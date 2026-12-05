module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Masyutka, Mikhail Moklyachuk,
   Maria Sidei, "Interpolation Problem for Multidimensional Stationary Processes with Missing
   Observations", arXiv:2511.07240, https://arxiv.org/abs/2511.07240. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07240.MinimaxGeneral
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Least Favorable Spectral Densities in Strip and $L_2$-Neighborhood Classes

Formalization of Section 5 of Masyutka, Moklyachuk, and Sidei, *Interpolation Problem for
Multidimensional Stationary Processes with Missing Observations* (`arXiv:2511.07240`,
*Stat. Optim. Inf. Comput.* 7 (2019), 118–136), proved under standard Lean axioms.

## Main declarations

* `stripMult1`..`stripMult4`, `l2Mult1`..`l2Mult4`: KKT Lagrange multiplier matrices for the
  strip classes $(D_V^U)^k$ and $L_2$-neighborhood classes $D_{2\delta}^k$ ($k = 1, 2, 3, 4$).
* `trace_integral_le_classDVU_1`..`trace_integral_le_classDVU_4`: trace-integral maximality
  inequalities on $(D_V^U)^k$ ($k = 1, 2, 3, 4$) via scalar and matrix complementary slackness.
* `trace_integral_le_classD2delta_1`..`trace_integral_le_classD2delta_4`: trace-integral maximality
  inequalities on $D_{2\delta}^k$ ($k = 1, 2, 3, 4$) via the $L^2$ Young / Cauchy–Schwarz
  inequality on the sphere boundary.
* `zero_mem_subdifferential_DVU1_D2delta1`..`zero_mem_subdifferential_DVU4_D2delta4`: KKT
  characterizations of $0 \in \partial \Delta_{(D_V^U)^k \times D_{2\delta}^k}(F^0, G^0)$
  (`\label{eq_5_1}`–`\label{eq_5_12}`).
* `theorem_5_1_DVU1_D2delta1`..`theorem_5_1_DVU4_D2delta4`: **Theorem 5.1**, establishing least
  favorability (`IsLeastFavorable`) and minimax-robustness (`IsMinimaxRobust`) of
  $h^0 = h(F^0, G^0)$ on $(D_V^U)^k \times D_{2\delta}^k$ ($k = 1, 2, 3, 4$).
* `corollary_5_1_DVU1`..`corollary_5_1_DVU4`,
  `corollary_5_2_D2delta1`..`corollary_5_2_D2delta4`: **Corollary 5.1** and **Corollary 5.2**,
  specializing to noiseless observations ($G = 0$) on $(D_V^U)^k$ and $D_{2\delta}^k$.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240v1`), Section 5 (Eqs. (35)–(46), Theorem 5.1, Corollary 5.1, and
Corollary 5.2).

## Formalization notes

1. In Eqs. (37), (40), (43), (46), and Eqs. (55)–(58) of Corollary 5.2, the source paper writes
   the dummy variable $G$ instead of the least favorable density $G^0$ (or $F^0$ in Corollary 5.2).
2. In Eq. (42) and Eq. (53) of Corollary 5.2, the source paper omits the weight matrix factor
   $B_2^\top$ on the right-hand side (compare Eq. (24) and Eq. (41)); the repaired statements
   include $B_2^\top$.
3. In Eq. (48) of Corollary 5.1 (for $(D_V^U)^2$), the source paper misprints the $D_{2\delta}^2$
   multiplier $\beta_k^2(g_{kk}^0 - g_{kk}^1)$ instead of the $(D_V^U)^2$ multiplier
   $\alpha_k^2 + \gamma_{1k}(\lambda) + \gamma_{2k}(\lambda)$.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section MultiplierDefinitions

variable {ι : Type*}

/-- KKT multiplier matrix $M_F^1(\lambda) = (\alpha^2 + \gamma_1(\lambda) + \gamma_2(\lambda)) I$
for the trace strip class $(D_V^U)^1$ (`\label{eq_5_1}`). -/
@[expose] noncomputable def stripMult1 [DecidableEq ι] (α : ℝ) (γ₁ γ₂ : ℝ → ℝ) (lam : ℝ) :
    Matrix ι ι ℂ :=
  ((α ^ 2 + γ₁ lam + γ₂ lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- KKT multiplier matrix $M_F^2(\lambda) = \mathrm{diag}(\alpha_k^2 + \gamma_{1k}(\lambda) +
\gamma_{2k}(\lambda))$ for the diagonal strip class $(D_V^U)^2$ (`\label{eq_5_4}`). -/
@[expose] noncomputable def stripMult2 [DecidableEq ι] (α : ι → ℝ) (γ₁ γ₂ : ℝ → ι → ℝ)
    (lam : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun k ↦ ((α k ^ 2 + γ₁ lam k + γ₂ lam k : ℝ) : ℂ))

/-- KKT multiplier matrix $M_F^3(\lambda) = (\alpha^2 + \gamma'_1(\lambda) + \gamma'_2(\lambda))
B_1^\top$ for the weighted-trace strip class $(D_V^U)^3$ (`\label{eq_5_7}`). -/
@[expose] noncomputable def stripMult3 (B1 : Matrix ι ι ℂ) (α : ℝ) (γ₁ γ₂ : ℝ → ℝ) (lam : ℝ) :
    Matrix ι ι ℂ :=
  ((α ^ 2 + γ₁ lam + γ₂ lam : ℝ) : ℂ) • B1ᵀ

/-- KKT multiplier matrix $M_F^4(\lambda) = \vec{\alpha}\vec{\alpha}^* + \Gamma_1(\lambda) +
\Gamma_2(\lambda)$ for the Loewner matrix strip class $(D_V^U)^4$ (`\label{eq_5_10}`). -/
@[expose] def stripMult4 (α : ι → ℂ) (Γ₁ Γ₂ : ℝ → Matrix ι ι ℂ) (lam : ℝ) :
    Matrix ι ι ℂ :=
  rankOneMatrix α + Γ₁ lam + Γ₂ lam

/-- KKT multiplier matrix $M_G^1(\lambda) = \beta^2 \mathrm{Tr}(G^0(\lambda) - G_1(\lambda)) I$
for the trace $L_2$-neighborhood class $D_{2\delta}^1$ (`\label{eq_5_2}`). -/
@[expose] noncomputable def l2Mult1 [Fintype ι] [DecidableEq ι] (β : ℝ)
    (G1 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) : Matrix ι ι ℂ :=
  (((β ^ 2 : ℝ) : ℂ) * Matrix.trace (G0 lam - G1 lam)) • (1 : Matrix ι ι ℂ)

/-- KKT multiplier matrix $M_G^2(\lambda) = \mathrm{diag}(\beta_k^2(g_{kk}^0(\lambda) -
g_{kk}^1(\lambda)))$ for the diagonal $L_2$-neighborhood class $D_{2\delta}^2$
(`\label{eq_5_5}`). -/
@[expose] noncomputable def l2Mult2 [DecidableEq ι] (β : ι → ℝ)
    (G1 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun k ↦ ((β k ^ 2 : ℝ) : ℂ) * (G0 lam k k - G1 lam k k))

/-- KKT multiplier matrix $M_G^3(\lambda) = \beta^2 \langle B_2, G^0(\lambda) - G_1(\lambda)
\rangle B_2^\top$ for $D_{2\delta}^3$ (`\label{eq_5_8}`, with repaired $B_2^\top$ factor). -/
@[expose] noncomputable def l2Mult3 [Fintype ι] (B2 : Matrix ι ι ℂ) (β : ℝ)
    (G1 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) : Matrix ι ι ℂ :=
  (((β ^ 2 : ℝ) : ℂ) * hsInner B2 (G0 lam - G1 lam)) • B2ᵀ

/-- KKT multiplier matrix $M_G^4(\lambda) = \{\beta_{ij}(g_{ij}^0(\lambda) -
g_{ij}^1(\lambda))\}_{i,j}$ for the entrywise $L_2$-neighborhood class $D_{2\delta}^4$
(`\label{eq_5_11}`). -/
@[expose] noncomputable def l2Mult4 (β : ι → ι → ℝ) (G1 G0 : ℝ → Matrix ι ι ℂ) (lam : ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of (fun i j ↦ (β i j : ℂ) * (G0 lam i j - G1 lam i j))

end MultiplierDefinitions

section MatrixTraceHelpers

variable {ι : Type*} [Fintype ι]

/-- Trace of a diagonal matrix times any matrix:
$\mathrm{Tr}(\mathrm{diag}(d) M) = \sum_i d_i M_{ii}$. -/
private lemma trace_diagonal_mul [DecidableEq ι] (d : ι → ℂ) (M : Matrix ι ι ℂ) :
    Matrix.trace (Matrix.diagonal d * M) = ∑ i : ι, d i * M i i := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]

/-- For two positive-semidefinite complex matrices $A, B$, $\mathrm{Re}\,\mathrm{Tr}(A B) \ge 0$. -/
private lemma trace_mul_re_nonneg_of_posSemidef {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  classical
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (ev i : ℂ))
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
  have hev_nonneg : ∀ i : ι, 0 ≤ ev i := by
    intro i
    have hq := hA.dotProduct_mulVec_nonneg ⇑(hA.isHermitian.eigenvectorBasis i)
    have heq := hA.isHermitian.eigenvalues_eq i
    simp only [ev, heq, RCLike.re_to_complex]
    exact (Complex.nonneg_iff.mp hq).1
  have htr : Matrix.trace (A * B) = Matrix.trace (D * (Uᴴ * B * U)) := by
    calc
      Matrix.trace (A * B) = Matrix.trace ((U * D * Uᴴ) * B) := by rw [hspec]
      _ = Matrix.trace ((U * (D * Uᴴ)) * B) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U * ((D * Uᴴ) * B)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (((D * Uᴴ) * B) * U) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (D * (Uᴴ * B * U)) := by simp only [Matrix.mul_assoc]
  rw [htr, trace_diagonal_mul]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hB' : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  exact mul_nonneg (hev_nonneg i) (hB'.diag_re_nonneg i)

/-- Elementary Young inequality $a (b - a) \le \frac{1}{2}(b^2 - a^2)$ for real numbers. -/
private lemma real_mul_sub_le_half_sq_sub (a b : ℝ) :
    a * (b - a) ≤ (b ^ 2 - a ^ 2) / 2 := by
  have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg (b - a)
  linarith

/-- Complex Young inequality $\mathrm{Re}(\overline{z_0}(z - z_0)) \le
\frac{1}{2}(\|z\|^2 - \|z_0\|^2)$. -/
private lemma complex_re_star_mul_sub_le_half_normSq_sub (z₀ z : ℂ) :
    (star z₀ * (z - z₀)).re ≤ (‖z‖ ^ 2 - ‖z₀‖ ^ 2) / 2 := by
  have hzz₀ : (star z₀ * z₀).re = ‖z₀‖ ^ 2 := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    have hsq := Complex.normSq_apply z₀
    linarith [Complex.normSq_eq_norm_sq z₀]
  have hre : (star z₀ * z).re ≤ (‖z₀‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
    have h1 : (star z₀ * z).re ≤ ‖star z₀ * z‖ := Complex.re_le_norm _
    have h2 : ‖star z₀ * z‖ = ‖z₀‖ * ‖z‖ := by simp
    have h3 : ‖z₀‖ * ‖z‖ ≤ (‖z₀‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
      have : 0 ≤ (‖z₀‖ - ‖z‖) ^ 2 := sq_nonneg _
      linarith
    linarith [h1, h2, h3]
  have hsub : (star z₀ * (z - z₀)).re = (star z₀ * z).re - (star z₀ * z₀).re := by
    rw [mul_sub, Complex.sub_re]
  linarith [hsub, hzz₀, hre]

/-- The real part of the trace of a spectral density matrix is integrable on $\mathbb{R}$. -/
private lemma integrable_trace_re_of_isSpectralDensityMatrix {F : ℝ → Matrix ι ι ℂ}
    (hF : IsSpectralDensityMatrix F) :
    Integrable (fun lam : ℝ ↦ (Matrix.trace (F lam)).re) := by
  have hsum : (fun lam : ℝ ↦ (Matrix.trace (F lam)).re) =
      fun lam : ℝ ↦ ∑ k : ι, (F lam k k).re := by
    ext lam; simp [Matrix.trace, Matrix.diag]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hF.integrable k k).re

/-- Commute Bochner integration with a finite sum over a `Fintype` index. -/
private lemma integral_sum_univ {α : Type*} [Fintype α] {f : α → ℝ → ℝ}
    (hf : ∀ i : α, Integrable (f i)) :
    ∫ lam : ℝ, ∑ i : α, f i lam = ∑ i : α, ∫ lam : ℝ, f i lam :=
  integral_finsetSum Finset.univ fun i _ ↦ hf i

/-- Commute Bochner integration with a double finite sum over `Fintype` indices. -/
private lemma integral_sum_sum_univ {α β : Type*} [Fintype α] [Fintype β] {f : α → β → ℝ → ℝ}
    (hf : ∀ (i : α) (j : β), Integrable (f i j)) :
    ∫ lam : ℝ, ∑ i : α, ∑ j : β, f i j lam = ∑ i : α, ∑ j : β, ∫ lam : ℝ, f i j lam := by
  rw [integral_sum_univ fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sum_univ fun j ↦ hf i j

/-- Elementary $L^2$ sphere bound: if $\frac{1}{2\pi}\int u = \delta$,
$\frac{1}{2\pi}\int v \le \delta$, and $0 \le c$, then $c \int (v - u) \le 0$. -/
private lemma half_sq_sub_integral_nonpos {u v : ℝ → ℝ} {c δ : ℝ}
    (hc : 0 ≤ c) (hu_int : Integrable u) (hv_int : Integrable v)
    (hu_eq : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, u lam = δ)
    (hv_le : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, v lam ≤ δ) :
    c * ∫ lam : ℝ, (v lam - u lam) ≤ 0 := by
  rw [integral_sub hv_int hu_int]
  have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : ∫ lam : ℝ, v lam ≤ 2 * Real.pi * δ := by
    have := mul_le_mul_of_nonneg_left hv_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
  have h2 : ∫ lam : ℝ, u lam = 2 * Real.pi * δ := by
    have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) hu_eq
    simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
  nlinarith

/-- Square of the real part of a complex number with zero imaginary part equals `‖z‖ ^ 2`. -/
private lemma re_sq_eq_norm_sq {z : ℂ} (hz : z.im = 0) : z.re ^ 2 = ‖z‖ ^ 2 := by
  have hnorm := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, hz, mul_zero, add_zero, ← sq] at hnorm
  exact hnorm

end MatrixTraceHelpers

section StripClassBounds

variable {ι : Type*} [Fintype ι]

/-- Trace-integral maximality inequality on the trace strip class $(D_V^U)^1$ (`\label{eq_5_1}`). -/
theorem trace_integral_le_classDVU_1 [DecidableEq ι]
    {V U F0 F : ℝ → Matrix ι ι ℂ} {p α : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hF0 : F0 ∈ classDVU_1 V U p) (hF : F ∈ classDVU_1 V U p)
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (Matrix.trace (V lam)).re < (Matrix.trace (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (Matrix.trace (F0 lam)).re < (Matrix.trace (U lam)).re → γ₂ lam = 0)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F0 lam)).re) := by
  rw [mem_classDVU_1_iff] at hF0 hF
  have htr_eval : ∀ X : ℝ → Matrix ι ι ℂ, ∀ lam : ℝ,
      (Matrix.trace (stripMult1 α γ₁ γ₂ lam * X lam)).re =
        α ^ 2 * (Matrix.trace (X lam)).re + (γ₁ lam + γ₂ lam) * (Matrix.trace (X lam)).re := by
    intro X lam
    simp only [stripMult1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hpt : ∀ lam : ℝ,
      (γ₁ lam + γ₂ lam) * (Matrix.trace (F lam)).re ≤
        (γ₁ lam + γ₂ lam) * (Matrix.trace (F0 lam)).re := by
    intro lam
    have h1 : γ₁ lam * (Matrix.trace (F lam)).re ≤ γ₁ lam * (Matrix.trace (F0 lam)).re := by
      rcases eq_or_lt_of_le (hF0.2.1 lam).1 with heq | hlt
      · rw [← heq]; exact mul_le_mul_of_nonpos_left (hF.2.1 lam).1 (hγ₁_le lam)
      · simp [hγ₁_cs lam hlt]
    have h2 : γ₂ lam * (Matrix.trace (F lam)).re ≤ γ₂ lam * (Matrix.trace (F0 lam)).re := by
      rcases eq_or_lt_of_le (hF0.2.1 lam).2 with heq | hlt
      · rw [heq]; exact mul_le_mul_of_nonneg_left (hF.2.1 lam).2 (hγ₂_ge lam)
      · simp [hγ₂_cs lam hlt]
    linarith
  have hInt_trF := (integrable_trace_re_of_isSpectralDensityMatrix hF.1).const_mul (α ^ 2)
  have hInt_trF0 := (integrable_trace_re_of_isSpectralDensityMatrix hF0.1).const_mul (α ^ 2)
  have hInt_gF : Integrable (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (Matrix.trace (F lam)).re) := by
    have heq : (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (Matrix.trace (F lam)).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F lam)).re -
          α ^ 2 * (Matrix.trace (F lam)).re := by ext lam; rw [htr_eval]; ring
    rw [heq]; exact hInt.sub hInt_trF
  have hInt_gF0 : Integrable (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (Matrix.trace (F0 lam)).re) := by
    have heq : (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (Matrix.trace (F0 lam)).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F0 lam)).re -
          α ^ 2 * (Matrix.trace (F0 lam)).re := by ext lam; rw [htr_eval]; ring
    rw [heq]; exact hInt0.sub hInt_trF0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [htr_eval]
  rw [integral_add hInt_trF hInt_gF, integral_add hInt_trF0 hInt_gF0]
  have heq_p : ∫ lam : ℝ, α ^ 2 * (Matrix.trace (F lam)).re =
      ∫ lam : ℝ, α ^ 2 * (Matrix.trace (F0 lam)).re := by
    rw [integral_const_mul, integral_const_mul]
    have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ∫ lam : ℝ, (Matrix.trace (F lam)).re = 2 * Real.pi * p := by
      have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) hF.2.2
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
    have h2 : ∫ lam : ℝ, (Matrix.trace (F0 lam)).re = 2 * Real.pi * p := by
      have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) hF0.2.2
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
    rw [h1, h2]
  rw [heq_p]
  exact add_le_add le_rfl (integral_mono hInt_gF hInt_gF0 hpt)

/-- Trace-integral maximality inequality on the diagonal strip class $(D_V^U)^2$
(`\label{eq_5_4}`). -/
theorem trace_integral_le_classDVU_2 [DecidableEq ι]
    {V U F0 F : ℝ → Matrix ι ι ℂ} {p α : ι → ℝ} {γ₁ γ₂ : ℝ → ι → ℝ}
    (hF0 : F0 ∈ classDVU_2 V U p) (hF : F ∈ classDVU_2 V U p)
    (hγ₁_le : ∀ (lam : ℝ) (k : ι), γ₁ lam k ≤ 0)
    (hγ₁_cs : ∀ (lam : ℝ) (k : ι), (V lam k k).re < (F0 lam k k).re → γ₁ lam k = 0)
    (hγ₂_ge : ∀ (lam : ℝ) (k : ι), 0 ≤ γ₂ lam k)
    (hγ₂_cs : ∀ (lam : ℝ) (k : ι), (F0 lam k k).re < (U lam k k).re → γ₂ lam k = 0)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F0 lam)).re) := by
  rw [mem_classDVU_2_iff] at hF0 hF
  have htr_eval : ∀ X : ℝ → Matrix ι ι ℂ, ∀ lam : ℝ,
      (Matrix.trace (stripMult2 α γ₁ γ₂ lam * X lam)).re =
        (∑ k : ι, α k ^ 2 * (X lam k k).re) +
          (∑ k : ι, (γ₁ lam k + γ₂ lam k) * (X lam k k).re) := by
    intro X lam
    rw [stripMult2, trace_diagonal_mul, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hpt : ∀ lam : ℝ,
      (∑ k : ι, (γ₁ lam k + γ₂ lam k) * (F lam k k).re) ≤
        (∑ k : ι, (γ₁ lam k + γ₂ lam k) * (F0 lam k k).re) := by
    intro lam
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : γ₁ lam k * (F lam k k).re ≤ γ₁ lam k * (F0 lam k k).re := by
      rcases eq_or_lt_of_le (hF0.2.1 lam k).1 with heq | hlt
      · rw [← heq]; exact mul_le_mul_of_nonpos_left (hF.2.1 lam k).1 (hγ₁_le lam k)
      · simp [hγ₁_cs lam k hlt]
    have h2 : γ₂ lam k * (F lam k k).re ≤ γ₂ lam k * (F0 lam k k).re := by
      rcases eq_or_lt_of_le (hF0.2.1 lam k).2 with heq | hlt
      · rw [heq]; exact mul_le_mul_of_nonneg_left (hF.2.1 lam k).2 (hγ₂_ge lam k)
      · simp [hγ₂_cs lam k hlt]
    linarith
  have hInt_aF : Integrable (fun lam : ℝ ↦ ∑ k : ι, α k ^ 2 * (F lam k k).re) :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hF.1.integrable k k).re.const_mul (α k ^ 2)
  have hInt_aF0 : Integrable (fun lam : ℝ ↦ ∑ k : ι, α k ^ 2 * (F0 lam k k).re) :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hF0.1.integrable k k).re.const_mul (α k ^ 2)
  have hInt_gF : Integrable (fun lam : ℝ ↦ ∑ k : ι, (γ₁ lam k + γ₂ lam k) * (F lam k k).re) := by
    have heq : (fun lam : ℝ ↦ ∑ k : ι, (γ₁ lam k + γ₂ lam k) * (F lam k k).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F lam)).re -
          ∑ k : ι, α k ^ 2 * (F lam k k).re := by ext lam; rw [htr_eval]; ring
    rw [heq]; exact hInt.sub hInt_aF
  have hInt_gF0 : Integrable (fun lam : ℝ ↦ ∑ k : ι, (γ₁ lam k + γ₂ lam k) * (F0 lam k k).re) := by
    have heq : (fun lam : ℝ ↦ ∑ k : ι, (γ₁ lam k + γ₂ lam k) * (F0 lam k k).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F0 lam)).re -
          ∑ k : ι, α k ^ 2 * (F0 lam k k).re := by ext lam; rw [htr_eval]; ring
    rw [heq]; exact hInt0.sub hInt_aF0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [htr_eval]
  rw [integral_add hInt_aF hInt_gF, integral_add hInt_aF0 hInt_gF0]
  have heq_p : ∫ lam : ℝ, (∑ k : ι, α k ^ 2 * (F lam k k).re) =
      ∫ lam : ℝ, (∑ k : ι, α k ^ 2 * (F0 lam k k).re) := by
    have hsum1 : ∫ lam : ℝ, (∑ k : ι, α k ^ 2 * (F lam k k).re) =
        ∑ k : ι, ∫ lam : ℝ, α k ^ 2 * (F lam k k).re :=
      integral_sum_univ fun k ↦ (hF.1.integrable k k).re.const_mul (α k ^ 2)
    have hsum2 : ∫ lam : ℝ, (∑ k : ι, α k ^ 2 * (F0 lam k k).re) =
        ∑ k : ι, ∫ lam : ℝ, α k ^ 2 * (F0 lam k k).re :=
      integral_sum_univ fun k ↦ (hF0.1.integrable k k).re.const_mul (α k ^ 2)
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ∫ lam : ℝ, (F lam k k).re = 2 * Real.pi * p k := by
      have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) (hF.2.2 k)
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
    have h2 : ∫ lam : ℝ, (F0 lam k k).re = 2 * Real.pi * p k := by
      have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) (hF0.2.2 k)
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
    rw [h1, h2]
  rw [heq_p]
  exact add_le_add le_rfl (integral_mono hInt_gF hInt_gF0 hpt)

/-- Trace-integral maximality inequality on the weighted-trace strip class $(D_V^U)^3$
(`\label{eq_5_7}`). -/
theorem trace_integral_le_classDVU_3
    {B1 : Matrix ι ι ℂ} {V U F0 F : ℝ → Matrix ι ι ℂ} {p α : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (_hB1_herm : B1.IsHermitian)
    (hF0 : F0 ∈ classDVU_3 B1 V U p) (hF : F ∈ classDVU_3 B1 V U p)
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (hsInner B1 (V lam)).re < (hsInner B1 (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (hsInner B1 (F0 lam)).re < (hsInner B1 (U lam)).re → γ₂ lam = 0)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F0 lam)).re) := by
  rw [mem_classDVU_3_iff] at hF0 hF
  have htr_hs : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X → ∀ lam : ℝ,
      (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * X lam)).re =
        α ^ 2 * (hsInner B1 (X lam)).re + (γ₁ lam + γ₂ lam) * (hsInner B1 (X lam)).re := by
    intro X _hX lam
    simp only [stripMult3, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsInner_def,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hpt : ∀ lam : ℝ,
      (γ₁ lam + γ₂ lam) * (hsInner B1 (F lam)).re ≤
        (γ₁ lam + γ₂ lam) * (hsInner B1 (F0 lam)).re := by
    intro lam
    have h1 : γ₁ lam * (hsInner B1 (F lam)).re ≤ γ₁ lam * (hsInner B1 (F0 lam)).re := by
      rcases eq_or_lt_of_le (hF0.2.1 lam).1 with heq | hlt
      · rw [← heq]; exact mul_le_mul_of_nonpos_left (hF.2.1 lam).1 (hγ₁_le lam)
      · simp [hγ₁_cs lam hlt]
    have h2 : γ₂ lam * (hsInner B1 (F lam)).re ≤ γ₂ lam * (hsInner B1 (F0 lam)).re := by
      rcases eq_or_lt_of_le (hF0.2.1 lam).2 with heq | hlt
      · rw [heq]; exact mul_le_mul_of_nonneg_left (hF.2.1 lam).2 (hγ₂_ge lam)
      · simp [hγ₂_cs lam hlt]
    linarith
  have hInt_hs : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X →
      Integrable (fun lam : ℝ ↦ (hsInner B1 (X lam)).re) := by
    intro X hX
    have heq : (fun lam : ℝ ↦ (hsInner B1 (X lam)).re) =
        fun lam : ℝ ↦ ∑ k : ι, ∑ l : ι,
          ((B1 k l).re * (X lam k l).re - (B1 k l).im * (X lam k l).im) := by
      ext lam
      simp only [hsInner_apply, Complex.re_sum, Complex.mul_re]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        ((hX.integrable k l).re.const_mul (B1 k l).re).sub
          ((hX.integrable k l).im.const_mul (B1 k l).im)
  have hInt_aF := (hInt_hs F hF.1).const_mul (α ^ 2)
  have hInt_aF0 := (hInt_hs F0 hF0.1).const_mul (α ^ 2)
  have hInt_gF : Integrable (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (hsInner B1 (F lam)).re) := by
    have heq : (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (hsInner B1 (F lam)).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F lam)).re -
          α ^ 2 * (hsInner B1 (F lam)).re := by ext lam; rw [htr_hs F hF.1]; ring
    rw [heq]; exact hInt.sub hInt_aF
  have hInt_gF0 : Integrable (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (hsInner B1 (F0 lam)).re) := by
    have heq : (fun lam : ℝ ↦ (γ₁ lam + γ₂ lam) * (hsInner B1 (F0 lam)).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F0 lam)).re -
          α ^ 2 * (hsInner B1 (F0 lam)).re := by ext lam; rw [htr_hs F0 hF0.1]; ring
    rw [heq]; exact hInt0.sub hInt_aF0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [htr_hs F hF.1, htr_hs F0 hF0.1]
  rw [integral_add hInt_aF hInt_gF, integral_add hInt_aF0 hInt_gF0]
  have heq_p : ∫ lam : ℝ, α ^ 2 * (hsInner B1 (F lam)).re =
      ∫ lam : ℝ, α ^ 2 * (hsInner B1 (F0 lam)).re := by
    rw [integral_const_mul, integral_const_mul]
    have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ∫ lam : ℝ, (hsInner B1 (F lam)).re = 2 * Real.pi * p := by
      have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) hF.2.2
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
    have h2 : ∫ lam : ℝ, (hsInner B1 (F0 lam)).re = 2 * Real.pi * p := by
      have := congrArg (fun x : ℝ ↦ 2 * Real.pi * x) hF0.2.2
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using this
    rw [h1, h2]
  rw [heq_p]
  exact add_le_add le_rfl (integral_mono hInt_gF hInt_gF0 hpt)

/-- Trace-integral maximality inequality on the Loewner matrix strip class $(D_V^U)^4$
(`\label{eq_5_10}`) via matrix complementary slackness. -/
theorem trace_integral_le_classDVU_4
    {V U F0 F : ℝ → Matrix ι ι ℂ} {P : Matrix ι ι ℂ} {α : ι → ℂ}
    {Γ₁ Γ₂ : ℝ → Matrix ι ι ℂ}
    (hF0 : F0 ∈ classDVU_4 V U P) (hF : F ∈ classDVU_4 V U P)
    (hΓ₁_psd : ∀ lam : ℝ, (-Γ₁ lam).PosSemidef)
    (hΓ₁_cs : ∀ lam : ℝ, (Matrix.trace (Γ₁ lam * (F0 lam - V lam))).re = 0)
    (hΓ₂_psd : ∀ lam : ℝ, (Γ₂ lam).PosSemidef)
    (hΓ₂_cs : ∀ lam : ℝ, (Matrix.trace (Γ₂ lam * (U lam - F0 lam))).re = 0)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F0 lam)).re) := by
  rw [mem_classDVU_4_iff] at hF0 hF
  have hsplit : ∀ X : ℝ → Matrix ι ι ℂ, ∀ lam : ℝ,
      (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * X lam)).re =
        (Matrix.trace (rankOneMatrix α * X lam)).re +
          (Matrix.trace ((Γ₁ lam + Γ₂ lam) * X lam)).re := by
    intro X lam
    rw [stripMult4, add_assoc, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hpt : ∀ lam : ℝ,
      (Matrix.trace ((Γ₁ lam + Γ₂ lam) * F lam)).re ≤
        (Matrix.trace ((Γ₁ lam + Γ₂ lam) * F0 lam)).re := by
    intro lam
    have h1_nonneg := trace_mul_re_nonneg_of_posSemidef (hΓ₁_psd lam) (hF.2.1 lam).1
    have h1_expand : (Matrix.trace ((-Γ₁ lam) * (F lam - V lam))).re =
        -((Matrix.trace (Γ₁ lam * F lam)).re - (Matrix.trace (Γ₁ lam * V lam)).re) := by
      rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub,
        Complex.neg_re, Complex.sub_re]
    have h1_cs0 : (Matrix.trace (Γ₁ lam * F0 lam)).re = (Matrix.trace (Γ₁ lam * V lam)).re := by
      have := hΓ₁_cs lam; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at this; linarith
    have h2_nonneg := trace_mul_re_nonneg_of_posSemidef (hΓ₂_psd lam) (hF.2.1 lam).2
    have h2_expand : (Matrix.trace (Γ₂ lam * (U lam - F lam))).re =
        (Matrix.trace (Γ₂ lam * U lam)).re - (Matrix.trace (Γ₂ lam * F lam)).re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have h2_cs0 : (Matrix.trace (Γ₂ lam * F0 lam)).re = (Matrix.trace (Γ₂ lam * U lam)).re := by
      have := hΓ₂_cs lam; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at this; linarith
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    linarith
  have hInt_rk : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X →
      Integrable (fun lam : ℝ ↦ (Matrix.trace (rankOneMatrix α * X lam)).re) := by
    intro X hX
    have heq : (fun lam : ℝ ↦ (Matrix.trace (rankOneMatrix α * X lam)).re) =
        fun lam : ℝ ↦ ∑ i : ι, ∑ j : ι, (rankOneMatrix α i j * X lam j i).re := by
      ext lam; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hX.integrable j i).const_mul (rankOneMatrix α i j)).re
  have hInt_rkF := hInt_rk F hF.1
  have hInt_rkF0 := hInt_rk F0 hF0.1
  have hInt_gF : Integrable (fun lam : ℝ ↦ (Matrix.trace ((Γ₁ lam + Γ₂ lam) * F lam)).re) := by
    have heq : (fun lam : ℝ ↦ (Matrix.trace ((Γ₁ lam + Γ₂ lam) * F lam)).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F lam)).re -
          (Matrix.trace (rankOneMatrix α * F lam)).re := by ext lam; rw [hsplit]; ring
    rw [heq]; exact hInt.sub hInt_rkF
  have hInt_gF0 : Integrable (fun lam : ℝ ↦ (Matrix.trace ((Γ₁ lam + Γ₂ lam) * F0 lam)).re) := by
    have heq : (fun lam : ℝ ↦ (Matrix.trace ((Γ₁ lam + Γ₂ lam) * F0 lam)).re) =
        fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F0 lam)).re -
          (Matrix.trace (rankOneMatrix α * F0 lam)).re := by ext lam; rw [hsplit]; ring
    rw [heq]; exact hInt0.sub hInt_rkF0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [hsplit]
  rw [integral_add hInt_rkF hInt_gF, integral_add hInt_rkF0 hInt_gF0]
  have heq_P : ∫ lam : ℝ, (Matrix.trace (rankOneMatrix α * F lam)).re =
      ∫ lam : ℝ, (Matrix.trace (rankOneMatrix α * F0 lam)).re := by
    have hexp : ∀ X : ℝ → Matrix ι ι ℂ,
        (fun lam : ℝ ↦ (Matrix.trace (rankOneMatrix α * X lam)).re) =
          fun lam : ℝ ↦ ∑ i : ι, ∑ j : ι, (rankOneMatrix α i j * X lam j i).re := by
      intro X; ext lam; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    have hsumF : ∫ lam : ℝ, ∑ i : ι, ∑ j : ι, (rankOneMatrix α i j * F lam j i).re =
        ∑ i : ι, ∑ j : ι, ∫ lam : ℝ, (rankOneMatrix α i j * F lam j i).re :=
      integral_sum_sum_univ fun i j ↦ ((hF.1.integrable j i).const_mul (rankOneMatrix α i j)).re
    have hsumF0 : ∫ lam : ℝ, ∑ i : ι, ∑ j : ι, (rankOneMatrix α i j * F0 lam j i).re =
        ∑ i : ι, ∑ j : ι, ∫ lam : ℝ, (rankOneMatrix α i j * F0 lam j i).re :=
      integral_sum_sum_univ fun i j ↦
        ((hF0.1.integrable j i).const_mul (rankOneMatrix α i j)).re
    rw [hexp F, hexp F0, hsumF, hsumF0]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_ij : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X →
        (∫ lam : ℝ, (rankOneMatrix α i j * X lam j i).re) =
          (rankOneMatrix α i j * ∫ lam : ℝ, X lam j i).re := by
      intro X hX
      have hcomm : (∫ lam : ℝ, (rankOneMatrix α i j * X lam j i).re) =
          (∫ lam : ℝ, rankOneMatrix α i j * X lam j i).re := by
        have h := Complex.reCLM.integral_comp_comm
          ((hX.integrable j i).const_mul (rankOneMatrix α i j))
        simp only [Complex.reCLM_apply] at h
        exact h
      rw [hcomm, integral_const_mul]
    rw [hint_ij F hF.1, hint_ij F0 hF0.1]
    have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : ∫ lam : ℝ, F lam j i = ((2 * Real.pi : ℝ) : ℂ) * P j i := by
      have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) (hF.2.2 j i)
      simpa [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hne] using hmul
    have h2 : ∫ lam : ℝ, F0 lam j i = ((2 * Real.pi : ℝ) : ℂ) * P j i := by
      have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) (hF0.2.2 j i)
      simpa [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hne] using hmul
    rw [h1, h2]
  rw [heq_P]
  exact add_le_add le_rfl (integral_mono hInt_gF hInt_gF0 hpt)

end StripClassBounds

section L2NeighborhoodBounds

variable {ι : Type*} [Fintype ι]

/-- Trace-integral maximality inequality on the trace $L_2$-neighborhood class $D_{2\delta}^1$
(`\label{eq_5_2}`, `\label{eq_5_3}`). -/
theorem trace_integral_le_classD2delta_1 [DecidableEq ι]
    {G1 G0 G : ℝ → Matrix ι ι ℂ} {δ β : ℝ}
    (hG1 : IsSpectralDensityMatrix G1)
    (hG0 : G0 ∈ classD2delta_1 G1 δ) (hG : G ∈ classD2delta_1 G1 δ)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖Matrix.trace (G0 lam - G1 lam)‖ ^ 2 = δ)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult1 β G1 G0 lam * G0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult1 β G1 G0 lam * G0 lam)).re) := by
  rw [mem_classD2delta_1_iff] at hG0 hG
  let a : ℝ → ℝ := fun lam ↦ (Matrix.trace (G0 lam - G1 lam)).re
  let b : ℝ → ℝ := fun lam ↦ (Matrix.trace (G lam - G1 lam)).re
  have him_zero : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X → ∀ lam : ℝ,
      (Matrix.trace (X lam - G1 lam)).im = 0 := by
    intro X hX lam
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Complex.im_sum, Complex.sub_im]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [(hX.posSemidef lam).diag_im_eq_zero k, (hG1.posSemidef lam).diag_im_eq_zero k, sub_zero]
  have ha_sq : ∀ lam : ℝ, a lam ^ 2 = ‖Matrix.trace (G0 lam - G1 lam)‖ ^ 2 :=
    fun lam ↦ re_sq_eq_norm_sq (him_zero G0 hG0.1 lam)
  have hb_sq : ∀ lam : ℝ, b lam ^ 2 = ‖Matrix.trace (G lam - G1 lam)‖ ^ 2 :=
    fun lam ↦ re_sq_eq_norm_sq (him_zero G hG.1 lam)
  have heval : ∀ X : ℝ → Matrix ι ι ℂ, ∀ lam : ℝ,
      (Matrix.trace (l2Mult1 β G1 G0 lam * X lam)).re =
        β ^ 2 * (a lam * (Matrix.trace (X lam)).re) := by
    intro X lam
    rw [l2Mult1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, him_zero G0 hG0.1 lam, zero_mul, sub_zero]
  have hdiff : ∀ lam : ℝ,
      (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re -
        (Matrix.trace (l2Mult1 β G1 G0 lam * G0 lam)).re = β ^ 2 * (a lam * (b lam - a lam)) := by
    intro lam
    rw [heval G lam, heval G0 lam]
    have hba : (Matrix.trace (G lam)).re - (Matrix.trace (G0 lam)).re = b lam - a lam := by
      simp [a, b, Matrix.trace, Matrix.diag]
    calc
      β ^ 2 * (a lam * (Matrix.trace (G lam)).re) - β ^ 2 * (a lam * (Matrix.trace (G0 lam)).re)
        = β ^ 2 * (a lam * ((Matrix.trace (G lam)).re - (Matrix.trace (G0 lam)).re)) := by ring
      _ = β ^ 2 * (a lam * (b lam - a lam)) := by rw [hba]
  have hInt_diff : Integrable (fun lam : ℝ ↦ β ^ 2 * (a lam * (b lam - a lam))) := by
    have heq : (fun lam : ℝ ↦ β ^ 2 * (a lam * (b lam - a lam))) =
        fun lam : ℝ ↦ (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re -
          (Matrix.trace (l2Mult1 β G1 G0 lam * G0 lam)).re := by ext lam; exact (hdiff lam).symm
    rw [heq]; exact hInt.sub hInt0
  have hInt_rhs : Integrable (fun lam : ℝ ↦
      (β ^ 2 / 2) * (‖Matrix.trace (G lam - G1 lam)‖ ^ 2 -
        ‖Matrix.trace (G0 lam - G1 lam)‖ ^ 2)) :=
    (hG.2.1.sub hG0.2.1).const_mul (β ^ 2 / 2)
  have hpt : ∀ lam : ℝ,
      β ^ 2 * (a lam * (b lam - a lam)) ≤
        (β ^ 2 / 2) * (‖Matrix.trace (G lam - G1 lam)‖ ^ 2 -
          ‖Matrix.trace (G0 lam - G1 lam)‖ ^ 2) := by
    intro lam; rw [← ha_sq lam, ← hb_sq lam]
    have hy := real_mul_sub_le_half_sq_sub (a lam) (b lam)
    nlinarith [sq_nonneg β]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  suffices hsub : (∫ lam : ℝ, (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re) -
      (∫ lam : ℝ, (Matrix.trace (l2Mult1 β G1 G0 lam * G0 lam)).re) ≤ 0 by linarith
  rw [← integral_sub hInt hInt0]
  simp_rw [hdiff]
  refine (integral_mono hInt_diff hInt_rhs hpt).trans ?_
  rw [integral_const_mul]
  exact half_sq_sub_integral_nonpos (by positivity) hG0.2.1 hG.2.1 hbnd0 hG.2.2

/-- Trace-integral maximality inequality on the diagonal $L_2$-neighborhood class $D_{2\delta}^2$
(`\label{eq_5_5}`, `\label{eq_5_6}`). -/
theorem trace_integral_le_classD2delta_2 [DecidableEq ι]
    {G1 G0 G : ℝ → Matrix ι ι ℂ} {δ β : ι → ℝ}
    (hG1 : IsSpectralDensityMatrix G1)
    (hG0 : G0 ∈ classD2delta_2 G1 δ) (hG : G ∈ classD2delta_2 G1 δ)
    (hbnd0 : ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G0 lam k k - G1 lam k k‖ ^ 2 = δ k)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult2 β G1 G0 lam * G0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult2 β G1 G0 lam * G0 lam)).re) := by
  rw [mem_classD2delta_2_iff] at hG0 hG
  let a : ι → ℝ → ℝ := fun k lam ↦ (G0 lam k k - G1 lam k k).re
  let b : ι → ℝ → ℝ := fun k lam ↦ (G lam k k - G1 lam k k).re
  have him_zero : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X → ∀ (k : ι) (lam : ℝ),
      (X lam k k - G1 lam k k).im = 0 := by
    intro X hX k lam
    rw [Complex.sub_im, (hX.posSemidef lam).diag_im_eq_zero k,
      (hG1.posSemidef lam).diag_im_eq_zero k, sub_zero]
  have ha_sq : ∀ (k : ι) (lam : ℝ), a k lam ^ 2 = ‖G0 lam k k - G1 lam k k‖ ^ 2 :=
    fun k lam ↦ re_sq_eq_norm_sq (him_zero G0 hG0.1 k lam)
  have hb_sq : ∀ (k : ι) (lam : ℝ), b k lam ^ 2 = ‖G lam k k - G1 lam k k‖ ^ 2 :=
    fun k lam ↦ re_sq_eq_norm_sq (him_zero G hG.1 k lam)
  have heval : ∀ X : ℝ → Matrix ι ι ℂ, ∀ lam : ℝ,
      (Matrix.trace (l2Mult2 β G1 G0 lam * X lam)).re =
        ∑ k : ι, β k ^ 2 * (a k lam * (X lam k k).re) := by
    intro X lam
    rw [l2Mult2, trace_diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, him_zero G0 hG0.1 k lam, zero_mul, sub_zero]
  have hdiff : ∀ lam : ℝ,
      (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re -
        (Matrix.trace (l2Mult2 β G1 G0 lam * G0 lam)).re =
      ∑ k : ι, β k ^ 2 * (a k lam * (b k lam - a k lam)) := by
    intro lam
    rw [heval G lam, heval G0 lam, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hba : (G lam k k).re - (G0 lam k k).re = b k lam - a k lam := by simp [a, b]
    calc
      β k ^ 2 * (a k lam * (G lam k k).re) - β k ^ 2 * (a k lam * (G0 lam k k).re)
        = β k ^ 2 * (a k lam * ((G lam k k).re - (G0 lam k k).re)) := by ring
      _ = β k ^ 2 * (a k lam * (b k lam - a k lam)) := by rw [hba]
  have hInt_diff : Integrable (fun lam : ℝ ↦
      ∑ k : ι, β k ^ 2 * (a k lam * (b k lam - a k lam))) := by
    have heq : (fun lam : ℝ ↦ ∑ k : ι, β k ^ 2 * (a k lam * (b k lam - a k lam))) =
        fun lam : ℝ ↦ (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re -
          (Matrix.trace (l2Mult2 β G1 G0 lam * G0 lam)).re := by ext lam; exact (hdiff lam).symm
    rw [heq]; exact hInt.sub hInt0
  have hInt_rhs : Integrable (fun lam : ℝ ↦
      ∑ k : ι, (β k ^ 2 / 2) * (‖G lam k k - G1 lam k k‖ ^ 2 -
        ‖G0 lam k k - G1 lam k k‖ ^ 2)) :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (((hG.2 k).1.sub (hG0.2 k).1).const_mul (β k ^ 2 / 2))
  have hpt : ∀ lam : ℝ,
      (∑ k : ι, β k ^ 2 * (a k lam * (b k lam - a k lam))) ≤
        ∑ k : ι, (β k ^ 2 / 2) * (‖G lam k k - G1 lam k k‖ ^ 2 -
          ‖G0 lam k k - G1 lam k k‖ ^ 2) := by
    intro lam
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← ha_sq k lam, ← hb_sq k lam]
    have hy := real_mul_sub_le_half_sq_sub (a k lam) (b k lam)
    nlinarith [sq_nonneg (β k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  suffices hsub : (∫ lam : ℝ, (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re) -
      (∫ lam : ℝ, (Matrix.trace (l2Mult2 β G1 G0 lam * G0 lam)).re) ≤ 0 by linarith
  rw [← integral_sub hInt hInt0]
  simp_rw [hdiff]
  refine (integral_mono hInt_diff hInt_rhs hpt).trans ?_
  have hsum_int :
      (∫ lam : ℝ, ∑ k : ι, (β k ^ 2 / 2) *
        (‖G lam k k - G1 lam k k‖ ^ 2 - ‖G0 lam k k - G1 lam k k‖ ^ 2)) =
      ∑ k : ι, ∫ lam : ℝ, (β k ^ 2 / 2) *
        (‖G lam k k - G1 lam k k‖ ^ 2 - ‖G0 lam k k - G1 lam k k‖ ^ 2) :=
    integral_sum_univ fun k ↦ (((hG.2 k).1.sub (hG0.2 k).1).const_mul (β k ^ 2 / 2))
  rw [hsum_int]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  rw [integral_const_mul]
  exact half_sq_sub_integral_nonpos (by positivity) (hG0.2 k).1 (hG.2 k).1 (hbnd0 k) (hG.2 k).2

/-- Trace-integral maximality inequality on the weighted-trace $L_2$-neighborhood class
$D_{2\delta}^3$ (`\label{eq_5_8}`, `\label{eq_5_9}`, with repaired $B_2^\top$ factor). -/
theorem trace_integral_le_classD2delta_3
    {B2 : Matrix ι ι ℂ} {G1 G0 G : ℝ → Matrix ι ι ℂ} {δ β : ℝ}
    (hB2_herm : B2.IsHermitian)
    (hG1 : IsSpectralDensityMatrix G1)
    (hG0 : G0 ∈ classD2delta_3 B2 G1 δ) (hG : G ∈ classD2delta_3 B2 G1 δ)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖hsInner B2 (G0 lam - G1 lam)‖ ^ 2 = δ)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G0 lam)).re) := by
  rw [mem_classD2delta_3_iff] at hG0 hG
  let a : ℝ → ℝ := fun lam ↦ (hsInner B2 (G0 lam - G1 lam)).re
  let b : ℝ → ℝ := fun lam ↦ (hsInner B2 (G lam - G1 lam)).re
  have him_zero : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X → ∀ lam : ℝ,
      (hsInner B2 (X lam - G1 lam)).im = 0 := by
    intro X hX lam
    exact hsInner_im_eq_zero hB2_herm
      ((hX.posSemidef lam).isHermitian.sub (hG1.posSemidef lam).isHermitian)
  have ha_sq : ∀ lam : ℝ, a lam ^ 2 = ‖hsInner B2 (G0 lam - G1 lam)‖ ^ 2 :=
    fun lam ↦ re_sq_eq_norm_sq (him_zero G0 hG0.1 lam)
  have hb_sq : ∀ lam : ℝ, b lam ^ 2 = ‖hsInner B2 (G lam - G1 lam)‖ ^ 2 :=
    fun lam ↦ re_sq_eq_norm_sq (him_zero G hG.1 lam)
  have heval : ∀ X : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix X → ∀ lam : ℝ,
      (Matrix.trace (l2Mult3 B2 β G1 G0 lam * X lam)).re =
        β ^ 2 * (a lam * (hsInner B2 (X lam)).re) := by
    intro X _hX lam
    have him0 : (B2ᵀ * (G0 lam - G1 lam)).trace.im = 0 := him_zero G0 hG0.1 lam
    simp only [l2Mult3, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsInner_def, a, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, him0]
  have hdiff : ∀ lam : ℝ,
      (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re -
        (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G0 lam)).re =
      β ^ 2 * (a lam * (b lam - a lam)) := by
    intro lam
    rw [heval G hG.1 lam, heval G0 hG0.1 lam]
    have hba : (hsInner B2 (G lam)).re - (hsInner B2 (G0 lam)).re = b lam - a lam := by
      simp [a, b, hsInner_apply, mul_sub, Finset.sum_sub_distrib]
    calc
      β ^ 2 * (a lam * (hsInner B2 (G lam)).re) - β ^ 2 * (a lam * (hsInner B2 (G0 lam)).re)
        = β ^ 2 * (a lam * ((hsInner B2 (G lam)).re - (hsInner B2 (G0 lam)).re)) := by ring
      _ = β ^ 2 * (a lam * (b lam - a lam)) := by rw [hba]
  have hInt_diff : Integrable (fun lam : ℝ ↦ β ^ 2 * (a lam * (b lam - a lam))) := by
    have heq : (fun lam : ℝ ↦ β ^ 2 * (a lam * (b lam - a lam))) =
        fun lam : ℝ ↦ (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re -
          (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G0 lam)).re := by ext lam; exact (hdiff lam).symm
    rw [heq]; exact hInt.sub hInt0
  have hInt_rhs : Integrable (fun lam : ℝ ↦
      (β ^ 2 / 2) * (‖hsInner B2 (G lam - G1 lam)‖ ^ 2 -
        ‖hsInner B2 (G0 lam - G1 lam)‖ ^ 2)) :=
    (hG.2.1.sub hG0.2.1).const_mul (β ^ 2 / 2)
  have hpt : ∀ lam : ℝ,
      β ^ 2 * (a lam * (b lam - a lam)) ≤
        (β ^ 2 / 2) * (‖hsInner B2 (G lam - G1 lam)‖ ^ 2 -
          ‖hsInner B2 (G0 lam - G1 lam)‖ ^ 2) := by
    intro lam; rw [← ha_sq lam, ← hb_sq lam]
    have hy := real_mul_sub_le_half_sq_sub (a lam) (b lam)
    nlinarith [sq_nonneg β]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  suffices hsub : (∫ lam : ℝ, (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re) -
      (∫ lam : ℝ, (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G0 lam)).re) ≤ 0 by linarith
  rw [← integral_sub hInt hInt0]
  simp_rw [hdiff]
  refine (integral_mono hInt_diff hInt_rhs hpt).trans ?_
  rw [integral_const_mul]
  exact half_sq_sub_integral_nonpos (by positivity) hG0.2.1 hG.2.1 hbnd0 hG.2.2

/-- Trace-integral maximality inequality on the entrywise $L_2$-neighborhood class $D_{2\delta}^4$
(`\label{eq_5_11}`, `\label{eq_5_12}`). -/
theorem trace_integral_le_classD2delta_4
    {G1 G0 G : ℝ → Matrix ι ι ℂ} {δ β : ι → ι → ℝ}
    (hG1 : IsSpectralDensityMatrix G1)
    (hG0 : G0 ∈ classD2delta_4 G1 δ) (hG : G ∈ classD2delta_4 G1 δ)
    (hβ : ∀ i j : ι, 0 ≤ β i j)
    (hbnd0 : ∀ i j : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G0 lam i j - G1 lam i j‖ ^ 2 = δ i j)
    (hInt0 : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult4 β G1 G0 lam * G0 lam)).re))
    (hInt : Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re)) :
    ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re) ≤
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (l2Mult4 β G1 G0 lam * G0 lam)).re) := by
  rw [mem_classD2delta_4_iff] at hG0 hG
  have hdiff : ∀ lam : ℝ,
      (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re -
        (Matrix.trace (l2Mult4 β G1 G0 lam * G0 lam)).re =
      ∑ i : ι, ∑ j : ι, β j i *
        (star (G0 lam i j - G1 lam i j) *
          ((G lam i j - G1 lam i j) - (G0 lam i j - G1 lam i j))).re := by
    intro lam
    have hsub : (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re -
        (Matrix.trace (l2Mult4 β G1 G0 lam * G0 lam)).re =
        (Matrix.trace (l2Mult4 β G1 G0 lam * (G lam - G0 lam))).re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    simp only [l2Mult4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Matrix.sub_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : G0 lam j i - G1 lam j i = star (G0 lam i j - G1 lam i j) := by
      rw [star_sub, (hG0.1.posSemidef lam).isHermitian.apply j i,
        (hG1.posSemidef lam).isHermitian.apply j i]
    have hGdiff : G lam i j - G0 lam i j =
        (G lam i j - G1 lam i j) - (G0 lam i j - G1 lam i j) := by ring
    rw [hconj, hGdiff, mul_assoc ((β j i : ℂ)),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hInt_diff : Integrable (fun lam : ℝ ↦
      ∑ i : ι, ∑ j : ι, β j i *
        (star (G0 lam i j - G1 lam i j) *
          ((G lam i j - G1 lam i j) - (G0 lam i j - G1 lam i j))).re) := by
    have heq : (fun lam : ℝ ↦ ∑ i : ι, ∑ j : ι, β j i *
          (star (G0 lam i j - G1 lam i j) *
            ((G lam i j - G1 lam i j) - (G0 lam i j - G1 lam i j))).re) =
        fun lam : ℝ ↦ (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re -
          (Matrix.trace (l2Mult4 β G1 G0 lam * G0 lam)).re := by ext lam; exact (hdiff lam).symm
    rw [heq]; exact hInt.sub hInt0
  have hInt_rhs : Integrable (fun lam : ℝ ↦
      ∑ i : ι, ∑ j : ι, (β j i / 2) *
        (‖G lam i j - G1 lam i j‖ ^ 2 - ‖G0 lam i j - G1 lam i j‖ ^ 2)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (((hG.2 i j).1.sub (hG0.2 i j).1).const_mul (β j i / 2))
  have hpt : ∀ lam : ℝ,
      (∑ i : ι, ∑ j : ι, β j i *
        (star (G0 lam i j - G1 lam i j) *
          ((G lam i j - G1 lam i j) - (G0 lam i j - G1 lam i j))).re) ≤
      ∑ i : ι, ∑ j : ι, (β j i / 2) *
        (‖G lam i j - G1 lam i j‖ ^ 2 - ‖G0 lam i j - G1 lam i j‖ ^ 2) := by
    intro lam
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hy := complex_re_star_mul_sub_le_half_normSq_sub
      (G0 lam i j - G1 lam i j) (G lam i j - G1 lam i j)
    have hβji := hβ j i
    nlinarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  suffices hsub : (∫ lam : ℝ, (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re) -
      (∫ lam : ℝ, (Matrix.trace (l2Mult4 β G1 G0 lam * G0 lam)).re) ≤ 0 by linarith
  rw [← integral_sub hInt hInt0]
  simp_rw [hdiff]
  refine (integral_mono hInt_diff hInt_rhs hpt).trans ?_
  have hsum_int :
      (∫ lam : ℝ, ∑ i : ι, ∑ j : ι, (β j i / 2) *
        (‖G lam i j - G1 lam i j‖ ^ 2 - ‖G0 lam i j - G1 lam i j‖ ^ 2)) =
      ∑ i : ι, ∑ j : ι, ∫ lam : ℝ, (β j i / 2) *
        (‖G lam i j - G1 lam i j‖ ^ 2 - ‖G0 lam i j - G1 lam i j‖ ^ 2) :=
    integral_sum_sum_univ fun i j ↦ (((hG.2 i j).1.sub (hG0.2 i j).1).const_mul (β j i / 2))
  rw [hsum_int]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  rw [integral_const_mul]
  exact half_sq_sub_integral_nonpos (by linarith [hβ j i])
    (hG0.2 i j).1 (hG.2 i j).1 (hbnd0 i j) (hG.2 i j).2

end L2NeighborhoodBounds

section SubdifferentialOptimality

variable {ι : Type*} [Fintype ι]

/-- Subdifferential optimality $0 \in \partial \Delta_{(D_V^U)^1 \times D_{2\delta}^1}(F^0, G^0)$
for the first pair $(D_V^U)^1 \times D_{2\delta}^1$ (`\label{eq_5_1}`–`\label{eq_5_3}`). -/
theorem zero_mem_subdifferential_DVU1_D2delta1 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {p δ α β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_1 V U p) (hG0 : G0 ∈ classD2delta_1 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (Matrix.trace (V lam)).re < (Matrix.trace (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (Matrix.trace (F0 lam)).re < (Matrix.trace (U lam)).re → γ₂ lam = 0)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖Matrix.trace (G0 lam - G1 lam)‖ ^ 2 = δ)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult1 α γ₁ γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult1 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_1 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_1 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0)
        (classDVU_1 V U p) (classD2delta_1 G1 δ)) (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (stripMult1 α γ₁ γ₂) (l2Mult1 β G1 G0)
    hF0 hG0 (fun lam ↦ ((mem_classDVU_1_iff V U p F0).mp hF0).1.posSemidef lam |>.isHermitian)
    (fun lam ↦ ((mem_classD2delta_1_iff G1 δ G0).mp hG0).1.posSemidef lam |>.isHermitian)
    hu hKKT_F hKKT_G
    (fun F hF ↦ trace_integral_le_classDVU_1 hF0 hF hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs
      (hIntF F0 hF0) (hIntF F hF))
    (fun G hG ↦ trace_integral_le_classD2delta_1 hG1 hG0 hG hbnd0
      (hIntG G0 hG0) (hIntG G hG))

/-- Subdifferential optimality $0 \in \partial \Delta_{(D_V^U)^2 \times D_{2\delta}^2}(F^0, G^0)$
for the second pair $(D_V^U)^2 \times D_{2\delta}^2$ (`\label{eq_5_4}`–`\label{eq_5_6}`). -/
theorem zero_mem_subdifferential_DVU2_D2delta2 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {p δ α β : ι → ℝ} {γ₁ γ₂ : ℝ → ι → ℝ}
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_2 V U p) (hG0 : G0 ∈ classD2delta_2 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hγ₁_le : ∀ (lam : ℝ) (k : ι), γ₁ lam k ≤ 0)
    (hγ₁_cs : ∀ (lam : ℝ) (k : ι), (V lam k k).re < (F0 lam k k).re → γ₁ lam k = 0)
    (hγ₂_ge : ∀ (lam : ℝ) (k : ι), 0 ≤ γ₂ lam k)
    (hγ₂_cs : ∀ (lam : ℝ) (k : ι), (F0 lam k k).re < (U lam k k).re → γ₂ lam k = 0)
    (hbnd0 : ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G0 lam k k - G1 lam k k‖ ^ 2 = δ k)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult2 α γ₁ γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult2 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_2 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_2 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0)
        (classDVU_2 V U p) (classD2delta_2 G1 δ)) (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (stripMult2 α γ₁ γ₂) (l2Mult2 β G1 G0)
    hF0 hG0 (fun lam ↦ ((mem_classDVU_2_iff V U p F0).mp hF0).1.posSemidef lam |>.isHermitian)
    (fun lam ↦ ((mem_classD2delta_2_iff G1 δ G0).mp hG0).1.posSemidef lam |>.isHermitian)
    hu hKKT_F hKKT_G
    (fun F hF ↦ trace_integral_le_classDVU_2 hF0 hF hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs
      (hIntF F0 hF0) (hIntF F hF))
    (fun G hG ↦ trace_integral_le_classD2delta_2 hG1 hG0 hG hbnd0
      (hIntG G0 hG0) (hIntG G hG))

/-- Subdifferential optimality $0 \in \partial \Delta_{(D_V^U)^3 \times D_{2\delta}^3}(F^0, G^0)$
for the third pair $(D_V^U)^3 \times D_{2\delta}^3$ (`\label{eq_5_7}`–`\label{eq_5_9}`). -/
theorem zero_mem_subdifferential_DVU3_D2delta3 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {B1 B2 : Matrix ι ι ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {p δ α β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hB1_herm : B1.IsHermitian) (hB2_herm : B2.IsHermitian)
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_3 B1 V U p) (hG0 : G0 ∈ classD2delta_3 B2 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (hsInner B1 (V lam)).re < (hsInner B1 (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (hsInner B1 (F0 lam)).re < (hsInner B1 (U lam)).re → γ₂ lam = 0)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖hsInner B2 (G0 lam - G1 lam)‖ ^ 2 = δ)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult3 B1 α γ₁ γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult3 B2 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_3 B1 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_3 B2 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0)
        (classDVU_3 B1 V U p) (classD2delta_3 B2 G1 δ)) (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (stripMult3 B1 α γ₁ γ₂) (l2Mult3 B2 β G1 G0)
    hF0 hG0 (fun lam ↦ ((mem_classDVU_3_iff B1 V U p F0).mp hF0).1.posSemidef lam |>.isHermitian)
    (fun lam ↦ ((mem_classD2delta_3_iff B2 G1 δ G0).mp hG0).1.posSemidef lam |>.isHermitian)
    hu hKKT_F hKKT_G
    (fun F hF ↦ trace_integral_le_classDVU_3 hB1_herm hF0 hF
      hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs (hIntF F0 hF0) (hIntF F hF))
    (fun G hG ↦ trace_integral_le_classD2delta_3 hB2_herm hG1 hG0 hG hbnd0
      (hIntG G0 hG0) (hIntG G hG))

/-- Subdifferential optimality $0 \in \partial \Delta_{(D_V^U)^4 \times D_{2\delta}^4}(F^0, G^0)$
for the fourth pair $(D_V^U)^4 \times D_{2\delta}^4$ (`\label{eq_5_10}`–`\label{eq_5_12}`). -/
theorem zero_mem_subdifferential_DVU4_D2delta4 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : ((ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {P : Matrix ι ι ℂ} {δ β : ι → ι → ℝ} {α : ι → ℂ}
    {Γ₁ Γ₂ : ℝ → Matrix ι ι ℂ}
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_4 V U P) (hG0 : G0 ∈ classD2delta_4 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hΓ₁_psd : ∀ lam : ℝ, (-Γ₁ lam).PosSemidef)
    (hΓ₁_cs : ∀ lam : ℝ, (Matrix.trace (Γ₁ lam * (F0 lam - V lam))).re = 0)
    (hΓ₂_psd : ∀ lam : ℝ, (Γ₂ lam).PosSemidef)
    (hΓ₂_cs : ∀ lam : ℝ, (Matrix.trace (Γ₂ lam * (U lam - F0 lam))).re = 0)
    (hβ : ∀ i j : ι, 0 ≤ β i j)
    (hbnd0 : ∀ i j : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G0 lam i j - G1 lam i j‖ ^ 2 = δ i j)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult4 α Γ₁ Γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult4 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_4 V U P,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_4 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0)
        (classDVU_4 V U P) (classD2delta_4 G1 δ)) (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (stripMult4 α Γ₁ Γ₂) (l2Mult4 β G1 G0)
    hF0 hG0 (fun lam ↦ ((mem_classDVU_4_iff V U P F0).mp hF0).1.posSemidef lam |>.isHermitian)
    (fun lam ↦ ((mem_classD2delta_4_iff G1 δ G0).mp hG0).1.posSemidef lam |>.isHermitian)
    hu hKKT_F hKKT_G
    (fun F hF ↦ trace_integral_le_classDVU_4 hF0 hF hΓ₁_psd hΓ₁_cs hΓ₂_psd hΓ₂_cs
      (hIntF F0 hF0) (hIntF F hF))
    (fun G hG ↦ trace_integral_le_classD2delta_4 hG1 hG0 hG hβ hbnd0
      (hIntG G0 hG0) (hIntG G hG))

end SubdifferentialOptimality

section MainTheorems

variable {ι : Type*} [Fintype ι]

/-- **Theorem 5.1** ($k = 1$): characterization of least favorable spectral densities
$(F^0, G^0) \in (D_V^U)^1 \times D_{2\delta}^1$ (`\label{eq_5_1}`–`\label{eq_5_3}`) and
minimax-robust spectral characteristic $h^0 = h(F^0, G^0)$. -/
theorem theorem_5_1_DVU1_D2delta1 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {p δ α β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_1 V U p) (hG0 : G0 ∈ classD2delta_1 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (h0_eq : optimalSpectralChar As Cs0 F0 G0 = hOpt F0 G0)
    (h0_adm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classDVU_1 V U p) (classD2delta_1 G1 δ))
    (hopt_min : ∀ F ∈ classDVU_1 V U p, ∀ G ∈ classD2delta_1 G1 δ,
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_1 V U p) (classD2delta_1 G1 δ),
      mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G)
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (Matrix.trace (V lam)).re < (Matrix.trace (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (Matrix.trace (F0 lam)).re < (Matrix.trace (U lam)).re → γ₂ lam = 0)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖Matrix.trace (G0 lam - G1 lam)‖ ^ 2 = δ)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult1 α γ₁ γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult1 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_1 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_1 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult1 β G1 G0 lam * G lam)).re)) :
    IsLeastFavorable As hOpt (classDVU_1 V U p) (classD2delta_1 G1 δ) F0 G0 ∧
      IsMinimaxRobust M N As (classDVU_1 V U p) (classD2delta_1 G1 δ)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) hOpt hF0 hG0 h0_eq h0_adm
    (zero_mem_subdifferential_DVU1_D2delta1 _ hG1 hF0 hG0 hu
      hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs hbnd0 hKKT_F hKKT_G hIntF hIntG)
    hopt_min

/-- **Theorem 5.1** ($k = 2$): characterization of least favorable spectral densities
$(F^0, G^0) \in (D_V^U)^2 \times D_{2\delta}^2$ (`\label{eq_5_4}`–`\label{eq_5_6}`) and
minimax-robust spectral characteristic $h^0 = h(F^0, G^0)$. -/
theorem theorem_5_1_DVU2_D2delta2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {p δ α β : ι → ℝ} {γ₁ γ₂ : ℝ → ι → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_2 V U p) (hG0 : G0 ∈ classD2delta_2 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (h0_eq : optimalSpectralChar As Cs0 F0 G0 = hOpt F0 G0)
    (h0_adm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classDVU_2 V U p) (classD2delta_2 G1 δ))
    (hopt_min : ∀ F ∈ classDVU_2 V U p, ∀ G ∈ classD2delta_2 G1 δ,
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_2 V U p) (classD2delta_2 G1 δ),
      mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G)
    (hγ₁_le : ∀ (lam : ℝ) (k : ι), γ₁ lam k ≤ 0)
    (hγ₁_cs : ∀ (lam : ℝ) (k : ι), (V lam k k).re < (F0 lam k k).re → γ₁ lam k = 0)
    (hγ₂_ge : ∀ (lam : ℝ) (k : ι), 0 ≤ γ₂ lam k)
    (hγ₂_cs : ∀ (lam : ℝ) (k : ι), (F0 lam k k).re < (U lam k k).re → γ₂ lam k = 0)
    (hbnd0 : ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G0 lam k k - G1 lam k k‖ ^ 2 = δ k)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult2 α γ₁ γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult2 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_2 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_2 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult2 β G1 G0 lam * G lam)).re)) :
    IsLeastFavorable As hOpt (classDVU_2 V U p) (classD2delta_2 G1 δ) F0 G0 ∧
      IsMinimaxRobust M N As (classDVU_2 V U p) (classD2delta_2 G1 δ)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) hOpt hF0 hG0 h0_eq h0_adm
    (zero_mem_subdifferential_DVU2_D2delta2 _ hG1 hF0 hG0 hu
      hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs hbnd0 hKKT_F hKKT_G hIntF hIntG)
    hopt_min

/-- **Theorem 5.1** ($k = 3$): characterization of least favorable spectral densities
$(F^0, G^0) \in (D_V^U)^3 \times D_{2\delta}^3$ (`\label{eq_5_7}`–`\label{eq_5_9}`) and
minimax-robust spectral characteristic $h^0 = h(F^0, G^0)$. -/
theorem theorem_5_1_DVU3_D2delta3 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {B1 B2 : Matrix ι ι ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {p δ α β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hB1_herm : B1.IsHermitian) (hB2_herm : B2.IsHermitian)
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_3 B1 V U p) (hG0 : G0 ∈ classD2delta_3 B2 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (h0_eq : optimalSpectralChar As Cs0 F0 G0 = hOpt F0 G0)
    (h0_adm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classDVU_3 B1 V U p) (classD2delta_3 B2 G1 δ))
    (hopt_min : ∀ F ∈ classDVU_3 B1 V U p, ∀ G ∈ classD2delta_3 B2 G1 δ,
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_3 B1 V U p) (classD2delta_3 B2 G1 δ),
      mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G)
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (hsInner B1 (V lam)).re < (hsInner B1 (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (hsInner B1 (F0 lam)).re < (hsInner B1 (U lam)).re → γ₂ lam = 0)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖hsInner B2 (G0 lam - G1 lam)‖ ^ 2 = δ)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult3 B1 α γ₁ γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult3 B2 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_3 B1 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_3 B2 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult3 B2 β G1 G0 lam * G lam)).re)) :
    IsLeastFavorable As hOpt (classDVU_3 B1 V U p) (classD2delta_3 B2 G1 δ) F0 G0 ∧
      IsMinimaxRobust M N As (classDVU_3 B1 V U p) (classD2delta_3 B2 G1 δ)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) hOpt hF0 hG0 h0_eq h0_adm
    (zero_mem_subdifferential_DVU3_D2delta3 _ hB1_herm hB2_herm
      hG1 hF0 hG0 hu hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs hbnd0 hKKT_F hKKT_G hIntF hIntG)
    hopt_min

/-- **Theorem 5.1** ($k = 4$): characterization of least favorable spectral densities
$(F^0, G^0) \in (D_V^U)^4 \times D_{2\delta}^4$ (`\label{eq_5_10}`–`\label{eq_5_12}`) and
minimax-robust spectral characteristic $h^0 = h(F^0, G^0)$. -/
theorem theorem_5_1_DVU4_D2delta4 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U G1 F0 G0 : ℝ → Matrix ι ι ℂ}
    {P : Matrix ι ι ℂ} {δ β : ι → ι → ℝ} {α : ι → ℂ}
    {Γ₁ Γ₂ : ℝ → Matrix ι ι ℂ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classDVU_4 V U P) (hG0 : G0 ∈ classD2delta_4 G1 δ)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (h0_eq : optimalSpectralChar As Cs0 F0 G0 = hOpt F0 G0)
    (h0_adm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classDVU_4 V U P) (classD2delta_4 G1 δ))
    (hopt_min : ∀ F ∈ classDVU_4 V U P, ∀ G ∈ classD2delta_4 G1 δ,
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_4 V U P) (classD2delta_4 G1 δ),
      mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G)
    (hΓ₁_psd : ∀ lam : ℝ, (-Γ₁ lam).PosSemidef)
    (hΓ₁_cs : ∀ lam : ℝ, (Matrix.trace (Γ₁ lam * (F0 lam - V lam))).re = 0)
    (hΓ₂_psd : ∀ lam : ℝ, (Γ₂ lam).PosSemidef)
    (hΓ₂_cs : ∀ lam : ℝ, (Matrix.trace (Γ₂ lam * (U lam - F0 lam))).re = 0)
    (hβ : ∀ i j : ι, 0 ≤ β i j)
    (hbnd0 : ∀ i j : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G0 lam i j - G1 lam i j‖ ^ 2 = δ i j)
    (hKKT_F : ∀ lam : ℝ,
      (F0 lam + G0 lam) * stripMult4 α Γ₁ Γ₂ lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ,
      (F0 lam + G0 lam) * l2Mult4 β G1 G0 lam * (F0 lam + G0 lam) =
        rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hIntF : ∀ F ∈ classDVU_4 V U P,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F lam)).re))
    (hIntG : ∀ G ∈ classD2delta_4 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult4 β G1 G0 lam * G lam)).re)) :
    IsLeastFavorable As hOpt (classDVU_4 V U P) (classD2delta_4 G1 δ) F0 G0 ∧
      IsMinimaxRobust M N As (classDVU_4 V U P) (classD2delta_4 G1 δ)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) hOpt hF0 hG0 h0_eq h0_adm
    (zero_mem_subdifferential_DVU4_D2delta4 _ hG1 hF0 hG0 hu
      hΓ₁_psd hΓ₁_cs hΓ₂_psd hΓ₂_cs hβ hbnd0 hKKT_F hKKT_G hIntF hIntG)
    hopt_min

/-- **Corollary 5.1** ($k = 1$): noiseless specialization ($G = 0$) for $(D_V^U)^1$. -/
theorem corollary_5_1_DVU1 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U F0 : ℝ → Matrix ι ι ℂ}
    {p α : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ classDVU_1 V U p) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDVU_1 V U p) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classDVU_1 V U p, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_1 V U p) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (Matrix.trace (V lam)).re < (Matrix.trace (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (Matrix.trace (F0 lam)).re < (Matrix.trace (U lam)).re → γ₂ lam = 0)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * stripMult1 α γ₁ γ₂ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classDVU_1 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult1 α γ₁ γ₂ lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDVU_1 V U p) {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classDVU_1 V U p) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (stripMult1 α γ₁ γ₂) hF0
      (fun lam ↦ ((mem_classDVU_1_iff V U p F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classDVU_1 hF0 hF hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.1** ($k = 2$): noiseless specialization ($G = 0$) for $(D_V^U)^2$
(with repaired diagonal strip multiplier $\alpha_k^2 + \gamma_{1k}(\lambda) +
\gamma_{2k}(\lambda)$). -/
theorem corollary_5_1_DVU2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U F0 : ℝ → Matrix ι ι ℂ}
    {p α : ι → ℝ} {γ₁ γ₂ : ℝ → ι → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ classDVU_2 V U p) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDVU_2 V U p) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classDVU_2 V U p, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_2 V U p) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hγ₁_le : ∀ (lam : ℝ) (k : ι), γ₁ lam k ≤ 0)
    (hγ₁_cs : ∀ (lam : ℝ) (k : ι), (V lam k k).re < (F0 lam k k).re → γ₁ lam k = 0)
    (hγ₂_ge : ∀ (lam : ℝ) (k : ι), 0 ≤ γ₂ lam k)
    (hγ₂_cs : ∀ (lam : ℝ) (k : ι), (F0 lam k k).re < (U lam k k).re → γ₂ lam k = 0)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * stripMult2 α γ₁ γ₂ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classDVU_2 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult2 α γ₁ γ₂ lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDVU_2 V U p) {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classDVU_2 V U p) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (stripMult2 α γ₁ γ₂) hF0
      (fun lam ↦ ((mem_classDVU_2_iff V U p F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classDVU_2 hF0 hF hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.1** ($k = 3$): noiseless specialization ($G = 0$) for $(D_V^U)^3$. -/
theorem corollary_5_1_DVU3 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {B1 : Matrix ι ι ℂ} {V U F0 : ℝ → Matrix ι ι ℂ}
    {p α : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hB1_herm : B1.IsHermitian)
    (hF0 : F0 ∈ classDVU_3 B1 V U p) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDVU_3 B1 V U p) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classDVU_3 B1 V U p, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_3 B1 V U p) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hγ₁_le : ∀ lam : ℝ, γ₁ lam ≤ 0)
    (hγ₁_cs : ∀ lam : ℝ, (hsInner B1 (V lam)).re < (hsInner B1 (F0 lam)).re → γ₁ lam = 0)
    (hγ₂_ge : ∀ lam : ℝ, 0 ≤ γ₂ lam)
    (hγ₂_cs : ∀ lam : ℝ, (hsInner B1 (F0 lam)).re < (hsInner B1 (U lam)).re → γ₂ lam = 0)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * stripMult3 B1 α γ₁ γ₂ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classDVU_3 B1 V U p,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult3 B1 α γ₁ γ₂ lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDVU_3 B1 V U p)
        {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classDVU_3 B1 V U p) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (stripMult3 B1 α γ₁ γ₂) hF0
      (fun lam ↦ ((mem_classDVU_3_iff B1 V U p F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classDVU_3 hB1_herm hF0 hF
        hγ₁_le hγ₁_cs hγ₂_ge hγ₂_cs (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.1** ($k = 4$): noiseless specialization ($G = 0$) for $(D_V^U)^4$. -/
theorem corollary_5_1_DVU4 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {V U F0 : ℝ → Matrix ι ι ℂ}
    {P : Matrix ι ι ℂ} {α : ι → ℂ} {Γ₁ Γ₂ : ℝ → Matrix ι ι ℂ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hF0 : F0 ∈ classDVU_4 V U P) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDVU_4 V U P) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classDVU_4 V U P, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classDVU_4 V U P) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hΓ₁_psd : ∀ lam : ℝ, (-Γ₁ lam).PosSemidef)
    (hΓ₁_cs : ∀ lam : ℝ, (Matrix.trace (Γ₁ lam * (F0 lam - V lam))).re = 0)
    (hΓ₂_psd : ∀ lam : ℝ, (Γ₂ lam).PosSemidef)
    (hΓ₂_cs : ∀ lam : ℝ, (Matrix.trace (Γ₂ lam * (U lam - F0 lam))).re = 0)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * stripMult4 α Γ₁ Γ₂ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classDVU_4 V U P,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (stripMult4 α Γ₁ Γ₂ lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDVU_4 V U P)
        {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classDVU_4 V U P) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (stripMult4 α Γ₁ Γ₂) hF0
      (fun lam ↦ ((mem_classDVU_4_iff V U P F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classDVU_4 hF0 hF hΓ₁_psd hΓ₁_cs hΓ₂_psd hΓ₂_cs
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.2** ($k = 1$): noiseless specialization ($G = 0$) for $D_{2\delta}^1$. -/
theorem corollary_5_2_D2delta1 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {G1 F0 : ℝ → Matrix ι ι ℂ} {δ β : ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classD2delta_1 G1 δ) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD2delta_1 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classD2delta_1 G1 δ, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classD2delta_1 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖Matrix.trace (F0 lam - G1 lam)‖ ^ 2 = δ)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * l2Mult1 β G1 F0 lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classD2delta_1 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult1 β G1 F0 lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD2delta_1 G1 δ)
        {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classD2delta_1 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (l2Mult1 β G1 F0) hF0
      (fun lam ↦ ((mem_classD2delta_1_iff G1 δ F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classD2delta_1 hG1 hF0 hF hbnd0
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.2** ($k = 2$): noiseless specialization ($G = 0$) for $D_{2\delta}^2$. -/
theorem corollary_5_2_D2delta2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {G1 F0 : ℝ → Matrix ι ι ℂ} {δ β : ι → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classD2delta_2 G1 δ) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD2delta_2 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classD2delta_2 G1 δ, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classD2delta_2 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hbnd0 : ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖F0 lam k k - G1 lam k k‖ ^ 2 = δ k)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * l2Mult2 β G1 F0 lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classD2delta_2 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult2 β G1 F0 lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD2delta_2 G1 δ)
        {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classD2delta_2 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (l2Mult2 β G1 F0) hF0
      (fun lam ↦ ((mem_classD2delta_2_iff G1 δ F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classD2delta_2 hG1 hF0 hF hbnd0
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.2** ($k = 3$): noiseless specialization ($G = 0$) for $D_{2\delta}^3$
(with repaired $B_2^\top$ factor). -/
theorem corollary_5_2_D2delta3 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {B2 : Matrix ι ι ℂ} {G1 F0 : ℝ → Matrix ι ι ℂ} {δ β : ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hB2_herm : B2.IsHermitian)
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classD2delta_3 B2 G1 δ) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD2delta_3 B2 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classD2delta_3 B2 G1 δ, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classD2delta_3 B2 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hbnd0 : (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖hsInner B2 (F0 lam - G1 lam)‖ ^ 2 = δ)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * l2Mult3 B2 β G1 F0 lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classD2delta_3 B2 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult3 B2 β G1 F0 lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD2delta_3 B2 G1 δ)
        {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classD2delta_3 B2 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (l2Mult3 B2 β G1 F0) hF0
      (fun lam ↦ ((mem_classD2delta_3_iff B2 G1 δ F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classD2delta_3 hB2_herm hG1 hF0 hF hbnd0
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

/-- **Corollary 5.2** ($k = 4$): noiseless specialization ($G = 0$) for $D_{2\delta}^4$. -/
theorem corollary_5_2_D2delta4 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : ℝ → ι → ℂ} {G1 F0 : ℝ → Matrix ι ι ℂ} {δ β : ι → ι → ℝ}
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (hG1 : IsSpectralDensityMatrix G1)
    (hF0 : F0 ∈ classD2delta_4 G1 δ) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (h0_eq : noiselessOptimalSpectralChar As Cs0 F0 = hOpt F0)
    (h0_adm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD2delta_4 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)})
    (hopt_min : ∀ F ∈ classD2delta_4 G1 δ, ∀ G ∈ ({(0 : ℝ → Matrix ι ι ℂ)} : Set _),
      ∀ h ∈ commonAdmissibleSubspace M N (classD2delta_4 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)},
      mseFunctional As (hOpt F) F G ≤ mseFunctional As h F G)
    (hβ : ∀ i j : ι, 0 ≤ β i j)
    (hbnd0 : ∀ i j : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖F0 lam i j - G1 lam i j‖ ^ 2 = δ i j)
    (hKKT_F : ∀ lam : ℝ,
      F0 lam * l2Mult4 β G1 F0 lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hIntF : ∀ F ∈ classD2delta_4 G1 δ,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (l2Mult4 β G1 F0 lam * F lam)).re)) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD2delta_4 G1 δ)
        {(0 : ℝ → Matrix ι ι ℂ)} F0 0 ∧
      IsMinimaxRobust M N As (classD2delta_4 G1 δ) {(0 : ℝ → Matrix ι ι ℂ)}
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : _ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq h0_adm
    (zero_mem_subdifferential_noiseless_of_kkt _ (l2Mult4 β G1 F0) hF0
      (fun lam ↦ ((mem_classD2delta_4_iff G1 δ F0).mp hF0).1.posSemidef lam |>.isHermitian)
      hu hKKT_F (fun F hF ↦ trace_integral_le_classD2delta_4 hG1 hF0 hF hβ hbnd0
        (hIntF F0 hF0) (hIntF F hF)))
    hopt_min

end MainTheorems

end Papers.arxiv_2511_07240
