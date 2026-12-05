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
import PaperLib.Analysis.Matrix.SkewHermitianSpectral

/-!
# Least Favorable Spectral Densities in the $\varepsilon$-Contamination Model

Formalization of Section 4 of Masyutka, Moklyachuk, and Sidei, *Interpolation Problem for
Multidimensional Stationary Processes with Missing Observations* (`arXiv:2511.07240`,
*Stat. Optim. Inf. Comput.* 7 (2019), 118–136), proved under standard Lean axioms.

## Main declarations

* `multContamF1`..`multContamF4`, `multContamG1`..`multContamG4`: KKT Lagrange multiplier matrix
  functions for the four pairs $D_0^k \times D_\varepsilon^k$ ($k = 1, 2, 3, 4$).
* `complementary_slackness_trace_re_of_posDef`,
  `trace_integral_bound_classD0_1`..`trace_integral_bound_classD0_4`, and
  `trace_integral_bound_classDeps_1`..`trace_integral_bound_classDeps_4`: trace-integral maximality
  inequalities on $D_0^k$ and $D_\varepsilon^k$ under $0 \le \varepsilon$ and KKT complementary
  slackness.
* `zero_mem_subdifferential_contamination_1`..`zero_mem_subdifferential_contamination_4`:
  subdifferential optimality $0 \in \partial \Delta_{D_0^k \times D_\varepsilon^k}(F^0, G^0)$
  from equations (`\label{eq_4_1}`)–(`\label{eq_4_8}`).
* `theorem_4_1_pair1`..`theorem_4_1_pair4`: **Theorem 4.1**, characterizing least favorable
  spectral densities $(F^0, G^0) \in D_0^k \times D_\varepsilon^k$ (`IsLeastFavorable`) and
  minimax-robust spectral characteristics $h^0 = h(F^0, G^0)$ (`IsMinimaxRobust`).
* `corollary_4_1_class1`..`corollary_4_1_class4` and
  `corollary_4_2_class1`..`corollary_4_2_class4`: **Corollary 4.1** and **Corollary 4.2**,
  noiseless specializations ($G = 0$) on $D_0^k$ and $D_\varepsilon^k$ for $h^0 = h(F^0)$.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 4 (`\label{eq_4_1}`–`\label{eq_4_8}`, Theorem 4.1, Corollary 4.1,
Corollary 4.2).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section MultiplierMatrices

variable {ι : Type*} [Fintype ι]

/-- KKT multiplier matrix $M_F^1(\lambda) = \alpha^2 I$ for $D_0^1$ (`\label{eq_4_1}`). -/
@[expose] noncomputable def multContamF1 [DecidableEq ι] (α _lam : ℝ) : Matrix ι ι ℂ :=
  ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

omit [Fintype ι] in @[simp] lemma multContamF1_apply [DecidableEq ι] (α lam : ℝ) :
    multContamF1 (ι := ι) α lam = ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := rfl

/-- KKT multiplier matrix $M_G^1(\lambda) = (\beta^2 + \gamma(\lambda)) I$ for $D_\varepsilon^1$
(`\label{eq_4_2}`). -/
@[expose] noncomputable def multContamG1 [DecidableEq ι] (β : ℝ) (γ : ℝ → ℝ) (lam : ℝ) :
    Matrix ι ι ℂ := ((β ^ 2 + γ lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

omit [Fintype ι] in @[simp] lemma multContamG1_apply [DecidableEq ι] (β : ℝ) (γ : ℝ → ℝ) (lam : ℝ) :
    multContamG1 (ι := ι) β γ lam = ((β ^ 2 + γ lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := rfl

/-- KKT multiplier matrix $M_F^2(\lambda) = \mathrm{diag}(\alpha_k^2)$ for $D_0^2$
(`\label{eq_4_3}`). -/
@[expose] noncomputable def multContamF2 [DecidableEq ι] (α : ι → ℝ) (_lam : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun k ↦ ((α k ^ 2 : ℝ) : ℂ)

omit [Fintype ι] in @[simp] lemma multContamF2_apply [DecidableEq ι] (α : ι → ℝ) (lam : ℝ) :
    multContamF2 α lam = Matrix.diagonal fun k ↦ ((α k ^ 2 : ℝ) : ℂ) := rfl

/-- KKT multiplier matrix $M_G^2(\lambda) = \mathrm{diag}(\beta_k^2 + \gamma_k(\lambda))$ for
$D_\varepsilon^2$ (`\label{eq_4_4}`). -/
@[expose] noncomputable def multContamG2 [DecidableEq ι] (β : ι → ℝ) (γ : ℝ → ι → ℝ) (lam : ℝ) :
    Matrix ι ι ℂ := Matrix.diagonal fun k ↦ ((β k ^ 2 + γ lam k : ℝ) : ℂ)

omit [Fintype ι] in @[simp] lemma multContamG2_apply [DecidableEq ι] (β : ι → ℝ) (γ : ℝ → ι → ℝ)
    (lam : ℝ) : multContamG2 β γ lam = Matrix.diagonal fun k ↦ ((β k ^ 2 + γ lam k : ℝ) : ℂ) := rfl

/-- KKT multiplier matrix $M_F^3(\lambda) = \alpha^2 B_1^\top$ for $D_0^3$ (`\label{eq_4_5}`). -/
@[expose] noncomputable def multContamF3 (α : ℝ) (B1 : Matrix ι ι ℂ) (_lam : ℝ) : Matrix ι ι ℂ :=
  ((α ^ 2 : ℝ) : ℂ) • B1ᵀ

omit [Fintype ι] in @[simp] lemma multContamF3_apply (α : ℝ) (B1 : Matrix ι ι ℂ) (lam : ℝ) :
    multContamF3 α B1 lam = ((α ^ 2 : ℝ) : ℂ) • B1ᵀ := rfl

/-- KKT multiplier matrix $M_G^3(\lambda) = (\beta^2 + \gamma'(\lambda)) B_2^\top$ for
$D_\varepsilon^3$ (`\label{eq_4_6}`). -/
@[expose] noncomputable def multContamG3 (β : ℝ) (γ' : ℝ → ℝ) (B2 : Matrix ι ι ℂ) (lam : ℝ) :
    Matrix ι ι ℂ := ((β ^ 2 + γ' lam : ℝ) : ℂ) • B2ᵀ

omit [Fintype ι] in @[simp] lemma multContamG3_apply (β : ℝ) (γ' : ℝ → ℝ) (B2 : Matrix ι ι ℂ)
    (lam : ℝ) : multContamG3 β γ' B2 lam = ((β ^ 2 + γ' lam : ℝ) : ℂ) • B2ᵀ := rfl

/-- KKT multiplier matrix $M_F^4(\lambda) = \vec{\alpha}\vec{\alpha}^*$ for $D_0^4$
(`\label{eq_4_7}`). -/
@[expose] def multContamF4 (α : ι → ℂ) (_lam : ℝ) : Matrix ι ι ℂ := rankOneMatrix α

omit [Fintype ι] in @[simp] lemma multContamF4_apply (α : ι → ℂ) (lam : ℝ) :
    multContamF4 α lam = rankOneMatrix α := rfl

/-- KKT multiplier matrix $M_G^4(\lambda) = \vec{\beta}\vec{\beta}^* + \Gamma(\lambda)$ for
$D_\varepsilon^4$ (`\label{eq_4_8}`). -/
@[expose] def multContamG4 (β : ι → ℂ) (Γ : ℝ → Matrix ι ι ℂ) (lam : ℝ) : Matrix ι ι ℂ :=
  rankOneMatrix β + Γ lam

omit [Fintype ι] in @[simp] lemma multContamG4_apply (β : ι → ℂ) (Γ : ℝ → Matrix ι ι ℂ)
    (lam : ℝ) : multContamG4 β Γ lam = rankOneMatrix β + Γ lam := rfl

private lemma trace_smul_one_mul_re [DecidableEq ι] (c : ℝ) (X : Matrix ι ι ℂ) :
    (Matrix.trace (((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) * X)).re = c * (Matrix.trace X).re := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma trace_diagonal_ofReal_mul_re [DecidableEq ι] (d : ι → ℝ) (X : Matrix ι ι ℂ) :
    (Matrix.trace (Matrix.diagonal (fun k ↦ ((d k : ℝ) : ℂ)) * X)).re =
      ∑ k : ι, d k * (X k k).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Ne.symm hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma integrable_sum_univ {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k)) : Integrable (fun lam : ℝ ↦ ∑ k ∈ s, f k lam) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have heq : (fun x : ℝ ↦ ∑ k ∈ insert a t, f k x) = fun x : ℝ ↦ f a x + ∑ k ∈ t, f k x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [heq]; exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_univ {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k)) :
    (∫ t : ℝ, ∑ k ∈ s, f k t) = ∑ k ∈ s, ∫ t : ℝ, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have heq : (fun x : ℝ ↦ ∑ k ∈ insert a t, f k x) = fun x : ℝ ↦ f a x + ∑ k ∈ t, f k x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_sum_univ t f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
        Finset.sum_insert ha, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

omit [Fintype ι] in
private lemma posSemidef_diag_re_nonneg {W : Matrix ι ι ℂ} (hW : W.PosSemidef) (k : ι) :
    0 ≤ (W k k).re := by
  have h : 0 ≤ W k k := by simpa [Finsupp.sum_single_index] using hW.2 (Finsupp.single k 1)
  exact (Complex.nonneg_iff.mp h).1

private lemma posSemidef_trace_re_nonneg {W : Matrix ι ι ℂ} (hW : W.PosSemidef) :
    0 ≤ (Matrix.trace W).re := (Complex.nonneg_iff.mp hW.trace_nonneg).1

omit [Fintype ι] in
private lemma posSemidef_transpose {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    Bᵀ.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hB.isHermitian.apply j i
  · let y : ι →₀ ℂ := x.mapRange star (star_zero _)
    have h := hB.2 y
    have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Bᵀ i j * xj) =
        (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * B i j * yj) := by
      simp only [y, Finsupp.sum, Finsupp.support_mapRange_of_injective _ _ star_injective,
        Finsupp.mapRange_apply, star_star, Matrix.transpose_apply]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact h

private lemma posSemidef_hsInner_re_nonneg {B W : Matrix ι ι ℂ}
    (hB : B.PosSemidef) (hW : W.PosSemidef) : 0 ≤ (hsInner B W).re :=
  (posSemidef_transpose hB).re_trace_mul_nonneg hW

/-- Complementary slackness consequence for $D_\varepsilon^4$: if $\Gamma(\lambda) = 0$ whenever
$G^0(\lambda) - (1-\varepsilon)G_1(\lambda)$ is strictly positive definite, then
$\mathrm{Re}\,\mathrm{Tr}(\Gamma(\lambda)(G^0(\lambda) - (1-\varepsilon)G_1(\lambda))) = 0$
on the strictly positive-definite locus. -/
theorem complementary_slackness_trace_re_of_posDef {Γ D : Matrix ι ι ℂ}
    (hcs : D.PosDef → Γ = 0) (hD : D.PosDef) : (Matrix.trace (Γ * D)).re = 0 := by
  rw [hcs hD, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

end MultiplierMatrices

section TraceIntegralBounds

variable {ι : Type*} [Fintype ι]
local notation "SpecMat" => ℝ → Matrix ι ι ℂ

omit [Fintype ι] in
private lemma trace_integral_bound_of_decomp {S : Set SpecMat} {G0 : SpecMat}
    {f g : SpecMat → ℝ → ℝ} (c : ℝ) (hG0 : G0 ∈ S)
    (heval : ∀ H ∈ S, ((2 * Real.pi)⁻¹ * ∫ t : ℝ, f H t) = c + (2 * Real.pi)⁻¹ * ∫ t : ℝ, g H t)
    (hInt : ∀ H ∈ S, Integrable (g H)) (hpt : ∀ H ∈ S, ∀ t : ℝ, g H t ≤ g G0 t) :
    ∀ G ∈ S, ((2 * Real.pi)⁻¹ * ∫ t : ℝ, f G t) ≤ ((2 * Real.pi)⁻¹ * ∫ t : ℝ, f G0 t) := by
  intro G hG; rw [heval G hG, heval G0 hG0]
  have := mul_le_mul_of_nonneg_left (integral_mono (hInt G hG) (hInt G0 hG0) (hpt G hG))
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  linarith

/-- Trace-integral maximality on $D_0^1$ for $M_F^1(\lambda) = \alpha^2 I$. -/
theorem trace_integral_bound_classD0_1 [DecidableEq ι] {p : ℝ} {F0 : SpecMat}
    (α : ℝ) (hF0 : F0 ∈ classD0_1 p) :
    ∀ F ∈ (classD0_1 p : Set SpecMat),
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF1 α lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF1 α lam * F0 lam)).re) := by
  have hp0 := ((mem_classD0_1_iff p F0).mp hF0).2
  have h_eval : ∀ H : SpecMat,
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (Matrix.trace (multContamF1 α t * H t)).re) =
        α ^ 2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (Matrix.trace (H t)).re) := fun H ↦ by
    have hpt : (fun t : ℝ ↦ (Matrix.trace (multContamF1 α t * H t)).re) =
        fun t : ℝ ↦ α ^ 2 * (Matrix.trace (H t)).re :=
      funext fun t ↦ trace_smul_one_mul_re (α ^ 2) (H t)
    rw [hpt, integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (α ^ 2), mul_assoc]
  intro F hF; rw [h_eval F, h_eval F0, ((mem_classD0_1_iff p F).mp hF).2, hp0]

/-- Trace-integral maximality on $D_\varepsilon^1$ for
$M_G^1(\lambda) = (\beta^2 + \gamma(\lambda)) I$ under $0 \le \varepsilon$,
$\gamma(\lambda) \le 0$, and complementary slackness
$\mathrm{Tr}\,G^0(\lambda) > (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda) \implies \gamma(\lambda) = 0$
(repairing the source paper's `F^0` typo in `\label{eq_4_2}`). -/
theorem trace_integral_bound_classDeps_1 [DecidableEq ι] {ε q : ℝ} {G1 G0 : SpecMat}
    (β : ℝ) (γ : ℝ → ℝ) (hε : 0 ≤ ε) (hG0 : G0 ∈ classDeps_1 ε q G1)
    (hγ_nonpos : ∀ lam : ℝ, γ lam ≤ 0)
    (hγ_cs : ∀ lam : ℝ,
      (1 - ε) * (Matrix.trace (G1 lam)).re < (Matrix.trace (G0 lam)).re → γ lam = 0)
    (hIntG : ∀ G ∈ classDeps_1 ε q G1,
      Integrable (fun lam : ℝ ↦ γ lam * (Matrix.trace (G lam)).re)) :
    ∀ G ∈ classDeps_1 ε q G1,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG1 β γ lam * G lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG1 β γ lam * G0 lam)).re) := by
  have htr_int : ∀ G : SpecMat, IsSpectralDensityMatrix G →
      Integrable (fun t : ℝ ↦ (Matrix.trace (G t)).re) := fun G hG ↦ by
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using integrable_sum_univ Finset.univ
      (fun k t ↦ (G t k k).re) fun k _ ↦ Complex.reCLM.integrable_comp (hG.integrable k k)
  have hG0_mem := (mem_classDeps_1_iff ε q G1 G0).mp hG0
  have hcs_prod : ∀ t : ℝ,
      γ t * ((1 - ε) * (Matrix.trace (G1 t)).re) = γ t * (Matrix.trace (G0 t)).re := by
    intro t; rcases hG0_mem.2.1 with ⟨W0, hW0, hW0_eq⟩
    by_cases hlt : (1 - ε) * (Matrix.trace (G1 t)).re < (Matrix.trace (G0 t)).re
    · simp [hγ_cs t hlt]
    · have hle2 : (1 - ε) * (Matrix.trace (G1 t)).re ≤ (Matrix.trace (G0 t)).re := by
        rw [hW0_eq t]
        have := mul_nonneg hε (posSemidef_trace_re_nonneg (hW0.posSemidef t)); linarith
      rw [le_antisymm (not_lt.mp hlt) hle2]
  refine trace_integral_bound_of_decomp (β ^ 2 * q) hG0 (fun H hH ↦ ?_) hIntG (fun G hG t ↦ ?_)
  · have hH_mem := (mem_classDeps_1_iff ε q G1 H).mp hH
    have hsplit : (fun t : ℝ ↦ (Matrix.trace (multContamG1 β γ t * H t)).re) =
        fun t : ℝ ↦ β ^ 2 * (Matrix.trace (H t)).re + γ t * (Matrix.trace (H t)).re :=
      funext fun t ↦ by rw [multContamG1_apply, trace_smul_one_mul_re, add_mul]
    rw [hsplit, integral_add ((htr_int H hH_mem.1).const_mul _) (hIntG H hH), integral_const_mul,
      mul_add, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (β ^ 2), mul_assoc, hH_mem.2.2]
  · rcases ((mem_classDeps_1_iff ε q G1 G).mp hG).2.1 with ⟨W, hW, hW_eq⟩
    have hlow : (1 - ε) * (Matrix.trace (G1 t)).re ≤ (Matrix.trace (G t)).re := by
      rw [hW_eq t]
      have := mul_nonneg hε (posSemidef_trace_re_nonneg (hW.posSemidef t)); linarith
    exact (mul_le_mul_of_nonpos_left hlow (hγ_nonpos t)).trans_eq (hcs_prod t)

/-- Trace-integral maximality on $D_0^2$ for $M_F^2(\lambda) = \mathrm{diag}(\alpha_k^2)$. -/
theorem trace_integral_bound_classD0_2 [DecidableEq ι] {p : ι → ℝ} {F0 : SpecMat}
    (α : ι → ℝ) (hF0 : F0 ∈ classD0_2 p) :
    ∀ F ∈ classD0_2 p,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF2 α lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF2 α lam * F0 lam)).re) := by
  have h_eval : ∀ H ∈ classD0_2 p,
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (Matrix.trace (multContamF2 α t * H t)).re) =
        ∑ k : ι, α k ^ 2 * p k := fun H hH ↦ by
    have hH_mem := (mem_classD0_2_iff p H).mp hH
    have hint : ∀ k ∈ (Finset.univ : Finset ι), Integrable (fun t : ℝ ↦ α k ^ 2 * (H t k k).re) :=
      fun k _ ↦ (Complex.reCLM.integrable_comp (hH_mem.1.integrable k k)).const_mul _
    simp only [multContamF2_apply, trace_diagonal_ofReal_mul_re]
    rw [integral_sum_univ Finset.univ _ hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (α k ^ 2), mul_assoc, hH_mem.2 k]
  intro F hF; rw [h_eval F hF, h_eval F0 hF0]

/-- Trace-integral maximality on $D_\varepsilon^2$ for
$M_G^2(\lambda) = \mathrm{diag}(\beta_k^2 + \gamma_k(\lambda))$ under $0 \le \varepsilon$,
$\gamma_k(\lambda) \le 0$, and complementary slackness
$g_{kk}^0(\lambda) > (1-\varepsilon)g_{kk}^1(\lambda) \implies \gamma_k(\lambda) = 0$. -/
theorem trace_integral_bound_classDeps_2 [DecidableEq ι] {ε : ℝ} {q : ι → ℝ} {G1 G0 : SpecMat}
    (β : ι → ℝ) (γ : ℝ → ι → ℝ) (hε : 0 ≤ ε) (hG0 : G0 ∈ classDeps_2 ε q G1)
    (hγ_nonpos : ∀ lam : ℝ, ∀ k : ι, γ lam k ≤ 0)
    (hγ_cs : ∀ lam : ℝ, ∀ k : ι, (1 - ε) * (G1 lam k k).re < (G0 lam k k).re → γ lam k = 0)
    (hIntG : ∀ G ∈ classDeps_2 ε q G1, ∀ k : ι,
      Integrable (fun lam : ℝ ↦ γ lam k * (G lam k k).re)) :
    ∀ G ∈ classDeps_2 ε q G1,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG2 β γ lam * G lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG2 β γ lam * G0 lam)).re) := by
  have hG0_mem := (mem_classDeps_2_iff ε q G1 G0).mp hG0
  have hcs_prod : ∀ t : ℝ, ∀ k : ι,
      γ t k * ((1 - ε) * (G1 t k k).re) = γ t k * (G0 t k k).re := by
    intro t k; rcases hG0_mem.2.1 with ⟨W0, hW0, hW0_eq⟩
    by_cases hlt : (1 - ε) * (G1 t k k).re < (G0 t k k).re
    · simp [hγ_cs t k hlt]
    · have hle2 : (1 - ε) * (G1 t k k).re ≤ (G0 t k k).re := by
        rw [hW0_eq t k]; have := mul_nonneg hε (posSemidef_diag_re_nonneg (hW0.posSemidef t) k)
        linarith
      rw [le_antisymm (not_lt.mp hlt) hle2]
  have hint_sum : ∀ H ∈ classDeps_2 ε q G1,
      Integrable (fun t : ℝ ↦ ∑ k : ι, γ t k * (H t k k).re) := fun H hH ↦
    integrable_sum_univ Finset.univ _ fun k _ ↦ hIntG H hH k
  refine trace_integral_bound_of_decomp (∑ k : ι, β k ^ 2 * q k) hG0 (fun H hH ↦ ?_) hint_sum
    (fun G hG t ↦ Finset.sum_le_sum fun k _ ↦ ?_)
  · have hH_mem := (mem_classDeps_2_iff ε q G1 H).mp hH
    have hint1 : ∀ k : ι, Integrable (fun t : ℝ ↦ β k ^ 2 * (H t k k).re) := fun k ↦
      (Complex.reCLM.integrable_comp (hH_mem.1.integrable k k)).const_mul _
    have heq : ∀ k : ι, (fun t : ℝ ↦ (β k ^ 2 + γ t k) * (H t k k).re) =
        fun t : ℝ ↦ β k ^ 2 * (H t k k).re + γ t k * (H t k k).re := fun _ ↦ funext fun _ ↦ by ring
    simp only [multContamG2_apply, trace_diagonal_ofReal_mul_re]
    rw [integral_sum_univ Finset.univ _
        (fun k _ ↦ by rw [heq k]; exact (hint1 k).add (hIntG H hH k)),
      integral_sum_univ Finset.univ _ (fun k _ ↦ hIntG H hH k), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [heq k, integral_add (hint1 k) (hIntG H hH k), integral_const_mul, mul_add]
    have hq := hH_mem.2.2 k
    calc (2 * Real.pi)⁻¹ * (β k ^ 2 * ∫ t : ℝ, (H t k k).re) +
            (2 * Real.pi)⁻¹ * ∫ t : ℝ, γ t k * (H t k k).re
        = β k ^ 2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (H t k k).re) +
            (2 * Real.pi)⁻¹ * ∫ t : ℝ, γ t k * (H t k k).re := by ring
      _ = β k ^ 2 * q k + (2 * Real.pi)⁻¹ * ∫ t : ℝ, γ t k * (H t k k).re := by rw [hq]
  · rcases ((mem_classDeps_2_iff ε q G1 G).mp hG).2.1 with ⟨W, hW, hW_eq⟩
    have hlow : (1 - ε) * (G1 t k k).re ≤ (G t k k).re := by
      rw [hW_eq t k]; have := mul_nonneg hε (posSemidef_diag_re_nonneg (hW.posSemidef t) k)
      linarith
    exact (mul_le_mul_of_nonpos_left hlow (hγ_nonpos t k)).trans_eq (hcs_prod t k)

/-- Trace-integral maximality on $D_0^3$ for $M_F^3(\lambda) = \alpha^2 B_1^\top$
(since $\mathrm{Re}\,\mathrm{Tr}(B_1^\top F) = \mathrm{Re}\,\langle B_1, F \rangle$). -/
theorem trace_integral_bound_classD0_3 {p : ℝ} {B1 : Matrix ι ι ℂ} {F0 : SpecMat}
    (α : ℝ) (hF0 : F0 ∈ classD0_3 B1 p) :
    ∀ F ∈ classD0_3 B1 p,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF3 α B1 lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF3 α B1 lam * F0 lam)).re) := by
  have h_eval : ∀ H ∈ classD0_3 B1 p,
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (Matrix.trace (multContamF3 α B1 t * H t)).re) =
        α ^ 2 * p := fun H hH ↦ by
    have hH_mem := (mem_classD0_3_iff B1 p H).mp hH
    have heq : (fun t : ℝ ↦ (Matrix.trace (multContamF3 α B1 t * H t)).re) =
        fun t : ℝ ↦ α ^ 2 * (hsInner B1 (H t)).re := funext fun t ↦ by
      simp only [multContamF3_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul]
      rw [trace_transpose_mul_re_eq_hsInner_re]
    rw [heq, integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (α ^ 2), mul_assoc, hH_mem.2]
  intro F hF; rw [h_eval F hF, h_eval F0 hF0]

/-- Trace-integral maximality on $D_\varepsilon^3$ for
$M_G^3(\lambda) = (\beta^2 + \gamma'(\lambda)) B_2^\top$ under $B_2 \succeq 0$,
$0 \le \varepsilon$, $\gamma'(\lambda) \le 0$, and complementary slackness
$\mathrm{Re}\,\langle B_2, G^0(\lambda)\rangle >
(1-\varepsilon)\mathrm{Re}\,\langle B_2, G_1(\lambda)\rangle \implies \gamma'(\lambda) = 0$. -/
theorem trace_integral_bound_classDeps_3 {ε q : ℝ} {B2 : Matrix ι ι ℂ} {G1 G0 : SpecMat}
    (β : ℝ) (γ' : ℝ → ℝ) (hB2_psd : B2.PosSemidef) (hε : 0 ≤ ε)
    (hG0 : G0 ∈ classDeps_3 ε B2 q G1) (hγ_nonpos : ∀ lam : ℝ, γ' lam ≤ 0)
    (hγ_cs : ∀ lam : ℝ,
      (1 - ε) * (hsInner B2 (G1 lam)).re < (hsInner B2 (G0 lam)).re → γ' lam = 0)
    (hIntG : ∀ G ∈ classDeps_3 ε B2 q G1,
      Integrable (fun lam : ℝ ↦ γ' lam * (hsInner B2 (G lam)).re)) :
    ∀ G ∈ classDeps_3 ε B2 q G1,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG3 β γ' B2 lam * G lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG3 β γ' B2 lam * G0 lam)).re) := by
  have hhs_int : ∀ G : SpecMat, IsSpectralDensityMatrix G →
      Integrable (fun t : ℝ ↦ (hsInner B2 (G t)).re) := fun G hG ↦ by
    simpa [hsInner_apply, Complex.re_sum] using integrable_sum_univ Finset.univ
      (fun k t ↦ ∑ l ∈ (Finset.univ : Finset ι), (B2 k l * G t k l).re) fun k _ ↦
        integrable_sum_univ Finset.univ (fun l t ↦ (B2 k l * G t k l).re) fun l _ ↦
          Complex.reCLM.integrable_comp ((hG.integrable k l).const_mul (B2 k l))
  have hG0_mem := (mem_classDeps_3_iff ε B2 q G1 G0).mp hG0
  have hcs_prod : ∀ t : ℝ,
      γ' t * ((1 - ε) * (hsInner B2 (G1 t)).re) = γ' t * (hsInner B2 (G0 t)).re := by
    intro t; rcases hG0_mem.2.1 with ⟨W0, hW0, hW0_eq⟩
    by_cases hlt : (1 - ε) * (hsInner B2 (G1 t)).re < (hsInner B2 (G0 t)).re
    · simp [hγ_cs t hlt]
    · have hle2 : (1 - ε) * (hsInner B2 (G1 t)).re ≤ (hsInner B2 (G0 t)).re := by
        rw [hW0_eq t]
        have := mul_nonneg hε (posSemidef_hsInner_re_nonneg hB2_psd (hW0.posSemidef t)); linarith
      rw [le_antisymm (not_lt.mp hlt) hle2]
  refine trace_integral_bound_of_decomp (β ^ 2 * q) hG0 (fun H hH ↦ ?_) hIntG (fun G hG t ↦ ?_)
  · have hH_mem := (mem_classDeps_3_iff ε B2 q G1 H).mp hH
    have hsplit : (fun t : ℝ ↦ (Matrix.trace (multContamG3 β γ' B2 t * H t)).re) =
        fun t : ℝ ↦ β ^ 2 * (hsInner B2 (H t)).re + γ' t * (hsInner B2 (H t)).re :=
      funext fun t ↦ by
        simp only [multContamG3_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        rw [trace_transpose_mul_re_eq_hsInner_re, add_mul]
    rw [hsplit, integral_add ((hhs_int H hH_mem.1).const_mul _) (hIntG H hH), integral_const_mul,
      mul_add, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (β ^ 2), mul_assoc, hH_mem.2.2]
  · rcases ((mem_classDeps_3_iff ε B2 q G1 G).mp hG).2.1 with ⟨W, hW, hW_eq⟩
    have hlow : (1 - ε) * (hsInner B2 (G1 t)).re ≤ (hsInner B2 (G t)).re := by
      rw [hW_eq t]
      have := mul_nonneg hε (posSemidef_hsInner_re_nonneg hB2_psd (hW.posSemidef t)); linarith
    exact (mul_le_mul_of_nonpos_left hlow (hγ_nonpos t)).trans_eq (hcs_prod t)

private lemma rankOne_trace_integral_eq_of_entry_integral
    (α : ι → ℂ) (P : Matrix ι ι ℂ) (H : ℝ → Matrix ι ι ℂ)
    (hH_int : ∀ i j : ι, Integrable (fun t : ℝ ↦ H t i j))
    (hH_P : ∀ i j : ι, (2 * Real.pi)⁻¹ * ∫ t : ℝ, H t i j = P i j) :
    ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (Matrix.trace (rankOneMatrix α * H t)).re) =
      (∑ i : ι, ∑ j : ι, (α i * star (α j)) * P j i).re := by
  have hint_ij : ∀ i j : ι, Integrable (fun t : ℝ ↦ ((α i * star (α j)) * H t j i).re) :=
    fun i j ↦ Complex.reCLM.integrable_comp ((hH_int j i).const_mul (α i * star (α j)))
  have heq : (fun t : ℝ ↦ (Matrix.trace (rankOneMatrix α * H t)).re) =
      fun t : ℝ ↦ ∑ i ∈ (Finset.univ : Finset ι), ∑ j ∈ (Finset.univ : Finset ι),
        ((α i * star (α j)) * H t j i).re := by
    ext t
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMatrix_apply, Complex.re_sum]
  rw [heq, integral_sum_univ Finset.univ _ fun i _ ↦
    integrable_sum_univ Finset.univ _ fun j _ ↦ hint_ij i j, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_univ Finset.univ _ fun j _ ↦ hint_ij i j, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : ∫ t : ℝ, ((α i * star (α j)) * H t j i).re =
      ((α i * star (α j)) * ∫ t : ℝ, H t j i).re := by
    have h1 := Complex.reCLM.integral_comp_comm ((hH_int j i).const_mul (α i * star (α j)))
    rw [integral_const_mul] at h1; exact h1
  have hPji : ∫ t : ℝ, H t j i = ((2 * Real.pi : ℝ) : ℂ) * P j i := by
    have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    simpa [mul_assoc, mul_left_comm, hne] using
      congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) (hH_P j i)
  have hmul : (α i * star (α j)) * (((2 * Real.pi : ℝ) : ℂ) * P j i) =
      ((2 * Real.pi : ℝ) : ℂ) * ((α i * star (α j)) * P j i) := by ring
  rw [hcomm, hPji, hmul, Complex.re_ofReal_mul, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Trace-integral maximality on $D_0^4$ for $M_F^4(\lambda) = \vec{\alpha}\vec{\alpha}^*$. -/
theorem trace_integral_bound_classD0_4 {P : Matrix ι ι ℂ} {F0 : SpecMat}
    (α : ι → ℂ) (hF0 : F0 ∈ classD0_4 P) :
    ∀ F ∈ classD0_4 P,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF4 α lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamF4 α lam * F0 lam)).re) := by
  have hF0_mem := (mem_classD0_4_iff P F0).mp hF0
  intro F hF; have hF_mem := (mem_classD0_4_iff P F).mp hF
  simp only [multContamF4_apply]
  rw [rankOne_trace_integral_eq_of_entry_integral α P F hF_mem.1.integrable hF_mem.2,
    rankOne_trace_integral_eq_of_entry_integral α P F0 hF0_mem.1.integrable hF0_mem.2]

/-- Trace-integral maximality on $D_\varepsilon^4$ for
$M_G^4(\lambda) = \vec{\beta}\vec{\beta}^* + \Gamma(\lambda)$ under $0 \le \varepsilon$,
$(-\Gamma(\lambda)) \succeq 0$, and complementary slackness
$\mathrm{Re}\,\mathrm{Tr}(\Gamma(\lambda)(G^0(\lambda) - (1-\varepsilon)G_1(\lambda))) = 0$
(which holds on the strictly positive-definite locus when $\Gamma(\lambda) = 0$ for
$G^0(\lambda) - (1-\varepsilon)G_1(\lambda) \succ 0$, repairing the source paper's `\Gamma_3`
and strict-inequality typos in `\label{eq_4_8}`). -/
theorem trace_integral_bound_classDeps_4 {ε : ℝ} {Q : Matrix ι ι ℂ} {G1 G0 : SpecMat}
    (β : ι → ℂ) (Γ : ℝ → Matrix ι ι ℂ) (hε : 0 ≤ ε) (hG0 : G0 ∈ classDeps_4 ε Q G1)
    (hΓ_neg_psd : ∀ lam : ℝ, (-Γ lam).PosSemidef)
    (hΓ_cs : ∀ lam : ℝ, (Matrix.trace (Γ lam * (G0 lam - (1 - ε) • G1 lam))).re = 0)
    (hIntG : ∀ G ∈ classDeps_4 ε Q G1,
      Integrable (fun lam : ℝ ↦ (Matrix.trace (Γ lam * G lam)).re)) :
    ∀ G ∈ classDeps_4 ε Q G1,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG4 β Γ lam * G lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (multContamG4 β Γ lam * G0 lam)).re) := by
  have hrk_int : ∀ H : SpecMat, IsSpectralDensityMatrix H →
      Integrable (fun t : ℝ ↦ (Matrix.trace (rankOneMatrix β * H t)).re) := fun H hH ↦ by
    have heq : (fun t : ℝ ↦ (Matrix.trace (rankOneMatrix β * H t)).re) =
        fun t : ℝ ↦ ∑ i ∈ (Finset.univ : Finset ι), ∑ j ∈ (Finset.univ : Finset ι),
          ((β i * star (β j)) * H t j i).re := by
      ext t
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMatrix_apply, Complex.re_sum]
    rw [heq]; exact integrable_sum_univ Finset.univ _ fun i _ ↦ integrable_sum_univ Finset.univ _
      fun j _ ↦ Complex.reCLM.integrable_comp ((hH.integrable j i).const_mul (β i * star (β j)))
  refine trace_integral_bound_of_decomp (∑ i : ι, ∑ j : ι, (β i * star (β j)) * Q j i).re hG0
    (fun H hH ↦ ?_) hIntG (fun G hG t ↦ ?_)
  · have hH_mem := (mem_classDeps_4_iff ε Q G1 H).mp hH
    have hsplit : (fun t : ℝ ↦ (Matrix.trace (multContamG4 β Γ t * H t)).re) =
        fun t : ℝ ↦ (Matrix.trace (rankOneMatrix β * H t)).re + (Matrix.trace (Γ t * H t)).re :=
      funext fun t ↦ by
        simp only [multContamG4_apply, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    rw [hsplit, integral_add (hrk_int H hH_mem.1) (hIntG H hH), mul_add,
      rankOne_trace_integral_eq_of_entry_integral β Q H hH_mem.1.integrable hH_mem.2.2]
  · rcases ((mem_classDeps_4_iff ε Q G1 G).mp hG).2.1 with ⟨W, hW, hW_eq⟩
    have hdiff_psd : (G t - (1 - ε) • G1 t).PosSemidef := by
      have : G t - (1 - ε) • G1 t = ε • W t := by rw [hW_eq t, add_sub_cancel_left]
      rw [this]; exact (hW.posSemidef t).smul hε
    have hnonneg : 0 ≤ (Matrix.trace ((-Γ t) * (G t - (1 - ε) • G1 t))).re :=
      (hΓ_neg_psd t).re_trace_mul_nonneg hdiff_psd
    have hsub1 : (Matrix.trace ((-Γ t) * (G t - (1 - ε) • G1 t))).re =
        (Matrix.trace (Γ t * ((1 - ε) • G1 t))).re - (Matrix.trace (Γ t * G t)).re := by
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub,
        Complex.neg_re, Complex.sub_re]; ring
    have hsub0 := hΓ_cs t; simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hsub0
    linarith

end TraceIntegralBounds

section SubdifferentialOptimality

variable {ι : Type*} [Fintype ι]
local notation "SpecMat" => ℝ → Matrix ι ι ℂ

/-- Subdifferential optimality $0 \in \partial \Delta_{D_0^1 \times D_\varepsilon^1}(F^0, G^0)$
from the KKT equations (`\label{eq_4_1}`) and (`\label{eq_4_2}`). -/
theorem zero_mem_subdifferential_contamination_1 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : (SpecMat × SpecMat) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {ε p q : ℝ} {G1 F0 G0 : SpecMat} (α β : ℝ) (γ : ℝ → ℝ)
    (hε : 0 ≤ ε) (hF0 : F0 ∈ classD0_1 p) (hG0 : G0 ∈ classDeps_1 ε q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF1 α lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG1 β γ lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hγ_nonpos : ∀ lam : ℝ, γ lam ≤ 0)
    (hγ_cs : ∀ t : ℝ, (1 - ε) * (Matrix.trace (G1 t)).re < (Matrix.trace (G0 t)).re → γ t = 0)
    (hIntG : ∀ G ∈ classDeps_1 ε q G1, Integrable (fun t : ℝ ↦ γ t * (Matrix.trace (G t)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0) (classD0_1 p) (classDeps_1 ε q G1))
      (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (multContamF1 α) (multContamG1 β γ) hF0 hG0
    (fun lam ↦ (((mem_classD0_1_iff p F0).mp hF0).1.posSemidef lam).isHermitian)
    (fun lam ↦ (((mem_classDeps_1_iff ε q G1 G0).mp hG0).1.posSemidef lam).isHermitian)
    hu hKKT_F hKKT_G (trace_integral_bound_classD0_1 α hF0)
    (trace_integral_bound_classDeps_1 β γ hε hG0 hγ_nonpos hγ_cs hIntG)

/-- Subdifferential optimality $0 \in \partial \Delta_{D_0^2 \times D_\varepsilon^2}(F^0, G^0)$
from the KKT equations (`\label{eq_4_3}`) and (`\label{eq_4_4}`). -/
theorem zero_mem_subdifferential_contamination_2 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : (SpecMat × SpecMat) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {ε : ℝ} {p q : ι → ℝ} {G1 F0 G0 : SpecMat}
    (α β : ι → ℝ) (γ : ℝ → ι → ℝ)
    (hε : 0 ≤ ε) (hF0 : F0 ∈ classD0_2 p) (hG0 : G0 ∈ classDeps_2 ε q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF2 α lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG2 β γ lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hγ_nonpos : ∀ lam : ℝ, ∀ k : ι, γ lam k ≤ 0)
    (hγ_cs : ∀ lam : ℝ, ∀ k : ι, (1 - ε) * (G1 lam k k).re < (G0 lam k k).re → γ lam k = 0)
    (hIntG : ∀ G ∈ classDeps_2 ε q G1, ∀ k : ι, Integrable (fun t : ℝ ↦ γ t k * (G t k k).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0) (classD0_2 p) (classDeps_2 ε q G1))
      (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (multContamF2 α) (multContamG2 β γ) hF0 hG0
    (fun lam ↦ (((mem_classD0_2_iff p F0).mp hF0).1.posSemidef lam).isHermitian)
    (fun lam ↦ (((mem_classDeps_2_iff ε q G1 G0).mp hG0).1.posSemidef lam).isHermitian)
    hu hKKT_F hKKT_G (trace_integral_bound_classD0_2 α hF0)
    (trace_integral_bound_classDeps_2 β γ hε hG0 hγ_nonpos hγ_cs hIntG)

/-- Subdifferential optimality $0 \in \partial \Delta_{D_0^3 \times D_\varepsilon^3}(F^0, G^0)$
from the KKT equations (`\label{eq_4_5}`) and (`\label{eq_4_6}`). -/
theorem zero_mem_subdifferential_contamination_3 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : (SpecMat × SpecMat) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {ε p q : ℝ} {B1 B2 : Matrix ι ι ℂ} {G1 F0 G0 : SpecMat}
    (α β : ℝ) (γ' : ℝ → ℝ) (_hB1 : B1.IsHermitian) (hB2_psd : B2.PosSemidef)
    (hε : 0 ≤ ε) (hF0 : F0 ∈ classD0_3 B1 p) (hG0 : G0 ∈ classDeps_3 ε B2 q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF3 α B1 lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG3 β γ' B2 lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hγ_nonpos : ∀ lam : ℝ, γ' lam ≤ 0)
    (hγ_cs : ∀ lam : ℝ, (1 - ε) * (hsInner B2 (G1 lam)).re < (hsInner B2 (G0 lam)).re → γ' lam = 0)
    (hIntG : ∀ G ∈ classDeps_3 ε B2 q G1, Integrable (fun t : ℝ ↦ γ' t * (hsInner B2 (G t)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0) (classD0_3 B1 p)
        (classDeps_3 ε B2 q G1)) (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (multContamF3 α B1) (multContamG3 β γ' B2) hF0 hG0
    (fun lam ↦ (((mem_classD0_3_iff B1 p F0).mp hF0).1.posSemidef lam).isHermitian)
    (fun lam ↦ (((mem_classDeps_3_iff ε B2 q G1 G0).mp hG0).1.posSemidef lam).isHermitian)
    hu hKKT_F hKKT_G (trace_integral_bound_classD0_3 α hF0)
    (trace_integral_bound_classDeps_3 β γ' hB2_psd hε hG0 hγ_nonpos hγ_cs hIntG)

/-- Subdifferential optimality $0 \in \partial \Delta_{D_0^4 \times D_\varepsilon^4}(F^0, G^0)$
from the KKT equations (`\label{eq_4_7}`) and (`\label{eq_4_8}`). -/
theorem zero_mem_subdifferential_contamination_4 [DecidableEq ι]
    {F_dual : Type*} [AddCommMonoid F_dual] [Module ℝ F_dual]
    (B : (SpecMat × SpecMat) →ₗ[ℝ] F_dual →ₗ[ℝ] ℝ)
    {As Cs0 : ℝ → ι → ℂ} {ε : ℝ} {P Q : Matrix ι ι ℂ} {G1 F0 G0 : SpecMat}
    (α β : ι → ℂ) (Γ : ℝ → Matrix ι ι ℂ)
    (hε : 0 ≤ ε) (hF0 : F0 ∈ classD0_4 P) (hG0 : G0 ∈ classDeps_4 ε Q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF4 α lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG4 β Γ lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hΓ_neg_psd : ∀ lam : ℝ, (-Γ lam).PosSemidef)
    (hΓ_cs : ∀ lam : ℝ, (Matrix.trace (Γ lam * (G0 lam - (1 - ε) • G1 lam))).re = 0)
    (hIntG : ∀ G ∈ classDeps_4 ε Q G1, Integrable (fun t : ℝ ↦ (Matrix.trace (Γ t * G t)).re)) :
    (0 : F_dual) ∈ TauCeti.subdifferential B
      (minimaxObjective As (optimalSpectralChar As Cs0 F0 G0) (classD0_4 P) (classDeps_4 ε Q G1))
      (F0, G0) :=
  zero_mem_subdifferential_of_optimal_kkt B (multContamF4 α) (multContamG4 β Γ) hF0 hG0
    (fun lam ↦ (((mem_classD0_4_iff P F0).mp hF0).1.posSemidef lam).isHermitian)
    (fun lam ↦ (((mem_classDeps_4_iff ε Q G1 G0).mp hG0).1.posSemidef lam).isHermitian)
    hu hKKT_F hKKT_G (trace_integral_bound_classD0_4 α hF0)
    (trace_integral_bound_classDeps_4 β Γ hε hG0 hΓ_neg_psd hΓ_cs hIntG)

end SubdifferentialOptimality

section Theorem4_1

variable {ι : Type*} [Fintype ι]
local notation "SpecMat" => ℝ → Matrix ι ι ℂ
local notation "SpecVec" => ℝ → ι → ℂ

/-- **Theorem 4.1** (pair $D_0^1 \times D_\varepsilon^1$, `\label{eq_4_1}`–`\label{eq_4_2}`):
least favorable $(F^0, G^0) \in D_0^1 \times D_\varepsilon^1$ and minimax-robust
$h^0 = h(F^0, G^0)$. -/
theorem theorem_4_1_pair1 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε p q : ℝ} {G1 F0 G0 : SpecMat} (α β : ℝ) (γ : ℝ → ℝ)
    (hOpt : SpecMat → SpecMat → SpecVec) (hε : 0 ≤ ε)
    (hF0 : F0 ∈ classD0_1 p) (hG0 : G0 ∈ classDeps_1 ε q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF1 α lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG1 β γ lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hγ_nonpos : ∀ lam : ℝ, γ lam ≤ 0)
    (hγ_cs : ∀ t : ℝ, (1 - ε) * (Matrix.trace (G1 t)).re < (Matrix.trace (G0 t)).re → γ t = 0)
    (hIntG : ∀ G ∈ classDeps_1 ε q G1, Integrable (fun t : ℝ ↦ γ t * (Matrix.trace (G t)).re))
    (h0_eq : hOpt F0 G0 = optimalSpectralChar As Cs0 F0 G0)
    (hadm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classD0_1 p) (classDeps_1 ε q G1))
    (hopt_min : ∀ F ∈ classD0_1 p, ∀ G ∈ classDeps_1 ε q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classD0_1 p) (classDeps_1 ε q G1),
        mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G) :
    IsLeastFavorable As hOpt (classD0_1 p) (classDeps_1 ε q G1) F0 G0 ∧
      IsMinimaxRobust M N As (classD0_1 p) (classDeps_1 ε q G1)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : (SpecMat × SpecMat) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    hOpt hF0 hG0 h0_eq.symm hadm
    (zero_mem_subdifferential_contamination_1 _ α β γ hε hF0 hG0 hu hKKT_F hKKT_G
      hγ_nonpos hγ_cs hIntG) hopt_min

/-- **Theorem 4.1** (pair $D_0^2 \times D_\varepsilon^2$, `\label{eq_4_3}`–`\label{eq_4_4}`):
least favorable $(F^0, G^0) \in D_0^2 \times D_\varepsilon^2$ and minimax-robust
$h^0 = h(F^0, G^0)$. -/
theorem theorem_4_1_pair2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε : ℝ} {p q : ι → ℝ} {G1 F0 G0 : SpecMat} (α β : ι → ℝ) (γ : ℝ → ι → ℝ)
    (hOpt : SpecMat → SpecMat → SpecVec) (hε : 0 ≤ ε)
    (hF0 : F0 ∈ classD0_2 p) (hG0 : G0 ∈ classDeps_2 ε q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF2 α lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG2 β γ lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hγ_nonpos : ∀ lam : ℝ, ∀ k : ι, γ lam k ≤ 0)
    (hγ_cs : ∀ lam : ℝ, ∀ k : ι, (1 - ε) * (G1 lam k k).re < (G0 lam k k).re → γ lam k = 0)
    (hIntG : ∀ G ∈ classDeps_2 ε q G1, ∀ k : ι, Integrable (fun t : ℝ ↦ γ t k * (G t k k).re))
    (h0_eq : hOpt F0 G0 = optimalSpectralChar As Cs0 F0 G0)
    (hadm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classD0_2 p) (classDeps_2 ε q G1))
    (hopt_min : ∀ F ∈ classD0_2 p, ∀ G ∈ classDeps_2 ε q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classD0_2 p) (classDeps_2 ε q G1),
        mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G) :
    IsLeastFavorable As hOpt (classD0_2 p) (classDeps_2 ε q G1) F0 G0 ∧
      IsMinimaxRobust M N As (classD0_2 p) (classDeps_2 ε q G1)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : (SpecMat × SpecMat) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    hOpt hF0 hG0 h0_eq.symm hadm
    (zero_mem_subdifferential_contamination_2 _ α β γ hε hF0 hG0 hu hKKT_F hKKT_G
      hγ_nonpos hγ_cs hIntG) hopt_min

/-- **Theorem 4.1** (pair $D_0^3 \times D_\varepsilon^3$, `\label{eq_4_5}`–`\label{eq_4_6}`):
least favorable $(F^0, G^0) \in D_0^3 \times D_\varepsilon^3$ and minimax-robust
$h^0 = h(F^0, G^0)$. -/
theorem theorem_4_1_pair3 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε p q : ℝ} {B1 B2 : Matrix ι ι ℂ} {G1 F0 G0 : SpecMat}
    (α β : ℝ) (γ' : ℝ → ℝ) (hOpt : SpecMat → SpecMat → SpecVec)
    (hB1 : B1.IsHermitian) (hB2_psd : B2.PosSemidef)
    (hε : 0 ≤ ε) (hF0 : F0 ∈ classD0_3 B1 p) (hG0 : G0 ∈ classDeps_3 ε B2 q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF3 α B1 lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG3 β γ' B2 lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hγ_nonpos : ∀ lam : ℝ, γ' lam ≤ 0)
    (hγ_cs : ∀ lam : ℝ, (1 - ε) * (hsInner B2 (G1 lam)).re < (hsInner B2 (G0 lam)).re → γ' lam = 0)
    (hIntG : ∀ G ∈ classDeps_3 ε B2 q G1, Integrable (fun t : ℝ ↦ γ' t * (hsInner B2 (G t)).re))
    (h0_eq : hOpt F0 G0 = optimalSpectralChar As Cs0 F0 G0)
    (hadm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classD0_3 B1 p) (classDeps_3 ε B2 q G1))
    (hopt_min : ∀ F ∈ classD0_3 B1 p, ∀ G ∈ classDeps_3 ε B2 q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classD0_3 B1 p) (classDeps_3 ε B2 q G1),
        mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G) :
    IsLeastFavorable As hOpt (classD0_3 B1 p) (classDeps_3 ε B2 q G1) F0 G0 ∧
      IsMinimaxRobust M N As (classD0_3 B1 p) (classDeps_3 ε B2 q G1)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : (SpecMat × SpecMat) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    hOpt hF0 hG0 h0_eq.symm hadm
    (zero_mem_subdifferential_contamination_3 _ α β γ' hB1 hB2_psd hε hF0 hG0 hu
      hKKT_F hKKT_G hγ_nonpos hγ_cs hIntG) hopt_min

/-- **Theorem 4.1** (pair $D_0^4 \times D_\varepsilon^4$, `\label{eq_4_7}`–`\label{eq_4_8}`):
least favorable $(F^0, G^0) \in D_0^4 \times D_\varepsilon^4$ and minimax-robust
$h^0 = h(F^0, G^0)$. -/
theorem theorem_4_1_pair4 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε : ℝ} {P Q : Matrix ι ι ℂ} {G1 F0 G0 : SpecMat}
    (α β : ι → ℂ) (Γ : ℝ → Matrix ι ι ℂ) (hOpt : SpecMat → SpecMat → SpecVec)
    (hε : 0 ≤ ε) (hF0 : F0 ∈ classD0_4 P) (hG0 : G0 ∈ classDeps_4 ε Q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam + G0 lam))
    (hKKT_F : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamF4 α lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * G0 lam k r + Cs0 lam r)))
    (hKKT_G : ∀ lam : ℝ, (F0 lam + G0 lam) * multContamG4 β Γ lam * (F0 lam + G0 lam) =
      rankOneMatrix (star (fun r ↦ ∑ k : ι, As lam k * F0 lam k r - Cs0 lam r)))
    (hΓ_neg_psd : ∀ lam : ℝ, (-Γ lam).PosSemidef)
    (hΓ_cs : ∀ lam : ℝ, (Matrix.trace (Γ lam * (G0 lam - (1 - ε) • G1 lam))).re = 0)
    (hIntG : ∀ G ∈ classDeps_4 ε Q G1, Integrable (fun t : ℝ ↦ (Matrix.trace (Γ t * G t)).re))
    (h0_eq : hOpt F0 G0 = optimalSpectralChar As Cs0 F0 G0)
    (hadm : optimalSpectralChar As Cs0 F0 G0 ∈
      commonAdmissibleSubspace M N (classD0_4 P) (classDeps_4 ε Q G1))
    (hopt_min : ∀ F ∈ classD0_4 P, ∀ G ∈ classDeps_4 ε Q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classD0_4 P) (classDeps_4 ε Q G1),
        mseFunctional As (hOpt F G) F G ≤ mseFunctional As h F G) :
    IsLeastFavorable As hOpt (classD0_4 P) (classDeps_4 ε Q G1) F0 G0 ∧
      IsMinimaxRobust M N As (classD0_4 P) (classDeps_4 ε Q G1)
        (optimalSpectralChar As Cs0 F0 G0) :=
  lemma_subdifferential_minimax M N (0 : (SpecMat × SpecMat) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    hOpt hF0 hG0 h0_eq.symm hadm
    (zero_mem_subdifferential_contamination_4 _ α β Γ hε hF0 hG0 hu hKKT_F hKKT_G
      hΓ_neg_psd hΓ_cs hIntG) hopt_min

end Theorem4_1

section Corollaries4_1_4_2

variable {ι : Type*} [Fintype ι]
local notation "SpecMat" => ℝ → Matrix ι ι ℂ
local notation "SpecVec" => ℝ → ι → ℂ
local notation "ZeroSet" => ({(0 : SpecMat)} : Set SpecMat)

private theorem noiseless_minimax_of_kkt [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {DF : Set SpecMat} {F0 : SpecMat} (MF : SpecMat)
    (hOpt : SpecMat → SpecVec) (hF0 : F0 ∈ DF) (hHermF : ∀ lam : ℝ, (F0 lam).IsHermitian)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * MF lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hbound : ∀ F ∈ DF,
      ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F lam)).re) ≤
        ((2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (MF lam * F0 lam)).re))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈ commonAdmissibleSubspace M N DF ZeroSet)
    (hopt_min : ∀ F ∈ DF, ∀ h ∈ commonAdmissibleSubspace M N DF ZeroSet,
      mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) DF ZeroSet F0 0 ∧
      IsMinimaxRobust M N As DF ZeroSet (noiselessOptimalSpectralChar As Cs0 F0) :=
  lemma_subdifferential_minimax M N (0 : (SpecMat × SpecMat) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (fun F _ ↦ hOpt F) hF0 (Set.mem_singleton _) h0_eq.symm hadm
    (zero_mem_subdifferential_noiseless_of_kkt _ MF hF0 hHermF hu hKKT hbound)
    (fun F hF _ hG h hh ↦ by rw [Set.mem_singleton_iff.mp hG]; exact hopt_min F hF h hh)

/-- **Corollary 4.1** (class $D_0^1$, noiseless $G = 0$). -/
theorem corollary_4_1_class1 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {p : ℝ} {F0 : SpecMat} (α : ℝ)
    (hOpt : SpecMat → SpecVec) (hF0 : F0 ∈ classD0_1 p) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamF1 α lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD0_1 p) ZeroSet)
    (hopt_min : ∀ F ∈ classD0_1 p, ∀ h ∈ commonAdmissibleSubspace M N (classD0_1 p) ZeroSet,
      mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD0_1 p) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classD0_1 p) ZeroSet (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamF1 α) hOpt hF0
    (fun lam ↦ (((mem_classD0_1_iff p F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classD0_1 α hF0) h0_eq hadm hopt_min

/-- **Corollary 4.1** (class $D_0^2$, noiseless $G = 0$). -/
theorem corollary_4_1_class2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {p : ι → ℝ} {F0 : SpecMat} (α : ι → ℝ)
    (hOpt : SpecMat → SpecVec) (hF0 : F0 ∈ classD0_2 p) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamF2 α lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD0_2 p) ZeroSet)
    (hopt_min : ∀ F ∈ classD0_2 p, ∀ h ∈ commonAdmissibleSubspace M N (classD0_2 p) ZeroSet,
      mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD0_2 p) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classD0_2 p) ZeroSet (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamF2 α) hOpt hF0
    (fun lam ↦ (((mem_classD0_2_iff p F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classD0_2 α hF0) h0_eq hadm hopt_min

/-- **Corollary 4.1** (class $D_0^3$, noiseless $G = 0$, repairing the source paper's `(B_2)^\top`
typo to `(B_1)^\top`). -/
theorem corollary_4_1_class3 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {p : ℝ} {B1 : Matrix ι ι ℂ} {F0 : SpecMat} (α : ℝ)
    (hOpt : SpecMat → SpecVec) (_hB1 : B1.IsHermitian) (hF0 : F0 ∈ classD0_3 B1 p)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamF3 α B1 lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD0_3 B1 p) ZeroSet)
    (hopt_min : ∀ F ∈ classD0_3 B1 p, ∀ h ∈ commonAdmissibleSubspace M N (classD0_3 B1 p) ZeroSet,
      mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD0_3 B1 p) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classD0_3 B1 p) ZeroSet (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamF3 α B1) hOpt hF0
    (fun lam ↦ (((mem_classD0_3_iff B1 p F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classD0_3 α hF0) h0_eq hadm hopt_min

/-- **Corollary 4.1** (class $D_0^4$, noiseless $G = 0$). -/
theorem corollary_4_1_class4 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {P : Matrix ι ι ℂ} {F0 : SpecMat} (α : ι → ℂ)
    (hOpt : SpecMat → SpecVec) (hF0 : F0 ∈ classD0_4 P) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamF4 α lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classD0_4 P) ZeroSet)
    (hopt_min : ∀ F ∈ classD0_4 P, ∀ h ∈ commonAdmissibleSubspace M N (classD0_4 P) ZeroSet,
      mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classD0_4 P) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classD0_4 P) ZeroSet (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamF4 α) hOpt hF0
    (fun lam ↦ (((mem_classD0_4_iff P F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classD0_4 α hF0) h0_eq hadm hopt_min

/-- **Corollary 4.2** (class $D_\varepsilon^1$, noiseless $G = 0$). -/
theorem corollary_4_2_class1 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε q : ℝ} {G1 F0 : SpecMat} (β : ℝ) (γ : ℝ → ℝ)
    (hOpt : SpecMat → SpecVec) (hε : 0 ≤ ε) (hF0 : F0 ∈ classDeps_1 ε q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamG1 β γ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hγ_nonpos : ∀ lam : ℝ, γ lam ≤ 0)
    (hγ_cs : ∀ t : ℝ, (1 - ε) * (Matrix.trace (G1 t)).re < (Matrix.trace (F0 t)).re → γ t = 0)
    (hIntF : ∀ F ∈ classDeps_1 ε q G1, Integrable (fun t : ℝ ↦ γ t * (Matrix.trace (F t)).re))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDeps_1 ε q G1) ZeroSet)
    (hopt_min : ∀ F ∈ classDeps_1 ε q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classDeps_1 ε q G1) ZeroSet,
        mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDeps_1 ε q G1) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classDeps_1 ε q G1) ZeroSet
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamG1 β γ) hOpt hF0
    (fun lam ↦ (((mem_classDeps_1_iff ε q G1 F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classDeps_1 β γ hε hF0 hγ_nonpos hγ_cs hIntF) h0_eq hadm hopt_min

/-- **Corollary 4.2** (class $D_\varepsilon^2$, noiseless $G = 0$). -/
theorem corollary_4_2_class2 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε : ℝ} {q : ι → ℝ} {G1 F0 : SpecMat} (β : ι → ℝ) (γ : ℝ → ι → ℝ)
    (hOpt : SpecMat → SpecVec) (hε : 0 ≤ ε) (hF0 : F0 ∈ classDeps_2 ε q G1)
    (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamG2 β γ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hγ_nonpos : ∀ lam : ℝ, ∀ k : ι, γ lam k ≤ 0)
    (hγ_cs : ∀ lam : ℝ, ∀ k : ι, (1 - ε) * (G1 lam k k).re < (F0 lam k k).re → γ lam k = 0)
    (hIntF : ∀ F ∈ classDeps_2 ε q G1, ∀ k : ι, Integrable (fun t : ℝ ↦ γ t k * (F t k k).re))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDeps_2 ε q G1) ZeroSet)
    (hopt_min : ∀ F ∈ classDeps_2 ε q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classDeps_2 ε q G1) ZeroSet,
        mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDeps_2 ε q G1) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classDeps_2 ε q G1) ZeroSet
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamG2 β γ) hOpt hF0
    (fun lam ↦ (((mem_classDeps_2_iff ε q G1 F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classDeps_2 β γ hε hF0 hγ_nonpos hγ_cs hIntF) h0_eq hadm hopt_min

/-- **Corollary 4.2** (class $D_\varepsilon^3$, noiseless $G = 0$). -/
theorem corollary_4_2_class3 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε q : ℝ} {B2 : Matrix ι ι ℂ} {G1 F0 : SpecMat} (β : ℝ) (γ' : ℝ → ℝ)
    (hOpt : SpecMat → SpecVec) (hB2_psd : B2.PosSemidef) (hε : 0 ≤ ε)
    (hF0 : F0 ∈ classDeps_3 ε B2 q G1) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamG3 β γ' B2 lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hγ_nonpos : ∀ lam : ℝ, γ' lam ≤ 0)
    (hγ_cs : ∀ lam : ℝ, (1 - ε) * (hsInner B2 (G1 lam)).re < (hsInner B2 (F0 lam)).re → γ' lam = 0)
    (hIntF : ∀ F ∈ classDeps_3 ε B2 q G1, Integrable (fun t : ℝ ↦ γ' t * (hsInner B2 (F t)).re))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDeps_3 ε B2 q G1) ZeroSet)
    (hopt_min : ∀ F ∈ classDeps_3 ε B2 q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classDeps_3 ε B2 q G1) ZeroSet,
        mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDeps_3 ε B2 q G1) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classDeps_3 ε B2 q G1) ZeroSet
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamG3 β γ' B2) hOpt hF0
    (fun lam ↦ (((mem_classDeps_3_iff ε B2 q G1 F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classDeps_3 β γ' hB2_psd hε hF0 hγ_nonpos hγ_cs hIntF)
    h0_eq hadm hopt_min

/-- **Corollary 4.2** (class $D_\varepsilon^4$, noiseless $G = 0$). -/
theorem corollary_4_2_class4 [DecidableEq ι] {s : ℕ} (M N : Fin s → ℝ)
    {As Cs0 : SpecVec} {ε : ℝ} {Q : Matrix ι ι ℂ} {G1 F0 : SpecMat} (β : ι → ℂ)
    (Γ : ℝ → Matrix ι ι ℂ) (hOpt : SpecMat → SpecVec) (hε : 0 ≤ ε)
    (hF0 : F0 ∈ classDeps_4 ε Q G1) (hu : ∀ lam : ℝ, IsUnit (F0 lam))
    (hKKT : ∀ lam : ℝ, F0 lam * multContamG4 β Γ lam * F0 lam = rankOneMatrix (star (Cs0 lam)))
    (hΓ_neg_psd : ∀ lam : ℝ, (-Γ lam).PosSemidef)
    (hΓ_cs : ∀ lam : ℝ, (Matrix.trace (Γ lam * (F0 lam - (1 - ε) • G1 lam))).re = 0)
    (hIntF : ∀ F ∈ classDeps_4 ε Q G1, Integrable (fun t : ℝ ↦ (Matrix.trace (Γ t * F t)).re))
    (h0_eq : hOpt F0 = noiselessOptimalSpectralChar As Cs0 F0)
    (hadm : noiselessOptimalSpectralChar As Cs0 F0 ∈
      commonAdmissibleSubspace M N (classDeps_4 ε Q G1) ZeroSet)
    (hopt_min : ∀ F ∈ classDeps_4 ε Q G1,
      ∀ h ∈ commonAdmissibleSubspace M N (classDeps_4 ε Q G1) ZeroSet,
        mseFunctional As (hOpt F) F 0 ≤ mseFunctional As h F 0) :
    IsLeastFavorable As (fun F _ ↦ hOpt F) (classDeps_4 ε Q G1) ZeroSet F0 0 ∧
      IsMinimaxRobust M N As (classDeps_4 ε Q G1) ZeroSet
        (noiselessOptimalSpectralChar As Cs0 F0) :=
  noiseless_minimax_of_kkt M N (multContamG4 β Γ) hOpt hF0
    (fun lam ↦ (((mem_classDeps_4_iff ε Q G1 F0).mp hF0).1.posSemidef lam).isHermitian)
    hu hKKT (trace_integral_bound_classDeps_4 β Γ hε hF0 hΓ_neg_psd hΓ_cs hIntF) h0_eq hadm hopt_min

end Corollaries4_1_4_2

end Papers.arxiv_2511_07240
