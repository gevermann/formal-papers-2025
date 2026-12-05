module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.GradientStructure
public import Papers.arxiv_2508_17178.ManufacturedAndGronwall

/-!
# Error Equations and Repaired Discrete-Grönwall Convergence Estimate

This module formalizes the error system (`\label{eq.4.7}`--`\label{eq.4.10}`) and the repaired
discrete-Grönwall convergence estimate of `arXiv:2508.17178v1` (Section 4.4),
including nonnegativity of the Grönwall history weights $G^k$, the first-step and recursive
squared-$L^2_h$ bounds, the strict maximum step-size threshold preventing denominator vanishing,
and the summed discrete-Grönwall error bounds on general nonuniform and cubic graded meshes, all
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.convGWeight`, `Papers.arxiv_2508_17178.convGWeight_nonneg`:
  recursive convergence history weights $G^k$ and proof of $G^k \ge 0$ for $\rho_j \ge 1$.
* `Papers.arxiv_2508_17178.error_scheme_eq_4_7`,
  `Papers.arxiv_2508_17178.error_step_one_bound`,
  `Papers.arxiv_2508_17178.error_operator_eq_4_8`,
  `Papers.arxiv_2508_17178.error_inner_inequality_eq_4_9`,
  `Papers.arxiv_2508_17178.error_recursive_inequality_eq_4_10`: error equations and recursive
  squared-$L^2_h$ inequality (`\label{eq.4.7}`--`\label{eq.4.10}`).
* `Papers.arxiv_2508_17178.kernelC_sub_kappa_pos`,
  `Papers.arxiv_2508_17178.repairedConvC1`,
  `Papers.arxiv_2508_17178.tfch_convergence_from_eq_4_10`,
  `Papers.arxiv_2508_17178.tfch_cubic_mesh_convergence_from_eq_4_10`: repaired summed
  discrete-Grönwall convergence theorem on general nonuniform and cubic graded meshes.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{eq.4.7}`--`\label{eq.4.10}` (L1020--1086): error system and recursive inequality.
  * `\label{Th.4.8}` (L998--1109): convergence theorem and step-size threshold.

## Formalization Notes

* In `\label{Th.4.8}` (`arXiv:2508.17178v1`, L1009 and L1108), equality $\tau_{\max} =
  \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$ makes the
  denominator $c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2}$ vanish; repaired to strict `$<$`.
* In `\label{eq.4.9}` (L1047), $\kappa L |(\mathcal{H} e^n, e^n)|$ holds only for linear $f$;
  repaired via $(\mathcal{H}(f(U^n)-f(u^n)), e^n) = (f(U^n)-f(u^n), \mathcal{H} e^n) \le
  L \|e^n\| \|\mathcal{H} e^n\|$ (`error_inner_inequality_eq_4_9`). In L1063,
  $\widetilde{c}_0^{(n)} - \widetilde{c}_1^{(n)}$ can be negative (e.g. $\alpha = 1/2$,
  $\rho_n = 1$), so `error_recursive_inequality_eq_4_10` groups the $e^{n-1}$ coefficient first,
  where $\widetilde{c}_0^{(n)} - \widetilde{c}_1^{(n)} + \theta c_0^{(n)} +
  \frac{\rho_n}{1+\rho_n} d_0^{(n)} > 0$.
* In `\label{Th.4.8}` (L1108), applying Lemma 4.6 without summing the forcing term or taking
  stepwise maxima yields an un-summed $C_1 \to 0$. The repaired constant `repairedConvC1` sums
  the forcing weights over $1 \le j \le N$ and takes $\sup_{k < m \le N}$ of the normalized $G^k$,
  retaining $\tau_1^{2-\alpha}$ alongside $\tau_{\max}^{3-\alpha}$ (giving
  $\tau_{\max}^{5-3\alpha} T^{3\alpha-6}$ prefactor scaling on the cubic mesh).
-/

public section

namespace Papers.arxiv_2508_17178

/-! ### 1. Convergence Grönwall Weights $G^k$ and Nonnegativity -/

section GWeights

variable {N : ℕ} {T : ℝ}

/-- History weight $G^k$ in the recursive discrete $L^2_h$ convergence inequality for
$1 \le k \le n - 1$ and $n \ge 2$ (`0` otherwise). -/
noncomputable def convGWeight (mesh : TemporalMesh N T) (α : ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k + 3 ≤ n then
    kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)
  else if 1 ≤ k ∧ k + 2 = n then
    kernelCTilde mesh α n 1 - kernelCTilde mesh α n 2 +
      (2 * mesh.ratio n ^ 3 * kernelD mesh α n 0) / (1 + mesh.ratio n)
  else if 1 ≤ k ∧ k + 1 = n then
    kernelCTilde mesh α n 0 - kernelCTilde mesh α n 1 +
      splittingTheta α * kernelC mesh α n 0 +
      (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0 +
      (2 * mesh.ratio n ^ 3 * kernelD mesh α n 0) / (1 + mesh.ratio n)
  else 0

/-- Definitional unfolding of `convGWeight`. -/
theorem convGWeight_def (mesh : TemporalMesh N T) (α : ℝ) (n k : ℕ) :
    convGWeight mesh α n k =
      if 1 ≤ k ∧ k + 3 ≤ n then
        kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)
      else if 1 ≤ k ∧ k + 2 = n then
        kernelCTilde mesh α n 1 - kernelCTilde mesh α n 2 +
          (2 * mesh.ratio n ^ 3 * kernelD mesh α n 0) / (1 + mesh.ratio n)
      else if 1 ≤ k ∧ k + 1 = n then
        kernelCTilde mesh α n 0 - kernelCTilde mesh α n 1 +
          splittingTheta α * kernelC mesh α n 0 +
          (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0 +
          (2 * mesh.ratio n ^ 3 * kernelD mesh α n 0) / (1 + mesh.ratio n)
      else 0 := by
  rfl

private lemma kernelC_zero_pos (mesh : TemporalMesh N T) {α : ℝ} (hα1 : α < 1) {n : ℕ}
    (hn : 1 ≤ n) : 0 < kernelC mesh α n 0 := by
  rw [kernelC_zero_apply mesh hn hα1]
  have h1 : 0 < mesh.step n ^ α := Real.rpow_pos_of_pos (mesh.step_pos hn) α
  have h2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma kernelD_zero_pos (mesh : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < kernelD mesh α n 0 := by
  have hp := kernelD_pos mesh hα0 hα1 hn hn le_rfl
  rwa [Nat.sub_self] at hp

private lemma kernelD_one_lt_kernelD_zero (mesh : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ mesh.ratio n) :
    kernelD mesh α n 1 < kernelD mesh α n 0 := by
  have hbd := (kernelD_interior_bounds mesh hα0 hα1 (n := n) (k := n - 1)
    (by omega) le_rfl).2
  rw [show n - (n - 1) = 1 by omega] at hbd
  have hd0 := kernelD_zero_apply mesh (by omega : 1 ≤ n) hα1
  have hd0_pos := kernelD_zero_pos mesh hα0 hα1 (by omega : 1 ≤ n)
  have hstep_rel : mesh.step (n - 1) = mesh.step n / mesh.ratio n := by
    rw [mesh.ratio_of_two_le hn, div_div_cancel₀ (mesh.step_ne_zero (by omega))]
  have htn : mesh.t n - mesh.t (n - 1) = mesh.step n := (mesh.step_of_one_le (by omega)).symm
  have hs := mesh.step_pos (by omega : 1 ≤ n)
  have hrpow : mesh.step n * mesh.step n ^ (-α - 1) = 1 / mesh.step n ^ α := by
    rw [show (-α - 1 : ℝ) = -α + (-1) by ring, Real.rpow_add hs, Real.rpow_neg_one,
      Real.rpow_neg hs.le]
    field_simp [hs.ne', (Real.rpow_pos_of_pos hs α).ne']
  have hG3 : Real.Gamma (3 - α) = (2 - α) * (1 - α) * Real.Gamma (1 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith),
      show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith), mul_assoc]
  have hgam1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hr_ne : mesh.ratio n ≠ 0 := (by linarith : 0 < mesh.ratio n).ne'
  have hupper : (α * mesh.step (n - 1) / (6 * Real.Gamma (1 - α))) *
      (mesh.t n - mesh.t (n - 1)) ^ (-α - 1) =
      ((1 - α) * (2 - α) / (6 * mesh.ratio n)) * kernelD mesh α n 0 := by
    rw [htn, hstep_rel, hd0, hG3]
    calc
      (α * (mesh.step n / mesh.ratio n) / (6 * Real.Gamma (1 - α))) * mesh.step n ^ (-α - 1)
          = (α / (6 * mesh.ratio n * Real.Gamma (1 - α))) *
              (mesh.step n * mesh.step n ^ (-α - 1)) := by ring
      _ = (α / (6 * mesh.ratio n * Real.Gamma (1 - α))) * (1 / mesh.step n ^ α) := by rw [hrpow]
      _ = ((1 - α) * (2 - α) / (6 * mesh.ratio n)) *
            (α / (mesh.step n ^ α * ((2 - α) * (1 - α) * Real.Gamma (1 - α)))) := by
          field_simp [hgam1, hr_ne, (by linarith : (1 : ℝ) - α ≠ 0),
            (by linarith : (2 : ℝ) - α ≠ 0)]
  have hfac_lt : (1 - α) * (2 - α) / (6 * mesh.ratio n) < 1 := by
    rw [div_lt_one (by linarith)]; nlinarith
  exact hbd.trans_lt (hupper ▸ mul_lt_of_lt_one_left hd0_pos hfac_lt)

private lemma lead_prev_coeff_pos (mesh : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ mesh.ratio j) :
    0 < kernelCTilde mesh α n 0 - kernelCTilde mesh α n 1 +
      splittingTheta α * kernelC mesh α n 0 +
      (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0 := by
  have hJ := auxKernelJ_mono mesh hα0 hα1 hn (k := n - 1) (by omega) le_rfl hrat
  rw [show n - (n - 1) = 1 by omega, show (1 : ℕ) - 1 = 0 by rfl,
    auxKernelJ_of_pos mesh α n zero_lt_one, auxKernelJ_zero] at hJ
  have hct0 : kernelCTilde mesh α n 0 =
      (1 - splittingTheta α) * kernelC mesh α n 0 +
        kernelD mesh α n 1 / (mesh.ratio n * (1 + mesh.ratio n)) := by
    rw [kernelCTilde_def]
    simp only [show 0 < n by omega, ↓reduceIte, Nat.sub_zero, show n ≠ 1 by omega]
  have hc0 := kernelC_zero_pos mesh hα1 (by omega : 1 ≤ n)
  have hθ : (1 / 2 : ℝ) < splittingTheta α := by
    have hnum := splittingTheta_num_pos hα0 hα1
    have h2α : 0 < 2 - α := by linarith
    have hr : 0 < 2 * (2 - α) * (1 + rhoBar) := by rw [rhoBar_def]; positivity
    have hlt1 : 1 / (2 - α) < splittingTheta α := by
      rw [splittingTheta_def]; linarith [div_pos hnum hr]
    have hlt2 : (1 / 2 : ℝ) < 1 / (2 - α) := by rw [div_lt_div_iff₀ two_pos h2α]; linarith
    exact hlt2.trans hlt1
  have hθ_term : 0 < (2 * splittingTheta α - 1) * kernelC mesh α n 0 := mul_pos (by linarith) hc0
  have hrn : 1 ≤ mesh.ratio n := hrat n hn le_rfl
  have hd_lt := kernelD_one_lt_kernelD_zero mesh hα0 hα1 hn hrn
  have hd0_pos := kernelD_zero_pos mesh hα0 hα1 (by omega : 1 ≤ n)
  have h1r : 0 < 1 + mesh.ratio n := mesh.one_add_ratio_pos n
  have hρsq : 1 ≤ mesh.ratio n ^ 2 := one_le_pow₀ hrn
  have h1 : kernelD mesh α n 1 / (mesh.ratio n * (1 + mesh.ratio n)) <
      kernelD mesh α n 0 / (mesh.ratio n * (1 + mesh.ratio n)) :=
    div_lt_div_of_pos_right hd_lt (by positivity)
  have h2 : kernelD mesh α n 0 / (mesh.ratio n * (1 + mesh.ratio n)) ≤
      (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h1r]
    calc
      kernelD mesh α n 0 * (1 + mesh.ratio n)
          = 1 * (kernelD mesh α n 0 * (1 + mesh.ratio n)) := by ring
      _ ≤ mesh.ratio n ^ 2 * (kernelD mesh α n 0 * (1 + mesh.ratio n)) :=
        mul_le_mul_of_nonneg_right hρsq (mul_pos hd0_pos h1r).le
      _ = mesh.ratio n * kernelD mesh α n 0 * (mesh.ratio n * (1 + mesh.ratio n)) := by ring
  linarith [hJ, hct0, h1.trans_le h2]

/-- Nonnegativity $G^k \ge 0$ of every discrete convergence history weight for
$\alpha \in (0, 1)$, $n \ge 2$, and $\rho_j \ge 1$ ($2 \le j \le n$). -/
theorem convGWeight_nonneg (mesh : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ mesh.ratio j) (k : ℕ) :
    0 ≤ convGWeight mesh α n k := by
  rw [convGWeight_def]
  have hd0 := (kernelD_zero_pos mesh hα0 hα1 (by omega : 1 ≤ n)).le
  have hrn : 0 ≤ mesh.ratio n := (mesh.ratio_pos hn).le
  have h1r : 0 < 1 + mesh.ratio n := mesh.one_add_ratio_pos n
  have htail : 0 ≤ (2 * mesh.ratio n ^ 3 * kernelD mesh α n 0) / (1 + mesh.ratio n) := by
    positivity
  split_ifs with h1 h2 h3
  · have hJ := auxKernelJ_mono mesh hα0 hα1 hn h1.1 (by omega) hrat
    rw [auxKernelJ_of_pos mesh α n (by omega), auxKernelJ_of_pos mesh α n (by omega)] at hJ
    linarith
  · have hJ := auxKernelJ_mono mesh hα0 hα1 hn h2.1 (by omega) hrat
    rw [show n - k - 1 = 1 by omega, show n - k = 2 by omega,
      auxKernelJ_of_pos mesh α n zero_lt_one, auxKernelJ_of_pos mesh α n zero_lt_two] at hJ
    linarith
  · linarith [lead_prev_coeff_pos mesh hα0 hα1 hn hrat]
  · exact le_rfl

end GWeights

/-! ### 2. Error Equations, Inner-Product Bound, and Recursive Inequality (`eq.4.7`--`eq.4.10`) -/

section ErrorInequalities

private lemma gridInner_add_left {M : ℕ} (h : ℝ) (u₁ u₂ v : ZeroBoundaryGridVec M) :
    gridInner h (u₁ + u₂) v = gridInner h u₁ v + gridInner h u₂ v := by
  simp only [gridInner_def, map_add, add_dotProduct]; ring

private lemma gridInner_sub_left {M : ℕ} (h : ℝ) (u₁ u₂ v : ZeroBoundaryGridVec M) :
    gridInner h (u₁ - u₂) v = gridInner h u₁ v - gridInner h u₂ v := by
  simp only [gridInner_def, map_sub, sub_dotProduct]; ring

private lemma gridInner_smul_left {M : ℕ} (h c : ℝ) (u v : ZeroBoundaryGridVec M) :
    gridInner h (c • u) v = c * gridInner h u v := by
  simp only [gridInner_def, map_smul, smul_dotProduct, smul_eq_mul]; ring

private lemma gridInner_sum_left {M : ℕ} (h : ℝ) {ι : Type*} (s : Finset ι)
    (u : ι → ZeroBoundaryGridVec M) (v : ZeroBoundaryGridVec M) :
    gridInner h (∑ k ∈ s, u k) v = ∑ k ∈ s, gridInner h (u k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gridInner_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, gridInner_add_left, ih, Finset.sum_insert ha]

private lemma abs_gridInner_le_mul_gridNorm {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u v : ZeroBoundaryGridVec M) :
    |gridInner h u v| ≤ gridNorm h u * gridNorm h v := by
  rw [gridNorm_def, gridNorm_def, ← Real.sqrt_mul (gridInner_self_nonneg hh u)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [gridInner_def, gridInner_def, gridInner_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (interiorVecEquiv M u) (interiorVecEquiv M v)
  simp only [dotProduct] at hcs ⊢
  simp_rw [← sq] at hcs ⊢
  rw [sq_abs]
  nlinarith [sq_nonneg h]

private lemma reaction_diff_gridNorm_le {M : ℕ} {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) (u v : ZeroBoundaryGridVec M) :
    gridNorm h (mapReactionGrid f u - mapReactionGrid f v) ≤ L * gridNorm h (u - v) := by
  have hsq : (gridNorm h (mapReactionGrid f u - mapReactionGrid f v)) ^ 2 ≤
      (L * gridNorm h (u - v)) ^ 2 := by
    rw [gridNorm_sq hh, mul_pow, gridNorm_sq hh, gridInner_def, gridInner_def]
    simp only [map_sub, interiorVecEquiv_mapReactionGrid, Pi.sub_apply, dotProduct]
    have hsum : ∑ k : Fin (M - 1),
          (f (interiorVecEquiv M u k) - f (interiorVecEquiv M v k)) *
            (f (interiorVecEquiv M u k) - f (interiorVecEquiv M v k)) ≤
        L ^ 2 * ∑ k : Fin (M - 1),
          (interiorVecEquiv M u k - interiorVecEquiv M v k) *
            (interiorVecEquiv M u k - interiorVecEquiv M v k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsqk := mul_self_le_mul_self (abs_nonneg _)
        (hf (interiorVecEquiv M u k) (interiorVecEquiv M v k))
      rw [abs_mul_abs_self] at hsqk
      nlinarith [sq_abs (interiorVecEquiv M u k - interiorVecEquiv M v k)]
    nlinarith [mul_le_mul_of_nonneg_left hsum hh]
  exact le_of_sq_le_sq hsq (by rw [gridNorm_def]; exact mul_nonneg hL (Real.sqrt_nonneg _))

private lemma discreteCaputoL2_sub {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α : ℝ)
    (U u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    discreteCaputoL2 mesh α (fun k ↦ U k - u k) n =
      discreteCaputoL2 mesh α U n - discreteCaputoL2 mesh α u n := by
  simp only [discreteCaputoL2_def, backDiff_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_sub, sub_sub_sub_comm]

private lemma sum_kernel_smul_backDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℕ → ℝ) (e : ℕ → E) (he0 : e 0 = 0) {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, c (n - k) • backDiff e k) =
      c 0 • e n - ∑ k ∈ Finset.Icc 1 (n - 1), (c (n - k - 1) - c (n - k)) • e k := by
  simp_rw [backDiff_apply, smul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k ∈ Finset.Icc 1 n, c (n - k) • e k) =
      (∑ k ∈ Finset.Icc 1 (n - 1), c (n - k) • e k) + c 0 • e n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega)]
    rw [← hn_eq, Nat.sub_self]
  have h2 : (∑ k ∈ Finset.Icc 1 n, c (n - k) • e (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), c (n - k - 1) • e k := by
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, he0, smul_zero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      (fun i hi j hj hij ↦ by
        have := (Finset.mem_Icc.mp hi).1; have := (Finset.mem_Icc.mp hj).1; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, Nat.add_sub_cancel k 1⟩)
      (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; congr 2; omega)
  have hcomb : (∑ k ∈ Finset.Icc 1 (n - 1), c (n - k) • e k) + c 0 • e n -
      ∑ k ∈ Finset.Icc 1 (n - 1), c (n - k - 1) • e k =
      c 0 • e n - ∑ k ∈ Finset.Icc 1 (n - 1), (c (n - k - 1) - c (n - k)) • e k := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
  rw [h1, h2, hcomb]

private lemma sum_Icc_rev_sub (f : ℕ → ℝ) (a p : ℕ) :
    (∑ k ∈ Finset.Icc 1 p, (f (p + a - k) - f (p + a + 1 - k))) = f a - f (p + a) := by
  induction p generalizing a with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 q), Nat.add_sub_cancel_left]
    have hre : (∑ k ∈ Finset.Icc 1 q, (f (q + 1 + a - k) - f (q + 1 + a + 1 - k))) =
        ∑ k ∈ Finset.Icc 1 q, (f (q + (a + 1) - k) - f (q + (a + 1) + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le := (Finset.mem_Icc.mp hk).2
      congr 2 <;> omega
    rw [hre, ih (a + 1), show q + 1 + a + 1 - (q + 1) = a + 1 by omega]; ring

private lemma abs_young_div {a b η : ℝ} (hη : 0 < η) :
    a * b ≤ η / 2 * a ^ 2 + 1 / (2 * η) * b ^ 2 := by
  have h := sq_nonneg (Real.sqrt η * a - b / Real.sqrt η)
  rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hη.le,
    show 2 * (Real.sqrt η * a) * (b / Real.sqrt η) = 2 * a * b by
      field_simp [(Real.sqrt_pos.mpr hη).ne']] at h
  have hexp : η / 2 * a ^ 2 + 1 / (2 * η) * b ^ 2 - a * b =
      (η * a ^ 2 - 2 * a * b + b ^ 2 / η) / 2 := by field_simp [hη.ne']; ring
  linarith

private lemma young_kappa_eps {κ ε L x y : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) :
    κ * L * x * y ≤ κ * ε ^ 2 * y ^ 2 + (κ * L ^ 2) / (4 * ε ^ 2) * x ^ 2 := by
  have h := mul_nonneg hκ (sq_nonneg (ε * y - (L / (2 * ε)) * x))
  have hexp : κ * ε ^ 2 * y ^ 2 + (κ * L ^ 2) / (4 * ε ^ 2) * x ^ 2 - κ * L * x * y =
      κ * (ε * y - (L / (2 * ε)) * x) ^ 2 := by field_simp [hε.ne']; ring
  linarith

/-- Coupled finite-difference error system between a residual trajectory and a compact TFCH
solution (`1 ≤ n ≤ N`). -/
theorem error_scheme_eq_4_7 {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h : ℝ}
    {f : ℝ → ℝ} {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v) :
    let e : ℕ → ZeroBoundaryGridVec M := fun n ↦ U n - u n
    e 0 = 0 ∧
      ∀ n, 1 ≤ n → n ≤ N →
        compactAvgOp M (discreteCaputoL2 mesh α e n) =
          κ • secondDiffOp M h (mapReactionGrid f (U n) - mapReactionGrid f (u n)) +
            (κ * ε ^ 2) • secondDiffOp M h (V n - v n) + r n ∧
          compactAvgOp M (V n - v n) = -secondDiffOp M h (e n) := by
  rw [isReactionTFCHSchemeSolution_iff] at hsol
  refine ⟨sub_eq_zero.mpr (hU0.trans hsol.1.symm), fun n hn1 hnN ↦ ?_⟩
  obtain ⟨hU1, hU2⟩ := hUeq n hn1 hnN
  obtain ⟨hu1, hu2⟩ := hsol.2 n hn1 hnN
  refine ⟨?_, ?_⟩
  · rw [discreteCaputoL2_sub, map_sub, hU1, hu1, map_sub, map_sub, smul_sub, smul_sub]; abel
  · rw [map_sub, hU2, hu2, map_sub]; abel

/-- First-step ($n = 1$) discrete $L^2_h$ error estimate for the TFCH scheme. -/
theorem error_step_one_bound {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε L h : ℝ}
    (hα1 : α < 1) (hκ : 0 ≤ κ) (hε : 0 < ε) (hL : 0 ≤ L) (hh : 0 ≤ h)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v) :
    let e : ℕ → ZeroBoundaryGridVec M := fun n ↦ U n - u n
    (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2)) * (gridNorm h (e 1)) ^ 2 ≤
      (9 / (4 * kernelC mesh α 1 0)) * (gridNorm h (r 1)) ^ 2 := by
  intro e
  obtain ⟨he0, herr⟩ := error_scheme_eq_4_7 mesh hU0 hUeq hsol
  have he0' : U 0 - u 0 = 0 := he0
  obtain ⟨heq1, heq2⟩ := herr 1 le_rfl mesh.pos_N
  have hVv : V 1 - v 1 = -compactLaplacianOp M h (e 1) := by
    rw [← compactAvgInvOp_compactAvgOp M (V 1 - v 1), heq2, map_neg,
      compactLaplacianOp_eq_inv_secondDiffOp]
  have hop1 : kernelC mesh α 1 0 • e 1 =
      κ • compactLaplacianOp M h (mapReactionGrid f (U 1) - mapReactionGrid f (u 1)) -
        (κ * ε ^ 2) • compactLaplacianOp M h (compactLaplacianOp M h (e 1)) +
        compactAvgInvOp M (r 1) := by
    have hin := congrArg (compactAvgInvOp M) heq1
    rw [compactAvgInvOp_compactAvgOp, discreteCaputoL2_one_apply, backDiff_apply,
      show (1 : ℕ) - 1 = 0 by rfl, he0', sub_zero, map_add, map_add, map_smul, map_smul,
      ← compactLaplacianOp_eq_inv_secondDiffOp, ← compactLaplacianOp_eq_inv_secondDiffOp,
      hVv, map_neg, smul_neg, ← sub_eq_add_neg] at hin
    exact hin
  have hinner := congrArg (gridInner h · (e 1)) hop1
  rw [gridInner_smul_left, ← gridNorm_sq hh (e 1), gridInner_add_left, gridInner_sub_left,
    gridInner_smul_left, gridInner_smul_left, compactLaplacianOp_symm,
    compactLaplacianOp_symm h (compactLaplacianOp M h (e 1)), ← gridNorm_sq hh] at hinner
  have hcs1 : gridInner h (mapReactionGrid f (U 1) - mapReactionGrid f (u 1))
      (compactLaplacianOp M h (e 1)) ≤
      L * gridNorm h (e 1) * gridNorm h (compactLaplacianOp M h (e 1)) := by
    have hb := (le_abs_self _).trans (abs_gridInner_le_mul_gridNorm hh
      (mapReactionGrid f (U 1) - mapReactionGrid f (u 1)) (compactLaplacianOp M h (e 1)))
    have hrn := reaction_diff_gridNorm_le hh hL hf (U 1) (u 1)
    have hgn : 0 ≤ gridNorm h (compactLaplacianOp M h (e 1)) := by
      rw [gridNorm_def]; exact Real.sqrt_nonneg _
    nlinarith
  have hy1 := young_kappa_eps hκ hε (L := L) (x := gridNorm h (e 1))
    (y := gridNorm h (compactLaplacianOp M h (e 1)))
  have hc0_pos := kernelC_zero_pos mesh hα1 le_rfl
  have hy2 : gridInner h (compactAvgInvOp M (r 1)) (e 1) ≤
      (kernelC mesh α 1 0 / 2) * (gridNorm h (e 1)) ^ 2 +
        (1 / (2 * kernelC mesh α 1 0)) * (gridNorm h (compactAvgInvOp M (r 1))) ^ 2 := by
    have hcs2 := (le_abs_self _).trans (abs_gridInner_le_mul_gridNorm hh
      (compactAvgInvOp M (r 1)) (e 1))
    have hya := abs_young_div (a := gridNorm h (e 1))
      (b := gridNorm h (compactAvgInvOp M (r 1))) hc0_pos
    nlinarith
  have hAr := mul_le_mul_of_nonneg_left (compactAvgInvOp_gridNorm_sq_le hh (r 1))
    (show 0 ≤ 1 / (2 * kernelC mesh α 1 0) by positivity)
  have hfac : (1 / (2 * kernelC mesh α 1 0)) * ((9 / 4 : ℝ) * (gridNorm h (r 1)) ^ 2) =
      (9 / (8 * kernelC mesh α 1 0)) * (gridNorm h (r 1)) ^ 2 := by ring
  have hhalf : (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2)) * (gridNorm h (e 1)) ^ 2 =
      2 * (kernelC mesh α 1 0 * (gridNorm h (e 1)) ^ 2 -
        (κ * L ^ 2) / (4 * ε ^ 2) * (gridNorm h (e 1)) ^ 2 -
        (kernelC mesh α 1 0 / 2) * (gridNorm h (e 1)) ^ 2) := by ring
  have hrhs_eq : (9 / (4 * kernelC mesh α 1 0)) * (gridNorm h (r 1)) ^ 2 =
      2 * ((9 / (8 * kernelC mesh α 1 0)) * (gridNorm h (r 1)) ^ 2) := by ring
  linarith [mul_le_mul_of_nonneg_left hcs1 hκ]

/-- Reformulated $\mathcal{H}$-operator error evolution equation for $2 \le n \le N$. -/
theorem error_operator_eq_4_8 {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h : ℝ}
    {f : ℝ → ℝ} {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v)
    {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    let e : ℕ → ZeroBoundaryGridVec M := fun k ↦ U k - u k
    (splittingTheta α * kernelC mesh α n 0 +
        (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e n -
      ((mesh.ratio n ^ 2 / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e (n - 1) +
      kernelCTilde mesh α n 0 • e n -
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)) • e k =
      κ • compactLaplacianOp M h (mapReactionGrid f (U n) - mapReactionGrid f (u n)) -
        (κ * ε ^ 2) • compactLaplacianOp M h (compactLaplacianOp M h (e n)) +
        compactAvgInvOp M (r n) := by
  intro e
  obtain ⟨he0, herr⟩ := error_scheme_eq_4_7 mesh hU0 hUeq hsol
  obtain ⟨heq1, heq2⟩ := herr n (by omega) hnN
  have hVv : V n - v n = -compactLaplacianOp M h (e n) := by
    rw [← compactAvgInvOp_compactAvgOp M (V n - v n), heq2, map_neg,
      compactLaplacianOp_eq_inv_secondDiffOp]
  have hin := congrArg (compactAvgInvOp M) heq1
  rw [compactAvgInvOp_compactAvgOp, discreteCaputoL2_eq_splitting mesh α e hn2,
    sum_kernel_smul_backDiff (kernelCTilde mesh α n) e he0 hn2, map_add, map_add, map_smul,
    map_smul, ← compactLaplacianOp_eq_inv_secondDiffOp, ← compactLaplacianOp_eq_inv_secondDiffOp,
    hVv, map_neg, smul_neg, ← sub_eq_add_neg] at hin
  rw [← hin]; abel

/-- Discrete $L^2_h$ inner-product error inequality via symmetry of $\mathcal{H}$ and
Cauchy--Schwarz for $2 \le n \le N$. -/
theorem error_inner_inequality_eq_4_9 {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {α κ ε L h : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hh : 0 ≤ h)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v)
    {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    let e : ℕ → ZeroBoundaryGridVec M := fun k ↦ U k - u k
    gridInner h
        ((splittingTheta α * kernelC mesh α n 0 +
            (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e n -
          ((mesh.ratio n ^ 2 / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e (n - 1) +
          kernelCTilde mesh α n 0 • e n -
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)) • e k)
        (e n) ≤
      κ * L * gridNorm h (e n) * gridNorm h (compactLaplacianOp M h (e n)) -
        κ * ε ^ 2 * (gridNorm h (compactLaplacianOp M h (e n))) ^ 2 +
        gridInner h (compactAvgInvOp M (r n)) (e n) := by
  intro e
  rw [error_operator_eq_4_8 mesh hU0 hUeq hsol hn2 hnN, gridInner_add_left, gridInner_sub_left,
    gridInner_smul_left, gridInner_smul_left, compactLaplacianOp_symm,
    compactLaplacianOp_symm h (compactLaplacianOp M h (e n)), ← gridNorm_sq hh]
  have hcs : gridInner h (mapReactionGrid f (U n) - mapReactionGrid f (u n))
      (compactLaplacianOp M h (e n)) ≤
      L * gridNorm h (e n) * gridNorm h (compactLaplacianOp M h (e n)) := by
    have hb := (le_abs_self _).trans (abs_gridInner_le_mul_gridNorm hh
      (mapReactionGrid f (U n) - mapReactionGrid f (u n)) (compactLaplacianOp M h (e n)))
    have hrn := reaction_diff_gridNorm_le hh hL hf (U n) (u n)
    have hgn : 0 ≤ gridNorm h (compactLaplacianOp M h (e n)) := by
      rw [gridNorm_def]; exact Real.sqrt_nonneg _
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcs hκ]

private lemma error_lhs_convG_match {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) (α h : ℝ)
    {e : ℕ → ZeroBoundaryGridVec M} (he0 : e 0 = 0) {n : ℕ} (hn2 : 2 ≤ n) :
    let ρ := mesh.ratio n
    let d0 := kernelD mesh α n 0
    let ct : ℕ → ℝ := kernelCTilde mesh α n
    let a_comb := ct 0 - ct 1 +
      (splittingTheta α * kernelC mesh α n 0 + (ρ / (1 + ρ)) * d0)
    let b := (ρ ^ 2 / (1 + ρ)) * d0
    a_comb / 2 * (gridNorm h (e (n - 1))) ^ 2 +
      b * (ρ * (gridNorm h (e (n - 1))) ^ 2 + ρ * (gridNorm h (e (n - 2))) ^ 2) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 2),
        (ct (n - k - 1) - ct (n - k)) * (gridNorm h (e k)) ^ 2 =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
        convGWeight mesh α n k * (gridNorm h (e k)) ^ 2 := by
  intro ρ d0 ct a_comb b
  have hgn0 : gridNorm h (e 0) = 0 := by simp [he0, gridNorm_def, gridInner_def]
  have hbρ : b * ρ = (ρ ^ 3 * d0) / (1 + ρ) := by dsimp [b]; ring
  have hgn1 : convGWeight mesh α n (n - 1) = a_comb + 2 * (b * ρ) := by
    rw [convGWeight_def]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · dsimp [a_comb, b, ct, ρ, d0]; ring
    · omega
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · simp [hgn0, Finset.Icc_eq_empty_of_lt, hgn1]; ring
  · have hsp1 : (∑ k ∈ Finset.Icc 1 (n - 1), convGWeight mesh α n k * (gridNorm h (e k)) ^ 2) =
        (∑ k ∈ Finset.Icc 1 (n - 2), convGWeight mesh α n k * (gridNorm h (e k)) ^ 2) +
          convGWeight mesh α n (n - 1) * (gridNorm h (e (n - 1))) ^ 2 := by
      rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show n - 2 + 1 = n - 1 by omega]
    have hsp2 : ∀ g : ℕ → ℝ, (∑ k ∈ Finset.Icc 1 (n - 2), g k) =
        (∑ k ∈ Finset.Icc 1 (n - 3), g k) + g (n - 2) := fun g ↦ by
      rw [show n - 2 = (n - 3) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        show n - 3 + 1 = n - 2 by omega]
    have hgn2 : convGWeight mesh α n (n - 2) = ct 1 - ct 2 + 2 * (b * ρ) := by
      rw [convGWeight_def]
      split_ifs with h1 h2
      · omega
      · dsimp [b, ct, ρ, d0]; ring
      · omega
      · omega
    have hrest : (∑ k ∈ Finset.Icc 1 (n - 3), convGWeight mesh α n k * (gridNorm h (e k)) ^ 2) =
        ∑ k ∈ Finset.Icc 1 (n - 3), (ct (n - k - 1) - ct (n - k)) * (gridNorm h (e k)) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkn3⟩ := Finset.mem_Icc.mp hk
      have hif : 1 ≤ k ∧ k + 3 ≤ n := ⟨hk1, by omega⟩
      rw [convGWeight_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hif hnot]
    rw [hsp1, hsp2 (fun k ↦ convGWeight mesh α n k * (gridNorm h (e k)) ^ 2),
      hsp2 (fun k ↦ (ct (n - k - 1) - ct (n - k)) * (gridNorm h (e k)) ^ 2),
      show n - (n - 2) - 1 = 1 by omega, show n - (n - 2) = 2 by omega, hrest, hgn1, hgn2]
    ring

private lemma error_lhs_lower_bound {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 ≤ h) {e : ℕ → ZeroBoundaryGridVec M} (he0 : e 0 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ mesh.ratio j) :
    (splittingTheta α / 2 * kernelC mesh α n 0 + (1 / 2 : ℝ) * kernelCTilde mesh α n 0 +
        (1 / 2 : ℝ) * kernelCTilde mesh α n (n - 1)) * (gridNorm h (e n)) ^ 2 -
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1), convGWeight mesh α n k * (gridNorm h (e k)) ^ 2 ≤
    gridInner h
      ((splittingTheta α * kernelC mesh α n 0 +
          (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e n -
        ((mesh.ratio n ^ 2 / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e (n - 1) +
        kernelCTilde mesh α n 0 • e n -
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)) • e k)
      (e n) := by
  let ρ := mesh.ratio n
  let d0 := kernelD mesh α n 0
  let ct : ℕ → ℝ := kernelCTilde mesh α n
  let a := splittingTheta α * kernelC mesh α n 0 + (ρ / (1 + ρ)) * d0
  let b := (ρ ^ 2 / (1 + ρ)) * d0
  let a_comb := ct 0 - ct 1 + a
  have hρ_pos : 0 < ρ := mesh.ratio_pos hn2
  have ha_comb_pos : 0 < a_comb := by
    have hp := lead_prev_coeff_pos mesh hα0 hα1 hn2 hrat
    dsimp [a_comb, a, ct, ρ, d0]; linarith
  have hsplit_sum :
      (∑ k ∈ Finset.Icc 1 (n - 1), (ct (n - k - 1) - ct (n - k)) • e k) =
        (∑ k ∈ Finset.Icc 1 (n - 2), (ct (n - k - 1) - ct (n - k)) • e k) +
          (ct 0 - ct 1) • e (n - 1) := by
    have hn1_eq : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [hn1_eq, Finset.sum_Icc_succ_top (by omega)]
    rw [← hn1_eq, show n - (n - 1) - 1 = 0 by omega, show n - (n - 1) = 1 by omega]
  have hdecomp :
      gridInner h (a • backDiff e n - b • backDiff e (n - 1) + ct 0 • e n -
          ∑ k ∈ Finset.Icc 1 (n - 1), (ct (n - k - 1) - ct (n - k)) • e k) (e n) =
        (a + ct 0) * (gridNorm h (e n)) ^ 2 - a_comb * gridInner h (e (n - 1)) (e n) -
          b * gridInner h (backDiff e (n - 1)) (e n) -
          ∑ k ∈ Finset.Icc 1 (n - 2),
            (ct (n - k - 1) - ct (n - k)) * gridInner h (e k) (e n) := by
    rw [hsplit_sum, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
      gridInner_add_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
      gridInner_smul_left, gridInner_sum_left, backDiff_apply, gridInner_sub_left,
      ← gridNorm_sq hh (e n)]
    simp_rw [gridInner_smul_left]; dsimp only [a_comb]; ring
  have hcomb_bd : -a_comb * gridInner h (e (n - 1)) (e n) ≥
      -(a_comb / 2) * ((gridNorm h (e n)) ^ 2 + (gridNorm h (e (n - 1))) ^ 2) := by
    have hcs := (abs_le.mp (abs_gridInner_le_mul_gridNorm hh (e (n - 1)) (e n))).2
    have hsq := sq_nonneg (gridNorm h (e n) - gridNorm h (e (n - 1)))
    nlinarith [ha_comb_pos]
  have hlag_bd : -b * gridInner h (backDiff e (n - 1)) (e n) ≥
      -b * ((1 / (2 * ρ)) * (gridNorm h (e n)) ^ 2 +
        ρ * (gridNorm h (e (n - 1))) ^ 2 + ρ * (gridNorm h (e (n - 2))) ^ 2) := by
    rw [backDiff_apply, show n - 1 - 1 = n - 2 by omega, gridInner_sub_left]
    have h1 := (abs_le.mp (abs_gridInner_le_mul_gridNorm hh (e (n - 1)) (e n))).2
    have h2 := (abs_le.mp (abs_gridInner_le_mul_gridNorm hh (e (n - 2)) (e n))).1
    have hy1 := abs_young_div (a := gridNorm h (e (n - 1))) (b := gridNorm h (e n))
      (mul_pos two_pos hρ_pos)
    have hy2 := abs_young_div (a := gridNorm h (e (n - 2))) (b := gridNorm h (e n))
      (mul_pos two_pos hρ_pos)
    have hbd_in : gridInner h (e (n - 1)) (e n) - gridInner h (e (n - 2)) (e n) ≤
        (1 / (2 * ρ)) * (gridNorm h (e n)) ^ 2 +
          ρ * (gridNorm h (e (n - 1))) ^ 2 + ρ * (gridNorm h (e (n - 2))) ^ 2 := by
      have hr2 : (2 * ρ) / 2 = ρ := by ring
      have hsumr : 1 / (2 * (2 * ρ)) + 1 / (2 * (2 * ρ)) = 1 / (2 * ρ) := by
        field_simp [hρ_pos.ne']; ring
      rw [hr2] at hy1 hy2
      have h1a : gridInner h (e (n - 1)) (e n) ≤
          ρ * (gridNorm h (e (n - 1))) ^ 2 + 1 / (2 * (2 * ρ)) * (gridNorm h (e n)) ^ 2 :=
        h1.trans hy1
      have h2a : -gridInner h (e (n - 2)) (e n) ≤
          ρ * (gridNorm h (e (n - 2))) ^ 2 + 1 / (2 * (2 * ρ)) * (gridNorm h (e n)) ^ 2 := by
        linarith
      have h12 := add_le_add h1a h2a
      have hrw : ρ * (gridNorm h (e (n - 1))) ^ 2 + 1 / (2 * (2 * ρ)) * (gridNorm h (e n)) ^ 2 +
          (ρ * (gridNorm h (e (n - 2))) ^ 2 + 1 / (2 * (2 * ρ)) * (gridNorm h (e n)) ^ 2) =
          (1 / (2 * ρ)) * (gridNorm h (e n)) ^ 2 +
            ρ * (gridNorm h (e (n - 1))) ^ 2 + ρ * (gridNorm h (e (n - 2))) ^ 2 := by
        calc
          _ = (1 / (2 * (2 * ρ)) + 1 / (2 * (2 * ρ))) * (gridNorm h (e n)) ^ 2 +
                ρ * (gridNorm h (e (n - 1))) ^ 2 + ρ * (gridNorm h (e (n - 2))) ^ 2 := by ring
          _ = _ := by rw [hsumr]
      linarith [h12, hrw]
    have h1ρ : 0 < 1 + ρ := mesh.one_add_ratio_pos n
    have hd0_nn : 0 ≤ d0 := (kernelD_zero_pos mesh hα0 hα1 (by omega : 1 ≤ n)).le
    have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    linarith [mul_le_mul_of_nonneg_left hbd_in hb_nn]
  have hsum_bd : ∑ k ∈ Finset.Icc 1 (n - 2),
        (ct (n - k - 1) - ct (n - k)) * gridInner h (e k) (e n) ≤
      ∑ k ∈ Finset.Icc 1 (n - 2),
        ((ct (n - k - 1) - ct (n - k)) / 2) *
          ((gridNorm h (e n)) ^ 2 + (gridNorm h (e k)) ^ 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkn2⟩ := Finset.mem_Icc.mp hk
    have hmono : 0 ≤ ct (n - k - 1) - ct (n - k) := by
      have hJ := auxKernelJ_mono mesh hα0 hα1 hn2 hk1 (by omega) hrat
      rw [auxKernelJ_of_pos mesh α n (by omega), auxKernelJ_of_pos mesh α n (by omega)] at hJ
      linarith
    have hcs := (abs_le.mp (abs_gridInner_le_mul_gridNorm hh (e k) (e n))).2
    have hsq := sq_nonneg (gridNorm h (e n) - gridNorm h (e k))
    nlinarith
  have htele_sum : (∑ k ∈ Finset.Icc 1 (n - 2), (ct (n - k - 1) - ct (n - k))) =
      ct 1 - ct (n - 1) := by
    have ht := sum_Icc_rev_sub ct 1 (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at ht
    refine Eq.trans (Finset.sum_congr rfl fun k hk ↦ ?_) ht
    have hkn2 := (Finset.mem_Icc.mp hk).2; congr 2 <;> omega
  have hsum_expand : (∑ k ∈ Finset.Icc 1 (n - 2),
        ((ct (n - k - 1) - ct (n - k)) / 2) *
          ((gridNorm h (e n)) ^ 2 + (gridNorm h (e k)) ^ 2)) =
      ((ct 1 - ct (n - 1)) / 2) * (gridNorm h (e n)) ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 2),
          (ct (n - k - 1) - ct (n - k)) * (gridNorm h (e k)) ^ 2 := by
    have h1 : ∀ k ∈ Finset.Icc 1 (n - 2),
        ((ct (n - k - 1) - ct (n - k)) / 2) * ((gridNorm h (e n)) ^ 2 + (gridNorm h (e k)) ^ 2) =
          (ct (n - k - 1) - ct (n - k)) * ((gridNorm h (e n)) ^ 2 / 2) +
            (1 / 2 : ℝ) * ((ct (n - k - 1) - ct (n - k)) * (gridNorm h (e k)) ^ 2) := fun _ _ ↦ by
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      htele_sum]
    ring
  have hG_match := error_lhs_convG_match mesh α h he0 hn2
  have hbρ_div : b * (1 / (2 * ρ)) = (ρ / (1 + ρ)) * d0 / 2 := by
    dsimp [b]; field_simp [hρ_pos.ne']
  have hmain_en : (a + ct 0 - a_comb / 2 - b * (1 / (2 * ρ)) - (ct 1 - ct (n - 1)) / 2) *
      (gridNorm h (e n)) ^ 2 =
      (splittingTheta α / 2 * kernelC mesh α n 0 + (1 / 2 : ℝ) * ct 0 +
        (1 / 2 : ℝ) * ct (n - 1)) * (gridNorm h (e n)) ^ 2 := by
    rw [hbρ_div]; dsimp [a_comb, a]; ring
  linarith [hdecomp, hcomb_bd, hlag_bd, hsum_bd, hsum_expand, hG_match, hmain_en]

/-- Key recursive squared-$L^2_h$ error inequality for $2 \le n \le N$,
$\alpha \in (0, 1)$, and $\rho_j \ge 1$ ($2 \le j \le n$). -/
theorem error_recursive_inequality_eq_4_10 {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {α κ ε L h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ) (hε : 0 < ε) (hL : 0 ≤ L)
    (hh : 0 ≤ h) {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v)
    {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hrat : ∀ j, 2 ≤ j → j ≤ n → 1 ≤ mesh.ratio j) :
    let e : ℕ → ZeroBoundaryGridVec M := fun k ↦ U k - u k
    (kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2)) * (gridNorm h (e n)) ^ 2 ≤
      (9 / (4 * kernelCTilde mesh α n (n - 1) +
          (4 * kernelD mesh α n 1) / (mesh.ratio n * (1 + mesh.ratio n)))) *
        (gridNorm h (r n)) ^ 2 +
      ∑ k ∈ Finset.Icc 1 (n - 1), convGWeight mesh α n k * (gridNorm h (e k)) ^ 2 := by
  intro e
  obtain ⟨he0, _⟩ := error_scheme_eq_4_7 mesh hU0 hUeq hsol
  have h49 := error_inner_inequality_eq_4_9 mesh hκ hL hh hf hU0 hUeq hsol hn2 hnN
  have hlhs := error_lhs_lower_bound mesh hα0 hα1 hh (e := e) he0 hn2 hrat
  have hy1 := young_kappa_eps hκ hε (L := L) (x := gridNorm h (e n))
    (y := gridNorm h (compactLaplacianOp M h (e n)))
  let μ := kernelCTilde mesh α n (n - 1) +
    kernelD mesh α n 1 / (mesh.ratio n * (1 + mesh.ratio n))
  have hμ_pos : 0 < μ := by
    have hct_pos : 0 < kernelCTilde mesh α n (n - 1) :=
      kernelCTilde_pos mesh hα0 hα1 (n := n) (k := 1) (by omega) le_rfl (by omega)
    have hd1_pos : 0 < kernelD mesh α n 1 := by
      have hp := kernelD_pos mesh hα0 hα1 (n := n) (k := n - 1) (by omega) (by omega) (by omega)
      rwa [show n - (n - 1) = 1 by omega] at hp
    have hρ : 0 < mesh.ratio n := mesh.ratio_pos hn2
    have h1ρ : 0 < 1 + mesh.ratio n := mesh.one_add_ratio_pos n
    positivity
  have hy2 : gridInner h (compactAvgInvOp M (r n)) (e n) ≤
      (μ / 2) * (gridNorm h (e n)) ^ 2 +
        (1 / (2 * μ)) * (gridNorm h (compactAvgInvOp M (r n))) ^ 2 := by
    have hcs := (le_abs_self _).trans (abs_gridInner_le_mul_gridNorm hh
      (compactAvgInvOp M (r n)) (e n))
    have hya := abs_young_div (a := gridNorm h (e n))
      (b := gridNorm h (compactAvgInvOp M (r n))) hμ_pos
    nlinarith
  have hAr := mul_le_mul_of_nonneg_left (compactAvgInvOp_gridNorm_sq_le hh (r n))
    (show 0 ≤ 1 / (2 * μ) by positivity)
  have hct0 : kernelCTilde mesh α n 0 =
      (1 - splittingTheta α) * kernelC mesh α n 0 +
        kernelD mesh α n 1 / (mesh.ratio n * (1 + mesh.ratio n)) := by
    rw [kernelCTilde_def]
    simp only [show 0 < n by omega, ↓reduceIte, Nat.sub_zero, show n ≠ 1 by omega]
  have hfac : (1 / (2 * μ)) * ((9 / 4 : ℝ) * (gridNorm h (r n)) ^ 2) =
      (9 / (8 * μ)) * (gridNorm h (r n)) ^ 2 := by ring
  have hcoeff_eq : 2 * (splittingTheta α / 2 * kernelC mesh α n 0 + (1 / 2 : ℝ) *
        kernelCTilde mesh α n 0 + (1 / 2 : ℝ) * kernelCTilde mesh α n (n - 1) -
        ((κ * L ^ 2) / (4 * ε ^ 2) + μ / 2)) =
      kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2) := by
    rw [hct0]; dsimp only [μ]; ring
  have hden_eq : 2 * ((9 / (8 * μ)) * (gridNorm h (r n)) ^ 2) =
      (9 / (4 * kernelCTilde mesh α n (n - 1) +
        (4 * kernelD mesh α n 1) / (mesh.ratio n * (1 + mesh.ratio n)))) *
        (gridNorm h (r n)) ^ 2 := by
    dsimp only [μ]; field_simp [hμ_pos.ne']; ring
  have hrhs_bd : (κ * L ^ 2 / (4 * ε ^ 2) + μ / 2) * (gridNorm h (e n)) ^ 2 +
      (9 / (8 * μ)) * (gridNorm h (r n)) ^ 2 ≥
      gridInner h
        ((splittingTheta α * kernelC mesh α n 0 +
            (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e n -
          ((mesh.ratio n ^ 2 / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff e (n - 1) +
          kernelCTilde mesh α n 0 • e n -
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (kernelCTilde mesh α n (n - k - 1) - kernelCTilde mesh α n (n - k)) • e k)
        (e n) := by
    have h1 : κ * L * gridNorm h (e n) * gridNorm h (compactLaplacianOp M h (e n)) -
        κ * ε ^ 2 * (gridNorm h (compactLaplacianOp M h (e n))) ^ 2 +
        gridInner h (compactAvgInvOp M (r n)) (e n) ≤
        (κ * L ^ 2 / (4 * ε ^ 2) + μ / 2) * (gridNorm h (e n)) ^ 2 +
          (9 / (8 * μ)) * (gridNorm h (r n)) ^ 2 := by
      linarith [hy1, hy2, hAr, hfac]
    exact h49.trans h1
  have hdiff_le : (splittingTheta α / 2 * kernelC mesh α n 0 +
        (1 / 2 : ℝ) * kernelCTilde mesh α n 0 +
        (1 / 2 : ℝ) * kernelCTilde mesh α n (n - 1) -
        ((κ * L ^ 2) / (4 * ε ^ 2) + μ / 2)) * (gridNorm h (e n)) ^ 2 ≤
      (9 / (8 * μ)) * (gridNorm h (r n)) ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1),
          convGWeight mesh α n k * (gridNorm h (e k)) ^ 2 := by
    linarith [hlhs, hrhs_bd]
  have h2_le := mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_assoc, hcoeff_eq] at h2_le
  refine h2_le.trans_eq ?_
  rw [mul_add, hden_eq]
  ring

end ErrorInequalities

/-! ### 3. Repaired Discrete-Grönwall Convergence Theorem -/

section RepairedTheorem48

variable {N : ℕ} {T : ℝ}

/-- Strict positivity $c_0^{(n)} - \frac{\kappa L^2}{2\varepsilon^2} > 0$ for all $1 \le n \le N$
under the strict maximum step-size condition
$\tau_{\max} < \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$. -/
theorem kernelC_sub_kappa_pos (mesh : TemporalMesh N T) {α κ ε L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L)
    (hmax : mesh.maxStep < ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α))
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    0 < kernelC mesh α n 0 - (κ * L ^ 2) / (2 * ε ^ 2) := by
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set B : ℝ := (2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))
  have hB : 0 < B := by dsimp [B]; positivity
  have hsn_lt : mesh.step n < B ^ (1 / α) :=
    (mesh.step_le_maxStep hn1 hnN).trans_lt hmax
  have hrpow : mesh.step n ^ α < B := by
    have h := Real.rpow_lt_rpow (mesh.step_pos hn1).le hsn_lt hα0
    rwa [← Real.rpow_mul hB.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h
  have hc0 : kernelC mesh α n 0 = 1 / (mesh.step n ^ α * Real.Gamma (2 - α)) :=
    kernelC_zero_apply mesh hn1 hα1
  have hstep_pos : 0 < mesh.step n ^ α := Real.rpow_pos_of_pos (mesh.step_pos hn1) α
  have hgt : (κ * L ^ 2) / (2 * ε ^ 2) < kernelC mesh α n 0 := by
    rw [hc0, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : κ * L ^ 2 * Real.Gamma (2 - α) * mesh.step n ^ α < 2 * ε ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hrpow (by positivity : 0 < κ * L ^ 2 * Real.Gamma (2 - α))
      dsimp [B] at h1
      rwa [mul_div_cancel₀ _ (by positivity)] at h1
    linarith
  linarith

/-- Repaired summed discrete-Grönwall convergence constant $C_{1,\mathrm{rep}}$ satisfying
$\|e^n\| \le C_{1,\mathrm{rep}} C \sqrt{b - a}(\tau_1^{2-\alpha} + \tau_{\max}^{3-\alpha} + h^4)$
for every $1 \le n \le N$. -/
noncomputable def repairedConvC1 (mesh : TemporalMesh N T) (α κ ε L : ℝ) : ℝ :=
  Real.sqrt
      (9 / (4 * kernelC mesh α 1 0 * (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2))) +
        ∑ j ∈ Finset.Icc 2 N,
          9 / ((kernelC mesh α j 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
            (4 * kernelCTilde mesh α j (j - 1) +
              (4 * kernelD mesh α j 1) / (mesh.ratio j * (1 + mesh.ratio j))))) *
    Real.exp
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (N - 1),
        if hk : k + 1 ≤ N then
          (Finset.Icc (k + 1) N).sup' (Finset.nonempty_Icc.mpr hk)
            (fun m ↦ convGWeight mesh α m k /
              (kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2)))
        else 0)

/-- Definitional unfolding of `repairedConvC1`. -/
theorem repairedConvC1_def (mesh : TemporalMesh N T) (α κ ε L : ℝ) :
    repairedConvC1 mesh α κ ε L =
      Real.sqrt
          (9 / (4 * kernelC mesh α 1 0 * (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2))) +
            ∑ j ∈ Finset.Icc 2 N,
              9 / ((kernelC mesh α j 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
                (4 * kernelCTilde mesh α j (j - 1) +
                  (4 * kernelD mesh α j 1) / (mesh.ratio j * (1 + mesh.ratio j))))) *
        Real.exp
          ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (N - 1),
            if hk : k + 1 ≤ N then
              (Finset.Icc (k + 1) N).sup' (Finset.nonempty_Icc.mpr hk)
                (fun m ↦ convGWeight mesh α m k /
                  (kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2)))
            else 0) := by
  rfl

private noncomputable def forcingPref (mesh : TemporalMesh N T) (α κ ε L : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then
    9 / (4 * kernelC mesh α 1 0 * (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2)))
  else
    9 / ((kernelC mesh α j 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
      (4 * kernelCTilde mesh α j (j - 1) +
        (4 * kernelD mesh α j 1) / (mesh.ratio j * (1 + mesh.ratio j))))

private noncomputable def supGWeight (mesh : TemporalMesh N T) (α κ ε L : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if hk : k + 1 ≤ N then
    (Finset.Icc (k + 1) N).sup' (Finset.nonempty_Icc.mpr hk)
      (fun m ↦ convGWeight mesh α m k / (kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2)))
  else 0

private lemma forcingPref_nonneg (mesh : TemporalMesh N T) {α κ ε L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L)
    (hmax : mesh.maxStep < ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α))
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    0 ≤ forcingPref mesh α κ ε L j := by
  have hden := kernelC_sub_kappa_pos mesh hα0 hα1 hκ hε hL hmax hj1 hjN
  dsimp [forcingPref]
  split_ifs with hj
  · subst hj
    have hc0 := kernelC_zero_pos mesh hα1 le_rfl
    exact div_nonneg (by norm_num) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc0) hden).le
  · have hj2 : 2 ≤ j := by omega
    have hct := kernelCTilde_pos mesh hα0 hα1 (n := j) (k := 1) (by omega) le_rfl (by omega)
    have hd1 : 0 < kernelD mesh α j 1 := by
      have hp := kernelD_pos mesh hα0 hα1 (n := j) (k := j - 1) (by omega) (by omega) (by omega)
      rwa [show j - (j - 1) = 1 by omega] at hp
    have hρ : 0 < mesh.ratio j := mesh.ratio_pos hj2
    have h1ρ : 0 < 1 + mesh.ratio j := mesh.one_add_ratio_pos j
    have hsec : 0 < 4 * kernelCTilde mesh α j (j - 1) +
        (4 * kernelD mesh α j 1) / (mesh.ratio j * (1 + mesh.ratio j)) := by positivity
    exact div_nonneg (by norm_num) (mul_pos hden hsec).le

private lemma supGWeight_nonneg (mesh : TemporalMesh N T) {α κ ε L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L)
    (hmax : mesh.maxStep < ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α))
    (hrat : ∀ j, 2 ≤ j → j ≤ N → 1 ≤ mesh.ratio j) (k : ℕ) :
    0 ≤ supGWeight mesh α κ ε L k := by
  dsimp [supGWeight]
  split_ifs with hk0 hkN
  · exact le_rfl
  · have hk1_mem : k + 1 ∈ Finset.Icc (k + 1) N := Finset.mem_Icc.mpr ⟨le_rfl, hkN⟩
    refine le_trans ?_ (Finset.le_sup' _ hk1_mem)
    have hden := kernelC_sub_kappa_pos mesh hα0 hα1 hκ hε hL hmax (by omega) hkN
    have hG := convGWeight_nonneg mesh hα0 hα1 (by omega : 2 ≤ k + 1)
      (fun j hj2 hjk ↦ hrat j hj2 (by omega)) k
    exact div_nonneg hG hden.le
  · exact le_rfl

private lemma error_gronwall_sq_le {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {α κ ε L h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L)
    (hh : 0 ≤ h) {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (hmax : mesh.maxStep < ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α))
    (hrat : ∀ j, 2 ≤ j → j ≤ N → 1 ≤ mesh.ratio j)
    {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let e : ℕ → ZeroBoundaryGridVec M := fun k ↦ U k - u k
    (gridNorm h (e n)) ^ 2 ≤
      (∑ j ∈ Finset.Icc 1 n, forcingPref mesh α κ ε L j * (gridNorm h (r j)) ^ 2) *
        Real.exp (∑ k ∈ Finset.Icc 1 (N - 1), supGWeight mesh α κ ε L k) := by
  intro e
  let φ : ℕ → ℝ := fun k ↦ (gridNorm h (e k)) ^ 2
  let y_s : ℕ → ℝ := fun k ↦ forcingPref mesh α κ ε L (k + 1) * (gridNorm h (r (k + 1))) ^ 2
  let g : ℕ → ℝ := supGWeight mesh α κ ε L
  have he0 : e 0 = 0 := (error_scheme_eq_4_7 mesh hU0 hUeq hsol).1
  have hφ0 : φ 0 = 0 := by
    have he0_zero : U 0 - u 0 = 0 := he0
    dsimp [φ, e]; rw [he0_zero]; simp [gridNorm_def, gridInner_def]
  have hy_nn : ∀ k < n, 0 ≤ y_s k := fun k hk ↦ mul_nonneg
    (forcingPref_nonneg mesh hα0 hα1 hκ hε hL hmax (by omega) (by omega)) (sq_nonneg _)
  have hg_nn_all : ∀ k, 0 ≤ g k :=
    supGWeight_nonneg mesh hα0 hα1 hκ hε hL hmax hrat
  have hstep : ∀ m, 1 ≤ m → m ≤ n →
      φ m ≤ 0 + (∑ k ∈ Finset.range m, y_s k) + ∑ k ∈ Finset.range m, g k * φ k := by
    intro m hm1 hmn
    have hmN : m ≤ N := hmn.trans hnN
    have hden := kernelC_sub_kappa_pos mesh hα0 hα1 hκ hε hL hmax hm1 hmN
    have hstep_m : φ m ≤ forcingPref mesh α κ ε L m * (gridNorm h (r m)) ^ 2 +
        ∑ k ∈ Finset.Icc 1 (m - 1),
          (convGWeight mesh α m k / (kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2))) *
            φ k := by
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · have h1 := error_step_one_bound mesh hα1 hκ.le hε hL.le hh hf hU0 hUeq hsol
        rw [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
        have hdiv := (le_div_iff₀' hden).mpr h1
        refine hdiv.trans_eq ?_
        have hc0 : kernelC mesh α 1 0 ≠ 0 := (kernelC_zero_pos mesh hα1 le_rfl).ne'
        have hp1 : forcingPref mesh α κ ε L 1 =
            9 / (4 * kernelC mesh α 1 0 * (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2))) := by
          simp [forcingPref]
        rw [hp1]; field_simp [hc0, hden.ne']
      · have hm_eq := error_recursive_inequality_eq_4_10 mesh hα0 hα1 hκ.le hε hL.le hh hf
          hU0 hUeq hsol hm2 hmN (fun j hj2 hjm ↦ hrat j hj2 (hjm.trans hmN))
        have hdiv := (le_div_iff₀' hden).mpr hm_eq
        refine hdiv.trans_eq ?_
        rw [add_div, Finset.sum_div]
        congr 1
        · have hct : 0 < kernelCTilde mesh α m (m - 1) :=
            kernelCTilde_pos mesh hα0 hα1 (by omega) le_rfl (by omega)
          have hd1 : 0 < kernelD mesh α m 1 := by
            have hp := kernelD_pos mesh hα0 hα1 (n := m) (k := m - 1)
              (by omega) (by omega) (by omega)
            rwa [show m - (m - 1) = 1 by omega] at hp
          have hρ : 0 < mesh.ratio m := mesh.ratio_pos hm2
          have h1ρ : 0 < 1 + mesh.ratio m := mesh.one_add_ratio_pos m
          have hsec : 4 * kernelCTilde mesh α m (m - 1) +
              (4 * kernelD mesh α m 1) / (mesh.ratio m * (1 + mesh.ratio m)) ≠ 0 := by
            positivity
          have hpm : forcingPref mesh α κ ε L m =
              9 / ((kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
                (4 * kernelCTilde mesh α m (m - 1) +
                  (4 * kernelD mesh α m 1) / (mesh.ratio m * (1 + mesh.ratio m)))) := by
            simp [forcingPref, show m ≠ 1 by omega]
          rw [hpm]; field_simp [hden.ne', hsec]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hy_sum : forcingPref mesh α κ ε L m * (gridNorm h (r m)) ^ 2 ≤
        ∑ k ∈ Finset.range m, y_s k := by
      have hre : (∑ k ∈ Finset.range m, y_s k) =
          (∑ k ∈ Finset.range (m - 1), y_s k) + y_s (m - 1) := by
        rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel hm1]
      have hy_m : y_s (m - 1) = forcingPref mesh α κ ε L m * (gridNorm h (r m)) ^ 2 := by
        dsimp [y_s]; rw [Nat.sub_add_cancel hm1]
      have hnn : 0 ≤ ∑ k ∈ Finset.range (m - 1), y_s k := Finset.sum_nonneg fun k hk ↦
        hy_nn k (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
      linarith
    have hg_sum : (∑ k ∈ Finset.Icc 1 (m - 1),
          (convGWeight mesh α m k / (kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2))) * φ k) ≤
        ∑ k ∈ Finset.range m, g k * φ k := by
      have hr : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), hφ0, mul_zero, zero_add]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk1, hkm1⟩ := Finset.mem_Icc.mp hk
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hkmN : k + 1 ≤ N := by omega
      have hg_eq : g k = (Finset.Icc (k + 1) N).sup' (Finset.nonempty_Icc.mpr hkmN)
          (fun j ↦ convGWeight mesh α j k /
            (kernelC mesh α j 0 - (κ * L ^ 2) / (2 * ε ^ 2))) := by
        dsimp [g, supGWeight]
        split_ifs <;> first | omega | rfl
      rw [hg_eq]
      exact Finset.le_sup' (fun j ↦
          convGWeight mesh α j k / (kernelC mesh α j 0 - (κ * L ^ 2) / (2 * ε ^ 2)))
        (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)
    linarith
  have hgr := modified_discrete_gronwall_of_le le_rfl hy_nn (fun k _ ↦ hg_nn_all k)
    (by linarith [hφ0]) hstep
  have hy_re : (∑ k ∈ Finset.range n, y_s k) =
      ∑ j ∈ Finset.Icc 1 n, forcingPref mesh α κ ε L j * (gridNorm h (r j)) ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun _ _ ↦ rfl)
  have hg_sub : (∑ k ∈ Finset.range n, g k) ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), g k := by
    have hr : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), show g 0 = 0 by simp [g, supGWeight], zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le_sub_right hnN 1)) fun k _ _ ↦ hg_nn_all k
  rw [zero_add, hy_re] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg_sub)
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (forcingPref_nonneg mesh hα0 hα1 hκ hε hL hmax
      (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hnN)) (sq_nonneg _)))

/-- Repaired summed discrete-Grönwall convergence estimate for the TFCH scheme under strict
step-size threshold
$\tau_{\max} < \bigl(\frac{2\varepsilon^2}{\kappa L^2 \Gamma(2-\alpha)}\bigr)^{1/\alpha}$
and $\rho_j \ge 1$ ($2 \le j \le N$). -/
theorem tfch_convergence_from_eq_4_10 {N M : ℕ} {T a b C : ℝ}
    (mesh : TemporalMesh N T) {α κ ε L h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L)
    (hh : 0 ≤ h) (hab : a ≤ b) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (hmax : mesh.maxStep < ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α))
    (hrat : ∀ j, 2 ≤ j → j ≤ N → 1 ≤ mesh.ratio j)
    {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v)
    (hres : ∀ n, 1 ≤ n → n ≤ N →
      (gridNorm h (r n)) ^ 2 ≤
        (b - a) * C ^ 2 *
          (if n = 1 then (mesh.step 1 ^ (2 - α) + h ^ 4) ^ 2
           else (mesh.maxStep ^ (3 - α) + h ^ 4) ^ 2)) :
    let e : ℕ → ZeroBoundaryGridVec M := fun n ↦ U n - u n
    ∀ n, 1 ≤ n → n ≤ N →
      gridNorm h (e n) ≤
        repairedConvC1 mesh α κ ε L * C * Real.sqrt (b - a) *
          (mesh.step 1 ^ (2 - α) + mesh.maxStep ^ (3 - α) + h ^ 4) := by
  intro e n hn1 hnN
  let R : ℝ := mesh.step 1 ^ (2 - α) + mesh.maxStep ^ (3 - α) + h ^ 4
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ mesh.step 1 ^ (2 - α) := Real.rpow_nonneg (mesh.step_pos le_rfl).le _
    have h2 : 0 ≤ mesh.maxStep ^ (3 - α) := Real.rpow_nonneg mesh.maxStep_pos.le _
    dsimp [R]; positivity
  have hres_R : ∀ j, 1 ≤ j → j ≤ N → (gridNorm h (r j)) ^ 2 ≤ (b - a) * C ^ 2 * R ^ 2 := by
    intro j hj1 hjN
    refine (hres j hj1 hjN).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg C)))
    have h1 : 0 ≤ mesh.step 1 ^ (2 - α) := Real.rpow_nonneg (mesh.step_pos le_rfl).le _
    have h2 : 0 ≤ mesh.maxStep ^ (3 - α) := Real.rpow_nonneg mesh.maxStep_pos.le _
    split_ifs
    · exact pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith) 2
    · exact pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith) 2
  have hgr := error_gronwall_sq_le mesh hα0 hα1 hκ hε hL hh hf hmax hrat hU0 hUeq hsol hn1 hnN
  have hsum_y : (∑ j ∈ Finset.Icc 1 n, forcingPref mesh α κ ε L j * (gridNorm h (r j)) ^ 2) ≤
      (∑ j ∈ Finset.Icc 1 N, forcingPref mesh α κ ε L j) * ((b - a) * C ^ 2 * R ^ 2) := by
    have hle1 : (∑ j ∈ Finset.Icc 1 n, forcingPref mesh α κ ε L j * (gridNorm h (r j)) ^ 2) ≤
        ∑ j ∈ Finset.Icc 1 n, forcingPref mesh α κ ε L j * ((b - a) * C ^ 2 * R ^ 2) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (hres_R j (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hnN))
        (forcingPref_nonneg mesh hα0 hα1 hκ hε hL hmax (Finset.mem_Icc.mp hj).1
          ((Finset.mem_Icc.mp hj).2.trans hnN))
    have hle2 : (∑ j ∈ Finset.Icc 1 n, forcingPref mesh α κ ε L j) ≤
        ∑ j ∈ Finset.Icc 1 N, forcingPref mesh α κ ε L j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN) fun j hj _ ↦
        forcingPref_nonneg mesh hα0 hα1 hκ hε hL hmax (Finset.mem_Icc.mp hj).1
          (Finset.mem_Icc.mp hj).2
    rw [← Finset.sum_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (by positivity))
  have hpref_split : (∑ j ∈ Finset.Icc 1 N, forcingPref mesh α κ ε L j) =
      forcingPref mesh α κ ε L 1 + ∑ j ∈ Finset.Icc 2 N, forcingPref mesh α κ ε L j := by
    have hI : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; have := mesh.pos_N; omega
    rw [hI, Finset.sum_insert (by simp)]
  have hpref_eq : forcingPref mesh α κ ε L 1 + ∑ j ∈ Finset.Icc 2 N, forcingPref mesh α κ ε L j =
      9 / (4 * kernelC mesh α 1 0 * (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2))) +
        ∑ j ∈ Finset.Icc 2 N,
          9 / ((kernelC mesh α j 0 - (κ * L ^ 2) / (2 * ε ^ 2)) *
            (4 * kernelCTilde mesh α j (j - 1) +
              (4 * kernelD mesh α j 1) / (mesh.ratio j * (1 + mesh.ratio j)))) := by
    have hp1 : forcingPref mesh α κ ε L 1 =
        9 / (4 * kernelC mesh α 1 0 * (kernelC mesh α 1 0 - (κ * L ^ 2) / (2 * ε ^ 2))) := by
      simp [forcingPref]
    rw [hp1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 := (Finset.mem_Icc.mp hj).1
    dsimp [forcingPref]; rw [ite_eq_right_iff.mpr (fun h1 ↦ by omega)]
  have hg_eq : (∑ k ∈ Finset.Icc 1 (N - 1), supGWeight mesh α κ ε L k) =
      ∑ k ∈ Finset.Icc 1 (N - 1),
        if hk : k + 1 ≤ N then
          (Finset.Icc (k + 1) N).sup' (Finset.nonempty_Icc.mpr hk)
            (fun m ↦ convGWeight mesh α m k /
              (kernelC mesh α m 0 - (κ * L ^ 2) / (2 * ε ^ 2)))
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    dsimp [supGWeight]; rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega)]
  set P : ℝ := ∑ j ∈ Finset.Icc 1 N, forcingPref mesh α κ ε L j
  set G : ℝ := ∑ k ∈ Finset.Icc 1 (N - 1), supGWeight mesh α κ ε L k
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun j hj ↦ forcingPref_nonneg mesh hα0 hα1 hκ hε hL hmax
    (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hC1_eq : repairedConvC1 mesh α κ ε L = Real.sqrt P * Real.exp ((1 / 2 : ℝ) * G) := by
    rw [repairedConvC1_def, ← hpref_eq, ← hg_eq, ← hpref_split]
  have hsq_le : (gridNorm h (e n)) ^ 2 ≤
      (repairedConvC1 mesh α κ ε L * C * Real.sqrt (b - a) * R) ^ 2 := by
    have h1 := hgr.trans (mul_le_mul_of_nonneg_right hsum_y (Real.exp_nonneg _))
    refine h1.trans_eq ?_
    rw [hC1_eq]
    have hexp_sq : Real.exp ((1 / 2 : ℝ) * G) ^ 2 = Real.exp G := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) * G + (1 / 2 : ℝ) * G = G by ring]
    change P * ((b - a) * C ^ 2 * R ^ 2) * Real.exp G =
      (Real.sqrt P * Real.exp ((1 / 2 : ℝ) * G) * C * Real.sqrt (b - a) * R) ^ 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP_nn,
      Real.sq_sqrt (sub_nonneg.mpr hab), hexp_sq]
    ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (mul_nonneg
    (by rw [repairedConvC1_def]; positivity) hC) (Real.sqrt_nonneg _)) hR_nn)

/-- Summed discrete-Grönwall convergence estimate specialized to the cubic nonuniform temporal
mesh `cubicTemporalMesh hN hT` ($N \ge 1, T > 0$): using $\tau_1 \le \tau_{\max}^4 / T^3$ yields
pure $(3 - \alpha)$-order temporal convergence with explicit
$\tau_{\max}^{5 - 3\alpha} T^{3\alpha - 6}$ prefactor bounding $\tau_1^{2 - \alpha}$. -/
theorem tfch_cubic_mesh_convergence_from_eq_4_10 {N M : ℕ} (hN : 0 < N) {T a b C : ℝ}
    (hT : 0 < T) {α κ ε L h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hL : 0 < L)
    (hh : 0 ≤ h) (hab : a ≤ b) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (hmax : (cubicTemporalMesh hN hT).maxStep <
      ((2 * ε ^ 2) / (κ * L ^ 2 * Real.Gamma (2 - α))) ^ (1 / α))
    {uInit : ZeroBoundaryGridVec M} {U V u v r : ℕ → ZeroBoundaryGridVec M}
    (hU0 : U 0 = uInit)
    (hUeq : ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 (cubicTemporalMesh hN hT) α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h (V n) + r n ∧
      compactAvgOp M (V n) = -secondDiffOp M h (U n))
    (hsol : IsReactionTFCHSchemeSolution (cubicTemporalMesh hN hT) α κ ε h f uInit u v)
    (hres : ∀ n, 1 ≤ n → n ≤ N →
      (gridNorm h (r n)) ^ 2 ≤
        (b - a) * C ^ 2 *
          (if n = 1 then ((cubicTemporalMesh hN hT).step 1 ^ (2 - α) + h ^ 4) ^ 2
           else ((cubicTemporalMesh hN hT).maxStep ^ (3 - α) + h ^ 4) ^ 2)) :
    let mesh := cubicTemporalMesh hN hT
    let e : ℕ → ZeroBoundaryGridVec M := fun n ↦ U n - u n
    ∀ n, 1 ≤ n → n ≤ N →
      gridNorm h (e n) ≤
        repairedConvC1 mesh α κ ε L * C * Real.sqrt (b - a) *
          ((1 + mesh.maxStep ^ (5 - 3 * α) / T ^ (6 - 3 * α)) *
            mesh.maxStep ^ (3 - α) + h ^ 4) := by
  intro mesh e n hn1 hnN
  have hrat : ∀ j, 2 ≤ j → j ≤ N → 1 ≤ mesh.ratio j := fun j hj _ ↦
    (cubicTemporalMesh_ratio_bounds hN hT hj hα0 hα1).1.le
  have hbase := tfch_convergence_from_eq_4_10 mesh hα0 hα1 hκ hε hL hh hab hC hf hmax hrat
    hU0 hUeq hsol hres n hn1 hnN
  have hstep1 := (cubicTemporalMesh_step_one_le_maxStep_pow hN hT).1
  have hpow1 : mesh.step 1 ^ (2 - α) ≤
      (mesh.maxStep ^ 4 / T ^ 3) ^ (2 - α) :=
    Real.rpow_le_rpow (mesh.step_pos le_rfl).le hstep1 (by linarith)
  have hm_pos : 0 < mesh.maxStep := mesh.maxStep_pos
  have hpow_eq : (mesh.maxStep ^ 4 / T ^ 3) ^ (2 - α) =
      (mesh.maxStep ^ (5 - 3 * α) / T ^ (6 - 3 * α)) * mesh.maxStep ^ (3 - α) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast mesh.maxStep 4, ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_natCast T 3, ← Real.rpow_mul hT.le,
      show ((4 : ℕ) : ℝ) * (2 - α) = (5 - 3 * α) + (3 - α) by push_cast; ring,
      show ((3 : ℕ) : ℝ) * (2 - α) = 6 - 3 * α by push_cast; ring,
      Real.rpow_add hm_pos]
    ring
  have hpre_nn : 0 ≤ repairedConvC1 mesh α κ ε L * C * Real.sqrt (b - a) :=
    mul_nonneg (mul_nonneg (by rw [repairedConvC1_def]; positivity) hC) (Real.sqrt_nonneg _)
  exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith [hpow1.trans_eq hpow_eq]) hpre_nn)

end RepairedTheorem48

end Papers.arxiv_2508_17178
