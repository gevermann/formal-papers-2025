module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Anning Yang, Chenyi Huang,
   Xinrong Li, Wanquan Liu, "Enhancing Unsupervised Feature Selection via Double Sparsity
   Constrained Optimization", arXiv:2501.00726 (v1), https://arxiv.org/abs/2501.00726v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Papers.arxiv_2501_00726.Defs

/-!
# Alternating Minimization Subproblems and Closed-Form Hard Thresholding

Proximal subproblem objectives, completing-the-square proximal center reductions, closed-form
entrywise and row-wise hard thresholding operators, and the proximal alternating minimization
iteration (Algorithm 1) for *Enhancing Unsupervised Feature Selection via Double Sparsity
Constrained Optimization* (`arXiv:2501.00726v1`).

## Main declarations
- `Papers.arxiv_2501_00726.subproblemXObj`, `subproblemYObj`, `subproblemZObj`: proximal
  subproblem objectives `\eqref{sub-x}`, `\eqref{sub-y}`, and `\eqref{sub-z}` in Algorithm 1.
- `Papers.arxiv_2501_00726.proxCenterY`, `proxCenterZ`: proximal centers $W^{k+1}$ and $V^{k+1}$
  and completing-the-square equivalences `subproblemYObj_eq_sq_dist_proxCenterY`,
  `subproblemZObj_eq_sq_dist_proxCenterZ`.
- `Papers.arxiv_2501_00726.entryHardThreshold`: entrywise $\ell_0$ hard-thresholding operator
  `\eqref{yk}`, feasibility `entryHardThreshold_mem_entrySparseSet`, and global optimality
  `entryHardThreshold_proxCenterY_isMinOn`.
- `Papers.arxiv_2501_00726.not_mem_entrySparseSet_of_ge_threshold_tie`: explicit tie-breaking
  counterexample showing that keeping all entries with $|W_{ij}| \ge t_s$ violates $\|Y\|_0 \le s$.
- `Papers.arxiv_2501_00726.entryHardThreshold_eq_of_ge_threshold_card_eq`: tie-free exactness
  of `entryHardThreshold` when $|\{(i, j) \mid t \le |W_{ij}|\}| = \min(s, dm)$.
- `Papers.arxiv_2501_00726.rowHardThreshold`: row-wise $\ell_{2,0}$ hard-thresholding operator
  `\eqref{zk}`, feasibility `rowHardThreshold_mem_rowSparseSet`, global optimality
  `rowHardThreshold_proxCenterZ_isMinOn`, and tie-free exactness
  `rowHardThreshold_eq_of_ge_threshold_card_eq`.
- `Papers.arxiv_2501_00726.IsDscofsAmaSeq`, `exists_isDscofsAmaSeq`,
  `isDscofsAmaSeq_yz_order_invariant`: Algorithm 1 sequence predicate, existence
  under $m \le d$ and $\tau_2, \tau_3 \ge 0$, and $Y/Z$ update order invariance (Remark 1).

## Source correspondence
- Section 3.2 (`PR.tex:269-300`): Algorithm 1, subproblems `\eqref{sub-x}`,
  `\eqref{sub-y}`, and `\eqref{sub-z}`.
- Section 3.2.2 (`PR.tex:382-400`): proximal center $W^{k+1}$ and entrywise hard thresholding
  `\eqref{yk}`.
- Section 3.2.3 (`PR.tex:402-420`): proximal center $V^{k+1}$ and row-wise hard thresholding
  `\eqref{zk}`.
- Remark 1 (`PR.tex:422-424`): order invariance of updating $Y^{k+1}$ and $Z^{k+1}$ in
  Algorithm 1.
-/

public section

namespace Papers.arxiv_2501_00726

open scoped Matrix Matrix.Norms.Frobenius

section SubproblemObjectives

variable {d m n : ℕ}

/-- Proximal subproblem objective (`\eqref{sub-x}`, `PR.tex:278`) for updating $X^{k+1}$ on the
Stiefel manifold $\mathcal{M}$:
$f(X, Y^k, Z^k) + \tau_1 \|X - X^k\|_{\mathrm{F}}^2$. -/
noncomputable def subproblemXObj (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  dscofsPenaltyObj A μ₁ μ₂ X Y_cur Z_cur + τ₁ * ‖X - X_cur‖ ^ 2

/-- Definitional unfolding of `subproblemXObj`. -/
theorem subproblemXObj_def (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur X : Matrix (Fin d) (Fin m) ℝ) :
    subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X =
      dscofsPenaltyObj A μ₁ μ₂ X Y_cur Z_cur + τ₁ * ‖X - X_cur‖ ^ 2 := by
  unfold subproblemXObj; rfl

/-- Evaluating `subproblemXObj` at the current iterate `X_cur` recovers `dscofsPenaltyObj`. -/
@[simp]
theorem subproblemXObj_self (A : Matrix (Fin d) (Fin n) ℝ) (μ₁ μ₂ τ₁ : ℝ)
    (X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur X_cur =
      dscofsPenaltyObj A μ₁ μ₂ X_cur Y_cur Z_cur := by
  simp [subproblemXObj]

/-- Proximal subproblem objective (`\eqref{sub-y}`, `PR.tex:285`) for updating $Y^{k+1}$ on
$\mathcal{S}$: $\|X^{k+1} - Y\|_{\mathrm{F}}^2 + \tau_2 \|Y - Y^k\|_{\mathrm{F}}^2$. -/
noncomputable def subproblemYObj (τ₂ : ℝ) (X_next Y_cur Y : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ‖X_next - Y‖ ^ 2 + τ₂ * ‖Y - Y_cur‖ ^ 2

/-- Definitional unfolding of `subproblemYObj`. -/
theorem subproblemYObj_def (τ₂ : ℝ) (X_next Y_cur Y : Matrix (Fin d) (Fin m) ℝ) :
    subproblemYObj τ₂ X_next Y_cur Y = ‖X_next - Y‖ ^ 2 + τ₂ * ‖Y - Y_cur‖ ^ 2 := by
  unfold subproblemYObj; rfl

/-- Evaluating `subproblemYObj` at `Y_cur` yields $\|X^{k+1} - Y^k\|_{\mathrm{F}}^2$. -/
@[simp]
theorem subproblemYObj_self (τ₂ : ℝ) (X_next Y_cur : Matrix (Fin d) (Fin m) ℝ) :
    subproblemYObj τ₂ X_next Y_cur Y_cur = ‖X_next - Y_cur‖ ^ 2 := by
  simp [subproblemYObj]

/-- Proximal subproblem objective (`\eqref{sub-z}`, `PR.tex:292`) for updating $Z^{k+1}$ on
$\mathcal{R}$: $\|X^{k+1} - Z\|_{\mathrm{F}}^2 + \tau_3 \|Z - Z^k\|_{\mathrm{F}}^2$. -/
noncomputable def subproblemZObj (τ₃ : ℝ) (X_next Z_cur Z : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ‖X_next - Z‖ ^ 2 + τ₃ * ‖Z - Z_cur‖ ^ 2

/-- Definitional unfolding of `subproblemZObj`. -/
theorem subproblemZObj_def (τ₃ : ℝ) (X_next Z_cur Z : Matrix (Fin d) (Fin m) ℝ) :
    subproblemZObj τ₃ X_next Z_cur Z = ‖X_next - Z‖ ^ 2 + τ₃ * ‖Z - Z_cur‖ ^ 2 := by
  unfold subproblemZObj; rfl

/-- Evaluating `subproblemZObj` at `Z_cur` yields $\|X^{k+1} - Z^k\|_{\mathrm{F}}^2$. -/
@[simp]
theorem subproblemZObj_self (τ₃ : ℝ) (X_next Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    subproblemZObj τ₃ X_next Z_cur Z_cur = ‖X_next - Z_cur‖ ^ 2 := by
  simp [subproblemZObj]

/-- Proximal center $W^{k+1} = \frac{X^{k+1} + \tau_2 Y^k}{1 + \tau_2}$ (`PR.tex:390`) for the
$Y$-subproblem. -/
noncomputable def proxCenterY (τ₂ : ℝ) (X_next Y_cur : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  (1 / (1 + τ₂)) • (X_next + τ₂ • Y_cur)

/-- Definitional unfolding of `proxCenterY`. -/
theorem proxCenterY_def (τ₂ : ℝ) (X_next Y_cur : Matrix (Fin d) (Fin m) ℝ) :
    proxCenterY τ₂ X_next Y_cur = (1 / (1 + τ₂)) • (X_next + τ₂ • Y_cur) := by
  unfold proxCenterY; rfl

/-- Proximal center $V^{k+1} = \frac{X^{k+1} + \tau_3 Z^k}{1 + \tau_3}$ (`PR.tex:410`) for the
$Z$-subproblem. -/
noncomputable def proxCenterZ (τ₃ : ℝ) (X_next Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  (1 / (1 + τ₃)) • (X_next + τ₃ • Z_cur)

/-- Definitional unfolding of `proxCenterZ`. -/
theorem proxCenterZ_def (τ₃ : ℝ) (X_next Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    proxCenterZ τ₃ X_next Z_cur = (1 / (1 + τ₃)) • (X_next + τ₃ • Z_cur) := by
  unfold proxCenterZ; rfl

/-- Completing-the-square reformulation (`PR.tex:384-389`) for the $Y$-subproblem: for
$\tau_2 \ne -1$,
$\|X^{k+1} - Y\|_{\mathrm{F}}^2 + \tau_2 \|Y - Y^k\|_{\mathrm{F}}^2 =
$(1 + \tau_2)\|Y - W^{k+1}\|_{\mathrm{F}}^2 +
\frac{\tau_2}{1 + \tau_2}\|X^{k+1} - Y^k\|_{\mathrm{F}}^2$. -/
theorem subproblemYObj_eq_sq_dist_proxCenterY {τ₂ : ℝ} (hτ₂ : τ₂ ≠ -1)
    (X_next Y_cur Y : Matrix (Fin d) (Fin m) ℝ) :
    subproblemYObj τ₂ X_next Y_cur Y =
      (1 + τ₂) * ‖Y - proxCenterY τ₂ X_next Y_cur‖ ^ 2 +
        (τ₂ / (1 + τ₂)) * ‖X_next - Y_cur‖ ^ 2 := by
  have h1 : 1 + τ₂ ≠ 0 := fun h ↦ hτ₂ (by linarith)
  rw [subproblemYObj_def, proxCenterY_def, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [h1]
  ring

/-- Completing-the-square reformulation (`PR.tex:404-409`) for the $Z$-subproblem: for
$\tau_3 \ne -1$,
$\|X^{k+1} - Z\|_{\mathrm{F}}^2 + \tau_3 \|Z - Z^k\|_{\mathrm{F}}^2 =
(1 + \tau_3)\|Z - V^{k+1}\|_{\mathrm{F}}^2 +
\frac{\tau_3}{1 + \tau_3}\|X^{k+1} - Z^k\|_{\mathrm{F}}^2$. -/
theorem subproblemZObj_eq_sq_dist_proxCenterZ {τ₃ : ℝ} (hτ₃ : τ₃ ≠ -1)
    (X_next Z_cur Z : Matrix (Fin d) (Fin m) ℝ) :
    subproblemZObj τ₃ X_next Z_cur Z =
      (1 + τ₃) * ‖Z - proxCenterZ τ₃ X_next Z_cur‖ ^ 2 +
        (τ₃ / (1 + τ₃)) * ‖X_next - Z_cur‖ ^ 2 :=
  subproblemYObj_eq_sq_dist_proxCenterY hτ₃ X_next Z_cur Z

end SubproblemObjectives

private lemma filter_ge_eq_of_card_eq {α : Type*} [Fintype α] (f : α → ℝ) (t : ℝ)
    [DecidablePred fun x ↦ t ≤ f x] {S : Finset α}
    (hcard : (Finset.univ.filter fun x ↦ t ≤ f x).card = S.card)
    (htop : ∀ q ∈ S, ∀ p ∉ S, f p ≤ f q) :
    (Finset.univ.filter fun x ↦ t ≤ f x) = S := by
  set C := Finset.univ.filter fun x ↦ t ≤ f x
  refine Finset.eq_of_subset_of_card_le ?_ hcard.ge
  by_contra hsub
  obtain ⟨p, hpC, hpS⟩ := Finset.not_subset.mp hsub
  have hnotSC : ¬ S ⊆ C := fun hSC ↦
    hsub (Finset.eq_of_subset_of_card_le hSC hcard.le).ge
  obtain ⟨q, hqS, hqC⟩ := Finset.not_subset.mp hnotSC
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hpC hqC
  linarith [htop q hqS p hpS]

section EntryHardThresholding

variable {d m : ℕ}

private def flattenEntries (W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d × Fin m) Unit ℝ :=
  Matrix.of fun p _ ↦ W p.1 p.2

private lemma frobenius_norm_sq_flattenEntries_sub (Y W : Matrix (Fin d) (Fin m) ℝ) :
    ‖flattenEntries Y - flattenEntries W‖ ^ 2 = ‖Y - W‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
  simp [flattenEntries]

private lemma flattenEntries_mem_l0SparseColSet {s : ℕ} {Y : Matrix (Fin d) (Fin m) ℝ}
    (hY : Y ∈ entrySparseSet d m s) :
    flattenEntries Y ∈ Matrix.l0SparseColSet s (Fin d × Fin m) Unit := by
  classical
  refine Matrix.mem_l0SparseColSet_iff_exists_finset.mpr fun _ ↦ ?_
  refine ⟨Finset.univ.filter fun p : Fin d × Fin m ↦ Y p.1 p.2 ≠ 0, ?_, fun p hp ↦ ?_⟩
  · simpa [l0Norm_def] using mem_entrySparseSet_iff.mp hY
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not] at hp
    simp [flattenEntries, hp]

/-- Entrywise hard-thresholding operator retaining `min s (d * m)` entries of $W$ with largest
absolute values (`\eqref{yk}`, `PR.tex:391-398`), defined via `Matrix.hardThreshold` on the
flattened entry vector. -/
noncomputable def entryHardThreshold (s : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    Matrix.hardThreshold s (Matrix.of fun (p : Fin d × Fin m) (_ : Unit) ↦ W p.1 p.2) (i, j) ()

/-- Definitional unfolding of `entryHardThreshold`. -/
theorem entryHardThreshold_def (s : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    entryHardThreshold s W =
      Matrix.of fun i j ↦
        Matrix.hardThreshold s
          (Matrix.of fun (p : Fin d × Fin m) (_ : Unit) ↦ W p.1 p.2) (i, j) () := by
  unfold entryHardThreshold; rfl

/-- `entryHardThreshold s W` restricts `W` to a `Matrix.IsTopMagnitudeSupport` subset of size
`min s (d * m)`. -/
theorem exists_topSupport_entryHardThreshold (s : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    ∃ S : Finset (Fin d × Fin m),
      Matrix.IsTopMagnitudeSupport s (fun p : Fin d × Fin m ↦ W p.1 p.2) S ∧
        ∀ i j, entryHardThreshold s W i j = if (i, j) ∈ S then W i j else 0 := by
  let v : Fin d × Fin m → ℝ := fun p ↦ W p.1 p.2
  let S : Finset (Fin d × Fin m) := (Matrix.exists_isTopMagnitudeSupport s v).choose
  have hS : Matrix.IsTopMagnitudeSupport s v S :=
    (Matrix.exists_isTopMagnitudeSupport s v).choose_spec
  refine ⟨S, hS, fun i j ↦ ?_⟩
  rw [entryHardThreshold_def, Matrix.of_apply, Matrix.hardThreshold_def,
    Matrix.hardThresholdSupport_apply]
  change (if (i, j) ∈
      (Matrix.exists_isTopMagnitudeSupport s
        ((Matrix.of fun (p : Fin d × Fin m) (_ : Unit) ↦ W p.1 p.2).col ())).choose
      then W i j else 0) = if (i, j) ∈ S then W i j else 0
  rfl

/-- `entryHardThreshold s W` satisfies the entrywise $\ell_0$-sparsity constraint
$\|Y\|_0 \le s$. -/
theorem entryHardThreshold_mem_entrySparseSet (s : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    entryHardThreshold s W ∈ entrySparseSet d m s := by
  classical
  obtain ⟨S, hS, happly⟩ := exists_topSupport_entryHardThreshold s W
  rw [mem_entrySparseSet_iff, l0Norm_def]
  have hsub :
      (Finset.univ.filter fun p : Fin d × Fin m ↦ entryHardThreshold s W p.1 p.2 ≠ 0) ⊆ S := by
    intro p hp
    have hne : entryHardThreshold s W p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    by_contra hpS
    exact hne (by simp [happly p.1 p.2, hpS])
  exact (Finset.card_le_card hsub).trans (hS.1.le.trans (min_le_left _ _))

/-- Global optimality of `entryHardThreshold s W` for minimizing $\|Y - W\|_{\mathrm{F}}^2$ over
$\mathcal{S} = \{Y \mid \|Y\|_0 \le s\}$. -/
theorem entryHardThreshold_isMinOn_norm_sq (s : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (fun Y ↦ ‖Y - W‖ ^ 2) (entrySparseSet d m s) (entryHardThreshold s W) := by
  intro Y hY
  have hflat_eq : flattenEntries (entryHardThreshold s W) =
      Matrix.hardThreshold s (flattenEntries W) := by
    ext ⟨i, j⟩ u
    cases u
    unfold flattenEntries entryHardThreshold
    rfl
  have hproj := Matrix.hardThreshold_mem_metricProjSet_l0SparseColSet s (flattenEntries W)
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (Matrix.l0SparseColSet_nonempty s (Fin d × Fin m) Unit)] at hproj
  have hdist := hproj.2 (flattenEntries Y) (flattenEntries_mem_l0SparseColSet hY)
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (flattenEntries W),
    norm_sub_rev (flattenEntries W)] at hdist
  have hsq : ‖Matrix.hardThreshold s (flattenEntries W) - flattenEntries W‖ ^ 2 ≤
      ‖flattenEntries Y - flattenEntries W‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [← hflat_eq, frobenius_norm_sq_flattenEntries_sub,
    frobenius_norm_sq_flattenEntries_sub] at hsq
  exact hsq

/-- Closed-form global optimality of $Y^{k+1} = \mathrm{entryHardThreshold}(s, W^{k+1})$ for the
$Y$-subproblem `\eqref{sub-y}` (`PR.tex:283-288`, `\eqref{yk}`) whenever $\tau_2 \ge 0$. -/
theorem entryHardThreshold_proxCenterY_isMinOn {τ₂ : ℝ} (hτ₂ : 0 ≤ τ₂) (s : ℕ)
    (X_next Y_cur : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (subproblemYObj τ₂ X_next Y_cur) (entrySparseSet d m s)
      (entryHardThreshold s (proxCenterY τ₂ X_next Y_cur)) := by
  have hτ₂_ne : τ₂ ≠ -1 := by linarith
  have hpos : 0 ≤ 1 + τ₂ := by linarith
  intro Y hY
  change subproblemYObj τ₂ X_next Y_cur (entryHardThreshold s (proxCenterY τ₂ X_next Y_cur)) ≤
    subproblemYObj τ₂ X_next Y_cur Y
  rw [subproblemYObj_eq_sq_dist_proxCenterY hτ₂_ne, subproblemYObj_eq_sq_dist_proxCenterY hτ₂_ne]
  have hmin :
      ‖entryHardThreshold s (proxCenterY τ₂ X_next Y_cur) - proxCenterY τ₂ X_next Y_cur‖ ^ 2 ≤
        ‖Y - proxCenterY τ₂ X_next Y_cur‖ ^ 2 :=
    entryHardThreshold_isMinOn_norm_sq s (proxCenterY τ₂ X_next Y_cur) hY
  nlinarith

/-- Tie-breaking counterexample (`PR.tex:391-398`): when the $s$-th largest entry magnitude
$t_s > 0$ has ties, retaining all entries satisfying $|W_{ij}| \ge t_s$ can exceed the sparsity
budget $s$ (here $s = 1$, $t_1 = 1$, and $\|Y_{\mathrm{tie}}\|_0 = 2 > 1$). -/
theorem not_mem_entrySparseSet_of_ge_threshold_tie :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let t : ℝ := 1
    let Y_tie : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if t ≤ |W i j| then W i j else 0
    0 < t ∧
      (∃ p : Fin 2 × Fin 2, |W p.1 p.2| = t) ∧
      (∀ p : Fin 2 × Fin 2, |W p.1 p.2| ≤ t) ∧
      Y_tie ∉ entrySparseSet 2 2 1 := by
  extract_lets W t Y_tie
  refine ⟨zero_lt_one, ⟨(0, 0), by simp [W, t]⟩, fun p ↦ ?_, fun hmem ↦ ?_⟩
  · rcases p with ⟨i, j⟩
    fin_cases i <;> simp [W, t]
  · rw [mem_entrySparseSet_iff, l0Norm_def] at hmem
    have hset : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y_tie p.1 p.2 ≠ 0) =
        {(0, 0), (0, 1)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      fin_cases i <;> fin_cases j <;> simp [Y_tie, W, t]
    have hcard :
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ Y_tie p.1 p.2 ≠ 0).card = 2 := by
      rw [hset]
      decide
    omega

/-- Tie-free exactness of the threshold formula `\eqref{yk}` (`PR.tex:391-398`): whenever the
upper-level set $\{(i, j) \mid t \le |W_{ij}|\}$ has cardinality $\min(s, dm)$,
`entryHardThreshold s W` coincides entrywise with thresholding at $t$. -/
theorem entryHardThreshold_eq_of_ge_threshold_card_eq (s : ℕ) (W : Matrix (Fin d) (Fin m) ℝ)
    (t : ℝ)
    [DecidablePred fun p : Fin d × Fin m ↦ t ≤ |W p.1 p.2|]
    (hcard : (Finset.univ.filter fun p : Fin d × Fin m ↦ t ≤ |W p.1 p.2|).card =
      min s (d * m)) :
    entryHardThreshold s W = Matrix.of fun i j ↦ if t ≤ |W i j| then W i j else 0 := by
  obtain ⟨S, hS, happly⟩ := exists_topSupport_entryHardThreshold s W
  rw [Matrix.isTopMagnitudeSupport_iff, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hS
  have hCS := filter_ge_eq_of_card_eq (fun p : Fin d × Fin m ↦ |W p.1 p.2|) t
    (hcard.trans hS.1.symm) hS.2
  ext i j
  rw [happly i j, Matrix.of_apply]
  have hmem : (i, j) ∈ S ↔ t ≤ |W i j| := by
    rw [← hCS]
    simp
  by_cases h : t ≤ |W i j|
  · have h' : (i, j) ∈ S := hmem.mpr h
    simp [h, h']
  · have h' : (i, j) ∉ S := mt hmem.mp h
    simp [h, h']

end EntryHardThresholding

section RowHardThresholding

variable {d m : ℕ}

private noncomputable def rowNormsCol (V : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) Unit ℝ :=
  Matrix.of fun i _ ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖

private lemma rowNormsCol_sq_eq_sum_sq (V : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) :
    rowNormsCol V i () ^ 2 = ∑ j : Fin m, V i j ^ 2 := by
  simpa [rowNormsCol] using
    (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m)))

private lemma frobenius_norm_sq_sub_ge_sum_compl {Z V : Matrix (Fin d) (Fin m) ℝ}
    {T : Finset (Fin d)} (hT : ∀ i ∉ T, Z i = 0) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T), rowNormsCol V i () ^ 2) ≤
      ‖Z - V‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.sub_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i ∈ T)
    (fun i : Fin d ↦ ∑ j : Fin m, (Z i j - V i j) ^ 2)).symm
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∈ T),
      ∑ j : Fin m, (Z i j - V i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcompl :
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T), ∑ j : Fin m, (Z i j - V i j) ^ 2) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T), rowNormsCol V i () ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i ∉ T := (Finset.mem_filter.mp hi).2
    rw [rowNormsCol_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzij : Z i j = 0 := congrFun (hT i hiT) j
    simp [hzij]
  linarith

/-- Row-wise hard-thresholding operator retaining `min r d` rows of $V$ with largest Euclidean
row norms and zeroing all remaining rows (`\eqref{zk}`, `PR.tex:411-418`). -/
noncomputable def rowHardThreshold (r : ℕ) (V : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  let S :=
    (Matrix.exists_isTopMagnitudeSupport r
      (fun i : Fin d ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖)).choose
  Matrix.of fun i j ↦ if i ∈ S then V i j else 0

/-- Definitional unfolding of `rowHardThreshold`. -/
theorem rowHardThreshold_def (r : ℕ) (V : Matrix (Fin d) (Fin m) ℝ) :
    rowHardThreshold r V =
      let S :=
        (Matrix.exists_isTopMagnitudeSupport r
          (fun i : Fin d ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖)).choose
      Matrix.of fun i j ↦ if i ∈ S then V i j else 0 := by
  unfold rowHardThreshold; rfl

/-- `rowHardThreshold r V` restricts `V` to a `Matrix.IsTopMagnitudeSupport` subset of row
indices of size `min r d`. -/
theorem exists_topSupport_rowHardThreshold (r : ℕ) (V : Matrix (Fin d) (Fin m) ℝ) :
    ∃ S : Finset (Fin d),
      Matrix.IsTopMagnitudeSupport r
        (fun i : Fin d ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖) S ∧
        ∀ i j, rowHardThreshold r V i j = if i ∈ S then V i j else 0 := by
  let w : Fin d → ℝ := fun i ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖
  exact ⟨(Matrix.exists_isTopMagnitudeSupport r w).choose,
    (Matrix.exists_isTopMagnitudeSupport r w).choose_spec, fun _ _ ↦ rfl⟩

/-- `rowHardThreshold r V` satisfies the row-wise $\ell_{2,0}$-sparsity constraint
$\|Z\|_{2,0} \le r$. -/
theorem rowHardThreshold_mem_rowSparseSet (r : ℕ) (V : Matrix (Fin d) (Fin m) ℝ) :
    rowHardThreshold r V ∈ rowSparseSet d m r := by
  classical
  obtain ⟨S, hS, happly⟩ := exists_topSupport_rowHardThreshold r V
  rw [mem_rowSparseSet_iff, l20Norm_def]
  have hsub : (Finset.univ.filter fun i : Fin d ↦ rowHardThreshold r V i ≠ 0) ⊆ S := by
    intro i hi
    have hne : rowHardThreshold r V i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hiS
    apply hne
    ext j
    simp [happly i j, hiS]
  exact (Finset.card_le_card hsub).trans (hS.1.le.trans (min_le_left _ _))

/-- Global optimality of `rowHardThreshold r V` for minimizing $\|Z - V\|_{\mathrm{F}}^2$ over
$\mathcal{R} = \{Z \mid \|Z\|_{2,0} \le r\}$. -/
theorem rowHardThreshold_isMinOn_norm_sq (r : ℕ) (V : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (fun Z ↦ ‖Z - V‖ ^ 2) (rowSparseSet d m r) (rowHardThreshold r V) := by
  classical
  let w : Fin d → ℝ := fun i ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖
  let S : Finset (Fin d) := (Matrix.exists_isTopMagnitudeSupport r w).choose
  have hR_eq :
      ‖rowHardThreshold r V - V‖ ^ 2 =
        ‖Matrix.hardThreshold r (rowNormsCol V) - rowNormsCol V‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hht : Matrix.hardThreshold r (rowNormsCol V) i () = if i ∈ S then w i else 0 := by
      rw [Matrix.hardThreshold_def, Matrix.hardThresholdSupport_apply]
      rfl
    simp only [Matrix.sub_apply, Fintype.sum_unique]
    rw [hht]
    by_cases hiS : i ∈ S
    · simp [rowHardThreshold_def, S, w, hiS, rowNormsCol]
    · have hsum : (∑ j : Fin m, (0 - V i j) ^ 2) = w i ^ 2 := by
        simpa [w, rowNormsCol] using (rowNormsCol_sq_eq_sum_sq V i).symm
      simpa [rowHardThreshold_def, S, w, hiS, rowNormsCol] using hsum
  have hproj := Matrix.hardThreshold_mem_metricProjSet_l0SparseColSet r (rowNormsCol V)
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le
    (Matrix.l0SparseColSet_nonempty r (Fin d) Unit)] at hproj
  intro Z hZ
  let T : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ Z i ≠ 0
  have hT_card : T.card ≤ r := by
    simpa [T, l20Norm_def] using mem_rowSparseSet_iff.mp hZ
  have hT_zero : ∀ i ∉ T, Z i = 0 := by
    intro i hiT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Decidable.not_not] at hiT
    exact hiT
  let Y_T : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ if i ∈ T then w i else 0
  have hYT_mem : Y_T ∈ Matrix.l0SparseColSet r (Fin d) Unit := by
    refine Matrix.mem_l0SparseColSet_iff_exists_finset.mpr fun _ ↦ ⟨T, hT_card, fun i hi ↦ ?_⟩
    simp [Y_T, hi]
  have hdist := hproj.2 Y_T hYT_mem
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (rowNormsCol V),
    norm_sub_rev (rowNormsCol V)] at hdist
  have hsq :
      ‖Matrix.hardThreshold r (rowNormsCol V) - rowNormsCol V‖ ^ 2 ≤
        ‖Y_T - rowNormsCol V‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hYT_eq :
      ‖Y_T - rowNormsCol V‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T), rowNormsCol V i () ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.sub_apply]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i ∈ T)
      (fun i : Fin d ↦ ∑ u : Unit, (Y_T i u - rowNormsCol V i u) ^ 2)).symm
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∈ T),
          ∑ u : Unit, (Y_T i u - rowNormsCol V i u) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiT : i ∈ T := (Finset.mem_filter.mp hi).2
      simp [Y_T, rowNormsCol, w, hiT]
    have hrest :
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T),
          ∑ u : Unit, (Y_T i u - rowNormsCol V i u) ^ 2) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T), rowNormsCol V i () ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiT : i ∉ T := (Finset.mem_filter.mp hi).2
      simp [Y_T, rowNormsCol, hiT]
    linarith
  calc
    ‖rowHardThreshold r V - V‖ ^ 2
      = ‖Matrix.hardThreshold r (rowNormsCol V) - rowNormsCol V‖ ^ 2 := hR_eq
    _ ≤ ‖Y_T - rowNormsCol V‖ ^ 2 := hsq
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ T), rowNormsCol V i () ^ 2 := hYT_eq
    _ ≤ ‖Z - V‖ ^ 2 := frobenius_norm_sq_sub_ge_sum_compl hT_zero

/-- Closed-form global optimality of $Z^{k+1} = \mathrm{rowHardThreshold}(r, V^{k+1})$ for the
$Z$-subproblem `\eqref{sub-z}` (`PR.tex:290-295`, `\eqref{zk}`) whenever $\tau_3 \ge 0$. -/
theorem rowHardThreshold_proxCenterZ_isMinOn {τ₃ : ℝ} (hτ₃ : 0 ≤ τ₃) (r : ℕ)
    (X_next Z_cur : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (subproblemZObj τ₃ X_next Z_cur) (rowSparseSet d m r)
      (rowHardThreshold r (proxCenterZ τ₃ X_next Z_cur)) := by
  have hτ₃_ne : τ₃ ≠ -1 := by linarith
  have hpos : 0 ≤ 1 + τ₃ := by linarith
  intro Z hZ
  change subproblemZObj τ₃ X_next Z_cur (rowHardThreshold r (proxCenterZ τ₃ X_next Z_cur)) ≤
    subproblemZObj τ₃ X_next Z_cur Z
  rw [subproblemZObj_eq_sq_dist_proxCenterZ hτ₃_ne, subproblemZObj_eq_sq_dist_proxCenterZ hτ₃_ne]
  have hmin :
      ‖rowHardThreshold r (proxCenterZ τ₃ X_next Z_cur) - proxCenterZ τ₃ X_next Z_cur‖ ^ 2 ≤
        ‖Z - proxCenterZ τ₃ X_next Z_cur‖ ^ 2 :=
    rowHardThreshold_isMinOn_norm_sq r (proxCenterZ τ₃ X_next Z_cur) hZ
  nlinarith

/-- Tie-free exactness of the row-threshold formula `\eqref{zk}` (`PR.tex:411-418`): whenever
the upper-level set $\{i \mid t \le \|V_{i:}\|_2\}$ has cardinality $\min(r, d)$,
`rowHardThreshold r V` coincides row-wise with thresholding at $t$. -/
theorem rowHardThreshold_eq_of_ge_threshold_card_eq (r : ℕ) (V : Matrix (Fin d) (Fin m) ℝ)
    (t : ℝ)
    [DecidablePred fun i : Fin d ↦
      t ≤ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖]
    (hcard : (Finset.univ.filter fun i : Fin d ↦
      t ≤ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖).card = min r d) :
    rowHardThreshold r V =
      Matrix.of fun i j ↦
        if t ≤ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖ then V i j else 0 := by
  let w : Fin d → ℝ := fun i ↦ ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ (Fin m))‖
  obtain ⟨S, hS, happly⟩ := exists_topSupport_rowHardThreshold r V
  rw [Matrix.isTopMagnitudeSupport_iff, Fintype.card_fin] at hS
  have htop : ∀ q ∈ S, ∀ p ∉ S, w p ≤ w q := fun q hq p hp ↦ by
    simpa [w, abs_of_nonneg (norm_nonneg _)] using hS.2 q hq p hp
  have hCS := filter_ge_eq_of_card_eq w t (hcard.trans hS.1.symm) htop
  ext i j
  rw [happly i j, Matrix.of_apply]
  have hmem : i ∈ S ↔ t ≤ w i := by
    rw [← hCS]
    simp [w]
  by_cases h : t ≤ w i
  · have h' : i ∈ S := hmem.mpr h
    simp [w, h, h']
  · have h' : i ∉ S := mt hmem.mp h
    simp [w, h, h']

end RowHardThresholding

section Algorithm1

variable {d m n : ℕ}

/-- A sequence `(X^k, Y^k, Z^k)` generated by the proximal alternating minimization algorithm
(Algorithm 1, `PR.tex:269-300`) for solving `\eqref{dsco-2}`:
- $(X^0, Y^0, Z^0) \in \mathcal{M} \times \mathcal{S} \times \mathcal{R}$;
- at each step $k$, $X^{k+1}$ globally minimizes `\eqref{sub-x}` over $\mathcal{M}$,
  $Y^{k+1}$ globally minimizes `\eqref{sub-y}` over $\mathcal{S}$, and
  $Z^{k+1}$ globally minimizes `\eqref{sub-z}` over $\mathcal{R}$. -/
def IsDscofsAmaSeq (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ)
    (X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  (X 0 ∈ stiefelSet d m ∧ Y 0 ∈ entrySparseSet d m s ∧ Z 0 ∈ rowSparseSet d m r) ∧
    ∀ k : ℕ,
      (X (k + 1) ∈ stiefelSet d m ∧
        IsMinOn (subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k)) (stiefelSet d m) (X (k + 1))) ∧
      (Y (k + 1) ∈ entrySparseSet d m s ∧
        IsMinOn (subproblemYObj τ₂ (X (k + 1)) (Y k)) (entrySparseSet d m s) (Y (k + 1))) ∧
      (Z (k + 1) ∈ rowSparseSet d m r ∧
        IsMinOn (subproblemZObj τ₃ (X (k + 1)) (Z k)) (rowSparseSet d m r) (Z (k + 1)))

/-- Definitional unfolding of `IsDscofsAmaSeq`. -/
theorem isDscofsAmaSeq_def (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ)
    (X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ) :
    IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z =
      ((X 0 ∈ stiefelSet d m ∧ Y 0 ∈ entrySparseSet d m s ∧ Z 0 ∈ rowSparseSet d m r) ∧
        ∀ k : ℕ,
          (X (k + 1) ∈ stiefelSet d m ∧
            IsMinOn (subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k)) (stiefelSet d m) (X (k + 1))) ∧
          (Y (k + 1) ∈ entrySparseSet d m s ∧
            IsMinOn (subproblemYObj τ₂ (X (k + 1)) (Y k)) (entrySparseSet d m s) (Y (k + 1))) ∧
          (Z (k + 1) ∈ rowSparseSet d m r ∧
            IsMinOn (subproblemZObj τ₃ (X (k + 1)) (Z k)) (rowSparseSet d m r)
              (Z (k + 1)))) := by
  unfold IsDscofsAmaSeq; rfl

/-- Characterization of `IsDscofsAmaSeq`. -/
theorem isDscofsAmaSeq_iff {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ} {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ}
    {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ} :
    IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z ↔
      (X 0 ∈ stiefelSet d m ∧ Y 0 ∈ entrySparseSet d m s ∧ Z 0 ∈ rowSparseSet d m r) ∧
        ∀ k : ℕ,
          (X (k + 1) ∈ stiefelSet d m ∧
            IsMinOn (subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k)) (stiefelSet d m) (X (k + 1))) ∧
          (Y (k + 1) ∈ entrySparseSet d m s ∧
            IsMinOn (subproblemYObj τ₂ (X (k + 1)) (Y k)) (entrySparseSet d m s) (Y (k + 1))) ∧
          (Z (k + 1) ∈ rowSparseSet d m r ∧
            IsMinOn (subproblemZObj τ₃ (X (k + 1)) (Z k)) (rowSparseSet d m r) (Z (k + 1))) :=
  Iff.rfl

/-- Every iterate $X^k$ of an Algorithm 1 sequence lies on the Stiefel manifold $\mathcal{M}$. -/
theorem IsDscofsAmaSeq.mem_stiefelSet {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (k : ℕ) :
    X k ∈ stiefelSet d m := by
  cases k with
  | zero => exact hseq.1.1
  | succ k => exact (hseq.2 k).1.1

/-- Every iterate $Y^k$ of an Algorithm 1 sequence lies in $\mathcal{S}$. -/
theorem IsDscofsAmaSeq.mem_entrySparseSet {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (k : ℕ) :
    Y k ∈ entrySparseSet d m s := by
  cases k with
  | zero => exact hseq.1.2.1
  | succ k => exact (hseq.2 k).2.1.1

/-- Every iterate $Z^k$ of an Algorithm 1 sequence lies in $\mathcal{R}$. -/
theorem IsDscofsAmaSeq.mem_rowSparseSet {A : Matrix (Fin d) (Fin n) ℝ} {s r : ℕ}
    {μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ} {X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ}
    (hseq : IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z) (k : ℕ) :
    Z k ∈ rowSparseSet d m r := by
  cases k with
  | zero => exact hseq.1.2.2
  | succ k => exact (hseq.2 k).2.2.1

/-- Existence of an Algorithm 1 sequence `(X^k, Y^k, Z^k)` whenever $m \le d$ and
$\tau_2, \tau_3 \ge 0$, constructed by attaining the continuous minimum of `\eqref{sub-x}` over
the compact Stiefel set $\mathcal{M}$ and applying `entryHardThreshold` and
`rowHardThreshold` at each step. -/
theorem exists_isDscofsAmaSeq (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ) (μ₁ μ₂ τ₁ : ℝ)
    {τ₂ τ₃ : ℝ} (hmd : m ≤ d) (hτ₂ : 0 ≤ τ₂) (hτ₃ : 0 ≤ τ₃) :
    ∃ X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ,
      IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z := by
  obtain ⟨X₀, hX₀⟩ := (stiefelSet_nonempty_iff d m).mpr hmd
  have hexX : ∀ X_cur Y_cur Z_cur : Matrix (Fin d) (Fin m) ℝ,
      ∃ X_next ∈ stiefelSet d m,
        IsMinOn (subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur) (stiefelSet d m) X_next := by
    intro X_cur Y_cur Z_cur
    have hcont : Continuous (subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur) := by
      have hfun :
          subproblemXObj A μ₁ μ₂ τ₁ X_cur Y_cur Z_cur =
            fun X ↦ -(Xᵀ * (A * Aᵀ) * X).trace + μ₁ * ‖X - Y_cur‖ ^ 2 +
              μ₂ * ‖X - Z_cur‖ ^ 2 + τ₁ * ‖X - X_cur‖ ^ 2 := by
        ext X
        rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
      rw [hfun]
      fun_prop
    exact (isCompact_stiefelSet d m).exists_isMinOn ⟨X₀, hX₀⟩ hcont.continuousOn
  let stepX :
      Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin m) ℝ →
        Matrix (Fin d) (Fin m) ℝ :=
    fun X_cur Y_cur Z_cur ↦ (hexX X_cur Y_cur Z_cur).choose
  let step :
      Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ →
        Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ :=
    fun state ↦
      let X_next := stepX state.1 state.2.1 state.2.2
      (X_next, entryHardThreshold s (proxCenterY τ₂ X_next state.2.1),
        rowHardThreshold r (proxCenterZ τ₃ X_next state.2.2))
  let seq :
      ℕ → Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ :=
    Nat.rec (X₀, 0, 0) (fun _ state ↦ step state)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2, ?_⟩
  refine ⟨⟨hX₀, zero_mem_entrySparseSet s, zero_mem_rowSparseSet r⟩, fun k ↦ ?_⟩
  have hX_step := (hexX (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec
  refine ⟨⟨hX_step.1, hX_step.2⟩,
    ⟨entryHardThreshold_mem_entrySparseSet s _,
      entryHardThreshold_proxCenterY_isMinOn hτ₂ s _ _⟩,
    ⟨rowHardThreshold_mem_rowSparseSet r _,
      rowHardThreshold_proxCenterZ_isMinOn hτ₃ r _ _⟩⟩

/-- Order invariance of updating $Y^{k+1}$ and $Z^{k+1}$ in Algorithm 1 (Remark 1,
`PR.tex:422-424`): because `\eqref{sub-y}` depends only on $(X^{k+1}, Y^k)$ and `\eqref{sub-z}`
depends only on $(X^{k+1}, Z^k)$, updating $Z^{k+1}$ before $Y^{k+1}$ defines the exact same
iterative optimality condition as `IsDscofsAmaSeq`. -/
theorem isDscofsAmaSeq_yz_order_invariant (A : Matrix (Fin d) (Fin n) ℝ) (s r : ℕ)
    (μ₁ μ₂ τ₁ τ₂ τ₃ : ℝ) (X Y Z : ℕ → Matrix (Fin d) (Fin m) ℝ) :
    IsDscofsAmaSeq A s r μ₁ μ₂ τ₁ τ₂ τ₃ X Y Z ↔
      (X 0 ∈ stiefelSet d m ∧ Y 0 ∈ entrySparseSet d m s ∧ Z 0 ∈ rowSparseSet d m r) ∧
        ∀ k : ℕ,
          (X (k + 1) ∈ stiefelSet d m ∧
            IsMinOn (subproblemXObj A μ₁ μ₂ τ₁ (X k) (Y k) (Z k)) (stiefelSet d m) (X (k + 1))) ∧
          (Z (k + 1) ∈ rowSparseSet d m r ∧
            IsMinOn (subproblemZObj τ₃ (X (k + 1)) (Z k)) (rowSparseSet d m r) (Z (k + 1))) ∧
          (Y (k + 1) ∈ entrySparseSet d m s ∧
            IsMinOn (subproblemYObj τ₂ (X (k + 1)) (Y k)) (entrySparseSet d m s) (Y (k + 1))) := by
  simp only [isDscofsAmaSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  tauto

end Algorithm1

end Papers.arxiv_2501_00726
