module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2505_13416.Defs

/-!
# Special Cases of the LMO Framework: Matrix Layer Norms, Muon, SignGD, Normalized GD, and unScion

This module formalizes Section 3.1 (`sec:det_examples`, `arXiv:2505.13416v1`, lines 263–289) and
Appendix C.1 (`sec:lmo_examples`, lines 619–665):
1. **Matrix layer seminorms & dual norms**: `spectralSeminorm` (`‖·‖_{2 → 2}`, dual `nuclearNorm`)
   and `l1ToLinftySeminorm` (`‖·‖_{1 → ∞}`, entrywise max and operator `sSup`, dual `ℓ_1`), with
   `n = 1` vector reductions.
2. **Five concrete LMO optimizers**: Normalized GD (with uniqueness for `g ≠ 0`), SignGD
   (`matrixSign`), Muon (`eq:muon`), `unScion` for LLM (`eq:scion_llm_main` / `eq:scion_llm` plus
   multi-layer `Fin (q + 1)` carrier and Borel-measurable `unScionLLMUnitBallLMO`), and `unScion`
   for CNN (`eq:scion_cnn` with 4D-to-2D linear isometry `conv4DToMatrix`).

## Main declarations

* `Papers.arxiv_2505_13416.spectralSeminorm`,
  `Papers.arxiv_2505_13416.dualNorm_spectralSeminorm`
* `Papers.arxiv_2505_13416.l1ToLinftySeminorm`,
  `Papers.arxiv_2505_13416.dualNorm_l1ToLinftySeminorm`
* `Papers.arxiv_2505_13416.isLinearMinOracle_normalizedGD`,
  `Papers.arxiv_2505_13416.isLinearMinOracle_normalizedGD_iff`
* `Papers.arxiv_2505_13416.matrixSign`, `Papers.arxiv_2505_13416.isLinearMinOracle_signGD`
* `Papers.arxiv_2505_13416.isLinearMinOracle_muon` (`eq:muon`)
* `Papers.arxiv_2505_13416.unScionHiddenSeminorm`,
  `Papers.arxiv_2505_13416.unScionEmbedSeminorm`,
  `Papers.arxiv_2505_13416.unScionLLMUnitBallLMO`,
  `Papers.arxiv_2505_13416.isLinearMinOracle_unScionLLM_step`
* `Papers.arxiv_2505_13416.unScionBiasSeminorm`, `Papers.arxiv_2505_13416.conv4DToMatrix`,
  `Papers.arxiv_2505_13416.unScionConvSeminorm`,
  `Papers.arxiv_2505_13416.isLinearMinOracle_unScionConv` (`eq:scion_cnn`)

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`): lines 263–289 and lines 619–665.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_13416

open MeasureTheory Optimization Set
open scoped InnerProductSpace NNReal Matrix

/-! ### Scoped Frobenius Inner-Product Activation and Private Helpers -/

section FrobeniusSetup

attribute [scoped instance] Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace Matrix.frobeniusIsBoundedSMul
  Matrix.frobeniusNormSMulClass

/-- Frobenius real inner-product space on `Matrix m n ℝ` scoped to `Papers.arxiv_2505_13416`. -/
@[expose, instance_reducible]
noncomputable def instMatrixFrobeniusInnerProductSpace (m n : Type*) [Fintype m] [Fintype n] :
    InnerProductSpace ℝ (Matrix m n ℝ) where
  __ := (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix m n ℝ))
  toInner := Matrix.frobeniusInnerProductSpace.toInner
  norm_sq_eq_re_inner := @InnerProductSpace.norm_sq_eq_re_inner ℝ (Matrix m n ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
  conj_inner_symm := @InnerProductSpace.conj_inner_symm ℝ (Matrix m n ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
  add_left := @InnerProductSpace.add_left ℝ (Matrix m n ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
  smul_left A B r := by simpa using Matrix.frobenius_inner_smul_left r A B

attribute [scoped instance] instMatrixFrobeniusInnerProductSpace

/-- Scoped `BorelSpace` witness aligning `Matrix.frobeniusNormedAddCommGroup` with `Matrix`. -/
scoped instance instMatrixFrobeniusBorelSpace (m n : Type*) [Fintype m] [Fintype n] :
    @BorelSpace (Matrix m n ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ :=
  (inferInstance : @BorelSpace (Matrix m n ℝ) instTopologicalSpaceMatrix _)

private lemma frobenius_inner_eq_trace_transpose_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin n, (A r c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]
private lemma mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, mul_one]
private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)
private lemma sum_abs_single_one {n : ℕ} (c : Fin n) :
    ∑ j : Fin n, |(Pi.single c (1 : ℝ) : Fin n → ℝ) j| = 1 := by
  rw [Finset.sum_eq_single c (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun hc ↦ absurd (Finset.mem_univ c) hc)]; simp
private lemma seminormBall_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Seminorm ℝ E) {c : ℝ≥0} (hc : 0 < c) (x : E) (t : ℝ) :
    seminormBall (c • N) x t = seminormBall N x (t / (c : ℝ)) := by
  have hcR : (0 : ℝ) < c := hc
  ext z; simp only [mem_seminormBall_iff, smul_apply, NNReal.smul_def, smul_eq_mul]
  rw [mul_comm, le_div_iff₀ hcR]
private lemma div_sqrt_div {t a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    t / Real.sqrt (a / b) = t * Real.sqrt (b / a) := by
  rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le, div_div_eq_mul_div, mul_div_assoc]
private lemma inv_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a / b))⁻¹ = Real.sqrt (b / a) := by
  simpa [one_div, one_mul] using div_sqrt_div (t := 1) ha hb
private lemma isDefinite_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {N : Seminorm ℝ F}
    (hN : N.IsDefinite) (e : E ≃ₗᵢ[ℝ] F) : (N.comp e.toLinearEquiv.toLinearMap).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  exact fun x hx ↦ (map_eq_zero_iff e e.injective).mp (hN.eq_zero_iff.mp hx)

private lemma dualNorm_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {N : Seminorm ℝ F} (hN : N.IsDefinite) (e : E ≃ₗᵢ[ℝ] F) (g : E) :
    dualNorm (N.comp e.toLinearEquiv.toLinearMap) g = dualNorm N (e g) := by
  have hNe := isDefinite_comp_linearIsometryEquiv hN e
  refine le_antisymm ((dualNorm_le_iff hNe).mpr fun z hz ↦ ?_)
    ((dualNorm_le_iff hN).mpr fun w hw ↦ ?_)
  · rw [← e.inner_map_map g z]; exact inner_le_dualNorm_of_mem_unitBall hN (e g)
      (by rw [mem_seminormBall_zero_iff] at hz ⊢; simpa [Seminorm.comp_apply] using hz)
  · have hle := inner_le_dualNorm_of_mem_unitBall hNe g (z := e.symm w)
      (by rw [mem_seminormBall_zero_iff] at hw ⊢; simpa [Seminorm.comp_apply] using hw)
    rwa [← e.inner_map_map g (e.symm w), e.apply_symm_apply] at hle

private lemma isLinearMinOracle_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (N : Seminorm ℝ F)
    (e : E ≃ₗᵢ[ℝ] F) {x g : E} {w : F} {t : ℝ}
    (hw : IsLinearMinOracle (seminormBall N (e x) t) (e g) w) :
    IsLinearMinOracle (seminormBall (N.comp e.toLinearEquiv.toLinearMap) x t) g (e.symm w) := by
  rw [isLinearMinOracle_iff] at hw ⊢
  refine ⟨by rw [mem_seminormBall_iff] at hw ⊢; simpa [Seminorm.comp_apply, map_sub] using hw.1,
    fun z hz ↦ ?_⟩
  have hle := hw.2 (e z) (by rw [mem_seminormBall_iff] at hz ⊢; simpa [map_sub] using hz)
  rwa [← e.inner_map_map g (e.symm w), e.apply_symm_apply, ← e.inner_map_map g z]

end FrobeniusSetup

/-! ### 1. Concrete Matrix Layer Seminorms and Dual Norms -/

section MatrixSeminorms

/-- Spectral (`2 → 2` operator) seminorm `‖A‖_{2 → 2} = Matrix.spectralNorm A`
(`arXiv:2505.13416v1`, Section 3.1, line 270). -/
noncomputable def spectralSeminorm (m n : ℕ) : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ) where
  toFun := Matrix.spectralNorm
  map_zero' := Matrix.spectralNorm_zero
  add_le' := Matrix.spectralNorm_add_le
  neg' := Matrix.spectralNorm_neg
  smul' _ _ := by simp [Real.norm_eq_abs]
lemma spectralSeminorm_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralSeminorm m n A = A.spectralNorm := by rfl
@[simp] lemma spectralSeminorm_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralSeminorm m n A = A.spectralNorm := by rfl
theorem spectralSeminorm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    spectralSeminorm m n A ≤ c ↔ ∀ x : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin x‖ ≤ c * ‖x‖ :=
  Matrix.spectralNorm_le_iff hc
theorem isDefinite_spectralSeminorm (m n : ℕ) : (spectralSeminorm m n).IsDefinite := by
  rw [Seminorm.isDefinite_iff]; exact fun A hA ↦ (Matrix.spectralNorm_eq_zero_iff A).mp hA

/-- **Spectral–nuclear norm duality**: `dualNorm (spectralSeminorm m n) G = G.nuclearNorm`. -/
theorem dualNorm_spectralSeminorm (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    dualNorm (spectralSeminorm m n) G = G.nuclearNorm := by
  have hdef := isDefinite_spectralSeminorm m n
  refine le_antisymm ((dualNorm_le_iff hdef).mpr fun Z hZ ↦ ?_) ?_
  · rw [mem_seminormBall_zero_iff, spectralSeminorm_apply] at hZ
    rw [frobenius_inner_eq_trace_transpose_mul, ← Matrix.trace_transpose (Gᵀ * Z),
      Matrix.transpose_mul, Matrix.transpose_transpose]
    have habs : |(Zᵀ * G).trace| ≤ Z.spectralNorm * G.nuclearNorm := by
      open scoped Matrix.Norms.L2Operator in
      simpa [Matrix.spectralNorm_eq_l2OpNorm] using
        Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Z G
    exact (le_abs_self _).trans
      (habs.trans (mul_le_of_le_one_left (Matrix.nuclearNorm_nonneg G) hZ))
  · obtain ⟨Z, hZ_norm, hZ_tr⟩ :
        ∃ Z : Matrix (Fin m) (Fin n) ℝ, Z.spectralNorm ≤ 1 ∧ (Zᵀ * G).trace = G.nuclearNorm := by
      open scoped Matrix.Norms.L2Operator in
      simpa [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.exists_polar_factor_trace_eq G
    have hle := inner_le_dualNorm_of_mem_unitBall hdef G
      (by rwa [mem_seminormBall_zero_iff, spectralSeminorm_apply])
    rwa [frobenius_inner_eq_trace_transpose_mul, ← Matrix.trace_transpose (Gᵀ * Z),
      Matrix.transpose_mul, Matrix.transpose_transpose, hZ_tr] at hle

/-- Column-vector (`n = 1`) reduction of `spectralSeminorm` to the Euclidean/Frobenius norm
(`arXiv:2505.13416v1`, Appendix C.1, line 623). -/
theorem spectralSeminorm_col_eq_frobenius (m : ℕ) (A : Matrix (Fin m) (Fin 1) ℝ) :
    spectralSeminorm m 1 A = ‖A‖ := by
  rw [spectralSeminorm_apply]; apply le_antisymm (Matrix.spectralNorm_le_frobenius_norm A)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have he₀ : ‖e₀‖ = 1 := by
    nlinarith [norm_nonneg e₀, show ‖e₀‖ ^ 2 = 1 by simp [e₀, EuclideanSpace.norm_sq_eq]]
  have hAe₀ : ‖A.toEuclideanLin e₀‖ = ‖A‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
    exact congrArg (· ^ 2) (by simp [e₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct])
  simpa [hAe₀, he₀] using Matrix.norm_toEuclideanLin_le_spectralNorm A e₀
theorem spectralSeminorm_col_eq_normSeminorm (m : ℕ) :
    spectralSeminorm m 1 = normSeminorm ℝ (Matrix (Fin m) (Fin 1) ℝ) := by
  ext A; simpa using spectralSeminorm_col_eq_frobenius m A

private def matrixEntryProjₗ (m n : ℕ) (r : Fin m) (c : Fin n) : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun A ↦ A r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Operator `1 → ∞` seminorm `‖A‖_{1 → ∞} = sup_{‖z‖_1 = 1} ‖A z‖_∞ = max_{r, c} |A r c|`
(`arXiv:2505.13416v1`, lines 270, 280, 629). -/
noncomputable def l1ToLinftySeminorm (m n : ℕ) : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  Finset.univ.sup fun p : Fin m × Fin n ↦ (normSeminorm ℝ ℝ).comp (matrixEntryProjₗ m n p.1 p.2)
lemma l1ToLinftySeminorm_def (m n : ℕ) :
    l1ToLinftySeminorm m n = Finset.univ.sup fun p : Fin m × Fin n ↦ (normSeminorm ℝ ℝ).comp
      ({ toFun := fun A ↦ A p.1 p.2, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ) := by rfl

theorem l1ToLinftySeminorm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {t : ℝ} (ht : 0 ≤ t) :
    l1ToLinftySeminorm m n A ≤ t ↔ ∀ (r : Fin m) (c : Fin n), |A r c| ≤ t := by
  rw [l1ToLinftySeminorm, Seminorm.finset_sup_apply]
  nth_rw 1 [← Real.coe_toNNReal t ht]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs,
    Real.le_toNNReal_iff_coe_le ht, NNReal.coe_mk, forall_const, Prod.forall]; rfl

theorem abs_entry_le_l1ToLinftySeminorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (c : Fin n) : |A r c| ≤ l1ToLinftySeminorm m n A :=
  (l1ToLinftySeminorm_le_iff (apply_nonneg (l1ToLinftySeminorm m n) A)).mp le_rfl r c

/-- Entrywise `Finset.sup'` formula `max_{r, c} |A r c|` when `0 < m` and `0 < n`. -/
theorem l1ToLinftySeminorm_eq_sup' {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    l1ToLinftySeminorm m n A = (Finset.univ : Finset (Fin m × Fin n)).sup'
      ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ (fun p ↦ |A p.1 p.2|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun p _ ↦ abs_entry_le_l1ToLinftySeminorm A p.1 p.2)
  rw [l1ToLinftySeminorm_le_iff ((abs_nonneg (A ⟨0, hm⟩ ⟨0, hn⟩)).trans
    (Finset.le_sup' (fun p : Fin m × Fin n ↦ |A p.1 p.2|) (Finset.mem_univ (⟨0, hm⟩, ⟨0, hn⟩))))]
  exact fun r c ↦ Finset.le_sup' (fun p : Fin m × Fin n ↦ |A p.1 p.2|) (Finset.mem_univ (r, c))

/-- `1 → ∞` operator bound `|(A *ᵥ z) r| ≤ l1ToLinftySeminorm m n A * ∑ c, |z c|`. -/
theorem abs_mulVec_le_l1ToLinftySeminorm_mul_l1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (r : Fin m) : |(A *ᵥ z) r| ≤ l1ToLinftySeminorm m n A * ∑ c : Fin n, |z c| := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_entry_le_l1ToLinftySeminorm A r c)
    (abs_nonneg (z c))

/-- **Operator-norm characterization of `l1ToLinftySeminorm`** (`arXiv:2505.13416v1`, line 270). -/
theorem l1ToLinftySeminorm_le_iff_opNorm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (ht : 0 ≤ t) : l1ToLinftySeminorm m n A ≤ t ↔
      ∀ z : Fin n → ℝ, (∑ c : Fin n, |z c| ≤ 1) → ∀ r : Fin m, |(A *ᵥ z) r| ≤ t := by
  refine ⟨fun h z hz r ↦ (abs_mulVec_le_l1ToLinftySeminorm_mul_l1 A z r).trans
    ((mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
      (mul_le_of_le_one_right ht hz)), fun h ↦ (l1ToLinftySeminorm_le_iff ht).mpr fun r c ↦ ?_⟩
  have hmul : (A *ᵥ Pi.single c (1 : ℝ)) r = A r c := by simp
  simpa [hmul] using h (Pi.single c 1) (sum_abs_single_one c).le r

private lemma mulVec_pi_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {z : Fin n → ℝ}
    (hz : ∑ c : Fin n, |z c| ≤ 1) : ‖A *ᵥ z‖ ≤ l1ToLinftySeminorm m n A :=
  (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun r ↦ by
    simpa [Real.norm_eq_abs] using
      (l1ToLinftySeminorm_le_iff_opNorm (apply_nonneg _ _)).mp le_rfl z hz r

/-- **Variational `1 → ∞` operator-norm formula**: `sup_{‖z‖_1 ≤ 1} ‖A *ᵥ z‖_∞`. -/
theorem l1ToLinftySeminorm_eq_sSup_opNorm (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    l1ToLinftySeminorm m n A =
      sSup {v : ℝ | ∃ z : Fin n → ℝ, (∑ c : Fin n, |z c| ≤ 1) ∧ v = ‖A *ᵥ z‖} := by
  set S := {v : ℝ | ∃ z : Fin n → ℝ, (∑ c : Fin n, |z c| ≤ 1) ∧ v = ‖A *ᵥ z‖}
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, by simp, by simp⟩
  have hbdd : BddAbove S := ⟨l1ToLinftySeminorm m n A, fun _ ⟨z, hz, hv⟩ ↦
    hv ▸ mulVec_pi_norm_le A hz⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ fun _ ⟨z, hz, hv⟩ ↦ hv ▸ mulVec_pi_norm_le A hz)
  rw [l1ToLinftySeminorm_le_iff_opNorm (le_csSup hbdd h0_mem)]; intro z hz r
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (A *ᵥ z) r).trans (le_csSup hbdd ⟨z, hz, rfl⟩)

/-- Unit-sphere `1 → ∞` operator-norm formula `sup_{‖z‖_1 = 1} ‖A *ᵥ z‖_∞` for `0 < n`. -/
theorem l1ToLinftySeminorm_eq_sSup_unitSphere (m : ℕ) {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) : l1ToLinftySeminorm m n A =
      sSup {v : ℝ | ∃ z : Fin n → ℝ, (∑ c : Fin n, |z c| = 1) ∧ v = ‖A *ᵥ z‖} := by
  set S := {v : ℝ | ∃ z : Fin n → ℝ, (∑ c : Fin n, |z c| = 1) ∧ v = ‖A *ᵥ z‖}
  have hbdd : BddAbove S := ⟨l1ToLinftySeminorm m n A, fun _ ⟨z, hz, hv⟩ ↦
    hv ▸ mulVec_pi_norm_le A hz.le⟩
  have h0 : 0 ≤ sSup S := (norm_nonneg _).trans
    (le_csSup hbdd ⟨Pi.single ⟨0, hn⟩ 1, sum_abs_single_one _, rfl⟩)
  refine le_antisymm ((l1ToLinftySeminorm_le_iff h0).mpr fun r c ↦ ?_)
    (csSup_le ⟨_, Pi.single ⟨0, hn⟩ 1, sum_abs_single_one _, rfl⟩ fun _ ⟨z, hz, hv⟩ ↦
      hv ▸ mulVec_pi_norm_le A hz.le)
  have hmul : (A *ᵥ Pi.single c (1 : ℝ)) r = A r c := by simp
  exact (by simpa [Real.norm_eq_abs, hmul] using norm_le_pi_norm (A *ᵥ Pi.single c (1 : ℝ)) r :
    |A r c| ≤ _).trans (le_csSup hbdd ⟨Pi.single c 1, sum_abs_single_one c, rfl⟩)

theorem isDefinite_l1ToLinftySeminorm (m n : ℕ) : (l1ToLinftySeminorm m n).IsDefinite := by
  rw [Seminorm.isDefinite_iff]; intro A hA; ext r c
  exact abs_nonpos_iff.mp ((abs_entry_le_l1ToLinftySeminorm A r c).trans_eq hA)

/-- Element-wise sign matrix `sign(G)` (`arXiv:2505.13416v1`, lines 285, 631, 650, 661). -/
noncomputable def matrixSign {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ Real.sign (G r c)
lemma matrixSign_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    matrixSign G = Matrix.of fun r c ↦ Real.sign (G r c) := by rfl
@[simp] lemma matrixSign_apply {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (c : Fin n) :
    matrixSign G r c = Real.sign (G r c) := by rfl

theorem l1ToLinftySeminorm_matrixSign_le_one {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    l1ToLinftySeminorm m n (matrixSign G) ≤ 1 :=
  (l1ToLinftySeminorm_le_iff zero_le_one).mpr fun r c ↦ abs_sign_le_one (G r c)
theorem inner_matrixSign {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    ⟪G, matrixSign G⟫_ℝ = ∑ r : Fin m, ∑ c : Fin n, |G r c| := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ mul_sign_eq_abs (G r c)
theorem measurable_matrixSign (m n : ℕ) : Measurable (matrixSign (m := m) (n := n)) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ measurable_real_sign.comp Matrix.measurable_apply

/-- **`1 → ∞` / entrywise `ℓ_1` duality**:
`dualNorm (l1ToLinftySeminorm m n) G = ∑ r, ∑ c, |G r c|`. -/
theorem dualNorm_l1ToLinftySeminorm (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    dualNorm (l1ToLinftySeminorm m n) G = ∑ r : Fin m, ∑ c : Fin n, |G r c| := by
  have hdef := isDefinite_l1ToLinftySeminorm m n
  refine le_antisymm ((dualNorm_le_iff hdef).mpr fun Z hZ ↦ ?_) ?_
  · rw [mem_seminormBall_zero_iff, l1ToLinftySeminorm_le_iff zero_le_one] at hZ
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ (le_abs_self _).trans
      ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (hZ r c) (abs_nonneg _)).trans_eq
        (mul_one _)))
  · have hle := inner_le_dualNorm_of_mem_unitBall hdef G
      (mem_seminormBall_zero_iff.mpr (l1ToLinftySeminorm_matrixSign_le_one G))
    rwa [inner_matrixSign] at hle

/-- Column-vector (`n = 1`) reduction of `l1ToLinftySeminorm` to `‖fun r ↦ A r 0‖` (line 629). -/
theorem l1ToLinftySeminorm_col (m : ℕ) (A : Matrix (Fin m) (Fin 1) ℝ) :
    l1ToLinftySeminorm m 1 A = ‖fun r : Fin m ↦ A r 0‖ := by
  refine le_antisymm ((l1ToLinftySeminorm_le_iff (norm_nonneg _)).mpr fun r c ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun r ↦ by
      simpa [Real.norm_eq_abs] using abs_entry_le_l1ToLinftySeminorm A r 0)
  rw [Subsingleton.elim c 0, ← Real.norm_eq_abs]; exact norm_le_pi_norm (fun i ↦ A i 0) r

end MatrixSeminorms

/-! ### 2. Layer-wise Normalized GD, Layer-wise SignGD, and Muon (`sec:lmo_examples`) -/

section BaseOptimizers

private lemma inner_normalizedGD_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) {g : E} (hg : g ≠ 0) (t : ℝ) : ⟪g, (x - (t / ‖g‖) • g) - x⟫_ℝ = -t * ‖g‖ := by
  have hgne : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- **Layer-wise Normalized GD LMO** (`arXiv:2505.13416v1`, Appendix C.1, lines 623–627). -/
theorem isLinearMinOracle_normalizedGD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g : E) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (normSeminorm ℝ E) x t) g (x - (t / ‖g‖) • g) := by
  rw [isLinearMinOracle_iff]; refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_seminormBall_iff, sub_sub_cancel_left, map_neg_eq_map, coe_normSeminorm, norm_smul,
      Real.norm_of_nonneg (div_nonneg ht (norm_nonneg g))]
    by_cases hg : g = 0
    · simp [hg, ht]
    · rw [div_mul_cancel₀ t (norm_ne_zero_iff.mpr hg)]
  · rw [mem_seminormBall_iff, coe_normSeminorm] at hz
    by_cases hg : g = 0
    · simp [hg]
    · have hsub := inner_normalizedGD_sub x hg t
      have hcs : -t * ‖g‖ ≤ ⟪g, z - x⟫_ℝ := by
        have h := real_inner_le_norm (-g) (z - x)
        rw [inner_neg_left, norm_neg] at h; linarith [mul_le_mul_of_nonneg_left hz (norm_nonneg g)]
      rw [inner_sub_right] at hsub hcs; linarith

/-- **Uniqueness of Normalized GD LMO** (`arXiv:2505.13416v1`, line 625) when `g ≠ 0`. -/
theorem isLinearMinOracle_normalizedGD_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x g v : E} {t : ℝ} (ht : 0 ≤ t) (hg : g ≠ 0) :
    IsLinearMinOracle (seminormBall (normSeminorm ℝ E) x t) g v ↔ v = x - (t / ‖g‖) • g := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ isLinearMinOracle_normalizedGD x g ht⟩
  rcases isLinearMinOracle_iff.mp hv with ⟨hv_mem, hv_opt⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp [sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hv_mem))]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    set u := x - (t / ‖g‖) • g
    have hv_norm : ‖v - x‖ ≤ t := by simpa using mem_seminormBall_iff.mp hv_mem
    have hv_le : ⟪g, v - x⟫_ℝ ≤ -t * ‖g‖ := by
      have hopt := hv_opt u (isLinearMinOracle_iff.mp (isLinearMinOracle_normalizedGD x g ht)).1
      have hu_inner : ⟪g, u - x⟫_ℝ = -t * ‖g‖ := inner_normalizedGD_sub x hg t
      rw [inner_sub_right] at hu_inner ⊢; linarith
    have hdiff_sq : ‖v - u‖ ^ 2 ≤ 0 := by
      rw [show v - u = (v - x) + (t / ‖g‖) • g by dsimp [u]; abel, norm_add_sq_real,
        inner_smul_right, real_inner_comm g (v - x), norm_smul,
        Real.norm_of_nonneg (div_pos htpos hgpos).le, div_mul_cancel₀ t hgpos.ne']
      have hm := mul_le_mul_of_nonneg_left hv_le (div_pos htpos hgpos).le
      have hc : t / ‖g‖ * (-t * ‖g‖) = -(t ^ 2) := by field_simp
      linarith [pow_le_pow_left₀ (norm_nonneg _) hv_norm 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))

/-- **Column-matrix Normalized GD under `spectralSeminorm m 1`** (`arxiv.tex:623–627`). -/
theorem isLinearMinOracle_normalizedGD_col_iff {m : ℕ} {X G V : Matrix (Fin m) (Fin 1) ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hG : G ≠ 0) :
    IsLinearMinOracle (seminormBall (spectralSeminorm m 1) X t) G V ↔ V = X - (t / ‖G‖) • G := by
  rw [spectralSeminorm_col_eq_normSeminorm]; exact isLinearMinOracle_normalizedGD_iff ht hG

theorem isLinearMinOracle_unitBall_signGD {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    IsLinearMinOracle (seminormBall (l1ToLinftySeminorm m n) 0 1) G (-matrixSign G) := by
  rw [isLinearMinOracle_unitBall_iff (isDefinite_l1ToLinftySeminorm m n)]
  exact ⟨(map_neg_eq_map _ _).trans_le (l1ToLinftySeminorm_matrixSign_le_one G),
    by rw [inner_neg_right, inner_matrixSign, dualNorm_l1ToLinftySeminorm]⟩

/-- **Layer-wise SignGD LMO** (`arXiv:2505.13416v1`, Appendix C.1, lines 629–633). -/
theorem isLinearMinOracle_signGD {m n : ℕ} (X G : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (l1ToLinftySeminorm m n) X t) G (X - t • matrixSign G) := by
  simpa [sub_eq_add_neg, smul_neg] using
    isLinearMinOracle_seminormBall_of_unitBall (isDefinite_l1ToLinftySeminorm m n) (x := X) ht
      (isLinearMinOracle_unitBall_signGD G)

theorem eq_neg_matrixSign_of_isLinearMinOracle_unitBall {m n : ℕ} {G U : Matrix (Fin m) (Fin n) ℝ}
    (hG : ∀ r c, G r c ≠ 0)
    (hU : IsLinearMinOracle (seminormBall (l1ToLinftySeminorm m n) 0 1) G U) :
    U = -matrixSign G := by
  rcases (isLinearMinOracle_unitBall_iff (isDefinite_l1ToLinftySeminorm m n)).mp hU with
    ⟨hU_norm, hU_inner⟩
  rw [l1ToLinftySeminorm_le_iff zero_le_one] at hU_norm
  rw [Matrix.frobenius_real_inner_eq_sum_mul, dualNorm_l1ToLinftySeminorm] at hU_inner
  have hsum_zero : ∑ r : Fin m, ∑ c : Fin n, (|G r c| + G r c * U r c) = 0 := by
    simp only [Finset.sum_add_distrib]; linarith
  have hnn : ∀ (r : Fin m) (c : Fin n), 0 ≤ |G r c| + G r c * U r c := fun r c ↦ by
    linarith [neg_abs_le (G r c * U r c), (abs_mul (G r c) (U r c)).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (hU_norm r c))]
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    Finset.sum_nonneg fun c _ ↦ hnn r c).mp hsum_zero
  ext r c
  have hrc := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hnn r c').mp
    (houter r (Finset.mem_univ r)) c (Finset.mem_univ c)
  simpa using mul_left_cancel₀ (hG r c)
    (show G r c * U r c = G r c * (-Real.sign (G r c)) by rw [mul_neg, mul_sign_eq_abs]; linarith)

theorem isLinearMinOracle_signGD_col {m : ℕ} (X G : Matrix (Fin m) (Fin 1) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (l1ToLinftySeminorm m 1) X t) G (X - t • matrixSign G) :=
  isLinearMinOracle_signGD X G ht

theorem isLinearMinOracle_unitBall_muon {m n r : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD G) :
    IsLinearMinOracle (seminormBall (spectralSeminorm m n) 0 1) G (-(D.U * D.Vᵀ)) := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D G).mp hD with ⟨hU, hV, hs, hG⟩
  rw [isLinearMinOracle_unitBall_iff (isDefinite_spectralSeminorm m n)]
  refine ⟨?_, by rw [inner_neg_right, real_inner_comm, frobenius_inner_eq_trace_transpose_mul,
      Matrix.trace_transpose_mul_of_svd hU hV hs hG, dualNorm_spectralSeminorm]⟩
  rw [map_neg_eq_map, spectralSeminorm_apply]
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.spectralNorm_eq_l2OpNorm] using
    Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hU hV

/-- **Muon LMO update** (`arXiv:2505.13416v1`, `eq:muon`, lines 277, 635–639) for any compact SVD
`D : Matrix.CompactSVD m n r` satisfying `D.IsCompactSVD G`. -/
theorem isLinearMinOracle_muon {m n r : ℕ} (X G : Matrix (Fin m) (Fin n) ℝ)
    {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD G) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (spectralSeminorm m n) X t) G (X - t • (D.U * D.Vᵀ)) := by
  simpa [sub_eq_add_neg, smul_neg] using
    isLinearMinOracle_seminormBall_of_unitBall (isDefinite_spectralSeminorm m n) (x := X) ht
      (isLinearMinOracle_unitBall_muon G hD)

theorem isLinearMinOracle_muon_canonicalThinSVD {m n : ℕ} (X G : Matrix (Fin m) (Fin n) ℝ)
    {t : ℝ} (ht : 0 ≤ t) : IsLinearMinOracle (seminormBall (spectralSeminorm m n) X t) G
      (X - t • ((Matrix.canonicalThinSVD G).U * (Matrix.canonicalThinSVD G).Vᵀ)) :=
  isLinearMinOracle_muon X G (Matrix.isOrderedThinSVD_canonicalThinSVD G).1 ht

theorem exists_reducedCompactSVD {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : Matrix.CompactSVD m n G.rank, D.IsCompactSVD G ∧ ∀ k : Fin G.rank, 0 < D.s k := by
  obtain ⟨U, V, σ, hU, hV, hσ, hG⟩ := Matrix.exists_compactSVD_pos G
  exact ⟨⟨U, σ, V⟩,
    (Matrix.CompactSVD.isCompactSVD_iff ⟨U, σ, V⟩ G).mpr ⟨hU, hV, fun k ↦ (hσ k).le, hG⟩, hσ⟩

end BaseOptimizers

/-! ### 3. Unconstrained Scion (`unScion`) for LLM Training (`eq:scion_llm_main`, `eq:scion_llm`) -/

section UnScionLLM

/-- Hidden transformer-block seminorm `√(n / m) ‖·‖_{2 → 2}` (`arXiv:2505.13416v1`, 280, 644). -/
noncomputable def unScionHiddenSeminorm (m n : ℕ) : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  (Real.sqrt ((n : ℝ) / (m : ℝ))).toNNReal • spectralSeminorm m n
lemma unScionHiddenSeminorm_def (m n : ℕ) : unScionHiddenSeminorm m n =
    (Real.sqrt ((n : ℝ) / (m : ℝ))).toNNReal • spectralSeminorm m n := by rfl
@[simp] lemma unScionHiddenSeminorm_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    unScionHiddenSeminorm m n A = Real.sqrt ((n : ℝ) / (m : ℝ)) * A.spectralNorm := by
  rw [unScionHiddenSeminorm, smul_apply, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), spectralSeminorm_apply]

private lemma unScionHiddenScale_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < (Real.sqrt ((n : ℝ) / (m : ℝ))).toNNReal :=
  Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)))

theorem isDefinite_unScionHiddenSeminorm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (unScionHiddenSeminorm m n).IsDefinite :=
  (isDefinite_spectralSeminorm m n).smul_of_pos (unScionHiddenScale_pos hm hn)

theorem dualNorm_unScionHiddenSeminorm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    dualNorm (unScionHiddenSeminorm m n) G = Real.sqrt ((m : ℝ) / (n : ℝ)) * G.nuclearNorm := by
  rw [unScionHiddenSeminorm, dualNorm_smul_seminorm (isDefinite_spectralSeminorm m n)
    (unScionHiddenScale_pos hm hn), Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    inv_sqrt_div (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm), dualNorm_spectralSeminorm]

/-- **unScion LLM hidden-layer LMO update** (`eq:scion_llm_main` line 284, `eq:scion_llm` 649). -/
theorem isLinearMinOracle_unScionHidden {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X G : Matrix (Fin m) (Fin n) ℝ) {D : Matrix.CompactSVD m n r} (hD : D.IsCompactSVD G)
    {t : ℝ} (ht : 0 ≤ t) : IsLinearMinOracle (seminormBall (unScionHiddenSeminorm m n) X t) G
      (X - (t * Real.sqrt ((m : ℝ) / (n : ℝ))) • (D.U * D.Vᵀ)) := by
  rw [unScionHiddenSeminorm, seminormBall_smul_eq _ (unScionHiddenScale_pos hm hn),
    Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    div_sqrt_div (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)]
  exact isLinearMinOracle_muon X G hD (mul_nonneg ht (Real.sqrt_nonneg _))

/-- Embedding / output shared layer seminorm `n ‖·‖_{1 → ∞}` (`arXiv:2505.13416v1`, 280, 645). -/
noncomputable def unScionEmbedSeminorm (m n : ℕ) : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  (n : ℝ≥0) • l1ToLinftySeminorm m n
lemma unScionEmbedSeminorm_def (m n : ℕ) :
    unScionEmbedSeminorm m n = (n : ℝ≥0) • l1ToLinftySeminorm m n := by rfl
@[simp] lemma unScionEmbedSeminorm_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    unScionEmbedSeminorm m n A = (n : ℝ) * l1ToLinftySeminorm m n A := by
  rw [unScionEmbedSeminorm, smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast]

theorem isDefinite_unScionEmbedSeminorm (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (unScionEmbedSeminorm m n).IsDefinite :=
  (isDefinite_l1ToLinftySeminorm m n).smul_of_pos (Nat.cast_pos.mpr hn)

theorem dualNorm_unScionEmbedSeminorm (m : ℕ) {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    dualNorm (unScionEmbedSeminorm m n) G = (n : ℝ)⁻¹ * ∑ r : Fin m, ∑ c : Fin n, |G r c| := by
  rw [unScionEmbedSeminorm, dualNorm_smul_seminorm (isDefinite_l1ToLinftySeminorm m n)
    (Nat.cast_pos.mpr hn), NNReal.coe_natCast, dualNorm_l1ToLinftySeminorm]

/-- **unScion embedding / classification-head LMO update** (`eq:scion_llm_main`, `eq:scion_llm`). -/
theorem isLinearMinOracle_unScionEmbed (m : ℕ) {n : ℕ} (hn : 0 < n)
    (X G : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (unScionEmbedSeminorm m n) X t) G
      (X - (t / (n : ℝ)) • matrixSign G) := by
  rw [unScionEmbedSeminorm, seminormBall_smul_eq _ (Nat.cast_pos.mpr hn), NNReal.coe_natCast]
  exact isLinearMinOracle_signGD X G (div_nonneg ht (Nat.cast_nonneg n))

/-- Layer carrier `S_i = ℝ^{m_i × n_i}` for a `(q + 1)`-group LLM parameter space. -/
abbrev UnScionLLMLayer {q : ℕ} (m n : Fin (q + 1) → ℕ) (i : Fin (q + 1)) : Type :=
  Matrix (Fin (m i)) (Fin (n i)) ℝ
/-- Full multi-layer LLM product parameter space `⨂_{i=1}^{q+1} ℝ^{m_i × n_i}` (`PiLp 2`). -/
abbrev UnScionLLMParamSpace {q : ℕ} (m n : Fin (q + 1) → ℕ) : Type := PiLp 2 (UnScionLLMLayer m n)

/-- Multi-layer `unScion` LLM seminorm family (`eq:scion_llm_main` & `eq:scion_llm`). -/
noncomputable def unScionLLMSeminorm {q : ℕ} (m n : Fin (q + 1) → ℕ)
    (i : Fin (q + 1)) : Seminorm ℝ (UnScionLLMLayer m n i) :=
  if i = Fin.last q then unScionEmbedSeminorm (m i) (n i) else unScionHiddenSeminorm (m i) (n i)
lemma unScionLLMSeminorm_def {q : ℕ} (m n : Fin (q + 1) → ℕ) (i : Fin (q + 1)) :
    unScionLLMSeminorm m n i = if i = Fin.last q then unScionEmbedSeminorm (m i) (n i)
      else unScionHiddenSeminorm (m i) (n i) := by rfl
@[simp] lemma unScionLLMSeminorm_castSucc {q : ℕ} (m n : Fin (q + 1) → ℕ) (j : Fin q) :
    unScionLLMSeminorm m n j.castSucc = unScionHiddenSeminorm (m j.castSucc) (n j.castSucc) := by
  simp [unScionLLMSeminorm, Fin.castSucc_ne_last]
@[simp] lemma unScionLLMSeminorm_last {q : ℕ} (m n : Fin (q + 1) → ℕ) :
    unScionLLMSeminorm m n (Fin.last q) =
      unScionEmbedSeminorm (m (Fin.last q)) (n (Fin.last q)) := by simp [unScionLLMSeminorm]

theorem isDefinite_unScionLLMSeminorm {q : ℕ} {m n : Fin (q + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (i : Fin (q + 1)) :
    (unScionLLMSeminorm m n i).IsDefinite := by
  dsimp [unScionLLMSeminorm]; split_ifs
  · exact isDefinite_unScionEmbedSeminorm (m i) (hn i)
  · exact isDefinite_unScionHiddenSeminorm (hm i) (hn i)

/-- Borel-measurable unit-ball LMO family across all `q + 1` layers of `unScion` for LLM. -/
noncomputable def unScionLLMUnitBallLMO {q : ℕ} {m n : Fin (q + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (i : Fin (q + 1)) :
    UnScionLLMLayer m n i → UnScionLLMLayer m n i :=
  canonicalUnitBallLMO (unScionLLMSeminorm m n i) (isDefinite_unScionLLMSeminorm hm hn i)
theorem isMeasurableUnitBallLMO_unScionLLM {q : ℕ} {m n : Fin (q + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) :
    IsMeasurableUnitBallLMO (unScionLLMSeminorm m n) (unScionLLMUnitBallLMO hm hn) :=
  isMeasurableUnitBallLMO_canonical (isDefinite_unScionLLMSeminorm hm hn)

theorem unScionLLMUnitBallLMO_last_eq_of_ne_zero {q : ℕ} {m n : Fin (q + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) {G : UnScionLLMLayer m n (Fin.last q)}
    (hG : ∀ r c, G r c ≠ 0) :
    unScionLLMUnitBallLMO hm hn (Fin.last q) G = -((n (Fin.last q) : ℝ)⁻¹ • matrixSign G) := by
  have hnp : 0 < n (Fin.last q) := hn (Fin.last q)
  have hnpR : (0 : ℝ) < n (Fin.last q) := Nat.cast_pos.mpr hnp
  have hlmo : IsLinearMinOracle (seminormBall (unScionLLMSeminorm m n (Fin.last q)) 0 1) G
      (unScionLLMUnitBallLMO hm hn (Fin.last q) G) :=
    canonicalUnitBallLMO_isLinearMinOracle (isDefinite_unScionLLMSeminorm hm hn (Fin.last q)) G
  rw [unScionLLMSeminorm_last, unScionEmbedSeminorm,
    seminormBall_smul_eq _ (Nat.cast_pos.mpr hnp), NNReal.coe_natCast, one_div] at hlmo
  have hunit := (isLinearMinOracle_seminormBall_iff_unitBall
    (isDefinite_l1ToLinftySeminorm _ _) (inv_pos.mpr hnpR)).mp hlmo
  simp only [inv_inv, sub_zero] at hunit
  simpa [smul_smul, inv_mul_cancel₀ hnpR.ne', smul_neg] using
    congrArg ((n (Fin.last q) : ℝ)⁻¹ • ·) (eq_neg_matrixSign_of_isLinearMinOracle_unitBall hG hunit)

/-- Joint multi-layer LMO verification of `eq:scion_llm_main` / `eq:scion_llm` on `Fin (q + 1)`. -/
theorem isLinearMinOracle_unScionLLM_step {q : ℕ} {m n : Fin (q + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (X G : UnScionLLMParamSpace m n)
    {r : Fin q → ℕ} {D : ∀ j : Fin q, Matrix.CompactSVD (m j.castSucc) (n j.castSucc) (r j)}
    (hD : ∀ j : Fin q, (D j).IsCompactSVD (G j.castSucc))
    {t : Fin (q + 1) → ℝ} (ht : ∀ i, 0 ≤ t i) (i : Fin (q + 1)) :
    IsLinearMinOracle (seminormBall (unScionLLMSeminorm m n i) (X i) (t i)) (G i)
      (Fin.lastCases
        (X (Fin.last q) - (t (Fin.last q) / (n (Fin.last q) : ℝ)) • matrixSign (G (Fin.last q)))
        (fun j ↦ X j.castSucc - (t j.castSucc *
          Real.sqrt ((m j.castSucc : ℝ) / (n j.castSucc : ℝ))) • ((D j).U * (D j).Vᵀ)) i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.lastCases_last, unScionLLMSeminorm_last]
    exact isLinearMinOracle_unScionEmbed _ (hn (Fin.last q)) _ _ (ht (Fin.last q))
  · simp only [Fin.lastCases_castSucc, unScionLLMSeminorm_castSucc]
    exact isLinearMinOracle_unScionHidden (hm j.castSucc) (hn j.castSucc) _ _ (hD j) (ht j.castSucc)

end UnScionLLM

/-! ### 4. Unconstrained Scion (`unScion`) for CNN Training (`eq:scion_cnn`) -/

section UnScionCNN

/-- Bias 1D layer seminorm `√(1 / C_out) ‖·‖_2` on `EuclideanSpace ℝ (Fin C_out)` (line 656). -/
noncomputable def unScionBiasSeminorm (C_out : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin C_out)) :=
  (Real.sqrt (1 / (C_out : ℝ))).toNNReal • normSeminorm ℝ (EuclideanSpace ℝ (Fin C_out))
lemma unScionBiasSeminorm_def (C_out : ℕ) : unScionBiasSeminorm C_out =
    (Real.sqrt (1 / (C_out : ℝ))).toNNReal • normSeminorm ℝ (EuclideanSpace ℝ (Fin C_out)) := by rfl
@[simp] lemma unScionBiasSeminorm_apply (C_out : ℕ) (x : EuclideanSpace ℝ (Fin C_out)) :
    unScionBiasSeminorm C_out x = Real.sqrt (1 / (C_out : ℝ)) * ‖x‖ := by
  rw [unScionBiasSeminorm, smul_apply, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), coe_normSeminorm]

private lemma unScionBiasScale_pos {C_out : ℕ} (hC : 0 < C_out) :
    0 < (Real.sqrt (1 / (C_out : ℝ))).toNNReal :=
  Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr (Nat.cast_pos.mpr hC)))

theorem isDefinite_unScionBiasSeminorm {C_out : ℕ} (hC : 0 < C_out) :
    (unScionBiasSeminorm C_out).IsDefinite :=
  (Seminorm.isDefinite_normSeminorm ℝ _).smul_of_pos (unScionBiasScale_pos hC)

theorem dualNorm_unScionBiasSeminorm {C_out : ℕ} (hC : 0 < C_out)
    (g : EuclideanSpace ℝ (Fin C_out)) :
    dualNorm (unScionBiasSeminorm C_out) g = Real.sqrt (C_out : ℝ) * ‖g‖ := by
  rw [unScionBiasSeminorm, dualNorm_smul_seminorm (Seminorm.isDefinite_normSeminorm ℝ _)
    (unScionBiasScale_pos hC), Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    inv_sqrt_div zero_lt_one (Nat.cast_pos.mpr hC), div_one, dualNorm_normSeminorm]

/-- **unScion CNN bias LMO update** (`arXiv:2505.13416v1`, `eq:scion_cnn`, line 659). -/
theorem isLinearMinOracle_unScionBias {C_out : ℕ} (hC : 0 < C_out)
    (x g : EuclideanSpace ℝ (Fin C_out)) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (unScionBiasSeminorm C_out) x t) g
      (x - (t * Real.sqrt (C_out : ℝ) / ‖g‖) • g) := by
  rw [unScionBiasSeminorm, seminormBall_smul_eq _ (unScionBiasScale_pos hC),
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), div_sqrt_div zero_lt_one (Nat.cast_pos.mpr hC),
    div_one]
  exact isLinearMinOracle_normalizedGD x g (mul_nonneg ht (Real.sqrt_nonneg _))

theorem isLinearMinOracle_unScionBias_iff {C_out : ℕ} (hC : 0 < C_out)
    {x g v : EuclideanSpace ℝ (Fin C_out)} {t : ℝ} (ht : 0 ≤ t) (hg : g ≠ 0) :
    IsLinearMinOracle (seminormBall (unScionBiasSeminorm C_out) x t) g v ↔
      v = x - (t * Real.sqrt (C_out : ℝ) / ‖g‖) • g := by
  rw [unScionBiasSeminorm, seminormBall_smul_eq _ (unScionBiasScale_pos hC),
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), div_sqrt_div zero_lt_one (Nat.cast_pos.mpr hC),
    div_one]
  exact isLinearMinOracle_normalizedGD_iff (mul_nonneg ht (Real.sqrt_nonneg _)) hg

/-- Carrier of 4D convolutional kernel tensors of shape `C_out × C_in × k × k` (`PiLp 2`). -/
abbrev Conv4DTensor (C_out C_in k : ℕ) : Type :=
  PiLp 2 fun _ : Fin C_out ↦ PiLp 2 fun _ : Fin C_in ↦ PiLp 2 fun _ : Fin k ↦
    EuclideanSpace ℝ (Fin k)
private def convColEquiv (C_in k : ℕ) : Fin C_in × (Fin k × Fin k) ≃ Fin (C_in * (k * k)) :=
  (Equiv.prodCongr (Equiv.refl (Fin C_in)) finProdFinEquiv).trans finProdFinEquiv

/-- Linear isometry reshaping `Conv4DTensor C_out C_in k` to `Matrix (Fin C_out) (Fin (C_in * k^2))`
(`arXiv:2505.13416v1`, Appendix C.1, line 656). -/
noncomputable def conv4DToMatrix (C_out C_in k : ℕ) :
    Conv4DTensor C_out C_in k ≃ₗᵢ[ℝ] Matrix (Fin C_out) (Fin (C_in * (k * k))) ℝ where
  toFun X := Matrix.of fun o col ↦
    let p := (convColEquiv C_in k).symm col; X o p.1 p.2.1 p.2.2
  invFun M := WithLp.toLp 2 fun o ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a ↦
    WithLp.toLp 2 fun b ↦ M o (convColEquiv C_in k (i, (a, b)))
  left_inv X := by ext o i a b; simp [Matrix.of_apply]
  right_inv M := by ext o col; simp [Matrix.of_apply]
  map_add' _ _ := by ext o col; rfl
  map_smul' _ _ := by ext o col; rfl
  norm_map' X := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, ← (convColEquiv C_in k).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.of_apply, Real.norm_eq_abs, sq_abs]

/-- Convolutional 4D layer seminorm `k^2 √(C_in / C_out) ‖reshape(·)‖_{2 → 2}` (line 656). -/
noncomputable def unScionConvSeminorm (C_out C_in k : ℕ) :
    Seminorm ℝ (Conv4DTensor C_out C_in k) :=
  (((k : ℝ) ^ 2 * Real.sqrt ((C_in : ℝ) / (C_out : ℝ))).toNNReal •
    spectralSeminorm C_out (C_in * (k * k))).comp
      (conv4DToMatrix C_out C_in k).toLinearEquiv.toLinearMap
lemma unScionConvSeminorm_def (C_out C_in k : ℕ) :
    unScionConvSeminorm C_out C_in k =
      (((k : ℝ) ^ 2 * Real.sqrt ((C_in : ℝ) / (C_out : ℝ))).toNNReal •
        spectralSeminorm C_out (C_in * (k * k))).comp
          (conv4DToMatrix C_out C_in k).toLinearEquiv.toLinearMap := by rfl
@[simp] lemma unScionConvSeminorm_apply (C_out C_in k : ℕ) (X : Conv4DTensor C_out C_in k) :
    unScionConvSeminorm C_out C_in k X = (k : ℝ) ^ 2 * Real.sqrt ((C_in : ℝ) / (C_out : ℝ)) *
      (conv4DToMatrix C_out C_in k X).spectralNorm := by
  have hnn := mul_nonneg (sq_nonneg (k : ℝ)) (Real.sqrt_nonneg ((C_in : ℝ) / (C_out : ℝ)))
  rw [unScionConvSeminorm, Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ hnn, spectralSeminorm_apply]; rfl

private lemma unScionConvScale_pos {C_out C_in k : ℕ} (hCout : 0 < C_out) (hCin : 0 < C_in)
    (hk : 0 < k) : 0 < (k : ℝ) ^ 2 * Real.sqrt ((C_in : ℝ) / (C_out : ℝ)) :=
  mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hk))
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hCin) (Nat.cast_pos.mpr hCout)))

theorem isDefinite_unScionConvSeminorm {C_out C_in k : ℕ} (hCout : 0 < C_out) (hCin : 0 < C_in)
    (hk : 0 < k) : (unScionConvSeminorm C_out C_in k).IsDefinite :=
  isDefinite_comp_linearIsometryEquiv ((isDefinite_spectralSeminorm _ _).smul_of_pos
    (Real.toNNReal_pos.mpr (unScionConvScale_pos hCout hCin hk))) (conv4DToMatrix C_out C_in k)

theorem dualNorm_unScionConvSeminorm {C_out C_in k : ℕ} (hCout : 0 < C_out) (hCin : 0 < C_in)
    (hk : 0 < k) (G : Conv4DTensor C_out C_in k) :
    dualNorm (unScionConvSeminorm C_out C_in k) G = (1 / (k : ℝ) ^ 2) *
      Real.sqrt ((C_out : ℝ) / (C_in : ℝ)) * (conv4DToMatrix C_out C_in k G).nuclearNorm := by
  have hc_pos := unScionConvScale_pos hCout hCin hk
  have hc := Real.toNNReal_pos.mpr hc_pos
  rw [unScionConvSeminorm, dualNorm_comp_linearIsometryEquiv
      ((isDefinite_spectralSeminorm _ _).smul_of_pos hc),
    dualNorm_smul_seminorm (isDefinite_spectralSeminorm _ _) hc, Real.coe_toNNReal _ hc_pos.le,
    mul_inv, inv_sqrt_div (Nat.cast_pos.mpr hCin) (Nat.cast_pos.mpr hCout),
    dualNorm_spectralSeminorm, one_div]

/-- **unScion CNN 4D convolutional LMO update** (`arXiv:2505.13416v1`, `eq:scion_cnn`, 660). -/
theorem isLinearMinOracle_unScionConv {C_out C_in k r : ℕ} (hCout : 0 < C_out) (hCin : 0 < C_in)
    (hk : 0 < k) (X G : Conv4DTensor C_out C_in k)
    {D : Matrix.CompactSVD C_out (C_in * (k * k)) r}
    (hD : D.IsCompactSVD (conv4DToMatrix C_out C_in k G)) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (unScionConvSeminorm C_out C_in k) X t) G
      (X - (t / (k : ℝ) ^ 2 * Real.sqrt ((C_out : ℝ) / (C_in : ℝ))) •
        (conv4DToMatrix C_out C_in k).symm (D.U * D.Vᵀ)) := by
  have hc_pos := unScionConvScale_pos hCout hCin hk
  set s := t / (k : ℝ) ^ 2 * Real.sqrt ((C_out : ℝ) / (C_in : ℝ))
  have hsymm : (conv4DToMatrix C_out C_in k).symm
      (conv4DToMatrix C_out C_in k X - s • (D.U * D.Vᵀ)) =
      X - s • (conv4DToMatrix C_out C_in k).symm (D.U * D.Vᵀ) := by
    rw [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
  rw [unScionConvSeminorm_def, ← hsymm]
  refine isLinearMinOracle_comp_linearIsometryEquiv _ (conv4DToMatrix C_out C_in k) ?_
  rw [seminormBall_smul_eq _ (Real.toNNReal_pos.mpr hc_pos), Real.coe_toNNReal _ hc_pos.le,
    ← div_div, div_sqrt_div (Nat.cast_pos.mpr hCin) (Nat.cast_pos.mpr hCout)]
  exact isLinearMinOracle_muon _ _ hD
    (mul_nonneg (div_nonneg ht (sq_nonneg _)) (Real.sqrt_nonneg _))

/-- **unScion CNN classification-head LMO update** (`arXiv:2505.13416v1`, `eq:scion_cnn`, 661). -/
theorem isLinearMinOracle_unScionCNNHead (m : ℕ) {n : ℕ} (hn : 0 < n)
    (X G : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsLinearMinOracle (seminormBall (unScionEmbedSeminorm m n) X t) G
      (X - (t / (n : ℝ)) • matrixSign G) :=
  isLinearMinOracle_unScionEmbed m hn X G ht

end UnScionCNN

end Papers.arxiv_2505_13416
