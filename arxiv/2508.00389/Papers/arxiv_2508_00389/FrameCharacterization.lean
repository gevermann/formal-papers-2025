module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Krishan Malhotra, Manisha Chhillar,
   Lalit Kumar Vashisht, "Discrete frames of non-uniform shifts in frequency domain",
   arXiv:2508.00389, https://arxiv.org/abs/2508.00389. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00389.FrequencyFolding
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Characterization of Matrix-Valued Discrete Frames of Nonuniform Shifts (`arXiv:2508.00389v1`)

Folded frequency-domain energy identity, exact characterization of matrix-valued discrete frames of
nonuniform shifts, dimension obstruction when $2p < 4 N n^2$, and the $16$-generator Parseval DFNS
witness on $\ell^2(\{0, 1/2\} + 2\mathbb{Z}, \mathcal{M}_2)$.

## Main declarations

- `summable_norm_inner_shiftOp_sq`, `lem_Blem12`, `lem_Blem12_Ico`
- `thm_MainthmI`, `not_isMatrixDFNS_of_two_mul_lt`
- `validParsevalFreq`, `validParsevalSeq`, `norm_fourierEquiv_validParsevalSeq_ae`,
  `isMatrixDFNS_validParsevalSeq`

## Source correspondence

- `lalitkv-2.tex` L478–656 (`\label{Blem12}`, Lemma 2.11): `summable_norm_inner_shiftOp_sq`,
  `lem_Blem12`, `lem_Blem12_Ico`
- `lalitkv-2.tex` L658–792 (`\label{MainthmI}`, Theorem 2.12): `thm_MainthmI`
- `lalitkv-2.tex` L794–815 (`\label{Ex3.10}`, Example 2.13): `not_isMatrixDFNS_of_two_mul_lt`,
  `validParsevalFreq`, `validParsevalSeq`, `norm_fourierEquiv_validParsevalSeq_ae`,
  `isMatrixDFNS_validParsevalSeq`

## Formalization Notes

In `lalitkv-2.tex` L794–815 (Example 2.13), $p = 8$ violates $2p \ge 4 N n^2 = 32$
(`not_isMatrixDFNS_of_two_mul_lt`); `validParsevalSeq` ($p = 16$) provides the repaired Parseval
DFNS (`isMatrixDFNS_validParsevalSeq`; see `README.md#formalization-notes` §1).
-/

public noncomputable section
namespace Papers.arxiv_2508_00389
open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Frobenius lp

/-! ### 1. Folded Frequency-Domain Energy Identity -/

private abbrev foldIoo (N : ℕ) : Set ℝ := Set.Ioo (0 : ℝ) (1 / (4 * (N : ℝ)))
private def gammaActionVec {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (x : ℝ)
    (w : Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N))) : EuclideanSpace ℂ (Fin (2 * p)) :=
  ∑ m : Fin n, ∑ k : Fin n, WithLp.toLp 2 ((gammaMat hN hr f m k x)ᴴ *ᵥ (w m k).ofLp)
private def expScaled4N (N : ℕ) (l : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * ((4 * (N : ℝ)) * (l : ℝ) * x)))
private lemma hasSum_prod_of_slices {α β : Type*} [Fintype β] {f : α → β → ℝ} {S : β → ℝ}
    (h : ∀ b : β, HasSum (fun a : α ↦ f a b) (S b)) :
    HasSum (fun q : α × β ↦ f q.1 q.2) (∑ b : β, S b) := by
  classical
  refine (hasSum_sum (f := fun b : β ↦ fun q : α × β ↦ if q.2 = b then f q.1 b else 0)
    fun b _ ↦ ?_).congr_fun fun ⟨a, b'⟩ ↦ by simp
  refine ((Prod.mk_left_injective b).hasSum_iff
    (f := fun q : α × β ↦ if q.2 = b then f q.1 b else 0) ?_).mp ((h b).congr_fun fun a ↦ by simp)
  rintro ⟨a, b'⟩ hne; simp [show b' ≠ b from fun h' ↦ hne ⟨a, congrArg (Prod.mk a) h'.symm⟩]
private lemma continuous_matEntry {n : ℕ} (m k : Fin n) : Continuous (fun M : Mat n ↦ M m k) :=
  (continuous_apply k).comp (continuous_apply m)
private lemma continuous_phaseVec_entry (N : ℕ) (r : ℤ) (idx : Fin (4 * N)) :
    Continuous (fun x : ℝ ↦ phaseVec N r x idx) := by
  rw [show (fun x : ℝ ↦ phaseVec N r x idx) = fun x : ℝ ↦
    Complex.exp (4 * Real.pi * Complex.I * (r : ℂ) *
      (((x + ((idx.1 % (2 * N) : ℕ) : ℝ) / (4 * (N : ℝ))) : ℝ) : ℂ)) from
    funext fun x ↦ by rw [phaseVec_apply]]; fun_prop
private lemma norm_phaseVec_entry (N : ℕ) (r : ℤ) (x : ℝ) (idx : Fin (4 * N)) :
    ‖phaseVec N r x idx‖ = 1 := by
  rw [phaseVec_apply, show 4 * (Real.pi : ℂ) * Complex.I * (r : ℂ) *
    (((x + ((idx.1 % (2 * N) : ℕ) : ℝ) / (4 * (N : ℝ))) : ℝ) : ℂ) =
    ((4 * Real.pi * (r : ℝ) * (x + ((idx.1 % (2 * N) : ℕ) : ℝ) / (4 * (N : ℝ))) : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma norm_expScaled4N (N : ℕ) (l : ℤ) (x : ℝ) : ‖expScaled4N N l x‖ = 1 := by
  rw [expScaled4N, show -(2 * (Real.pi : ℂ) * Complex.I * ((4 * (N : ℝ)) * (l : ℝ) * x)) =
    ((-(2 * Real.pi * (4 * (N : ℝ) * (l : ℝ) * x)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma memLp_comp_omegaFoldPt {E : Type*} [NormedAddCommGroup E] {N : ℕ} (hN : 0 < N)
    {φ : ℝ → E} (hφ : MemLp φ 2 (volume.restrict (omegaSet N))) (idx : Fin (4 * N)) :
    MemLp (fun x : ℝ ↦ φ (omegaFoldPt N x idx)) 2 (volume.restrict (foldIoo N)) := by
  have hsub : (fun x : ℝ ↦ omegaFoldPt N x idx) '' foldIoo N ⊆ omegaSet N := by
    rintro _ ⟨x, hx, rfl⟩; exact omegaFoldPt_mem_omegaSet hN ⟨hx.1.le, hx.2⟩ idx
  have hmp : MeasurePreserving (fun x : ℝ ↦ omegaFoldPt N x idx) (volume.restrict (foldIoo N))
      (volume.restrict ((fun x : ℝ ↦ omegaFoldPt N x idx) '' foldIoo N)) := by
    rw [show (fun x : ℝ ↦ omegaFoldPt N x idx) = (· + omegaFoldOffset N idx) from
      funext fun x ↦ omegaFoldPt_eq_add_offset N x idx]
    exact (measurePreserving_add_right volume (omegaFoldOffset N idx)).restrict_image_emb
      (Homeomorph.addRight (omegaFoldOffset N idx)).measurableEmbedding _
  exact (hφ.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp
private lemma ae_norm_fourierEquiv_omegaFoldPt_le {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀) :
    ∀ᵐ x ∂volume.restrict (foldIoo N), ∀ j : Fin p, ∀ idx : Fin (4 * N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx)‖ ≤ b₀ := by
  have hall := (ae_ball_iff (Finset.countable_toSet
    (Finset.univ : Finset (Fin p × Fin (4 * N))))).mpr
    fun q _ ↦ ((ae_omegaSet_iff_forall_omegaFoldPt_Ioo hN _).mp (hF q.1)) q.2
  filter_upwards [hall] with x hx j idx using hx (j, idx) (Finset.mem_univ _)
private lemma cexp_lambdaEquiv_omegaFoldPt {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (l : ℤ)
    (b : Fin 2) (x : ℝ) (idx : Fin (4 * N)) :
    Complex.exp (-(4 * Real.pi * Complex.I * (N : ℝ) * (lambdaEquiv hN hr (l, b) : ℝ) *
      omegaFoldPt N x idx)) =
    (if b = 0 then (1 : ℂ) else star (phaseVec N r x idx)) * expScaled4N N l x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNc : (N : ℂ) * ((r : ℂ) / (N : ℂ)) = (r : ℂ) :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hN0)
  have h4N0 : (4 : ℂ) * (N : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hN0)
  have hc_div : ∀ a : ℂ, (4 * (N : ℂ)) * (a / (4 * (N : ℂ))) = a := fun a ↦ mul_div_cancel₀ a h4N0
  have hc1 : (4 * (N : ℂ)) * ((N : ℂ) / 2) = 2 * (N : ℂ) * (N : ℂ) := by ring
  have hcexp : ∀ {a c : ℂ}, (∃ m : ℤ, a - c = (m : ℂ) * (2 * Real.pi * Complex.I)) →
      Complex.exp a = Complex.exp c := by
    rintro a c ⟨m, hm⟩; rw [show a = c + (m : ℂ) * (2 * Real.pi * Complex.I) by
      linear_combination hm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  fin_cases b
  · rw [Fin.zero_eta, lambdaEquiv_zero, coe_lambdaEven, expScaled4N]
    simp only [↓reduceIte, one_mul]; refine hcexp ?_; by_cases hlt : idx.1 < 2 * N
    · rw [omegaFoldPt_of_lt x hlt]; refine ⟨-(l * (idx.1 : ℤ)), ?_⟩; push_cast
      linear_combination -(2 * Real.pi * Complex.I * (l : ℂ)) * hc_div (idx.1 : ℂ)
    · rw [omegaFoldPt_of_ge x (not_lt.mp hlt)]; set g := idx.1 - 2 * N
      refine ⟨-(2 * (N : ℤ) * (N : ℤ) * l + l * (g : ℤ)), ?_⟩; push_cast
      linear_combination -(2 * Real.pi * Complex.I * (l : ℂ)) * hc1 -
        (2 * Real.pi * Complex.I * (l : ℂ)) * hc_div (g : ℂ)
  · rw [Fin.mk_one, lambdaEquiv_one, coe_lambdaCoset, expScaled4N, phaseVec_apply,
      Complex.star_def, ← Complex.exp_conj]
    simp only [one_ne_zero, ↓reduceIte, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    refine hcexp ?_; by_cases hlt : idx.1 < 2 * N
    · rw [omegaFoldPt_of_lt x hlt, Nat.mod_eq_of_lt hlt]; refine ⟨-(l * (idx.1 : ℤ)), ?_⟩; push_cast
      linear_combination
        -(4 * Real.pi * Complex.I * ((x : ℂ) + (idx.1 : ℂ) / (4 * (N : ℂ)))) * hNc -
        (2 * Real.pi * Complex.I * (l : ℂ)) * hc_div (idx.1 : ℂ)
    · have hge : 2 * N ≤ idx.1 := not_lt.mp hlt; have hlt4 : idx.1 < 4 * N := idx.2
      rw [omegaFoldPt_of_ge x hge, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      set g := idx.1 - 2 * N
      refine ⟨-(r * (N : ℤ) + 2 * (N : ℤ) * (N : ℤ) * l + l * (g : ℤ)), ?_⟩; push_cast
      linear_combination
        -(4 * Real.pi * Complex.I * ((x : ℂ) + (N : ℂ) / 2 + (g : ℂ) / (4 * (N : ℂ)))) * hNc -
        (2 * Real.pi * Complex.I * (l : ℂ)) * hc1 -
        (2 * Real.pi * Complex.I * (l : ℂ)) * hc_div (g : ℂ)
private def foldCoeff {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (g : l2Matrix N r n) (j : Fin p) (b : Fin 2) (x : ℝ) : ℂ :=
  ∑ idx : Fin (4 * N), (if b = 0 then (1 : ℂ) else star (phaseVec N r x idx)) *
    ⟪(fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx),
      (fourierEquiv hN hr g : ℝ → Mat n) (omegaFoldPt N x idx)⟫_ℂ
private lemma gammaMat_action_col {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (g : l2Matrix N r n) (x : ℝ) (j : Fin p) (b : Fin 2) :
    gammaActionVec hN hr f x (fun m k ↦ gfVec hN hr g m k x) ⟨2 * j.1 + b.1, by omega⟩ =
      foldCoeff hN hr f g j b x := by
  have hreord : ∀ φ : Fin n → Fin n → Fin (4 * N) → ℂ,
      (∑ m, ∑ k, ∑ idx, φ m k idx) = ∑ idx, ∑ m, ∑ k, φ m k idx := fun φ ↦ by
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  fin_cases b
  · simp only [Fin.zero_eta, Fin.val_zero, add_zero, ↓reduceIte, one_mul, gammaActionVec,
      WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      gammaMat_even_col, upsilonVec_apply, gfVec_apply, Complex.star_def, foldCoeff,
      Matrix.frobenius_inner_eq_sum_conj_mul]; rw [hreord]
  · simp only [Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte, gammaActionVec, WithLp.ofLp_sum,
      Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, gammaMat_odd_col,
      psiVec_apply, upsilonVec_apply, gfVec_apply, star_mul, Complex.star_def, foldCoeff,
      Matrix.frobenius_inner_eq_sum_conj_mul]
    rw [hreord]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma memLp_foldCoeff {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀)
    (g : l2Matrix N r n) (j : Fin p) (b : Fin 2) :
    MemLp (foldCoeff hN hr f g j b) 2 (volume.restrict (foldIoo N)) := by
  have hFfold := (ae_omegaSet_iff_forall_omegaFoldPt_Ioo hN _).mp (hF j)
  refine memLp_finsetSum Finset.univ fun idx _ ↦ ?_
  have hf_mem := memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr (f j))) idx
  have hg_mem := memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr g)) idx
  have hw_cont : Continuous (fun x : ℝ ↦ if b = 0 then (1 : ℂ) else star (phaseVec N r x idx)) := by
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
    exacts [continuous_const, (continuous_phaseVec_entry N r idx).star]
  have hw_norm : ∀ x : ℝ, ‖if b = 0 then (1 : ℂ) else star (phaseVec N r x idx)‖ = 1 := fun x ↦ by
    by_cases hb0 : b = 0 <;> simp only [hb0, ↓reduceIte, norm_one, norm_star]
    exact norm_phaseVec_entry N r x idx
  refine (hg_mem.const_smul b₀).of_le (hw_cont.aestronglyMeasurable.mul
    (AEStronglyMeasurable.inner (𝕜 := ℂ) hf_mem.aestronglyMeasurable
      hg_mem.aestronglyMeasurable)) ?_
  filter_upwards [hFfold idx] with x hx
  rw [norm_mul, hw_norm, one_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hb₀.le]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
private lemma inner_shiftOp_lambdaEquiv_eq_integral {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {n p : ℕ} (f : Fin p → l2Matrix N r n) (g : l2Matrix N r n) (j : Fin p) (l : ℤ) (b : Fin 2) :
    ⟪shiftOp N r (lambdaEquiv hN hr (l, b)) (f j), g⟫_ℂ =
      ∫ x in foldIoo N, foldCoeff hN hr f g j b x * expScaled4N N l x := by
  let ν := lambdaEquiv hN hr (l, b)
  have hintΩ : IntegrableOn (fun x : ℝ ↦
      (∑ m : Fin n, ∑ k : Fin n, conj ((fourierEquiv hN hr (f j) : ℝ → Mat n) x m k) *
        (fourierEquiv hN hr g : ℝ → Mat n) x m k) *
        Complex.exp (-(4 * Real.pi * Complex.I * (N : ℝ) * (ν : ℝ) * x))) (omegaSet N) volume := by
    refine (L2.integrable_inner (fourierEquiv hN hr (shiftOp N r ν (f j)))
      (fourierEquiv hN hr g)).congr ?_
    filter_upwards [fourierEquiv_shiftOp_ae hN hr ν (f j)] with x hx
    rw [hx, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_eq_sum_conj_mul,
      ← Complex.exp_conj, mul_comm]
    congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; congr 1; ring
  rw [inner_shiftOp_eq_integral hN hr, integral_omegaSet_eq_sum_Ioo hN hintΩ]
  let w : Fin (4 * N) → ℝ → ℂ := fun idx x ↦
    (if b = 0 then (1 : ℂ) else star (phaseVec N r x idx)) * expScaled4N N l x
  have hwc : ∀ idx, Continuous (w idx) := fun idx ↦ by
    dsimp only [w, expScaled4N]; by_cases hb0 : b = 0 <;> simp only [hb0, ↓reduceIte]
    exacts [by fun_prop, (continuous_phaseVec_entry N r idx).star.mul (by fun_prop)]
  have hint : ∀ idx : Fin (4 * N), IntegrableOn (fun x : ℝ ↦
      ⟪(fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx),
        (fourierEquiv hN hr g : ℝ → Mat n) (omegaFoldPt N x idx)⟫_ℂ * w idx x)
      (foldIoo N) volume := fun idx ↦ by
    have h1 := memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr (f j))) idx
    have h2 := memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr g)) idx
    refine (h1.norm.integrable_mul h2.norm).mono'
      ((AEStronglyMeasurable.inner (𝕜 := ℂ) h1.aestronglyMeasurable
        h2.aestronglyMeasurable).mul (hwc idx).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hwn : ‖w idx x‖ = 1 := by
      dsimp only [w]; by_cases hb0 : b = 0 <;>
        simp only [hb0, ↓reduceIte, one_mul, norm_mul, norm_star]
      exacts [norm_expScaled4N N l x, by rw [norm_phaseVec_entry, norm_expScaled4N, one_mul]]
    rw [norm_mul, Pi.mul_apply, hwn, mul_one]; exact norm_inner_le_norm _ _
  refine (Finset.sum_congr rfl fun idx _ ↦
    setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_).trans
      ((integral_finsetSum Finset.univ fun idx _ ↦ hint idx).symm.trans
        (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_))
  · dsimp only [ν]
    rw [← Matrix.frobenius_inner_eq_sum_conj_mul, cexp_lambdaEquiv_omegaFoldPt hN hr]
  · simp only [foldCoeff, Finset.sum_mul, w]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasSum_scaled_inner_shiftOp {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀) (g : l2Matrix N r n) :
    HasSum
      (fun idx : Lambda N r × Fin p ↦ (4 * (N : ℝ)) * ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2)
      (∑ j : Fin p, ∑ b : Fin 2, ∫ x in foldIoo N, ‖foldCoeff hN hr f g j b x‖ ^ 2) := by
  have hb : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  let term : ℤ × Fin 2 → Fin p → ℝ := fun k j ↦
    (4 * (N : ℝ)) * ‖⟪shiftOp N r (lambdaEquiv hN hr k) (f j), g⟫_ℂ‖ ^ 2
  have hj : ∀ j : Fin p, HasSum (fun k : ℤ × Fin 2 ↦ term k j)
      (∑ b : Fin 2, ∫ x in foldIoo N, ‖foldCoeff hN hr f g j b x‖ ^ 2) := fun j ↦
    hasSum_prod_of_slices (f := fun l b ↦ term (l, b) j) fun b ↦
      (MeasureTheory.hasSum_norm_sq_integral_expScaled_Ioo hb 0
        (memLp_foldCoeff hN hr hb₀ hF g j b)).congr_fun fun l ↦ by
        dsimp only [term]; rw [inner_shiftOp_lambdaEquiv_eq_integral]
        simp only [expScaled4N, foldIoo, Complex.ofReal_zero, add_zero, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
  exact ((Equiv.prodCongr (lambdaEquiv hN hr) (Equiv.refl (Fin p))).hasSum_iff).mp
    (hasSum_prod_of_slices hj)

/-- Summability of the squared analysis coefficients $|\langle \mathcal{D}_{2N\lambda}\mathbf{f}_j,
\mathbf{g}\rangle|^2$ under an almost-everywhere Fourier norm bound. -/
theorem summable_norm_inner_shiftOp_sq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀)
    (g : l2Matrix N r n) :
    Summable (fun idx : Lambda N r × Fin p ↦ ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) := by
  have hb : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  refine ((hasSum_scaled_inner_shiftOp hN hr hb₀ hF g).summable.mul_left
    (4 * (N : ℝ))⁻¹).congr fun idx ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- Folded frequency-domain analysis-energy identity on `(0, 1/(4N))`. -/
theorem lem_Blem12 {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀)
    (g : l2Matrix N r n) :
    4 * (N : ℝ) *
      (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) =
    ∫ x in Set.Ioo (0 : ℝ) (1 / (4 * (N : ℝ))),
      ‖∑ m : Fin n, ∑ k : Fin n,
        WithLp.toLp 2 ((gammaMat hN hr f m k x)ᴴ *ᵥ (gfVec hN hr g m k x).ofLp)‖ ^ 2 := by
  rw [← tsum_mul_left, (hasSum_scaled_inner_shiftOp hN hr hb₀ hF g).tsum_eq]
  have hint : ∀ (j : Fin p) (b : Fin 2),
      IntegrableOn (fun x : ℝ ↦ ‖foldCoeff hN hr f g j b x‖ ^ 2) (foldIoo N) volume :=
    fun j b ↦ (memLp_foldCoeff hN hr hb₀ hF g j b).norm.integrable_sq
  have hsum_int :
      (∑ j : Fin p, ∑ b : Fin 2, ∫ x in foldIoo N, ‖foldCoeff hN hr f g j b x‖ ^ 2) =
      ∫ x in foldIoo N, ∑ j : Fin p, ∑ b : Fin 2, ‖foldCoeff hN hr f g j b x‖ ^ 2 := by
    simp_rw [← integral_finsetSum Finset.univ fun b _ ↦ hint _ b]
    exact (integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint j b).symm
  rw [hsum_int]; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  change _ = ‖gammaActionVec hN hr f x (fun m k ↦ gfVec hN hr g m k x)‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  let e : Fin p × Fin 2 ≃ Fin (2 * p) :=
    { toFun := fun q ↦ ⟨2 * q.1.1 + q.2.1, by omega⟩
      invFun := fun col ↦ (⟨col.1 / 2, by omega⟩, ⟨col.1 % 2, by omega⟩)
      left_inv := fun ⟨j, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun col ↦ by ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp only [e, Equiv.coe_fn_mk, gammaMat_action_col]

/-- Half-open interval version of `lem_Blem12` on `[0, 1/(4N))`. -/
theorem lem_Blem12_Ico {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀)
    (g : l2Matrix N r n) :
    4 * (N : ℝ) *
      (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) =
    ∫ x in Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))),
      ‖∑ m : Fin n, ∑ k : Fin n,
        WithLp.toLp 2 ((gammaMat hN hr f m k x)ᴴ *ᵥ (gfVec hN hr g m k x).ofLp)‖ ^ 2 := by
  rw [lem_Blem12 hN hr hb₀ hF g, setIntegral_congr_set Ioo_ae_eq_Ico]

/-! ### 2. Necessary and Sufficient Characterization of Matrix-Valued DFNS -/

private lemma integrableOn_const_mul_sum_norm_gfVec_sq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {n : ℕ} (c : ℝ) (g : l2Matrix N r n) :
    IntegrableOn (fun x : ℝ ↦ c * ∑ m : Fin n, ∑ k : Fin n, ‖gfVec hN hr g m k x‖ ^ 2)
      (foldIoo N) volume := by
  refine Integrable.const_mul (integrable_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ ?_) _
  rw [show (fun x : ℝ ↦ ‖gfVec hN hr g m k x‖ ^ 2) = fun x : ℝ ↦
    ∑ idx : Fin (4 * N), ‖(fourierEquiv hN hr g : ℝ → Mat n) (omegaFoldPt N x idx) m k‖ ^ 2 from
    funext fun x ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp [gfVec_apply]]
  refine integrable_finsetSum Finset.univ fun idx _ ↦ ?_
  have hcomp := memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr g)) idx
  refine hcomp.norm.integrable_sq.mono'
    (((continuous_matEntry m k).comp_aestronglyMeasurable hcomp.aestronglyMeasurable).norm.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm _ m k) 2

private lemma integral_sum_norm_gfVec_sq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (g : l2Matrix N r n) :
    (∫ x in foldIoo N, ∑ m : Fin n, ∑ k : Fin n, ‖gfVec hN hr g m k x‖ ^ 2) = ‖g‖ ^ 2 := by
  rw [← norm_fourierEquiv hN hr g, norm_L2Matrix_sq,
    integral_omegaSet_eq_sum_Ioo hN (Lp.memLp (fourierEquiv hN hr g)).norm.integrable_sq,
    ← integral_finsetSum Finset.univ fun idx _ ↦
      (memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr g)) idx).norm.integrable_sq]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  simp_rw [PiLp.norm_sq_eq_of_L2, gfVec_apply, norm_mat_sq]
  rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm (f := fun (k : Fin n) (idx : Fin (4 * N)) ↦
    ‖(fourierEquiv hN hr g : ℝ → Mat n) (omegaFoldPt N x idx) m k‖ ^ 2), Finset.sum_comm]

private lemma norm_gammaMat_action_sq_le {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) {b₀ : ℝ} (hb₀ : 0 < b₀) (x : ℝ)
    (hbnd : ∀ j : Fin p, ∀ idx : Fin (4 * N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx)‖ ≤ b₀)
    (w : Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N))) :
    ‖gammaActionVec hN hr f x w‖ ^ 2 ≤
      (2 * (p : ℝ) * (4 * (N : ℝ) * (n : ℝ) ^ 2 * b₀ ^ 2)) *
        ∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hcol_le : ∀ col : Fin (2 * p), ‖(gammaActionVec hN hr f x w) col‖ ^ 2 ≤
      (4 * (N : ℝ) * (n : ℝ) ^ 2 * b₀ ^ 2) * ∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2 := by
    intro col; let j : Fin p := ⟨col.1 / 2, by omega⟩
    have hg : ∀ m k : Fin n, ∀ idx : Fin (4 * N), ‖gammaMat hN hr f m k x idx col‖ ≤ b₀ := by
      intro m k idx; have he := (Matrix.norm_apply_le_frobenius_norm _ m k).trans (hbnd j idx)
      by_cases hmod : col.1 % 2 = 0
      · rw [show col = ⟨2 * j.1, by omega⟩ by ext; dsimp [j]; omega,
          gammaMat_even_col, upsilonVec_apply]; exact he
      · rw [show col = ⟨2 * j.1 + 1, by omega⟩ by ext; dsimp [j]; omega, gammaMat_odd_col,
          psiVec_apply, norm_mul, norm_phaseVec_entry, one_mul, upsilonVec_apply]; exact he
    simp only [gammaActionVec, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Complex.star_def]
    rw [show (∑ m : Fin n, ∑ k : Fin n, ∑ idx : Fin (4 * N),
        (starRingEnd ℂ) (gammaMat hN hr f m k x idx col) * w m k idx) =
      ∑ t : (Fin n × Fin n) × Fin (4 * N),
        (starRingEnd ℂ) (gammaMat hN hr f t.1.1 t.1.2 x t.2 col) * w t.1.1 t.1.2 t.2 by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]]
    have hns : ‖∑ t : (Fin n × Fin n) × Fin (4 * N),
          (starRingEnd ℂ) (gammaMat hN hr f t.1.1 t.1.2 x t.2 col) * w t.1.1 t.1.2 t.2‖ ≤
        b₀ * ∑ t : (Fin n × Fin n) × Fin (4 * N), ‖w t.1.1 t.1.2 t.2‖ := by
      rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hg t.1.1 t.1.2 t.2) (norm_nonneg _)
    calc _ ≤ (b₀ * ∑ t : (Fin n × Fin n) × Fin (4 * N), ‖w t.1.1 t.1.2 t.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hns 2
      _ ≤ b₀ ^ 2 * ((Fintype.card ((Fin n × Fin n) × Fin (4 * N)) : ℝ) *
            ∑ t : (Fin n × Fin n) × Fin (4 * N), ‖w t.1.1 t.1.2 t.2‖ ^ 2) := by
          rw [mul_pow]; gcongr; simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun t : (Fin n × Fin n) × Fin (4 * N) ↦ ‖w t.1.1 t.1.2 t.2‖))
      _ = (4 * (N : ℝ) * (n : ℝ) ^ 2 * b₀ ^ 2) * ∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [← PiLp.norm_sq_eq_of_L2, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
            Nat.cast_ofNat]; ring
  refine (Finset.sum_le_sum fun col _ ↦ hcol_le col).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]; ring_nf; exact le_rfl

private lemma disjoint_omegaFoldPt_image {N : ℕ} (hN : 0 < N) {idx₁ idx₂ : Fin (4 * N)}
    (hne : idx₁ ≠ idx₂) :
    Disjoint ((fun x : ℝ ↦ omegaFoldPt N x idx₁) '' foldIoo N)
      ((fun x : ℝ ↦ omegaFoldPt N x idx₂) '' foldIoo N) := by
  let off : Fin (4 * N) → ℕ := fun i ↦ if i.1 < 2 * N then i.1 else 2 * N * N + (i.1 - 2 * N)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hoff : ∀ (x : ℝ) (idx : Fin (4 * N)),
      omegaFoldPt N x idx = x + ((off idx : ℕ) : ℝ) / (4 * (N : ℝ)) := fun x idx ↦ by
    dsimp only [off]; by_cases hlt : idx.1 < 2 * N
    · simp only [hlt, ↓reduceIte, omegaFoldPt_of_lt x hlt]
    · simp only [hlt, ↓reduceIte, omegaFoldPt_of_ge x (not_lt.mp hlt)]
      push_cast; field_simp [hN0]; ring
  rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩; dsimp only at heq
  rw [hoff x₁ idx₁, hoff x₂ idx₂] at heq
  have hdiff : ((off idx₁ : ℕ) : ℝ) - ((off idx₂ : ℕ) : ℝ) = 4 * (N : ℝ) * (x₂ - x₁) := by
    field_simp [hNpos.ne'] at heq; linarith
  have habs : |4 * (N : ℝ) * (x₂ - x₁)| < 1 := by
    rw [abs_mul, abs_of_pos hNpos, ← lt_div_iff₀' hNpos, abs_lt]
    constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  have hz : (off idx₁ : ℤ) - (off idx₂ : ℤ) = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast (by push_cast; rw [hdiff]; exact habs :
      |((off idx₁ : ℤ) - (off idx₂ : ℤ) : ℝ)| < 1))
  have h2N : 2 * N ≤ 2 * N * N := by nlinarith
  have hnat : off idx₁ = off idx₂ := by omega
  dsimp only [off] at hnat; split_ifs at hnat with h₁ h₂ h₂ <;> exact hne (by ext; omega)

private lemma exists_indicator_signal {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    {E : Set ℝ} (hEm : MeasurableSet E) (hEsub : E ⊆ foldIoo N)
    (w : Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N))) :
    ∃ gE : l2Matrix N r n,
      (∀ m k : Fin n, (fun x : ℝ ↦ gfVec hN hr gE m k x) =ᵐ[volume.restrict (foldIoo N)]
        fun x : ℝ ↦ (E.indicator (1 : ℝ → ℂ) x) • w m k) ∧
      ‖gE‖ ^ 2 = volume.real E * ∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2 := by
  let S : Fin (4 * N) → Set ℝ := fun idx ↦ (· + omegaFoldOffset N idx) '' E
  let raw : ℝ → Mat n := fun y ↦ ∑ idx : Fin (4 * N),
    (S idx).indicator (fun _ ↦ Matrix.of fun m k : Fin n ↦ w m k idx) y
  have hmem : MemLp raw 2 (volume.restrict (omegaSet N)) := by
    refine MemLp.of_bound (Finset.aestronglyMeasurable_fun_sum Finset.univ fun idx _ ↦
      aestronglyMeasurable_const.indicator
        ((Homeomorph.addRight _).measurableEmbedding.measurableSet_image.mpr hEm))
      (∑ idx : Fin (4 * N), ‖(Matrix.of fun m k : Fin n ↦ w m k idx : Mat n)‖)
      (ae_of_all _ fun y ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ ↦ by
        by_cases hy : y ∈ S idx <;> simp [hy]))
  let gE : l2Matrix N r n := (fourierEquiv hN hr).symm (hmem.toLp raw)
  have heval : ∀ idx : Fin (4 * N), ∀ x ∈ foldIoo N, raw (omegaFoldPt N x idx) =
      (E.indicator (1 : ℝ → ℂ) x) • Matrix.of fun m k : Fin n ↦ w m k idx := by
    intro idx x hx
    have hiff : ∀ i : Fin (4 * N), omegaFoldPt N x idx ∈ S i ↔ i = idx ∧ x ∈ E := fun i ↦
      ⟨fun ⟨t, htE, hteq⟩ ↦ by
        dsimp only at hteq; rw [← omegaFoldPt_eq_add_offset] at hteq
        have hidx : i = idx := by
          by_contra hne; exact Set.disjoint_left.mp (disjoint_omegaFoldPt_image hN hne)
            ⟨t, hEsub htE, hteq⟩ ⟨x, hx, rfl⟩
        subst hidx; rw [omegaFoldPt_eq_add_offset, omegaFoldPt_eq_add_offset] at hteq
        exact ⟨rfl, (add_right_cancel hteq) ▸ htE⟩,
       fun ⟨heq, hxE⟩ ↦ by subst heq; exact ⟨x, hxE, (omegaFoldPt_eq_add_offset N x i).symm⟩⟩
    dsimp only [raw]; rw [Finset.sum_eq_single idx]
    · by_cases hxE : x ∈ E
      · simp [(hiff idx).mpr ⟨rfl, hxE⟩, hxE]
      · simp [show omegaFoldPt N x idx ∉ S idx from fun h ↦ hxE ((hiff idx).mp h).2, hxE]
    · intro i _ hne; simp [show omegaFoldPt N x idx ∉ S i from fun h ↦ hne ((hiff i).mp h).1]
    · exact fun h ↦ False.elim (h (Finset.mem_univ idx))
  refine ⟨gE, fun m k ↦ ?_, ?_⟩
  · have hae : (fourierEquiv hN hr gE : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)] raw := by
      dsimp only [gE]; rw [LinearIsometryEquiv.apply_symm_apply]; exact hmem.coeFn_toLp
    have hfin := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset (Fin (4 * N))))).mpr
      fun idx _ ↦ ((ae_omegaSet_iff_forall_omegaFoldPt_Ioo hN _).mp hae) idx
    filter_upwards [hfin, ae_restrict_mem measurableSet_Ioo] with x hx_all hxIoo
    ext idx; rw [gfVec_apply, PiLp.smul_apply, hx_all idx (Finset.mem_univ idx),
      heval idx x hxIoo]; simp
  · dsimp only [gE]; rw [LinearIsometryEquiv.norm_map, norm_L2Matrix_sq,
      integral_congr_ae (hmem.coeFn_toLp.mono fun y hy ↦ by rw [hy]),
      integral_omegaSet_eq_sum_Ioo hN hmem.norm.integrable_sq]
    have hidx : ∀ idx : Fin (4 * N), (∫ x in foldIoo N, ‖raw (omegaFoldPt N x idx)‖ ^ 2) =
        volume.real E * ∑ m : Fin n, ∑ k : Fin n, ‖w m k idx‖ ^ 2 := fun idx ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ show ‖raw (omegaFoldPt N x idx)‖ ^ 2 =
            E.indicator (fun _ ↦ ∑ m : Fin n, ∑ k : Fin n, ‖w m k idx‖ ^ 2) x by
            rw [heval idx x hx]; by_cases hxE : x ∈ E <;> simp [hxE, norm_mat_sq],
          integral_indicator hEm, Measure.restrict_restrict hEm,
          Set.inter_eq_left.mpr hEsub, setIntegral_const, smul_eq_mul]
    simp_rw [hidx, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_comm).trans
      (Finset.sum_congr rfl fun k _ ↦ by simp_rw [PiLp.norm_sq_eq_of_L2])

private lemma integrableOn_gammaMat_action_sq {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀)
    (w : ℝ → Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N)))
    (hw : ∀ m k : Fin n, ∀ idx : Fin (4 * N), AEStronglyMeasurable (fun x : ℝ ↦ w x m k idx)
      (volume.restrict (foldIoo N)))
    (hw_int : IntegrableOn (fun x : ℝ ↦ ∑ m : Fin n, ∑ k : Fin n, ‖w x m k‖ ^ 2)
      (foldIoo N) volume) :
    IntegrableOn (fun x : ℝ ↦ ‖gammaActionVec hN hr f x (w x)‖ ^ 2) (foldIoo N) volume := by
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ ‖gammaActionVec hN hr f x (w x)‖ ^ 2)
      (volume.restrict (foldIoo N)) := by
    refine (continuous_norm.pow 2).comp_aestronglyMeasurable ?_
    rw [show (fun x : ℝ ↦ gammaActionVec hN hr f x (w x)) = fun x : ℝ ↦
      ∑ col : Fin (2 * p), (∑ m : Fin n, ∑ k : Fin n, ∑ idx : Fin (4 * N),
        (starRingEnd ℂ) (gammaMat hN hr f m k x idx col) * w x m k idx) •
          PiLp.single (p := 2) (β := fun _ : Fin (2 * p) ↦ ℂ) col (1 : ℂ) from funext fun x ↦ by
      ext col; simp [gammaActionVec, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, Pi.single_apply]]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun col _ ↦
      AEStronglyMeasurable.smul_const (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun idx _ ↦ ?_) _
    let j : Fin p := ⟨col.1 / 2, by omega⟩
    have hf : AEStronglyMeasurable
        (fun x : ℝ ↦ (fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx) m k)
        (volume.restrict (foldIoo N)) := (continuous_matEntry m k).comp_aestronglyMeasurable
      (memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr (f j))) idx).aestronglyMeasurable
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ gammaMat hN hr f m k x idx col)
        (volume.restrict (foldIoo N)) := by
      by_cases hmod : col.1 % 2 = 0
      · simp_rw [show col = ⟨2 * j.1, by omega⟩ by ext; dsimp [j]; omega,
          gammaMat_even_col, upsilonVec_apply]; exact hf
      · simp_rw [show col = ⟨2 * j.1 + 1, by omega⟩ by ext; dsimp [j]; omega,
          gammaMat_odd_col, psiVec_apply, upsilonVec_apply]
        exact (continuous_phaseVec_entry N r idx).aestronglyMeasurable.mul hf
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hg).mul (hw m k idx)
  refine (hw_int.const_mul (2 * (p : ℝ) * (4 * (N : ℝ) * (n : ℝ) ^ 2 * b₀ ^ 2))).mono' haesm ?_
  filter_upwards [ae_norm_fourierEquiv_omegaFoldPt_le hN hr hF] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_gammaMat_action_sq_le hN hr f hb₀ x hx (w x)

/-- Characterization of matrix-valued discrete frames of nonuniform shifts
$\{\mathcal{D}_{2N\lambda}\mathbf{f}_j\}$ in terms of uniform lower coercivity of
$\sum_{m,k} \Gamma_{m,k}(x)^* \mathbf{w}_{m,k}$ for almost every $x \in (0, 1/(4N))$. -/
theorem thm_MainthmI {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    {f : Fin p → l2Matrix N r n} {b₀ a₀ : ℝ} (hb₀ : 0 < b₀) (ha₀ : 0 < a₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀) :
    (∃ B : ℝ, IsMatrixDFNS f a₀ B) ↔
      ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / (4 * (N : ℝ)))),
        ∀ w : Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N)),
          4 * (N : ℝ) * a₀ * (∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2) ≤
            ‖∑ m : Fin n, ∑ k : Fin n,
              WithLp.toLp 2 ((gammaMat hN hr f m k x)ᴴ *ᵥ (w m k).ofLp)‖ ^ 2 := by
  have h4Npos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hvol : volume (foldIoo N) ≠ ⊤ := Real.volume_Ioo.trans_ne ENNReal.ofReal_ne_top
  constructor
  · rintro ⟨B, hdfns⟩; obtain ⟨_, _, hframe⟩ := isMatrixDFNS_iff.mp hdfns
    have hpt : ∀ w : Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N)),
        ∀ᵐ x ∂volume.restrict (foldIoo N),
          4 * (N : ℝ) * a₀ * (∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2) ≤
            ‖gammaActionVec hN hr f x w‖ ^ 2 := fun w ↦ by
      let Cw : ℝ := 4 * (N : ℝ) * a₀ * (∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2)
      let Φw : ℝ → ℝ := fun x ↦ ‖gammaActionVec hN hr f x w‖ ^ 2
      have hΦint : IntegrableOn Φw (foldIoo N) volume :=
        integrableOn_gammaMat_action_sq hN hr hb₀ hF (fun _ ↦ w)
          (fun _ _ _ ↦ aestronglyMeasurable_const) (integrableOn_const (hs := hvol))
      refine eventually_sub_nonneg.mp (ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter
        (hΦint.sub (integrableOn_const (hs := hvol))) fun s hs _ ↦ ?_)
      let E := s ∩ foldIoo N; have hEm : MeasurableSet E := hs.inter measurableSet_Ioo
      have hEsub : E ⊆ foldIoo N := Set.inter_subset_right
      obtain ⟨gE, hgfE, hnorm_gE⟩ := exists_indicator_signal hN hr hEm hEsub w
      have hlow := (hframe gE).2.1; have hBlem := lem_Blem12 hN hr hb₀ hF gE
      have hae_int : (fun x : ℝ ↦ ‖gammaActionVec hN hr f x (fun m k ↦ gfVec hN hr gE m k x)‖ ^ 2)
          =ᵐ[volume.restrict (foldIoo N)] fun x : ℝ ↦ E.indicator Φw x := by
        have hall := (ae_ball_iff (Finset.countable_toSet
          (Finset.univ : Finset (Fin n × Fin n)))).mpr fun q _ ↦ hgfE q.1 q.2
        filter_upwards [hall] with x hx
        have hvec : gammaActionVec hN hr f x (fun m k ↦ gfVec hN hr gE m k x) =
            (E.indicator (1 : ℝ → ℂ) x) • gammaActionVec hN hr f x w := by
          ext col; simp only [gammaActionVec, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
            Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hx (m, k) (Finset.mem_univ _)]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_left_comm]
        rw [hvec, norm_smul, mul_pow]; by_cases hxE : x ∈ E <;> simp [hxE, Φw]
      change 4 * (N : ℝ) *
        (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), gE⟫_ℂ‖ ^ 2) =
        ∫ x in foldIoo N, ‖gammaActionVec hN hr f x (fun m k ↦ gfVec hN hr gE m k x)‖ ^ 2 at hBlem
      rw [integral_congr_ae hae_int, integral_indicator hEm, Measure.restrict_restrict hEm,
        Set.inter_eq_left.mpr hEsub] at hBlem
      rw [integral_sub' (hΦint.mono_set hEsub) ((integrableOn_const (hs := hvol)).mono_set hEsub),
        setIntegral_const, smul_eq_mul, sub_nonneg]
      calc volume.real E * Cw = 4 * (N : ℝ) * (a₀ * ‖gE‖ ^ 2) := by
            rw [hnorm_gE]; dsimp only [Cw]; ring
        _ ≤ 4 * (N : ℝ) *
              (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), gE⟫_ℂ‖ ^ 2) := by gcongr
        _ = ∫ x in E, Φw x := hBlem
    obtain ⟨D, hDc, hDdense⟩ :=
      TopologicalSpace.exists_countable_dense (Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N)))
    filter_upwards [(ae_ball_iff hDc).mpr fun w _ ↦ hpt w] with x hxD w
    have hvec : Continuous (gammaActionVec hN hr f x) := by
      rw [show gammaActionVec hN hr f x = fun u ↦ WithLp.toLp 2 fun col ↦
        ∑ m : Fin n, ∑ k : Fin n, ∑ idx : Fin (4 * N),
          ((gammaMat hN hr f m k x)ᴴ col idx) * u m k idx from funext fun u ↦ by
        ext col; simp [gammaActionVec, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec,
          dotProduct]]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin (2 * p) ↦ ℂ)).comp
        (continuous_pi fun col ↦ continuous_finsetSum Finset.univ fun m _ ↦
          continuous_finsetSum Finset.univ fun k _ ↦
          continuous_finsetSum Finset.univ fun idx _ ↦ continuous_const.mul
            ((continuous_apply idx).comp ((PiLp.continuous_ofLp 2 _).comp
              ((continuous_apply k).comp (continuous_apply m)))))
    exact closure_minimal (fun u hu ↦ hxD u hu) (isClosed_le (by fun_prop) (hvec.norm.pow 2))
      (by rw [hDdense.closure_eq]; exact Set.mem_univ w)
  · intro hcoerc
    let C : ℝ := 2 * (p : ℝ) * (4 * (N : ℝ) * (n : ℝ) ^ 2 * b₀ ^ 2)
    refine ⟨max a₀ (C / (4 * (N : ℝ))), isMatrixDFNS_iff.mpr ⟨ha₀, le_max_left _ _, fun g ↦ ?_⟩⟩
    let Φg : ℝ → ℝ := fun x ↦ ‖gammaActionVec hN hr f x (fun m k ↦ gfVec hN hr g m k x)‖ ^ 2
    have hBlem : 4 * (N : ℝ) *
        (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) =
        ∫ x in foldIoo N, Φg x := lem_Blem12 hN hr hb₀ hF g
    have hint_Φg : IntegrableOn Φg (foldIoo N) volume := by
      refine integrableOn_gammaMat_action_sq hN hr hb₀ hF (fun x m k ↦ gfVec hN hr g m k x)
        (fun m k idx ↦ ?_) (by simpa using integrableOn_const_mul_sum_norm_gfVec_sq hN hr 1 g)
      simpa only [gfVec_apply] using (continuous_matEntry m k).comp_aestronglyMeasurable
        (memLp_comp_omegaFoldPt hN (Lp.memLp (fourierEquiv hN hr g)) idx).aestronglyMeasurable
    refine ⟨summable_norm_inner_shiftOp_sq hN hr hb₀ hF g,
      (mul_le_mul_iff_right₀ h4Npos).mp ?_, (mul_le_mul_iff_right₀ h4Npos).mp ?_⟩
    · calc 4 * (N : ℝ) * (a₀ * ‖g‖ ^ 2)
          = ∫ x in foldIoo N,
              4 * (N : ℝ) * a₀ * ∑ m : Fin n, ∑ k : Fin n, ‖gfVec hN hr g m k x‖ ^ 2 := by
            rw [integral_const_mul, integral_sum_norm_gfVec_sq hN hr g]; ring
        _ ≤ ∫ x in foldIoo N, Φg x := setIntegral_mono_ae_restrict
            (integrableOn_const_mul_sum_norm_gfVec_sq hN hr (4 * (N : ℝ) * a₀) g) hint_Φg
            (hcoerc.mono fun x hx ↦ hx (fun m k ↦ gfVec hN hr g m k x))
        _ = 4 * (N : ℝ) *
              (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) := hBlem.symm
    · calc 4 * (N : ℝ) * (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2)
          = ∫ x in foldIoo N, Φg x := hBlem
        _ ≤ ∫ x in foldIoo N, C * ∑ m : Fin n, ∑ k : Fin n, ‖gfVec hN hr g m k x‖ ^ 2 :=
            setIntegral_mono_ae_restrict hint_Φg
              (integrableOn_const_mul_sum_norm_gfVec_sq hN hr C g)
              ((ae_norm_fourierEquiv_omegaFoldPt_le hN hr hF).mono fun x hx ↦
                norm_gammaMat_action_sq_le hN hr f hb₀ x hx (fun m k ↦ gfVec hN hr g m k x))
        _ = 4 * (N : ℝ) * ((C / (4 * (N : ℝ))) * ‖g‖ ^ 2) := by
            rw [integral_const_mul, integral_sum_norm_gfVec_sq hN hr g]; field_simp [h4Npos.ne']
        _ ≤ 4 * (N : ℝ) * (max a₀ (C / (4 * (N : ℝ))) * ‖g‖ ^ 2) := by
            gcongr; exact le_max_right _ _

/-! ### 3. Dimension/Rank Obstruction for Matrix-Valued DFNS -/

/-- Necessary generator-count bound: if `2p < 4N n²` and `n > 0`, no family `{f_j}_{j ∈ Fin p}`
with bounded Fourier transform can generate a matrix-valued DFNS for `ℓ²(Λ, M_n)`. -/
theorem not_isMatrixDFNS_of_two_mul_lt {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (hn : 0 < n) (hdim : 2 * p < 4 * N * n ^ 2) {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb₀ : 0 < b₀)
    (hF : ∀ j : Fin p, ∀ᵐ x ∂volume.restrict (omegaSet N),
      ‖(fourierEquiv hN hr (f j) : ℝ → Mat n) x‖ ≤ b₀) :
    ¬ ∃ a₀ B : ℝ, IsMatrixDFNS f a₀ B := by
  rintro ⟨a₀, B, hdfns⟩; have ha₀ : 0 < a₀ := (isMatrixDFNS_iff.mp hdfns).1
  have : NeZero (volume.restrict (foldIoo N)) := ⟨fun h0 ↦ by
    have hvol := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
    simp only [foldIoo, Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol
    linarith [show (0 : ℝ) < 1 / (4 * (N : ℝ)) by positivity]⟩
  obtain ⟨x, hx⟩ := Filter.Eventually.exists ((thm_MainthmI hN hr hb₀ ha₀ hF).mp ⟨B, hdfns⟩)
  let L : (Fin n × Fin n × Fin (4 * N) → ℂ) →ₗ[ℂ] (Fin (2 * p) → ℂ) :=
    { toFun := fun u col ↦ ∑ m : Fin n, ∑ k : Fin n,
        ((gammaMat hN hr f m k x)ᴴ *ᵥ (fun idx : Fin (4 * N) ↦ u (m, k, idx))) col
      map_add' := fun u v ↦ by
        ext col; simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c u ↦ by
        ext col; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hle
    have : n * (n * (4 * N)) = 4 * N * n ^ 2 := by ring
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨u, hLu, hu_ne⟩ := hnot_inj
  let w : Fin n → Fin n → EuclideanSpace ℂ (Fin (4 * N)) :=
    fun m k ↦ WithLp.toLp 2 (fun idx : Fin (4 * N) ↦ u (m, k, idx))
  obtain ⟨⟨m₀, k₀, idx₀⟩, hu₀⟩ := Function.ne_iff.mp hu_ne
  have hw_pos : 0 < ∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨m₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ _, by
        dsimp only [w]; rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨idx₀, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)⟩⟩⟩
  have hLw : ∑ m : Fin n, ∑ k : Fin n,
      WithLp.toLp 2 ((gammaMat hN hr f m k x)ᴴ *ᵥ (w m k).ofLp) = 0 := by
    ext col; simpa [w, L, WithLp.ofLp_sum, Finset.sum_apply] using congrFun hLu col
  have hcontra := hx w; rw [hLw, norm_zero, zero_pow two_ne_zero] at hcontra
  have : 0 < (4 * (N : ℝ) * a₀ * ∑ m : Fin n, ∑ k : Fin n, ‖w m k‖ ^ 2) * (n : ℝ) :=
    mul_pos (mul_pos (mul_pos (by positivity) ha₀) hw_pos) (Nat.cast_pos.mpr hn)
  nlinarith

/-! ### 4. Genuine Intended-Domain Parseval DFNS Witness (`N = 2, r = 1, n = 2, p = 16`) -/

/-- Four coset-representative frequencies in `Λ = {0, 1/2} + 2ℤ` for the `N = 2, r = 1, n = 2,
p = 16` Parseval DFNS construction (`{0, 4, 1/2, 9/2}`). -/
def validParsevalFreq : Fin 4 → Lambda 2 1
  | 0 => lambdaEven 2 1 0
  | 1 => lambdaEven 2 1 2
  | 2 => lambdaCoset 2 1 0
  | 3 => lambdaCoset 2 1 2

private def validParsevalIndexEquiv : (Fin 4 × Fin 2 × Fin 2) ≃ Fin 16 :=
  (Equiv.prodAssoc (Fin 4) (Fin 2) (Fin 2)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv)

/-- Explicit 16-generator matrix sequence in `ℓ²({0, 1/2} + 2ℤ, M_2)` (`N = 2, r = 1, n = 2,
p = 16`) whose nonuniform shift system forms a Parseval DFNS (`a₀ = b₀ = 1`). -/
def validParsevalSeq (j : Fin 16) : l2Matrix 2 1 2 :=
  let t := validParsevalIndexEquiv.symm j
  l2MatrixSingle (validParsevalFreq t.1)
    (Matrix.of fun m k : Fin 2 ↦ if m = t.2.1 ∧ k = t.2.2 then (1 : ℂ) else 0)

/-- Almost-everywhere unit Frobenius norm bound `‖F(f_j)(x)‖ = 1` on `Ω` for `validParsevalSeq`. -/
theorem norm_fourierEquiv_validParsevalSeq_ae (j : Fin 16) :
    ∀ᵐ x ∂volume.restrict (omegaSet 2),
      ‖(fourierEquiv (by decide : 0 < 2) odd_one (validParsevalSeq j) : ℝ → Mat 2) x‖ = 1 := by
  dsimp only [validParsevalSeq]; set t := validParsevalIndexEquiv.symm j
  filter_upwards [fourierEquiv_l2MatrixSingle_ae (by decide : 0 < 2) odd_one (validParsevalFreq t.1)
    (Matrix.of fun m k : Fin 2 ↦ if m = t.2.1 ∧ k = t.2.2 then (1 : ℂ) else 0)] with x hx
  rw [hx, norm_smul,
    show 2 * (Real.pi : ℂ) * Complex.I * (((validParsevalFreq t.1 : ℝ) : ℂ) * (x : ℂ)) =
      ((2 * Real.pi * ((validParsevalFreq t.1 : ℝ) * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
  rw [norm_mat_sq, one_pow]; rcases t with ⟨_, m₀, k₀⟩
  fin_cases m₀ <;> fin_cases k₀ <;> simp [Fin.sum_univ_two]

private def validParsevalShiftEquiv : (Lambda 2 1 × Fin 16) ≃ (Lambda 2 1 × Fin 2 × Fin 2) :=
  Equiv.ofBijective
    (fun idx ↦ let t := validParsevalIndexEquiv.symm idx.2
      (lambdaShiftAdd (validParsevalFreq t.1) idx.1, t.2.1, t.2.2))
    ⟨by
      let cval : Fin 4 → ℤ := fun | 0 => 0 | 1 => 8 | 2 => 1 | 3 => 9
      have hval : ∀ (c : Fin 4) (q : ℤ) (b : Fin 2),
          (2 : ℝ) * ((validParsevalFreq c : ℝ) +
            (2 : ℝ) * (2 : ℝ) * (lambdaEquiv (by decide : 0 < 2) odd_one (q, b) : ℝ)) =
          ((16 * q + 4 * (b.1 : ℤ) + cval c : ℤ) : ℝ) := fun c q b ↦ by
        fin_cases c <;> fin_cases b <;>
          simp [cval, validParsevalFreq, coe_lambdaEven, coe_lambdaCoset, lambdaEquiv_zero,
            lambdaEquiv_one] <;> ring
      rintro ⟨ν₁, j₁⟩ ⟨ν₂, j₂⟩ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨hμ, hm, hk⟩
      obtain ⟨⟨q₁, b₁⟩, rfl⟩ := (lambdaEquiv (by decide : 0 < 2) odd_one).surjective ν₁
      obtain ⟨⟨q₂, b₂⟩, rfl⟩ := (lambdaEquiv (by decide : 0 < 2) odd_one).surjective ν₂
      rcases h₁ : validParsevalIndexEquiv.symm j₁ with ⟨c₁, m₁, k₁⟩
      rcases h₂ : validParsevalIndexEquiv.symm j₂ with ⟨c₂, m₂, k₂⟩
      rw [h₁, h₂] at hμ hm hk; dsimp only at hμ hm hk
      have hr : ((16 * q₁ + 4 * (b₁.1 : ℤ) + cval c₁ : ℤ) : ℝ) =
          ((16 * q₂ + 4 * (b₂.1 : ℤ) + cval c₂ : ℤ) : ℝ) := by
        rw [← hval c₁ q₁ b₁, ← hval c₂ q₂ b₂]
        have hv := congrArg Subtype.val hμ; simp only [coe_lambdaShiftAdd, Nat.cast_ofNat] at hv
        linarith
      have hint := Int.cast_injective hr; have hb₁ := b₁.2; have hb₂ := b₂.2
      have hc : c₁ = c₂ := by fin_cases c₁ <;> fin_cases c₂ <;> dsimp [cval] at hint ⊢ <;> omega
      have hb : b₁ = b₂ := by ext; fin_cases c₁ <;> fin_cases c₂ <;> dsimp [cval] at hint <;> omega
      have hq : q₁ = q₂ := by fin_cases c₁ <;> fin_cases c₂ <;> dsimp [cval] at hint <;> omega
      exact Prod.ext (by rw [hq, hb]) (validParsevalIndexEquiv.symm.injective
        (h₁.trans ((Prod.ext hc (Prod.ext hm hk)).trans h₂.symm))),
    by
      rintro ⟨μ, m₀, k₀⟩
      obtain ⟨⟨k, b⟩, rfl⟩ := (lambdaEquiv (by decide : 0 < 2) odd_one).surjective μ
      have hdiv : 4 * (k / 4) + k % 4 = k := Int.mul_ediv_add_emod k 4
      have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      have hk : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + ((k % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
      refine ⟨(if k % 4 = 0 ∨ k % 4 = 2 then lambdaEven 2 1 (k / 4) else lambdaCoset 2 1 (k / 4),
        validParsevalIndexEquiv (if k % 4 = 0 ∨ k % 4 = 1 then (if b = 0 then 0 else 2)
          else (if b = 0 then 1 else 3), m₀, k₀)), ?_⟩
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq, and_true]; ext; rw [coe_lambdaShiftAdd]
      fin_cases b <;> rcases hrem with hr | hr | hr | hr <;>
        simp [hr, Fin.zero_eta, Fin.mk_one, validParsevalFreq, coe_lambdaEven, coe_lambdaCoset,
          lambdaEquiv_zero, lambdaEquiv_one, hk] <;> ring⟩

/-- `validParsevalSeq` generates a matrix-valued Parseval DFNS (`a₀ = b₀ = 1`) for
`ℓ²({0, 1/2} + 2ℤ, M_2)`. -/
theorem isMatrixDFNS_validParsevalSeq : IsMatrixDFNS validParsevalSeq 1 1 := by
  rw [isMatrixDFNS_iff]; refine ⟨zero_lt_one, le_rfl, fun g ↦ ?_⟩
  have hterm : ∀ idx : Lambda 2 1 × Fin 16,
      ‖⟪shiftOp 2 1 idx.1 (validParsevalSeq idx.2), g⟫_ℂ‖ ^ 2 =
        ‖g (validParsevalShiftEquiv idx).1 (validParsevalShiftEquiv idx).2.1
          (validParsevalShiftEquiv idx).2.2‖ ^ 2 := fun idx ↦ by
    change ‖⟪shiftOp 2 1 idx.1 (validParsevalSeq idx.2), g⟫_ℂ‖ ^ 2 =
      ‖g (lambdaShiftAdd (validParsevalFreq (validParsevalIndexEquiv.symm idx.2).1) idx.1)
        (validParsevalIndexEquiv.symm idx.2).2.1 (validParsevalIndexEquiv.symm idx.2).2.2‖ ^ 2
    dsimp only [validParsevalSeq]; set t := validParsevalIndexEquiv.symm idx.2
    rw [shiftOp_l2MatrixSingle, inner_l2MatrixSingle_left, Matrix.frobenius_inner_eq_sum_conj_mul]
    congr 2; rcases t with ⟨_, m₀, k₀⟩; fin_cases m₀ <;> fin_cases k₀ <;> simp [Fin.sum_univ_two]
  have hsum_mu : Summable (fun μ : Lambda 2 1 ↦ ‖g μ‖ ^ 2) := by
    simpa [show ((2 : ℝ≥0∞).toReal : ℝ) = 2 by norm_num, Real.rpow_two] using
      g.2.summable (by norm_num)
  have hsum_entry : ∀ q : Fin 2 × Fin 2, Summable (fun μ : Lambda 2 1 ↦ ‖g μ q.1 q.2‖ ^ 2) :=
    fun q ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun μ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.norm_apply_le_frobenius_norm (g μ) q.1 q.2) 2) hsum_mu
  have hsum_prod :
      HasSum (fun p : Lambda 2 1 × Fin 2 × Fin 2 ↦ ‖g p.1 p.2.1 p.2.2‖ ^ 2) (‖g‖ ^ 2) := by
    have htot := hasSum_prod_of_slices fun q : Fin 2 × Fin 2 ↦ (hsum_entry q).hasSum
    have hnorm : (∑ q : Fin 2 × Fin 2, ∑' μ : Lambda 2 1, ‖g μ q.1 q.2‖ ^ 2) = ‖g‖ ^ 2 := by
      rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_entry q), norm_l2Matrix_sq]
      exact tsum_congr fun μ ↦ by rw [norm_mat_sq, Fintype.sum_prod_type]
    rwa [hnorm] at htot
  have hsum_idx : HasSum (fun idx : Lambda 2 1 × Fin 16 ↦
      ‖⟪shiftOp 2 1 idx.1 (validParsevalSeq idx.2), g⟫_ℂ‖ ^ 2) (‖g‖ ^ 2) :=
    ((validParsevalShiftEquiv.hasSum_iff
      (f := fun p : Lambda 2 1 × Fin 2 × Fin 2 ↦ ‖g p.1 p.2.1 p.2.2‖ ^ 2)).mpr
        hsum_prod).congr_fun hterm
  refine ⟨hsum_idx.summable, ?_, ?_⟩ <;> rw [hsum_idx.tsum_eq, one_mul]

end Papers.arxiv_2508_00389
