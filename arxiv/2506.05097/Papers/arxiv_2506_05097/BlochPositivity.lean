module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.BlochMatrix
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bloch-Norm Sufficient Criterion for Positive Linear Maps

Formalizes Proposition `\label{positive}` (Section 4.2, lines 931–936 of `arXiv:2506.05097v1`),
giving the sufficient Bloch-norm inequality for positivity of a star-preserving linear map between
matrix algebras, its equal-dimension specialization $d_1 = d_2 = d$, and the concrete rectangular
counterexample on $(d_1, d_2) = (2, 3)$ showing why the dimension factors $\sqrt{d_1 - 1}$ and
$\sqrt{d_2 - 1}$ attach to $\|t\|$ and $\|s\|$ respectively.

## Main declarations

* `Papers.arxiv_2506_05097.isPositiveMap_of_bloch_bound`: sharp rectangular Bloch-norm criterion
  for positivity of a star-preserving linear map $\Phi : M_{d_1}(\mathbb{C}) \to
  M_{d_2}(\mathbb{C})$.
* `Papers.arxiv_2506_05097.isPositiveMap_of_bloch_bound_same_dim`: equal-dimension specialization
  on $M_d(\mathbb{C})$.
* `Papers.arxiv_2506_05097.counterexample_prop44_swapped_dim`: explicit $(d_1, d_2) = (2, 3)$
  counterexample to the swapped-dimension bound.
* `Papers.arxiv_2506_05097.exists_rectangular_bloch_bound_witness`: non-vacuity witness on
  $(d_1, d_2) = (2, 3)$ via the unital depolarizing map $\Phi(X) = \frac{1}{2}\mathrm{Tr}(X) I_3$.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 4.2
  (lines 931–936): Proposition `\label{positive}`.
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

private abbrev zeroFinSq' (d : ℕ) [NeZero d] : Fin (d ^ 2) :=
  ⟨0, Nat.pow_pos (NeZero.pos d)⟩

/-! ### Proposition 4.4: Sufficient Bloch-norm criterion for positivity -/

section BlochPositivityCriterion

variable {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]

private lemma sum_sq_eigenvalues_eq_re_trace_sq {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ∑ i : Fin d, (hH.eigenvalues i) ^ 2 = (H * H).trace.re := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : H = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hsq : H * H = U * (D * D) * star U := by
    calc
      H * H = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * (D * (star U * U) * D) * star U := by simp only [mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, mul_one]
  have htr : (H * H).trace = (D * D).trace := by
    rw [hsq, Matrix.trace_mul_cycle, hUU, one_mul]
  have hDD : (D * D).trace = ∑ i : Fin d, (((hH.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]
  rw [htr, hDD, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht_nonneg : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ht_ih : ∑ i ∈ t, f i ^ 2 ≤ (∑ i ∈ t, f i) ^ 2 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma posSemidef_re_trace_sq_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) :
    0 ≤ X.trace.re ∧ (X * X).trace.re ≤ X.trace.re ^ 2 := by
  have htr : X.trace.re = ∑ i : Fin d, hX.isHermitian.eigenvalues i := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues]
    simp
  have hnonneg : ∀ i : Fin d, 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg
  refine ⟨?_, ?_⟩
  · rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ hnonneg i
  · rw [← sum_sq_eigenvalues_eq_re_trace_sq hX.isHermitian, htr]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ hnonneg i

private lemma traceless_eigenvalues_lower_bound {d : ℕ} [NeZero d]
    {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) (htr : C.trace = 0) (k : Fin d) :
    -hC.eigenvalues k ≤
      Real.sqrt (d - 1 : ℝ) / Real.sqrt d * Real.sqrt (C * C).trace.re := by
  let lam : Fin d → ℝ := hC.eigenvalues
  have hsum0 : ∑ j : Fin d, lam j = 0 := by
    have h := congrArg Complex.re hC.trace_eq_sum_eigenvalues
    rw [htr] at h
    simpa [lam] using h.symm
  have hsum_sq : ∑ j : Fin d, lam j ^ 2 = (C * C).trace.re :=
    sum_sq_eigenvalues_eq_re_trace_sq hC
  let s : Finset (Fin d) := Finset.univ.erase k
  have hcard : (s.card : ℝ) = (d : ℝ) - 1 := by
    have hd_ge : 1 ≤ d := NeZero.one_le
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ k), Nat.cast_sub hd_ge]
  have herase_sum : ∑ j ∈ s, lam j = -lam k := by
    have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ k)
    linarith
  have herase_sq : ∑ j ∈ s, lam j ^ 2 = (C * C).trace.re - lam k ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ 2) (Finset.mem_univ k)
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) lam
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [herase_sum, hcard, herase_sq] at hcs
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_le : (d : ℝ) * lam k ^ 2 ≤ (d - 1 : ℝ) * (C * C).trace.re := by linarith
  have hdiv : lam k ^ 2 ≤ ((d - 1 : ℝ) * (C * C).trace.re) / d :=
    (le_div_iff₀ hd_pos).mpr (by linarith)
  have hd1_nonneg : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
    linarith
  calc
    -lam k ≤ |lam k| := neg_le_abs _
    _ = Real.sqrt (lam k ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (((d - 1 : ℝ) * (C * C).trace.re) / d) := Real.sqrt_le_sqrt hdiv
    _ = Real.sqrt ((d - 1 : ℝ) * (C * C).trace.re) / Real.sqrt d :=
      Real.sqrt_div (mul_nonneg hd1_nonneg (by
        rw [← hsum_sq]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) _
    _ = Real.sqrt (d - 1 : ℝ) * Real.sqrt (C * C).trace.re / Real.sqrt d := by
      rw [Real.sqrt_mul hd1_nonneg]
    _ = Real.sqrt (d - 1 : ℝ) / Real.sqrt d * Real.sqrt (C * C).trace.re := by ring

private lemma posSemidef_smul_one_add_of_eigenvalues {d : ℕ}
    {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) {c : ℝ}
    (heig : ∀ k : Fin d, 0 ≤ c + hC.eigenvalues k) :
    ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef := by
  let U : Matrix (Fin d) (Fin d) ℂ := hC.eigenvectorUnitary
  have hUstar : star U = Uᴴ := rfl
  have hUU : U * Uᴴ = 1 := by
    rw [← hUstar]
    exact Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hspec : C = U * Matrix.diagonal (fun k ↦ (hC.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, hUstar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hC.spectral_theorem
  have hone : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      U * Matrix.diagonal (fun _ ↦ (c : ℂ)) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun _ : Fin d ↦ (c : ℂ)) =
        (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, mul_smul_comm, smul_mul_assoc, mul_one, hUU]
  have hsum : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + C =
      U * Matrix.diagonal (fun k ↦ ((c + hC.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs =>
      lhs
      rw [hone]
    conv_lhs =>
      rhs
      rw [hspec]
    rw [← add_mul, ← mul_add]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hsum]
  refine (Matrix.posSemidef_diagonal_iff.mpr ?_).mul_mul_conjTranspose_same U
  intro k
  exact_mod_cast heig k

/-- Sufficient Bloch-norm criterion for positivity of a star-preserving linear map
$\Phi : M_{d_1}(\mathbb{C}) \to M_{d_2}(\mathbb{C})$: if
$\sqrt{d_1 - 1}\,\|t\| + \sqrt{d_2 - 1}\,\|s\| + \sqrt{(d_2 - 1)(d_1 - 1)}\,\|\Delta\| \le R_{00}$,
then $\Phi$ is a positive map. -/
theorem isPositiveMap_of_bloch_bound (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ)
    (hbound :
      Real.sqrt (d₁ - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
          Real.sqrt (d₂ - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
          Real.sqrt ((d₂ - 1 : ℝ) * (d₁ - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ ≤
        blochScalar B₁ B₂ Φ) :
    Matrix.IsPositiveMap Φ := by
  rw [Matrix.isPositiveMap_iff]
  intro X hX
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (NeZero.pos d₁)
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (NeZero.pos d₂)
  have hd₁1 : (0 : ℝ) ≤ (d₁ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d₁ := by exact_mod_cast NeZero.one_le
    linarith
  have hd₂1 : (0 : ℝ) ≤ (d₂ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d₂ := by exact_mod_cast NeZero.one_le
    linarith
  let x₀ : ℝ := ((B₁.elem (zeroFinSq' d₁) * X).trace).re
  let x : EuclideanSpace ℝ (TracelessIdx d₁) :=
    WithLp.toLp 2 fun α ↦ ((B₁.elem α.1 * X).trace).re
  have hx₀_eq : x₀ = X.trace.re / Real.sqrt d₁ := by
    simp only [x₀, B₁.zero_eq, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rcases posSemidef_re_trace_sq_le hX with ⟨htr_nonneg, htr_sq_le⟩
  have hx₀_nonneg : 0 ≤ x₀ := by
    rw [hx₀_eq]
    exact div_nonneg htr_nonneg (Real.sqrt_nonneg _)
  have hx_norm : ‖x‖ ≤ Real.sqrt (d₁ - 1 : ℝ) * x₀ := by
    have hparseval := B₁.sum_sq_re_trace_mul hX.isHermitian
    rw [fin_sq_split_sum] at hparseval
    have hnorm_sq : ‖x‖ ^ 2 = ∑ α : TracelessIdx d₁, ((B₁.elem α.1 * X).trace).re ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [x]
    have htr_sq : X.trace.re ^ 2 = (d₁ : ℝ) * x₀ ^ 2 := by
      have hs₁ : Real.sqrt d₁ ≠ 0 := Real.sqrt_ne_zero'.mpr hd₁_pos
      have hmul : X.trace.re = Real.sqrt d₁ * x₀ := by
        rw [hx₀_eq, mul_div_cancel₀ _ hs₁]
      rw [hmul, mul_pow, Real.sq_sqrt hd₁_pos.le]
    have hsq_le : ‖x‖ ^ 2 ≤ ((d₁ : ℝ) - 1) * x₀ ^ 2 := by linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hd₁1, Real.sqrt_sq hx₀_nonneg] at hsqrt
  let y₀ : ℝ := blochScalar B₁ B₂ Φ * x₀ + inner ℝ (blochRowVec B₁ B₂ Φ) x
  let Δx : EuclideanSpace ℝ (TracelessIdx d₂) :=
    (EuclideanSpace.equiv (TracelessIdx d₂) ℝ).symm (blochCore B₁ B₂ Φ *ᵥ x.ofLp)
  let y : EuclideanSpace ℝ (TracelessIdx d₂) := x₀ • blochColVec B₁ B₂ Φ + Δx
  let C : Matrix (Fin d₂) (Fin d₂) ℂ :=
    ∑ β : TracelessIdx d₂, (y.ofLp β : ℂ) • B₂.elem β.1
  have hΦX : Φ X = ((y₀ / Real.sqrt d₂ : ℝ) : ℂ) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) + C := by
    have hX_exp : X = (x₀ : ℂ) • B₁.elem (zeroFinSq' d₁) +
        ∑ α : TracelessIdx d₁, (x.ofLp α : ℂ) • B₁.elem α.1 := by
      conv_lhs => rw [B₁.sum_trace_smul_elem X]
      rw [fin_sq_split_sum, B₁.trace_mul_eq_ofReal_re hX.isHermitian (zeroFinSq' d₁)]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [B₁.trace_mul_eq_ofReal_re hX.isHermitian α.1]
    rw [hX_exp, map_add, map_smul, map_sum,
      apply_elem_eq_sum_blochMatrix B₁ B₂ hΦ (zeroFinSq' d₁), fin_sq_split_sum]
    have hsum_α : ∑ α : TracelessIdx d₁, Φ ((x.ofLp α : ℂ) • B₁.elem α.1) =
        (∑ α : TracelessIdx d₁,
            ((blochRowVec B₁ B₂ Φ).ofLp α * x.ofLp α : ℂ)) • B₂.elem (zeroFinSq' d₂) +
          ∑ β : TracelessIdx d₂, (Δx.ofLp β : ℂ) • B₂.elem β.1 := by
      have hterm : ∀ α : TracelessIdx d₁, Φ ((x.ofLp α : ℂ) • B₁.elem α.1) =
          (((blochRowVec B₁ B₂ Φ).ofLp α * x.ofLp α : ℝ) : ℂ) • B₂.elem (zeroFinSq' d₂) +
            ∑ β : TracelessIdx d₂,
              ((blochCore B₁ B₂ Φ β α * x.ofLp α : ℝ) : ℂ) • B₂.elem β.1 := by
        intro α
        rw [map_smul, apply_elem_eq_sum_blochMatrix B₁ B₂ hΦ α.1, fin_sq_split_sum, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1
        · congr 1
          rw [blochRowVec_apply, Complex.ofReal_mul, mul_comm]
        · refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [smul_smul, blochCore_apply, Complex.ofReal_mul, mul_comm]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_comm]
      congr 1
      · congr 1
        simp
      · refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        simp [Δx, Matrix.mulVec, dotProduct]
    rw [hsum_α, smul_add, Finset.smul_sum, smul_smul]
    have hy₀_term :
        ((x₀ : ℂ) * (blochMatrix B₁ B₂ Φ (zeroFinSq' d₂) (zeroFinSq' d₁) : ℂ)) •
            B₂.elem (zeroFinSq' d₂) +
          (∑ α : TracelessIdx d₁, ((blochRowVec B₁ B₂ Φ).ofLp α * x.ofLp α : ℂ)) •
            B₂.elem (zeroFinSq' d₂) =
        ((y₀ / Real.sqrt d₂ : ℝ) : ℂ) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) := by
      rw [← add_smul, B₂.zero_eq, smul_smul]
      congr 1
      have hinner : inner ℝ (blochRowVec B₁ B₂ Φ) x =
          ∑ α : TracelessIdx d₁, (blochRowVec B₁ B₂ Φ).ofLp α * x.ofLp α := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      simp only [y₀, hinner, blochScalar_def, zeroFinSq', Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one]
      ring
    have hC_term :
        (∑ β : TracelessIdx d₂,
            (x₀ : ℂ) • ((blochMatrix B₁ B₂ Φ β.1 (zeroFinSq' d₁) : ℂ) • B₂.elem β.1)) +
          (∑ β : TracelessIdx d₂, (Δx.ofLp β : ℂ) • B₂.elem β.1) = C := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [smul_smul, ← add_smul]
      congr 1
      simp [y]
    calc
      ((x₀ : ℂ) * (blochMatrix B₁ B₂ Φ (zeroFinSq' d₂) (zeroFinSq' d₁) : ℂ)) •
            B₂.elem (zeroFinSq' d₂) +
          ∑ x_1 : TracelessIdx d₂,
            (x₀ : ℂ) • (blochMatrix B₁ B₂ Φ x_1.1 (zeroFinSq' d₁) : ℂ) • B₂.elem x_1.1 +
        ((∑ α : TracelessIdx d₁, ((blochRowVec B₁ B₂ Φ).ofLp α * x.ofLp α : ℂ)) •
            B₂.elem (zeroFinSq' d₂) +
          ∑ β : TracelessIdx d₂, (Δx.ofLp β : ℂ) • B₂.elem β.1) =
        (((x₀ : ℂ) * (blochMatrix B₁ B₂ Φ (zeroFinSq' d₂) (zeroFinSq' d₁) : ℂ)) •
              B₂.elem (zeroFinSq' d₂) +
            (∑ α : TracelessIdx d₁, ((blochRowVec B₁ B₂ Φ).ofLp α * x.ofLp α : ℂ)) •
              B₂.elem (zeroFinSq' d₂)) +
          ((∑ x_1 : TracelessIdx d₂,
              (x₀ : ℂ) • (blochMatrix B₁ B₂ Φ x_1.1 (zeroFinSq' d₁) : ℂ) • B₂.elem x_1.1) +
            ∑ β : TracelessIdx d₂, (Δx.ofLp β : ℂ) • B₂.elem β.1) := by abel
      _ = _ := by rw [hy₀_term, hC_term]
  have hC_herm : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (B₂.isHermitian β.1).eq]
  have hC_tr : C.trace = 0 := by
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [Matrix.trace_smul, B₂.trace_of_ne_zero β.2, smul_zero]
  have hC_sq : (C * C).trace.re = ‖y‖ ^ 2 := by
    have hcoord : ∀ α : Fin (d₂ ^ 2),
        ((B₂.elem α * C).trace).re = if hα : α.val = 0 then 0 else y.ofLp ⟨α, hα⟩ := by
      intro α
      have htr : (B₂.elem α * C).trace =
          ∑ β : TracelessIdx d₂, (y.ofLp β : ℂ) * (B₂.elem α * B₂.elem β.1).trace := by
        simp only [C, Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
          smul_eq_mul]
      rw [htr]
      by_cases hα : α.val = 0
      · simp only [hα, ↓reduceDIte]
        have hzero : ∑ β : TracelessIdx d₂,
            (y.ofLp β : ℂ) * (B₂.elem α * B₂.elem β.1).trace = 0 := by
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          have hne : α ≠ β.1 := fun h ↦ β.2 (h ▸ hα)
          rw [B₂.trace_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
        rw [hzero, Complex.zero_re]
      · simp only [hα, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨α, hα⟩]
        · simp [B₂.trace_mul]
        · intro β _ hβ
          have hne : α ≠ β.1 := fun h ↦ hβ (Subtype.ext h.symm)
          simp [B₂.trace_mul, hne]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
    rw [← B₂.sum_sq_re_trace_mul hC_herm, fin_sq_split_sum, PiLp.norm_sq_eq_of_L2]
    have h0 : ((B₂.elem (zeroFinSq' d₂) * C).trace).re = 0 := by
      simpa using hcoord (zeroFinSq' d₂)
    rw [h0, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hb : ((B₂.elem β.1 * C).trace).re = y.ofLp β := by
      simpa [β.2] using hcoord β.1
    rw [hb, Real.norm_eq_abs, sq_abs]
  have hy_norm : ‖y‖ ≤
      x₀ * (‖blochColVec B₁ B₂ Φ‖ + Real.sqrt (d₁ - 1 : ℝ) * ‖blochCore B₁ B₂ Φ‖) := by
    have hΔx : ‖Δx‖ ≤ ‖blochCore B₁ B₂ Φ‖ * ‖x‖ :=
      Matrix.l2_opNorm_mulVec (blochCore B₁ B₂ Φ) x
    have htri : ‖y‖ ≤ ‖x₀ • blochColVec B₁ B₂ Φ‖ + ‖Δx‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hx₀_nonneg] at htri
    have hmul : ‖blochCore B₁ B₂ Φ‖ * ‖x‖ ≤
        ‖blochCore B₁ B₂ Φ‖ * (Real.sqrt (d₁ - 1 : ℝ) * x₀) :=
      mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
    linarith
  have hy₀_ge :
      x₀ * (blochScalar B₁ B₂ Φ - Real.sqrt (d₁ - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖) ≤ y₀ := by
    have hcs : inner ℝ (blochRowVec B₁ B₂ Φ) (-x) ≤ ‖blochRowVec B₁ B₂ Φ‖ * ‖-x‖ :=
      real_inner_le_norm _ _
    rw [inner_neg_right, norm_neg] at hcs
    have hmul : ‖blochRowVec B₁ B₂ Φ‖ * ‖x‖ ≤
        ‖blochRowVec B₁ B₂ Φ‖ * (Real.sqrt (d₁ - 1 : ℝ) * x₀) :=
      mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
    dsimp only [y₀]
    linarith
  rw [hΦX]
  refine posSemidef_smul_one_add_of_eigenvalues hC_herm fun k ↦ ?_
  have heig_lb := traceless_eigenvalues_lower_bound hC_herm hC_tr k
  rw [hC_sq, Real.sqrt_sq (norm_nonneg _)] at heig_lb
  have hs₂_pos : 0 < Real.sqrt d₂ := Real.sqrt_pos.mpr hd₂_pos
  have hmul_prod :
      Real.sqrt (d₂ - 1 : ℝ) * (Real.sqrt (d₁ - 1 : ℝ) * ‖blochCore B₁ B₂ Φ‖) =
        Real.sqrt ((d₂ - 1 : ℝ) * (d₁ - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ := by
    rw [Real.sqrt_mul hd₂1, mul_assoc]
  have hnum_ge :
      x₀ * (blochScalar B₁ B₂ Φ -
        (Real.sqrt (d₁ - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
          Real.sqrt (d₂ - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
          Real.sqrt ((d₂ - 1 : ℝ) * (d₁ - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖)) ≤
        y₀ - Real.sqrt (d₂ - 1 : ℝ) * ‖y‖ := by
    have hscaled : Real.sqrt (d₂ - 1 : ℝ) * ‖y‖ ≤
        Real.sqrt (d₂ - 1 : ℝ) *
          (x₀ * (‖blochColVec B₁ B₂ Φ‖ + Real.sqrt (d₁ - 1 : ℝ) * ‖blochCore B₁ B₂ Φ‖)) :=
      mul_le_mul_of_nonneg_left hy_norm (Real.sqrt_nonneg _)
    nlinarith [hy₀_ge, hscaled, hmul_prod]
  have hnum_nonneg : 0 ≤ y₀ - Real.sqrt (d₂ - 1 : ℝ) * ‖y‖ := by
    have hdiff_nonneg : 0 ≤ blochScalar B₁ B₂ Φ -
        (Real.sqrt (d₁ - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
          Real.sqrt (d₂ - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
          Real.sqrt ((d₂ - 1 : ℝ) * (d₁ - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖) := by linarith
    exact le_trans (mul_nonneg hx₀_nonneg hdiff_nonneg) hnum_ge
  have hdiv_nonneg : 0 ≤ (y₀ - Real.sqrt (d₂ - 1 : ℝ) * ‖y‖) / Real.sqrt d₂ :=
    div_nonneg hnum_nonneg hs₂_pos.le
  have hsplit : (y₀ - Real.sqrt (d₂ - 1 : ℝ) * ‖y‖) / Real.sqrt d₂ =
      y₀ / Real.sqrt d₂ - Real.sqrt (d₂ - 1 : ℝ) / Real.sqrt d₂ * ‖y‖ := by ring
  linarith

/-- Equal-dimension Bloch-norm positivity criterion on $M_d(\mathbb{C})$: if
$\sqrt{d - 1}\,\|t\| + \sqrt{d - 1}\,\|s\| + (d - 1)\,\|\Delta\| \le R_{00}$, then $\Phi$ is a
positive map. -/
theorem isPositiveMap_of_bloch_bound_same_dim {d : ℕ} [NeZero d] (B₁ B₂ : HermitianONB d)
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ)
    (hbound :
      Real.sqrt (d - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
          Real.sqrt (d - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
          Real.sqrt ((d - 1 : ℝ) * (d - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ ≤
        blochScalar B₁ B₂ Φ) :
    Matrix.IsPositiveMap Φ :=
  isPositiveMap_of_bloch_bound B₁ B₂ hΦ hbound

/-- Counterexample on $(d_1, d_2) = (2, 3)$ showing that the swapped-dimension bound
$\sqrt{d_2 - 1}\,\|t\| + \sqrt{d_1 - 1}\,\|s\| + \sqrt{(d_2 - 1)(d_1 - 1)}\,\|\Delta\| \le R_{00}$
does not imply positivity when $d_1 \ne d_2$, even for the canonical Heisenberg-Weyl bases. -/
theorem counterexample_prop44_swapped_dim :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      let B₁ := hwHermitianONB 2 isHWPhase_hwPhasePlus
      let B₂ := hwHermitianONB 3 isHWPhase_hwPhasePlus
      Matrix.IsStarPreservingMap Φ ∧
        Real.sqrt (3 - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
            Real.sqrt (2 - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
            Real.sqrt ((3 - 1 : ℝ) * (2 - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ ≤
          blochScalar B₁ B₂ Φ ∧
        ¬ Matrix.IsPositiveMap Φ := by
  let B₁ := hwHermitianONB 2 isHWPhase_hwPhasePlus
  let B₂ := hwHermitianONB 3 isHWPhase_hwPhasePlus
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun X ↦ (B₁.elem 0 * X).trace • (B₂.elem 0 + B₂.elem 1)
      map_add' := fun X Y ↦ by rw [mul_add, Matrix.trace_add, add_smul]
      map_smul' := fun c X ↦ by
        rw [mul_smul_comm, Matrix.trace_smul, RingHom.id_apply, smul_assoc] }
  refine ⟨Φ, ?_⟩
  have hstar : Matrix.IsStarPreservingMap Φ := by
    intro X
    change (B₁.elem 0 * Xᴴ).trace • (B₂.elem 0 + B₂.elem 1) =
      ((B₁.elem 0 * X).trace • (B₂.elem 0 + B₂.elem 1))ᴴ
    have htr' : (B₁.elem 0 * Xᴴ).trace = star (B₁.elem 0 * X).trace := by
      rw [← Matrix.trace_conjTranspose (B₁.elem 0 * X), Matrix.conjTranspose_mul,
        (B₁.isHermitian 0).eq, Matrix.trace_mul_comm]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, (B₂.isHermitian 0).eq,
      (B₂.isHermitian 1).eq, htr']
  have hΦ_zero : Φ (B₁.elem 0) = B₂.elem 0 + B₂.elem 1 := by
    change (B₁.elem 0 * B₁.elem 0).trace • (B₂.elem 0 + B₂.elem 1) = B₂.elem 0 + B₂.elem 1
    rw [B₁.trace_mul]
    simp
  have hΦ_ne : ∀ α : TracelessIdx 2, Φ (B₁.elem α.1) = 0 := by
    intro α
    change (B₁.elem 0 * B₁.elem α.1).trace • (B₂.elem 0 + B₂.elem 1) = 0
    have hne : (0 : Fin 4) ≠ α.1 := fun h ↦ α.2 (congrArg Fin.val h.symm)
    rw [B₁.trace_mul]
    simp [hne]
  have hrow : blochRowVec B₁ B₂ Φ = 0 := by
    ext α
    rw [PiLp.zero_apply, blochRowVec_apply, blochMatrix_apply, hΦ_ne α, mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  have hcore : blochCore B₁ B₂ Φ = 0 := by
    ext β α
    rw [Matrix.zero_apply, blochCore_apply, blochMatrix_apply, hΦ_ne α, mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  have hsc : blochScalar B₁ B₂ Φ = 1 := by
    rw [blochScalar_def, blochMatrix_apply]
    change ((B₂.elem 0 * Φ (B₁.elem 0)).trace).re = 1
    rw [hΦ_zero, mul_add, Matrix.trace_add, B₂.trace_mul, B₂.trace_mul]
    simp
  have hcol_norm : ‖blochColVec B₁ B₂ Φ‖ = 1 := by
    have hentry : ∀ β : TracelessIdx 3,
        (blochColVec B₁ B₂ Φ).ofLp β = if β.1 = 1 then 1 else 0 := by
      intro β
      rw [blochColVec_apply, blochMatrix_apply]
      change ((B₂.elem β.1 * Φ (B₁.elem 0)).trace).re = if β.1 = 1 then 1 else 0
      rw [hΦ_zero, mul_add, Matrix.trace_add, B₂.trace_mul, B₂.trace_mul]
      have hne0 : β.1 ≠ 0 := fun h ↦ β.2 (congrArg Fin.val h)
      by_cases h1 : β.1 = 1
      · rw [h1]; simp
      · simp [hne0, h1]
    have hsq : ‖blochColVec B₁ B₂ Φ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [hentry]
      rw [Finset.sum_eq_single (⟨1, by decide⟩ : TracelessIdx 3)]
      · simp
      · intro β _ hβ
        have hne1 : β.1 ≠ 1 := fun h ↦ hβ (Subtype.ext h)
        simp [hne1]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hsqrt := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hswapped :
      Real.sqrt (3 - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
          Real.sqrt (2 - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
          Real.sqrt ((3 - 1 : ℝ) * (2 - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ ≤
        blochScalar B₁ B₂ Φ := by
    rw [hrow, hcore, hsc, hcol_norm, norm_zero]
    norm_num
  have hnot_pos : ¬ Matrix.IsPositiveMap Φ := by
    intro hpos
    have hpsd : (Φ 1).PosSemidef := hpos Matrix.PosSemidef.one
    have hQ1 : hwObservable 3 hwPhasePlus 0 1 =
        hwPhasePlus • shiftOp 3 + star hwPhasePlus • (shiftOp 3)ᴴ := by
      rw [hwObservable_def]
      have hD01 : displacementOp 3 0 1 = shiftOp 3 := by
        simpa using displacementOp_natCast 3 0 1
      rw [hD01]
    have hΦ1 : Φ 1 =
        ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) • (1 + hwObservable 3 hwPhasePlus 0 1) := by
      change (B₁.elem 0 * 1).trace • (B₂.elem 0 + B₂.elem 1) = _
      have htr0 : (B₁.elem 0 * 1).trace = (Real.sqrt 2 : ℂ) := by
        rw [mul_one]; exact B₁.trace_zero
      have hB20 : B₂.elem 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) • 1 := B₂.zero_eq
      have hB21 : B₂.elem 1 = ((1 / Real.sqrt 3 : ℝ) : ℂ) • hwObservable 3 hwPhasePlus 0 1 := by
        have h1 : B₂.elem 1 = (hwHermitianONB 3 isHWPhase_hwPhasePlus).elem ⟨1, by decide⟩ := rfl
        rw [h1, hwHermitianONB_elem, hwIndexEquiv_apply]
        norm_num
      rw [htr0, hB20, hB21, ← smul_add, smul_smul, ← Complex.ofReal_mul]
      congr 2; ring
    have hs3 : ∀ i j : Fin 3, shiftOp 3 i j =
        if i.val = (j.val + 1) % 3 then 1 else 0 := by
      intro i j
      rw [shiftOp_apply]
      fin_cases i <;> fin_cases j <;> exact if_congr (by decide) rfl rfl
    have hshift : ∀ w : Fin 3 → ℂ, (shiftOp 3).mulVec w = ![w 2, w 0, w 1] := by
      intro w; ext i; fin_cases i <;>
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hs3]
          simp
    have hshiftH : ∀ w : Fin 3 → ℂ, (shiftOp 3)ᴴ.mulVec w = ![w 1, w 2, w 0] := by
      intro w; ext i; fin_cases i <;>
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.conjTranspose_apply, hs3]
          simp
    have hpos_coef : 0 < Real.sqrt 2 / Real.sqrt 3 := by positivity
    rcases isHWPhase_iff.mp isHWPhase_hwPhasePlus with hχ | hχ
    · let v : Fin 3 → ℂ := ![2, -1 - 2 * Complex.I, -1 + 2 * Complex.I]
      have hv_nonneg := hpsd.re_dotProduct_nonneg v
      have hquad : RCLike.re (star v ⬝ᵥ (Φ 1).mulVec v) =
          (Real.sqrt 2 / Real.sqrt 3) * (-5) := by
        rw [hΦ1, hQ1, hχ]
        simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hshift, hshiftH]
        simp [v, dotProduct, Fin.sum_univ_three]
        ring
      rw [hquad] at hv_nonneg
      nlinarith
    · let v : Fin 3 → ℂ := ![2, -1 + 2 * Complex.I, -1 - 2 * Complex.I]
      have hv_nonneg := hpsd.re_dotProduct_nonneg v
      have hquad : RCLike.re (star v ⬝ᵥ (Φ 1).mulVec v) =
          (Real.sqrt 2 / Real.sqrt 3) * (-5) := by
        rw [hΦ1, hQ1, hχ]
        simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hshift, hshiftH]
        simp [v, dotProduct, Fin.sum_univ_three]
        ring
      rw [hquad] at hv_nonneg
      nlinarith
  exact ⟨hstar, hswapped, hnot_pos⟩

/-- Non-vacuity witness on strictly unequal dimensions $(d_1, d_2) = (2, 3)$: the unital
depolarizing map $\Phi(X) = \frac{1}{2} \mathrm{Tr}(X) I_3$ is star-preserving, unital,
satisfies the sharp rectangular Bloch-norm criterion of `isPositiveMap_of_bloch_bound`
($t = 0$, $s = 0$, $\Delta = 0$, $R_{00} = \sqrt{3 / 2} > 0$), and is positive. -/
theorem exists_rectangular_bloch_bound_witness :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      let B₁ := hwHermitianONB 2 isHWPhase_hwPhasePlus
      let B₂ := hwHermitianONB 3 isHWPhase_hwPhasePlus
      Matrix.IsStarPreservingMap Φ ∧
        IsUnitalMap Φ ∧
        blochRowVec B₁ B₂ Φ = 0 ∧
        blochColVec B₁ B₂ Φ = 0 ∧
        blochCore B₁ B₂ Φ = 0 ∧
        blochScalar B₁ B₂ Φ = Real.sqrt (3 / 2 : ℝ) ∧
        Real.sqrt (2 - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
            Real.sqrt (3 - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
            Real.sqrt ((3 - 1 : ℝ) * (2 - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ ≤
          blochScalar B₁ B₂ Φ ∧
        Matrix.IsPositiveMap Φ := by
  let B₁ := hwHermitianONB 2 isHWPhase_hwPhasePlus
  let B₂ := hwHermitianONB 3 isHWPhase_hwPhasePlus
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun X ↦ ((1 / 2 : ℝ) : ℂ) • X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ)
      map_add' := fun X Y ↦ by rw [Matrix.trace_add, add_smul, smul_add]
      map_smul' := fun c X ↦ by
        simp only [Matrix.trace_smul, RingHom.id_apply, smul_eq_mul, smul_smul]
        congr 1
        ring }
  refine ⟨Φ, ?_⟩
  have hstar : Matrix.IsStarPreservingMap Φ := by
    intro X
    change ((1 / 2 : ℝ) : ℂ) • Xᴴ.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (((1 / 2 : ℝ) : ℂ) • X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  have hunital : IsUnitalMap Φ := by
    rw [isUnitalMap_iff]
    change ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ).trace •
        (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1
    rw [Matrix.trace_one, Fintype.card_fin, smul_smul]
    norm_num
  have ⟨hcol, hsc⟩ :
      blochColVec B₁ B₂ Φ = 0 ∧ blochScalar B₁ B₂ Φ = Real.sqrt (3 / 2 : ℝ) := by
    simpa using (isUnitalMap_iff_bloch B₁ B₂ hstar).mp hunital
  have hΦ_ne : ∀ α : TracelessIdx 2, Φ (B₁.elem α.1) = 0 := by
    intro α
    change ((1 / 2 : ℝ) : ℂ) • (B₁.elem α.1).trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 0
    rw [B₁.trace_of_ne_zero α.2, zero_smul, smul_zero]
  have hrow : blochRowVec B₁ B₂ Φ = 0 := by
    ext α
    rw [PiLp.zero_apply, blochRowVec_apply, blochMatrix_apply, hΦ_ne α, mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  have hcore : blochCore B₁ B₂ Φ = 0 := by
    ext β α
    rw [Matrix.zero_apply, blochCore_apply, blochMatrix_apply, hΦ_ne α, mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  have hbound :
      Real.sqrt (2 - 1 : ℝ) * ‖blochRowVec B₁ B₂ Φ‖ +
          Real.sqrt (3 - 1 : ℝ) * ‖blochColVec B₁ B₂ Φ‖ +
          Real.sqrt ((3 - 1 : ℝ) * (2 - 1 : ℝ)) * ‖blochCore B₁ B₂ Φ‖ ≤
        blochScalar B₁ B₂ Φ := by
    rw [hrow, hcol, hcore, hsc]
    simp only [norm_zero, mul_zero, add_zero, Real.sqrt_nonneg]
  have hpos : Matrix.IsPositiveMap Φ := isPositiveMap_of_bloch_bound B₁ B₂ hstar hbound
  exact ⟨hstar, hunital, hrow, hcol, hcore, hsc, hbound, hpos⟩

end BlochPositivityCriterion

end Papers.arxiv_2506_05097
