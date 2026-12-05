module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malena Sabaté Landman, "Flexible inner-product free Krylov methods for inverse problems",
arXiv:2510.18853 (v1), https://arxiv.org/abs/2510.18853v1. Original paper copyright (c) 2025 the
author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_18853.FlexibleGeneralizedHessenberg
public import Papers.arxiv_2510_18853.FlexibleHessenberg
public import Papers.arxiv_2510_18853.SpectralConditioning
public import Papers.arxiv_2510_18853.VariationalMajorant

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexamples and Statement Discrepancies in Section 4 (`arXiv:2510.18853v1`)

This module constructs explicit concrete counterexamples on genuine matrices, vectors, and
Algorithm 1 / Algorithm 2 runs (`flexHessRun`, `flexGenHessRun`) documenting
the statement discrepancies analyzed in `Papers/arxiv_2510_18853/README.md`
(`## Formalization Notes`) for Section 4 of Malena Sabaté Landman,
*"Flexible inner-product free Krylov methods for inverse problems"* (`arXiv:2510.18853v1`):

1. **Corollary 2 (`counterexample_cor2_unscaled_sketch`,
   `counterexample_cor2_unscaled_sketch_unit_lam`)**: in S&S-H-FCMRH
   (`\eqref{eq:H_sketched_projection_hybrid}`), only the data-fit residual `A x - b` is sketched by
   `S₁`, whereas the hybrid Tikhonov regularizer `λ ‖x‖₂²` carries unscaled weight `1`. Scaling
   `S₁ = 2 • 1` leaves `posCondNumber S₁ = 1` (`κ(S₁)² - 1 = 0`, including on the restricted range
   `[A Z₁, b]`), yet over-weights data fit relative to `λ ‖x‖₂²` and strictly increases
   `A.tikhonovObjective b lam` (`t(x₀) < t(x₁)`). Monotonicity requires comparing `σ(S₁)²` against
   `1` via `max(‖S₁‖², 1) / min(σ_min⁺(S₁)², 1) - 1`.
2. **Proposition 3 (`counterexample_prop3_upper_factor_pinv`,
   `counterexample_prop3_positive_majorant_shift`)**:
   - In `\eqref{eq:IRW_H_projection_approx}`, `L_k^{LU} U_k^{LU} = W_k L Z_k` has unit lower
     trapezoidal `L_k^{LU} ∈ ℝ^{d × k}` and upper triangular `U_k^{LU} ∈ ℝ^{k × k}`. Writing
     `(U_k^{LU})^† W_k L x` in Proposition 3 has mismatched dimension when `k < d`, fails to match
     `‖U_k^{LU} y‖₂²` even when `d = k = 2`, and omits the distortion of `L_k^{LU}`, allowing the
     `U_k^{LU}`-based relative-decrease bound to hold while `f(x₀) < f(x₁)` strictly increases.
     Left-inversion of `L_k^{LU} U_k^{LU} = W_k L Z_k` instead uses `(L_k^{LU})^†`.
   - For smoothed `ℓ₁` regularization (`p = 1`, `tau = 1`), the tangent-majorant shift `c_k` from
     `isQuadTangentMajorant_lpSmoothReg` is strictly positive (`c_k > 0`), so the proof's
     intermediate inequality `qHat_k(x) ≤ k₁ * q_k(x)` fails whenever `k₁ < 1` unless `1` is
     included in `max(k₁, 1)` or `c_k` is subtracted before forming the relative decrease
     (`qHat_k⁰ = qHat_k - c_k`, matching `\eqref{eq:IRW_H_projection_approx}`).
3. **Corollary 3 (`counterexample_cor3_unshifted_constant`)**: for `S₁ = 2 • 1` and
   `S₂ = 2 • 1` (`C = Matrix.fromBlocks S₁ 0 0 S₂` with `posCondNumber C = 1`), keeping an
   unsketched `c_k > 0` inside `qHat_k` violates `σ_min⁺(C)² * q_k(x) ≤ qHat_k(x)`, whereas the
   unshifted functional `qHat_k⁰` of `\eqref{eq:H_sketched_projection_IRW}` satisfies the two-sided
   `C`-sandwich; in addition, when `λ ≠ 1`, omitting `√λ` in the coupled subspace range
   `[[A Z_k, b]; [W_k L Z_k, 0]]` allows `posCondNumber (C * Q_paper) = 1` even for block-diagonal
   `C = diag(S₁, S₂)` while the S&S-IRW-FCMRH step strictly increases `f(x)` (`f(x₀) < f(x₁)`).
-/

public section

namespace Papers.arxiv_2510_18853

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Private reusable helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {m k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [toEuclideanLin, toLpLin_mul_same]

private lemma one_permMatrix_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    (1 : Equiv.Perm (Fin m)).permMatrix ℝ * M = M := by
  ext i j
  change ((1 : Equiv.Perm (Fin m)).permMatrix ℝ *ᵥ fun k ↦ M k j) i = M i j
  rw [permMatrix_mulVec]
  rfl

/-- Spectral norm, smallest positive singular value, and positive condition number of any matrix
`M : Matrix m (Fin r) ℝ` (`0 < r`) satisfying `Mᵀ * M = (σ ^ 2) • 1` with `0 < σ`. -/
private lemma spectral_of_transpose_mul_self_eq_sq_smul_one {m : Type*} [Fintype m]
    {r : ℕ} (hr : 0 < r) {M : Matrix m (Fin r) ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hgram : Mᵀ * M = (σ ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    M ≠ 0 ∧ ‖M‖ = σ ∧ M.minPosSingularValue = σ ∧ posCondNumber M = 1 := by
  classical
  let e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    EuclideanSpace.basisFun (Fin r) ℝ
  let μ : Fin r → ℝ := fun _ ↦ σ ^ 2
  have hμ : Antitone μ := fun _ _ _ ↦ le_rfl
  have he : ∀ i : Fin r,
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (e i) = (μ i : ℝ) • e i := by
    intro i
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    apply WithLp.ofLp_injective 2
    have hcomp : (Mᵀ.toEuclideanLin (M.toEuclideanLin (e i))).ofLp =
        (Mᵀ * M) *ᵥ (e i).ofLp := by
      change Mᵀ *ᵥ (M *ᵥ (e i).ofLp) = (Mᵀ * M) *ᵥ (e i).ofLp
      rw [mulVec_mulVec]
    rw [hcomp, hgram, smul_mulVec, one_mulVec]
    rfl
  have hsv : ∀ k : Fin r, M.toEuclideanLin.singularValues k = σ := by
    intro k
    have hsq := M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he k
    exact (sq_eq_sq₀ (M.toEuclideanLin.singularValues_nonneg k) hσ.le).mp hsq
  have hnorm : ‖M‖ = σ := by
    rw [l2_opNorm_eq_singularValues_zero]
    exact hsv ⟨0, hr⟩
  have hne : M ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    linarith
  have hrank : M.rank = r := by
    rw [M.rank_eq_finrank_range_toEuclideanLin]
    have hle : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≤ r := by
      have hw := M.rank_le_card_width
      rwa [M.rank_eq_finrank_range_toEuclideanLin, Fintype.card_fin] at hw
    have hpos_last : 0 < M.toEuclideanLin.singularValues (r - 1) := by
      rw [hsv ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
      exact hσ
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range] at hpos_last
    omega
  have hmin : M.minPosSingularValue = σ := by
    rw [minPosSingularValue_def, hrank]
    exact hsv ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hcond : posCondNumber M = 1 := by
    rw [posCondNumber_def, hnorm, hmin, div_self hσ.ne']
  exact ⟨hne, hnorm, hmin, hcond⟩

/-- Closed-form execution of `flexHessRun (α • 1) ![b₀, 0] 0 P` at `k = 1` and `k = 2` on `Fin 2`
when `0 < α`, `0 < b₀`, and `(P 0 *ᵥ ![1, 0]) 1 ≠ 0`. -/
private lemma flexHessRun_smul_one_fin_two {α b₀ : ℝ} (hα : 0 < α) (hb₀ : 0 < b₀)
    (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hz₁ : (P 0 *ᵥ ![1, 0]) 1 ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := α • 1
    let b : Fin 2 → ℝ := ![b₀, 0]
    let z := P 0 *ᵥ ![1, 0]
    let w := P 1 *ᵥ ![0, 1]
    let st₁ := flexHessRun A b 0 P 1
    let st₂ := flexHessRun A b 0 P 2
    st₁.stopped = false ∧ st₁.p = 1 ∧ st₁.beta = b₀ ∧
      st₁.Z = Matrix.of ![![z 0], ![z 1]] ∧ st₁.V = 1 ∧
      st₁.H = Matrix.of ![![α * z 0], ![α * z 1]] ∧
      st₂.Z = Matrix.of ![![z 0, w 0], ![z 1, w 1]] := by
  intro A b z w st₁ st₂
  have hr₀ : b - A *ᵥ 0 = ![b₀, 0] := by simp [b]
  have hr₀_ne : b - A *ᵥ 0 ≠ 0 := by
    rw [hr₀]; intro h; have h0 := congr_fun h 0; simp [hb₀.ne'] at h0
  have hp0 : ∀ h : 0 < 2, (1 : Equiv.Perm (Fin 2)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (b - A *ᵥ 0) 1 ⟨0, h⟩) = 1 := fun h ↦ by
    rw [show (⟨0, h⟩ : Fin 2) = 0 from rfl,
      show pivotArgmax (b - A *ᵥ 0) 1 0 = 0 from
        pivotArgmax_eq_of_unique_max (Fin.zero_le 0) fun j _ hle ↦ by
          rw [hr₀] at hle
          fin_cases j
          · rfl
          · simp [abs_of_pos hb₀] at hle; linarith,
      Equiv.swap_self, show Equiv.refl (Fin 2) = 1 from rfl, mul_one]
  have hv₀ : b₀⁻¹ • (![b₀, 0] : Fin 2 → ℝ) = ![1, 0] := by
    ext i; fin_cases i <;> simp [hb₀.ne']
  have hst0 : flexHessRun A b 0 P 0 =
      { p := 1, beta := b₀, V := appendCol 0 ![1, 0], Z := 0, H := 0,
        zNext := z, stopped := false } := by
    rw [flexHessRun_zero]
    change (let r₀ := b - A *ᵥ 0
      if hr : 0 < 2 ∧ r₀ ≠ 0 then
        let p₀ := (1 : Equiv.Perm (Fin 2)) * Equiv.swap ⟨0, hr.1⟩ (pivotArgmax r₀ 1 ⟨0, hr.1⟩)
        let β := r₀ (p₀ ⟨0, hr.1⟩); let v₀ := β⁻¹ • r₀
        ({ p := p₀, beta := β, V := appendCol 0 v₀, Z := 0, H := 0,
           zNext := P 0 *ᵥ v₀, stopped := false } : FlexHessState 2 0)
      else _) = _
    rw [dite_eq_left_of_eq_true (eq_true ⟨by decide, hr₀_ne⟩)]
    dsimp only
    rw [hp0 (by decide), show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hr₀]
    simp [hv₀, z]
  have hw₀ : A *ᵥ z = ![α * z 0, α * z 1] := by
    ext i; fin_cases i <;> simp [A, smul_mulVec]
  have hwFinal : elimVec 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]) (A *ᵥ z) 1 =
      ![0, α * z 1] := by
    rw [elimVec_succ, elimVec_zero]
    change ((if hsr : 0 < 1 then if hsm : 0 < 2 then
      let c := (A *ᵥ z) ((1 : Equiv.Perm (Fin 2)) ⟨0, hsm⟩)
      (c, (A *ᵥ z) - c • (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]).col ⟨0, hsr⟩)
      else _ else _) : ℝ × (Fin 2 → ℝ)).2 = _
    rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one),
      dite_eq_left_of_eq_true (eq_true (by decide)),
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, col_appendCol_last, hw₀]
    ext i; fin_cases i <;> simp
  have hc0 : elimCoeff 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]) (A *ᵥ z) 0 =
      α * z 0 := by
    change ((if hsr : 0 < 1 then if hsm : 0 < 2 then
      let c := (A *ᵥ z) ((1 : Equiv.Perm (Fin 2)) ⟨0, hsm⟩)
      (c, (A *ᵥ z) - c • (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]).col ⟨0, hsr⟩)
      else _ else _) : ℝ × (Fin 2 → ℝ)).1 = _
    rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one),
      dite_eq_left_of_eq_true (eq_true (by decide)),
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hw₀]
    simp
  have hwFinal_ne : (![0, α * z 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h1 : α * z 1 = 0 := by simpa using congr_fun h 1
    exact mul_ne_zero hα.ne' hz₁ h1
  have hw_cond : 1 < 2 ∧
      elimVec 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]) (A *ᵥ z) 1 ≠ 0 := by
    rw [hwFinal]; exact ⟨by decide, hwFinal_ne⟩
  have hp1 : ∀ h : 0 + 1 < 2,
      pivotArgmax (![0, α * z 1] : Fin 2 → ℝ) 1 ⟨0 + 1, h⟩ = 1 := fun h ↦ by
    rw [show (⟨0 + 1, h⟩ : Fin 2) = 1 from rfl]
    refine pivotArgmax_eq_of_unique_max le_rfl fun j hj _ ↦ ?_
    fin_cases j <;> [simp at hj; rfl]
  have hv₁ : (α * z 1)⁻¹ • (![0, α * z 1] : Fin 2 → ℝ) = ![0, 1] := by
    have hne : α * z 1 ≠ 0 := mul_ne_zero hα.ne' hz₁
    ext i; fin_cases i
    · simp
    · change (α * z 1)⁻¹ * (α * z 1) = 1
      exact inv_mul_cancel₀ hne
  have hst1_eq : st₁ =
      { p := 1, beta := b₀,
        V := appendCol (appendCol 0 ![1, 0]) ![0, 1],
        Z := appendCol 0 z,
        H := extendHessenberg 0 (fun _ ↦ α * z 0) (α * z 1),
        zNext := w, stopped := false } := by
    dsimp only [st₁]
    rw [flexHessRun_succ, hst0]
    change (if false = true then _ else
      let w₀ := A *ᵥ z
      let c : Fin 1 → ℝ := fun s ↦ elimCoeff 1 (appendCol 0 ![1, 0]) w₀ s
      let wF := elimVec 1 (appendCol 0 ![1, 0]) w₀ 1
      if h : 1 < 2 ∧ wF ≠ 0 then
        let p' := (1 : Equiv.Perm (Fin 2)) * Equiv.swap ⟨1, h.1⟩ (pivotArgmax wF 1 ⟨1, h.1⟩)
        let hSub := wF (p' ⟨1, h.1⟩); let vNext := hSub⁻¹ • wF
        ({ p := p', beta := b₀, V := appendCol (appendCol 0 ![1, 0]) vNext, Z := appendCol 0 z,
           H := extendHessenberg 0 c hSub, zNext := P 1 *ᵥ vNext,
           stopped := false } : FlexHessState 2 1)
      else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hw_cond), show (⟨1, _⟩ : Fin 2) = 1 from rfl]
    have hc_eq : (fun s : Fin 1 ↦
        elimCoeff 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]) (A *ᵥ z) s) =
        fun _ ↦ α * z 0 := by
      ext s; fin_cases s; exact hc0
    have hp1' : pivotArgmax (![0, α * z 1] : Fin 2 → ℝ) 1 1 = 1 := hp1 (by decide)
    rw [hwFinal, hc_eq, hp1', Equiv.swap_self, show Equiv.refl (Fin 2) = 1 from rfl, mul_one]
    have hv_sub : ((![0, α * z 1] : Fin 2 → ℝ) ((1 : Equiv.Perm (Fin 2)) 1)) = α * z 1 := rfl
    rw [hv_sub, hv₁]
  have hZ1 : appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) z = Matrix.of ![![z 0], ![z 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hV1 : appendCol (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]) ![0, 1] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH1 : extendHessenberg (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ ↦ α * z 0) (α * z 1) =
      Matrix.of ![![α * z 0], ![α * z 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZ2 : st₂.Z = Matrix.of ![![z 0, w 0], ![z 1, w 1]] := by
    have hz2_app : st₂.Z = appendCol st₁.Z st₁.zNext := by
      dsimp only [st₂]
      rw [flexHessRun_succ]
      change FlexHessState.Z (if st₁.stopped then _ else
        if h : 2 < 2 ∧ _ then _ else _) = _
      split
      · rfl
      · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ Nat.lt_irrefl 2 h.1)]
    rw [hz2_app, hst1_eq, hZ1]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hst1_eq]
  exact ⟨rfl, rfl, rfl, hZ1, hV1, hH1, hZ2⟩

/-- Exact unique constrained minimization of a 1D positive quadratic along `Z₁`. -/
private lemma unique_min_quad_fin_one {m : Type*}
    (Z₁ : Matrix m (Fin 1) ℝ) {qHat : EuclideanSpace ℝ m → ℝ}
    {a b c : ℝ} (ha : 0 < a)
    (hq : ∀ t : ℝ,
      qHat (Z₁.toEuclideanLin (WithLp.toLp 2 ![t])) = a * t ^ 2 - 2 * b * t + c) :
    let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![b / a]
    let x₁ : EuclideanSpace ℝ m := Z₁.toEuclideanLin y₁
    qHat x₁ = c - b ^ 2 / a ∧
      IsLeast (qHat '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ m)))
        (qHat x₁) ∧
      ∀ x ∈ LinearMap.range Z₁.toEuclideanLin, qHat x = qHat x₁ ↔ x = x₁ := by
  intro y₁ x₁
  have hx₁_val : qHat x₁ = c - b ^ 2 / a := by
    dsimp only [x₁, y₁]
    rw [hq (b / a)]
    field_simp [ha.ne']
    ring
  have hcomplete (t : ℝ) :
      a * t ^ 2 - 2 * b * t + c = a * (t - b / a) ^ 2 + (c - b ^ 2 / a) := by
    field_simp [ha.ne']
    ring
  have hy_rep (y : EuclideanSpace ℝ (Fin 1)) : y = WithLp.toLp 2 ![y.ofLp 0] := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; rfl
  refine ⟨hx₁_val, ⟨⟨x₁, ⟨y₁, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [hy_rep y, hq (y.ofLp 0), hcomplete, hx₁_val]
    linarith [mul_nonneg ha.le (sq_nonneg (y.ofLp 0 - b / a))]
  · rintro _ ⟨y, rfl⟩
    constructor
    · intro heq
      rw [hy_rep y, hq (y.ofLp 0), hcomplete, hx₁_val] at heq
      have hsq0 : (y.ofLp 0 - b / a) ^ 2 = 0 := by
        have hmul0 : a * (y.ofLp 0 - b / a) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left ha.ne'
      have ht : y.ofLp 0 = b / a := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      dsimp only [x₁, y₁]
      rw [hy_rep y, ht]
    · intro hx_eq
      rw [hx_eq]

/-- At `xBar = 0` with `p = 1` and `tau = 1`, `lpWeightDiag 1 1 0` equals the identity matrix. -/
private lemma lpWeightDiag_one_one_zero {d : Type*} [DecidableEq d] :
    lpWeightDiag 1 1 (0 : EuclideanSpace ℝ d) = 1 := by
  rw [lpWeightDiag_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Rational evaluation of `(u ^ 2 + 1) ^ (1 / 2 : ℝ)` when `u ^ 2 + 1 = v ^ 2` with `0 ≤ v`. -/
private lemma rpow_half_sq_add_one {u v : ℝ} (hv : 0 ≤ v) (hsq : u ^ 2 + 1 = v ^ 2) :
    (u ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) = v := by
  rw [one_pow, hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq hv]

end Helpers

/-! ### 2. Discrepancy 1: Unscaled Sketching in Hybrid Corollary 2 -/

section DiscrepancyCor2

/-- **Counterexample to Corollary 2 (`\eqref{eq:H_sketched_projection_hybrid}`, lines 382–387)**:
for `A = 1 : Matrix (Fin 2) (Fin 2) ℝ` (`IsUnit A`, `ker A ∩ ker L = ⊥` with `L = 1`), nonzero
`b = (5, 0)`, `lam = 4 > 0`, `x₀ = 0`, 1-step `flexHessRun` (`stopped = false`, orthonormal-column
`Z₁` so `‖Z₁ y‖₂² = ‖y‖₂²` and `\eqref{eq:H_sketched_projection_hybrid}` coincides identically
with `qHat(x) = ‖S₁(A x - b)‖₂² + lam * ‖x‖₂²`), and `S₁ = (2 : ℝ) • 1`:
- `S₁` is invertible with `posCondNumber S₁ = 1` (`posCondNumber S₁ ^ 2 - 1 = 0`, including on the
  restricted subspace `range [A Z₁, b] = ⊤`),
- the unique constrained minimizer `x₁ ∈ range Z₁` satisfies `0 < qHat x₁` and strict decrease
  `(qHat x₀ - qHat x₁) / qHat x₁ > posCondNumber S₁ ^ 2 - 1`,
- yet the true Tikhonov objective strictly increases:
  `A.tikhonovObjective b lam x₀ < A.tikhonovObjective b lam x₁` (`25 < 109 / 4`).

Mathematically, scaling `S₁` by `α > 1` leaves `κ(S₁) = 1` invariant while weighting the data fit
by `α²` against the unsketched `1 · λ ‖x‖₂²`; the valid monotonicity threshold from Proposition 2
is `max(‖S₁‖², 1) / min(S₁.minPosSingularValue², 1) - 1 = 3` (which `9 / 41` does not exceed). -/
theorem counterexample_cor2_unscaled_sketch :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 4
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]] else 1
    let st₁ := flexHessRun A b.ofLp x₀.ofLp P 1
    let Z₁ := st₁.Z
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let qHat : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := Z₁.toEuclideanLin (WithLp.toLp 2 ![3 / 2])
    A ≠ 0 ∧ IsUnit A ∧
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      b ≠ 0 ∧ 0 < lam ∧ st₁.stopped = false ∧ Z₁.IsUnitaryCols ∧
      Function.Injective Z₁.mulVec ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        ‖S₁.toEuclideanLin (A.toEuclideanLin (Z₁.toEuclideanLin y) - b)‖ ^ 2 + lam * ‖y‖ ^ 2 =
          qHat (Z₁.toEuclideanLin y)) ∧
      IsUnit S₁ ∧ posCondNumber S₁ = 1 ∧ posCondNumber S₁ ^ 2 - 1 = 0 ∧
      LinearMap.range (Matrix.of ![![(A * Z₁) 0 0, b.ofLp 0],
        ![(A * Z₁) 1 0, b.ofLp 1]]).toEuclideanLin = ⊤ ∧
      x₁ ∈ LinearMap.range Z₁.toEuclideanLin ∧
      IsLeast (qHat '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))))
        (qHat x₁) ∧
      (∀ x ∈ LinearMap.range Z₁.toEuclideanLin, qHat x = qHat x₁ ↔ x = x₁) ∧
      0 < qHat x₁ ∧
      posCondNumber S₁ ^ 2 - 1 < (qHat x₀ - qHat x₁) / qHat x₁ ∧
      A.tikhonovObjective b lam x₀ < A.tikhonovObjective b lam x₁ := by
  intro A L b x₀ lam P st₁ Z₁ S₁ qHat x₁
  have hPz : P 0 *ᵥ ![1, 0] = ![3 / 5, 4 / 5] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hrun := flexHessRun_smul_one_fin_two (α := 1) (b₀ := 5)
    (by norm_num) (by norm_num) P (by rw [hPz]; norm_num)
  have hA_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A := one_smul _ _
  have hstop : st₁.stopped = false := by
    simpa only [st₁, b, x₀, hA_eq, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun.1
  have hZ₁_eq : Z₁ = Matrix.of ![![3 / 5], ![4 / 5]] := by
    have hz : (flexHessRun ((1 : ℝ) • 1) ![5, 0] 0 P 1).Z =
        Matrix.of ![![(P 0 *ᵥ ![1, 0]) 0], ![(P 0 *ᵥ ![1, 0]) 1]] := hrun.2.2.2.1
    rw [hPz, hA_eq] at hz
    simpa only [Z₁, st₁, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hz
  have hZ₁_unit : Z₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial, hZ₁_eq]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hZ₁_inj : Function.Injective Z₁.mulVec := hZ₁_unit.mulVec_injective
  have hproj_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
      ‖S₁.toEuclideanLin (A.toEuclideanLin (Z₁.toEuclideanLin y) - b)‖ ^ 2 + lam * ‖y‖ ^ 2 =
        qHat (Z₁.toEuclideanLin y) := fun y ↦ by
    dsimp only [qHat]
    rw [hZ₁_unit.norm_toEuclideanLin y]
  have hA_ne : A ≠ 0 := by
    intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [A] at h00
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxA, _⟩
    simpa [A, toEuclideanLin] using hxA
  have hb_ne : b ≠ 0 := by
    intro h; have h0 := congr_fun (congrArg WithLp.ofLp h) 0; simp [b] at h0
  have hS₁_unit : IsUnit S₁ := by
    rw [isUnit_iff_isUnit_det]
    have hdet : S₁.det = 4 := by simp [S₁, Fintype.card_fin]; norm_num
    rw [hdet]; norm_num
  have hS₁_gram : S₁ᵀ * S₁ = ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁] <;> norm_num
  obtain ⟨_, _, _, hS₁_cond⟩ := spectral_of_transpose_mul_self_eq_sq_smul_one
    (by decide) (by norm_num : (0 : ℝ) < 2) hS₁_gram
  have hS₁_cond_sq : posCondNumber S₁ ^ 2 - 1 = 0 := by rw [hS₁_cond]; norm_num
  have hrange_full :
      LinearMap.range (Matrix.of ![![(A * Z₁) 0 0, b.ofLp 0],
        ![(A * Z₁) 1 0, b.ofLp 1]]).toEuclideanLin = ⊤ := by
    set B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(A * Z₁) 0 0, b.ofLp 0], ![(A * Z₁) 1 0, b.ofLp 1]]
    have hB_unit : IsUnit B := by
      rw [isUnit_iff_isUnit_det]
      have hdet : B.det = -4 := by simp [B, A, hZ₁_eq, b, det_fin_two]; norm_num
      rw [hdet]; norm_num
    rw [LinearMap.range_eq_top]
    intro v
    have hdet : IsUnit B.det := (isUnit_iff_isUnit_det _).mp hB_unit
    refine ⟨B⁻¹.toEuclideanLin v, ?_⟩
    rw [← toEuclideanLin_mul_apply, mul_nonsing_inv B hdet]
    simp [toEuclideanLin]
  have hqHat_poly : ∀ t : ℝ,
      qHat (Z₁.toEuclideanLin (WithLp.toLp 2 ![t])) = 8 * t ^ 2 - 2 * 12 * t + 100 := by
    intro t
    dsimp only [qHat, S₁, A, b, lam]
    rw [hZ₁_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨hx₁_val, hmin, huniq⟩ :=
    unique_min_quad_fin_one Z₁ (by norm_num : (0 : ℝ) < 8) hqHat_poly
  have hqHat_x₀ : qHat x₀ = 100 := by
    dsimp only [qHat, S₁, A, b, x₀, lam]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have h12_eq : (WithLp.toLp 2 ![3 / 2] : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 ![12 / 8] := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; norm_num
  have hqHat_x₁ : qHat x₁ = 82 := by
    dsimp only [x₁]; rw [h12_eq, hx₁_val]; norm_num
  have hmin' :
      IsLeast (qHat '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))))
        (qHat x₁) := by
    dsimp only [x₁]; rwa [h12_eq]
  have huniq' : ∀ x ∈ LinearMap.range Z₁.toEuclideanLin, qHat x = qHat x₁ ↔ x = x₁ := by
    dsimp only [x₁]; rwa [h12_eq]
  have hrel : posCondNumber S₁ ^ 2 - 1 < (qHat x₀ - qHat x₁) / qHat x₁ := by
    rw [hS₁_cond_sq, hqHat_x₀, hqHat_x₁]; norm_num
  have htik_inc : A.tikhonovObjective b lam x₀ < A.tikhonovObjective b lam x₁ := by
    rw [tikhonovObjective_def, tikhonovObjective_def]
    dsimp only [A, b, x₀, x₁, lam]
    rw [hZ₁_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, toLpLin_apply,
      mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_sub, WithLp.ofLp_zero, WithLp.ofLp_toLp,
      Pi.sub_apply, Pi.zero_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨hA_ne, isUnit_one, hker, hb_ne, by norm_num, hstop, hZ₁_unit, hZ₁_inj, hproj_eq,
    hS₁_unit, hS₁_cond, hS₁_cond_sq, hrange_full, ⟨WithLp.toLp 2 ![3 / 2], rfl⟩,
    hmin', huniq', by linarith [hqHat_x₁], hrel, htik_inc⟩

/-- Companion `lam = 1` witness for Corollary 2 (`\eqref{eq:H_sketched_projection_hybrid}`): with
unit regularization parameter `lam = 1`, invertible `A = (1 / 2 : ℝ) • 1`, `x₀ = 0`, 1-step
`flexHessRun` (`stopped = false`, `Z₁.IsUnitaryCols`), and `S₁ = (2 : ℝ) • 1`,
`posCondNumber S₁ = 1` and `(qHat x₀ - qHat x₁) / qHat x₁ > posCondNumber S₁ ^ 2 - 1`, yet
`t(x₀) = 25 < 109 / 4 = t(x₁)`.
(For `A = 1`, `x₀ = 0`, and `S₁ = 2 • 1`, `x₁ = (4 / (4 + lam)) P_{Z₁} b` exceeds the descent
cutoff `2 / (1 + lam)` iff `lam > 2`, or equivalently `lam / σ_min(A)² > 2`.) -/
theorem counterexample_cor2_unscaled_sketch_unit_lam :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 1
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]] else 1
    let st₁ := flexHessRun A b.ofLp x₀.ofLp P 1
    let Z₁ := st₁.Z
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let qHat : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := Z₁.toEuclideanLin (WithLp.toLp 2 ![3])
    IsUnit A ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      st₁.stopped = false ∧ Z₁.IsUnitaryCols ∧ posCondNumber S₁ ^ 2 - 1 = 0 ∧
      IsLeast (qHat '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))))
        (qHat x₁) ∧
      0 < qHat x₁ ∧
      posCondNumber S₁ ^ 2 - 1 < (qHat x₀ - qHat x₁) / qHat x₁ ∧
      A.tikhonovObjective b lam x₀ < A.tikhonovObjective b lam x₁ := by
  intro A L b x₀ lam P st₁ Z₁ S₁ qHat x₁
  have hPz : P 0 *ᵥ ![1, 0] = ![3 / 5, 4 / 5] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hrun := flexHessRun_smul_one_fin_two (α := 1 / 2) (b₀ := 5)
    (by norm_num) (by norm_num) P (by rw [hPz]; norm_num)
  have hstop : st₁.stopped = false := by
    simpa only [st₁, A, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun.1
  have hZ₁_eq : Z₁ = Matrix.of ![![3 / 5], ![4 / 5]] := by
    have hz : (flexHessRun ((1 / 2 : ℝ) • 1) ![5, 0] 0 P 1).Z =
        Matrix.of ![![(P 0 *ᵥ ![1, 0]) 0], ![(P 0 *ᵥ ![1, 0]) 1]] := hrun.2.2.2.1
    rw [hPz] at hz
    simpa only [Z₁, st₁, A, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hz
  have hZ₁_unit : Z₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial, hZ₁_eq]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA_unit : IsUnit A := by
    rw [isUnit_iff_isUnit_det]
    have hdet : A.det = 1 / 4 := by simp [A, Fintype.card_fin]; norm_num
    rw [hdet]; norm_num
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨_, hxL⟩
    simpa [L, toEuclideanLin] using hxL
  have hS₁_gram : S₁ᵀ * S₁ = ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁] <;> norm_num
  obtain ⟨_, _, _, hS₁_cond⟩ := spectral_of_transpose_mul_self_eq_sq_smul_one
    (by decide) (by norm_num : (0 : ℝ) < 2) hS₁_gram
  have hS₁_cond_sq : posCondNumber S₁ ^ 2 - 1 = 0 := by rw [hS₁_cond]; norm_num
  have hqHat_poly : ∀ t : ℝ,
      qHat (Z₁.toEuclideanLin (WithLp.toLp 2 ![t])) = 2 * t ^ 2 - 2 * 6 * t + 100 := by
    intro t
    dsimp only [qHat, S₁, A, b, lam]
    rw [hZ₁_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨hx₁_val, hmin, _⟩ :=
    unique_min_quad_fin_one Z₁ (by norm_num : (0 : ℝ) < 2) hqHat_poly
  have h62 : (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![6 / 2] := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; norm_num
  have hmin' :
      IsLeast (qHat '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))))
        (qHat x₁) := by
    dsimp only [x₁]; rwa [h62]
  have hqHat_x₁ : qHat x₁ = 82 := by
    dsimp only [x₁]; rw [h62, hx₁_val]; norm_num
  have hqHat_x₀ : qHat x₀ = 100 := by
    dsimp only [qHat, S₁, A, b, x₀, lam]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have hrel : posCondNumber S₁ ^ 2 - 1 < (qHat x₀ - qHat x₁) / qHat x₁ := by
    rw [hS₁_cond_sq, hqHat_x₀, hqHat_x₁]; norm_num
  have htik_inc : A.tikhonovObjective b lam x₀ < A.tikhonovObjective b lam x₁ := by
    rw [tikhonovObjective_def, tikhonovObjective_def]
    dsimp only [A, b, x₀, x₁, lam]
    rw [hZ₁_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_toLp, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨hA_unit, hker, hstop, hZ₁_unit, hS₁_cond_sq, hmin', by linarith [hqHat_x₁], hrel,
    htik_inc⟩

end DiscrepancyCor2

/-! ### 3. Discrepancy 2: `(U_k^{LU})^†` vs `(L_k^{LU})^†` and Positive Shift `c_k` -/

section DiscrepancyProp3

/-- **Counterexample to Proposition 3 (`(U_k^{LU})^†` vs `(L_k^{LU})^†`, lines 394 & 406–412)**:
with `d = 2, n = 2`, invertible `A = 1`, `L = 1`, positive-definite diagonal
`W_k = lpWeightDiag 1 1 0`, `b = (12, 0)`, `x₀ = 0`, `lam = 119 / 25 > 0`, and `flexHessRun`
iterates `st₁` (`k = 1`, `stopped = false`) and `st₂` (`k = 2`):
1. At `k = 1`, `L_lu1 * U_lu1 = W_k * L * st₁.Z` has `(1.permMatrix ℝ * L_lu1).IsUnitLowerTrap`
   and `U_lu1 : Matrix (Fin 1) (Fin 1) ℝ` while `(W_k * L).toEuclideanLin x ∈ ℝ²`
   (`Fintype.card (Fin 1) ≠ Fintype.card (Fin 2)`); even at `d = k = 2`, the square LU
   factorization `L_lu2 * U_lu2 = W_k * L * st₂.Z` (`L_lu2 ≠ 1` unit lower triangular, `U_lu2`
   upper triangular) satisfies
   `‖L_lu2.pinv.toEuclideanLin ((W_k * L).toEuclideanLin (st₂.Z.toEuclideanLin y))‖ ^ 2 =
     ‖U_lu2.toEuclideanLin y‖ ^ 2` for every `y`, whereas
   `‖U_lu2.pinv.toEuclideanLin ((W_k * L).toEuclideanLin (st₂.Z.toEuclideanLin y))‖ ^ 2 ≠
     ‖U_lu2.toEuclideanLin y‖ ^ 2` at `y = (1, 0)`.
2. In the `2 × 2` IRW-FCMRH step (`\eqref{eq:IRW_H_projection_approx}` at `k = 1`), both
   `st₁.V.pinv` and `U_lu1.pinv` have all positive singular values equal to `1`, so the
   `U_lu1^†`-based threshold `max(σ₁(U₂^†)², σ₁(U_lu1^†)²) / min(σ₂(U₂^†)², σ₁(U_lu1^†)²) - 1`
   is `0` and `(qHat_y 0 - qHat_y y₁) / qHat_y y₁ > 0`, yet both the variational objective
   `variationalObj A b lam (lpSmoothReg 1 1 L)` and `irwFunctional A b lam L (lpWeightDiag 1 1)`
   strictly increase from `x₀ = 0` to `x₁ = st₁.Z y₁` (`f(x₀) < f(x₁)`), because the omitted
   unit lower trapezoidal factor `L_lu1` carries the distortion. -/
theorem counterexample_prop3_upper_factor_pinv :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 119 / 25
    let W_k : Matrix (Fin 2) (Fin 2) ℝ := lpWeightDiag 1 1 (L.toEuclideanLin x₀)
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then Matrix.of ![![1, 0], ![16 / 5, 1]]
        else Matrix.of ![![1, 1], ![0, 21 / 5]]
    let st₁ := flexHessRun A b.ofLp x₀.ofLp P 1
    let st₂ := flexHessRun A b.ofLp x₀.ofLp P 2
    let L_lu1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![16 / 5]]
    let U_lu1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let L_lu2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![16 / 5, 1]]
    let U_lu2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let qHat_y : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
      ‖st₁.H.toEuclideanLin y - st₁.beta • WithLp.toLp 2 (Pi.single 0 1)‖ ^ 2 +
        lam * ‖U_lu1.toEuclideanLin y‖ ^ 2
    let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 4]
    let x₁ : EuclideanSpace ℝ (Fin 2) := st₁.Z.toEuclideanLin y₁
    let f := variationalObj A b lam (lpSmoothReg 1 1 L)
    let f_irw := irwFunctional A b lam L (lpWeightDiag 1 1)
    IsUnit A ∧ IsUnit L ∧ W_k.PosDef ∧ st₁.stopped = false ∧
      Fintype.card (Fin 1) ≠ Fintype.card (Fin 2) ∧
      IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu1) ∧
      U_lu1.IsUpperTriangular ∧ L_lu1 * U_lu1 = W_k * L * st₁.Z ∧
      L_lu2 ≠ 1 ∧ IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu2) ∧
      U_lu2.IsUpperTriangular ∧ L_lu2 * U_lu2 = W_k * L * st₂.Z ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖L_lu2.pinv.toEuclideanLin ((W_k * L).toEuclideanLin (st₂.Z.toEuclideanLin y))‖ ^ 2 =
          ‖U_lu2.toEuclideanLin y‖ ^ 2) ∧
      ‖U_lu2.pinv.toEuclideanLin
          ((W_k * L).toEuclideanLin (st₂.Z.toEuclideanLin (WithLp.toLp 2 ![1, 0])))‖ ^ 2 ≠
        ‖U_lu2.toEuclideanLin (WithLp.toLp 2 ![1, 0])‖ ^ 2 ∧
      IsLeast (Set.range qHat_y) (qHat_y y₁) ∧ 0 < qHat_y y₁ ∧
      max ((toEuclideanLin st₁.V.pinv).singularValues 0 ^ 2)
          ((toEuclideanLin U_lu1.pinv).singularValues 0 ^ 2) /
        min ((toEuclideanLin st₁.V.pinv).singularValues 1 ^ 2)
          ((toEuclideanLin U_lu1.pinv).singularValues 0 ^ 2) - 1 ≤
        (qHat_y 0 - qHat_y y₁) / qHat_y y₁ ∧
      f x₀ < f x₁ ∧ f_irw x₀ < f_irw x₁ := by
  intro A L b x₀ lam W_k P st₁ st₂ L_lu1 U_lu1 L_lu2 U_lu2 qHat_y y₁ x₁ f f_irw
  have hWk_pos : W_k.PosDef := posDef_lpWeightDiag 1 one_ne_zero _
  have hWk_eq : W_k = 1 := by
    dsimp only [W_k, L, x₀]
    rw [map_zero]
    exact lpWeightDiag_one_one_zero
  have hPz : P 0 *ᵥ ![1, 0] = ![1, 16 / 5] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hPw : P 1 *ᵥ ![0, 1] = ![1, 21 / 5] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hrun := flexHessRun_smul_one_fin_two (α := 1) (b₀ := 12)
    (by norm_num) (by norm_num) P (by rw [hPz]; norm_num)
  have hA_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A := one_smul _ _
  have hstop : st₁.stopped = false := by
    simpa only [st₁, b, x₀, hA_eq, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun.1
  have hbeta : st₁.beta = 12 := by
    simpa only [st₁, b, x₀, hA_eq, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun.2.2.1
  have hZ₁_eq : st₁.Z = L_lu1 := by
    have hz := hrun.2.2.2.1
    rw [hPz, hA_eq] at hz
    simpa only [st₁, L_lu1, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hz
  have hV₁_eq : st₁.V = 1 := by
    simpa only [st₁, b, x₀, hA_eq, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun.2.2.2.2.1
  have hH₁_eq : st₁.H = L_lu1 := by
    have hh := hrun.2.2.2.2.2.1
    rw [hPz, hA_eq] at hh
    simpa only [st₁, L_lu1, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hh
  have hZ₂_eq : st₂.Z = Matrix.of ![![1, 1], ![16 / 5, 21 / 5]] := by
    have hz2 := hrun.2.2.2.2.2.2
    rw [hPz, hPw, hA_eq] at hz2
    simpa only [st₂, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hz2
  have hL1_trap : IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu1) := by
    rw [one_permMatrix_mul, isUnitLowerTrap_iff]
    refine ⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases j; simp at hij
    · fin_cases j; rfl
  have hU1_tri : U_lu1.IsUpperTriangular := by
    intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
  have hLU1 : L_lu1 * U_lu1 = W_k * L * st₁.Z := by
    rw [hWk_eq, hZ₁_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L_lu1, U_lu1, L, Matrix.mul_apply]
  have hL2_ne : L_lu2 ≠ 1 := by
    intro h; have h10 := congr_fun (congr_fun h 1) 0; simp [L_lu2] at h10
  have hL2_trap : IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu2) := by
    rw [one_permMatrix_mul, isUnitLowerTrap_iff]
    refine ⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [L_lu2] at hij ⊢
    · fin_cases j <;> rfl
  have hU2_tri : U_lu2.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [U_lu2] at hij ⊢
  have hLU2 : L_lu2 * U_lu2 = W_k * L * st₂.Z := by
    rw [hWk_eq, hZ₂_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_lu2, U_lu2, L, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hL2_inj : Function.Injective L_lu2.mulVec := by
    have hL2_only : IsUnitLowerTrap L_lu2 := by rwa [one_permMatrix_mul] at hL2_trap
    exact IsUnitLowerTrap.mulVec_injective le_rfl hL2_only
  have hL2_pinv_id : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖L_lu2.pinv.toEuclideanLin ((W_k * L).toEuclideanLin (st₂.Z.toEuclideanLin y))‖ ^ 2 =
        ‖U_lu2.toEuclideanLin y‖ ^ 2 := fun y ↦ by
    rw [← toEuclideanLin_mul_apply (W_k * L) st₂.Z, ← hLU2, toEuclideanLin_mul_apply,
      pinv_toEuclideanLin_self_of_mulVec_injective hL2_inj]
  have hU2_pinv_eq : U_lu2.pinv = Matrix.of ![![1, -1], ![0, 1]] := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
    have hmul : M * U_lu2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, U_lu2, Matrix.mul_apply, Fin.sum_univ_two]
    have hU2_inj : Function.Injective U_lu2.mulVec := fun u v huv ↦ by
      have hm := congrArg M.mulVec huv
      rwa [mulVec_mulVec, mulVec_mulVec, hmul, one_mulVec, one_mulVec] at hm
    have hpinv_mul : U_lu2.pinv * U_lu2 = 1 :=
      PaperLib.Matrix.pinv_mul_eq_one_of_mulVec_injective hU2_inj
    have hmul2 : U_lu2 * M = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, U_lu2, Matrix.mul_apply, Fin.sum_univ_two]
    calc U_lu2.pinv = U_lu2.pinv * (U_lu2 * M) := by rw [hmul2, Matrix.mul_one]
      _ = (U_lu2.pinv * U_lu2) * M := (Matrix.mul_assoc _ _ _).symm
      _ = M := by rw [hpinv_mul, Matrix.one_mul]
  have hU2_pinv_ne :
      ‖U_lu2.pinv.toEuclideanLin
          ((W_k * L).toEuclideanLin (st₂.Z.toEuclideanLin (WithLp.toLp 2 ![1, 0])))‖ ^ 2 ≠
        ‖U_lu2.toEuclideanLin (WithLp.toLp 2 ![1, 0])‖ ^ 2 := by
    rw [hU2_pinv_eq, hWk_eq, hZ₂_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [L, U_lu2, Matrix.one_mul, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    norm_num
  have hV1_pinv : st₁.V.pinv = 1 := by rw [hV₁_eq, pinv_one]
  have hU1_eq_one : U_lu1 = 1 := by ext i j; fin_cases i; fin_cases j; rfl
  have hU1_pinv : U_lu1.pinv = 1 := by rw [hU1_eq_one, pinv_one]
  have hV_gram : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = ((1 : ℝ) ^ 2) • 1 := by simp
  obtain ⟨_, hV_norm, hV_min, _⟩ :=
    spectral_of_transpose_mul_self_eq_sq_smul_one (by decide) one_pos hV_gram
  have hU_gram : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = ((1 : ℝ) ^ 2) • 1 := by simp
  obtain ⟨_, hU_norm, _, _⟩ :=
    spectral_of_transpose_mul_self_eq_sq_smul_one (by decide) one_pos hU_gram
  have hsvV0 : (toEuclideanLin st₁.V.pinv).singularValues 0 = 1 := by
    rw [singularValues_zero_pinv_eq_l2_opNorm, hV1_pinv, hV_norm]
  have hsvV1 : (toEuclideanLin st₁.V.pinv).singularValues 1 = 1 := by
    have hinj : Function.Injective st₁.V.mulVec := by
      rw [hV₁_eq]; intro u v h; simpa using h
    rw [singularValues_last_pinv_eq_minPosSingularValue hinj, hV1_pinv, hV_min]
  have hsvU0 : (toEuclideanLin U_lu1.pinv).singularValues 0 = 1 := by
    rw [singularValues_zero_pinv_eq_l2_opNorm, hU1_pinv, hU_norm]
  have hthresh :
      max ((toEuclideanLin st₁.V.pinv).singularValues 0 ^ 2)
          ((toEuclideanLin U_lu1.pinv).singularValues 0 ^ 2) /
        min ((toEuclideanLin st₁.V.pinv).singularValues 1 ^ 2)
          ((toEuclideanLin U_lu1.pinv).singularValues 0 ^ 2) - 1 = 0 := by
    rw [hsvV0, hsvV1, hsvU0]; norm_num
  have hqHat_poly : ∀ t : ℝ,
      qHat_y ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![t])) =
        16 * t ^ 2 - 2 * 12 * t + 144 := by
    intro t
    dsimp only [qHat_y, lam]
    rw [hH₁_eq, hbeta, hU1_eq_one, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_one]
    have hs1 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by simp
    simp only [L_lu1, toEuclideanLin, toLpLin_one, LinearMap.id_apply, toLpLin_apply,
      mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, hs1, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨hy₁_val, hmin_img, _⟩ :=
    unique_min_quad_fin_one (1 : Matrix (Fin 1) (Fin 1) ℝ) (by norm_num : (0 : ℝ) < 16) hqHat_poly
  have hy₁_eq :
      ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![12 / 16])) = y₁ := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j
    simp [y₁, toEuclideanLin]; norm_num
  have hrange_one :
      (LinearMap.range (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin :
        Set (EuclideanSpace ℝ (Fin 1))) = Set.univ := by
    ext v; simp [toEuclideanLin]
  have hmin_y : IsLeast (Set.range qHat_y) (qHat_y y₁) := by
    rw [← Set.image_univ, ← hrange_one, ← hy₁_eq]
    exact hmin_img
  have hqHat_y1 : qHat_y y₁ = 135 := by
    rw [← hy₁_eq, hy₁_val]; norm_num
  have hqHat_y0 : qHat_y 0 = 144 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (WithLp.toLp 2 ![0]) := by
      apply WithLp.ofLp_injective 2; ext j; fin_cases j; simp [toEuclideanLin]
    rw [h0, hqHat_poly 0]; norm_num
  have hrel_le :
      max ((toEuclideanLin st₁.V.pinv).singularValues 0 ^ 2)
          ((toEuclideanLin U_lu1.pinv).singularValues 0 ^ 2) /
        min ((toEuclideanLin st₁.V.pinv).singularValues 1 ^ 2)
          ((toEuclideanLin U_lu1.pinv).singularValues 0 ^ 2) - 1 ≤
        (qHat_y 0 - qHat_y y₁) / qHat_y y₁ := by
    rw [hthresh, hqHat_y0, hqHat_y1]; norm_num
  have hx₁_coords : x₁ = WithLp.toLp 2 ![3 / 4, 12 / 5] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · dsimp only [x₁, y₁]; rw [hZ₁_eq]; simp [L_lu1, toEuclideanLin, toLpLin_apply]
    · dsimp only [x₁, y₁]; rw [hZ₁_eq]; simp [L_lu1, toEuclideanLin, toLpLin_apply]; norm_num
  have hf_x0 : f x₀ = 4076 / 25 := by
    dsimp only [f, A, b, lam, L, x₀]
    rw [variationalObj_def, lpSmoothReg_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have hf_inc : f x₀ < f x₁ := by
    rw [hf_x0]
    dsimp only [f, A, b, lam, L]
    rw [hx₁_coords, variationalObj_def, lpSmoothReg_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, WithLp.ofLp_sub,
      WithLp.ofLp_toLp, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hr0 := rpow_half_sq_add_one (u := 3 / 4) (v := 5 / 4) (by norm_num) (by norm_num)
    have hr1 := rpow_half_sq_add_one (u := 12 / 5) (v := 13 / 5) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, hr0, hr1]
    norm_num
  have hfirw_x0 : f_irw x₀ = 144 := by
    dsimp only [f_irw, A, b, lam, L, x₀]
    rw [irwFunctional_zero_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hfirw_inc : f_irw x₀ < f_irw x₁ := by
    rw [hfirw_x0]
    dsimp only [f_irw, A, b, lam, L]
    rw [hx₁_coords, irwFunctional_def, lpWeightDiag_def, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, toLpLin_apply,
      mulVec_diagonal, WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_pow]
    have hp0 : (((3 / 4 : ℝ) ^ 2 + 1 ^ 2) ^ (((1 : ℝ) - 2) / 4)) ^ 2 = 4 / 5 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) - 2) / 4 * (2 : ℕ) = -((1 : ℝ) / 2) by push_cast; ring,
        Real.rpow_neg (by positivity),
        rpow_half_sq_add_one (u := 3 / 4) (v := 5 / 4) (by norm_num) (by norm_num)]
      norm_num
    have hp1 : (((12 / 5 : ℝ) ^ 2 + 1 ^ 2) ^ (((1 : ℝ) - 2) / 4)) ^ 2 = 5 / 13 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) - 2) / 4 * (2 : ℕ) = -((1 : ℝ) / 2) by push_cast; ring,
        Real.rpow_neg (by positivity),
        rpow_half_sq_add_one (u := 12 / 5) (v := 13 / 5) (by norm_num) (by norm_num)]
      norm_num
    rw [hp0, hp1]
    norm_num
  exact ⟨isUnit_one, isUnit_one, hWk_pos, hstop, by decide, hL1_trap, hU1_tri, hLU1,
    hL2_ne, hL2_trap, hU2_tri, hLU2, hL2_pinv_id, hU2_pinv_ne, hmin_y,
    by linarith [hqHat_y1], hrel_le, hf_inc, hfirw_inc⟩

/-- **Statement discrepancy in Proposition 3 (`c_k > 0` shift, lines 402, 406, 410–414)**:
on a concrete smoothed `ℓ₁` problem (`p = 1`, `tau = 1`, `lam = 1`, `L = 1`, `x₀ = 0`), the
quadratic tangent majorant constant `c_k` from `isQuadTangentMajorant_lpSmoothReg` is
strictly positive (`c_k = 4 > 0`):
1. In an IRW-FLSLU (`flexGenHessRun`, `m = 4, n = 2, k = 1`, `stopped = false`) step with
   unit lower trapezoidal `st.U` and `L_lu` whose pseudoinverses satisfy
   `k₁ = max (‖st.U.pinv‖ ^ 2) (‖L_lu.pinv‖ ^ 2) = 16 / 25 < 1`, Proposition 3's intermediate
   bound `qHat_k x ≤ k₁ * q_k x` strictly fails (`k₁ * q_k x₀ < qHat_k x₀`), whereas adjoining `1`
   in `max k₁ 1` restores `qHat_k x ≤ max k₁ 1 * q_k x` and subtracting `c_k`
   (`qHat_k⁰ = qHat_k - c_k`, matching `\eqref{eq:IRW_H_projection_approx}`) restores
   `k₂ * q_k⁰ x ≤ qHat_k⁰ x ≤ k₁ * q_k⁰ x`.
2. On a `2 × 2` IRW-FCMRH step with `C = Matrix.fromBlocks st'.V.pinv 0 0 L_lu.pinv`
   (`posCondNumber C' ^ 2 - 1 = 9 / 16`), the unshifted relative decrease
   `(qHat0' x₀ - qHat0' x₁') / qHat0' x₁'` exceeds `posCondNumber C' ^ 2 - 1` (`16 / 25 ≥ 9 / 16`)
   and guarantees `f x₁' < f x₀`, whereas retaining `c_k > 0` in the denominator of
   `qHat' = qHat0' + c_k` depresses the ratio strictly below `posCondNumber C' ^ 2 - 1`
   (`400 / 789 < 9 / 16`). -/
theorem counterexample_prop3_positive_majorant_shift :
    let A : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![1, 0], ![0, 1], ![3 / 4, 0], ![0, 3 / 4]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 0, 3, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 1
    let W_k : Matrix (Fin 2) (Fin 2) ℝ := lpWeightDiag 1 1 (L.toEuclideanLin x₀)
    let c_k : ℝ := lam * (lpSmoothReg 1 1 L x₀ - ‖(W_k * L).toEuclideanLin x₀‖ ^ 2)
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then Matrix.of ![![1, 0], ![3 / 4, 1]] else 1
    let st := flexGenHessRun A b.ofLp x₀.ofLp P 1
    let L_lu : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![3 / 4]]
    let U_lu : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let q_k := irwMajorantQuad A b lam L W_k c_k
    let qHat_k : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖st.U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2 + c_k
    let k₁ : ℝ := max (‖st.U.pinv‖ ^ 2) (‖L_lu.pinv‖ ^ 2)
    let b' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let st' := flexHessRun (1 : Matrix (Fin 2) (Fin 2) ℝ) b'.ofLp x₀.ofLp P 1
    let C' := Matrix.fromBlocks st'.V.pinv 0 0 L_lu.pinv
    let qHat0' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖st'.V.pinv.toEuclideanLin (x - b')‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2
    let qHat' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ qHat0' x + c_k
    let x₁' : EuclideanSpace ℝ (Fin 2) := st'.Z.toEuclideanLin (WithLp.toLp 2 ![80 / 41])
    0 < c_k ∧
      IsQuadTangentMajorant (variationalObj A b lam (lpSmoothReg 1 1 L)) q_k x₀ ∧
      st.stopped = false ∧ IsUnitLowerTrap (st.q.permMatrix ℝ * st.U) ∧
      IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu) ∧
      L_lu * U_lu = W_k * L * st.Z ∧
      k₁ < 1 ∧ ¬ (qHat_k x₀ ≤ k₁ * q_k x₀) ∧
      (∀ x, qHat_k x ≤ max k₁ 1 * q_k x) ∧
      st'.stopped = false ∧
      posCondNumber C' ^ 2 - 1 ≤ (qHat0' x₀ - qHat0' x₁') / qHat0' x₁' ∧
      (qHat' x₀ - qHat' x₁') / qHat' x₁' < posCondNumber C' ^ 2 - 1 ∧
      variationalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) b' lam (lpSmoothReg 1 1 L) x₁' <
        variationalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) b' lam (lpSmoothReg 1 1 L) x₀ := by
  intro A L b x₀ lam W_k c_k P st L_lu U_lu q_k qHat_k k₁ b' st' C' qHat0' qHat' x₁'
  have hmaj := (isQuadTangentMajorant_lpSmoothReg A b (by norm_num : (0 : ℝ) ≤ lam)
    one_pos (by norm_num) one_ne_zero L x₀).2
  have hWk_eq : W_k = 1 := by
    dsimp only [W_k, L, x₀]; rw [map_zero]; exact lpWeightDiag_one_one_zero
  have hck_eq : c_k = 4 := by
    dsimp only [c_k, lam, L, x₀]
    rw [lpSmoothReg_def, Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have hr₀ : b.ofLp - A *ᵥ x₀.ofLp = ![4, 0, 3, 0] := by
    ext i; fin_cases i <;> simp [A, b, x₀]
  have hr₀_ne : b.ofLp - A *ᵥ x₀.ofLp ≠ 0 := by
    rw [hr₀]; intro h; have h0 := congr_fun h 0; simp at h0
  have hq0 : ∀ h : 0 < 4, (1 : Equiv.Perm (Fin 4)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (b.ofLp - A *ᵥ x₀.ofLp) 1 ⟨0, h⟩) = 1 := fun h ↦ by
    rw [show (⟨0, h⟩ : Fin 4) = 0 from rfl,
      show pivotArgmax (b.ofLp - A *ᵥ x₀.ofLp) 1 0 = 0 from
        pivotArgmax_eq_of_unique_max (Fin.zero_le 0) fun j _ hle ↦ by
          rw [hr₀] at hle
          fin_cases j
          · rfl
          · dsimp at hle; simp at hle; norm_num at hle
          · dsimp at hle; simp at hle; norm_num at hle
          · dsimp at hle; simp at hle; norm_num at hle,
      Equiv.swap_self, show Equiv.refl (Fin 4) = 1 from rfl, mul_one]
  have hu₀ : (4 : ℝ)⁻¹ • (![4, 0, 3, 0] : Fin 4 → ℝ) = ![1, 0, 3 / 4, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  have hvInit : Aᵀ *ᵥ (![1, 0, 3 / 4, 0] : Fin 4 → ℝ) = ![25 / 16, 0] := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hvInit_ne : (![25 / 16, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have h0 := congr_fun h 0; simp at h0
  have hv_init_cond :
      let r₀ := b.ofLp - A *ᵥ x₀.ofLp
      let q₀ := (1 : Equiv.Perm (Fin 4)) *
        Equiv.swap ⟨0, by decide⟩ (pivotArgmax r₀ 1 ⟨0, by decide⟩)
      0 < 2 ∧ Aᵀ *ᵥ ((r₀ (q₀ ⟨0, by decide⟩))⁻¹ • r₀) ≠ 0 := by
    dsimp only
    rw [hq0 (by decide), show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hr₀]
    change 0 < 2 ∧ Aᵀ *ᵥ ((4 : ℝ)⁻¹ • ![4, 0, 3, 0]) ≠ 0
    rw [hu₀, hvInit]
    exact ⟨by decide, hvInit_ne⟩
  have hg0 : ∀ h : 0 < 2, (1 : Equiv.Perm (Fin 2)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (![25 / 16, 0] : Fin 2 → ℝ) 1 ⟨0, h⟩) = 1 := fun h ↦ by
    rw [show (⟨0, h⟩ : Fin 2) = 0 from rfl,
      show pivotArgmax (![25 / 16, 0] : Fin 2 → ℝ) 1 0 = 0 from
        pivotArgmax_eq_of_unique_max (Fin.zero_le 0) fun j _ hle ↦ by
          fin_cases j
          · rfl
          · dsimp at hle; simp at hle,
      Equiv.swap_self, show Equiv.refl (Fin 2) = 1 from rfl, mul_one]
  have hv₀ : (25 / 16 : ℝ)⁻¹ • (![25 / 16, 0] : Fin 2 → ℝ) = ![1, 0] := by
    ext i; fin_cases i <;> simp
  have hPz : P 0 *ᵥ ![1, 0] = ![1, 3 / 4] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hst0 : flexGenHessRun A b.ofLp x₀.ofLp P 0 =
      { q := 1, g := 1, beta := 4,
        U := appendCol 0 ![1, 0, 3 / 4, 0], V := appendCol 0 ![1, 0],
        Z := 0, H := 0, T := Matrix.of fun _ _ ↦ 25 / 16,
        zNext := ![1, 3 / 4], stopped := false } := by
    rw [flexGenHessRun_zero]
    change (let r₀ := b.ofLp - A *ᵥ x₀.ofLp
      if hr : 0 < 4 ∧ r₀ ≠ 0 then
        let q₀ := (1 : Equiv.Perm (Fin 4)) * Equiv.swap ⟨0, hr.1⟩ (pivotArgmax r₀ 1 ⟨0, hr.1⟩)
        let β := r₀ (q₀ ⟨0, hr.1⟩); let u₀ := β⁻¹ • r₀
        let U₀ := appendCol (0 : Matrix (Fin 4) (Fin 0) ℝ) u₀; let vI := Aᵀ *ᵥ u₀
        if hv : 0 < 2 ∧ vI ≠ 0 then
          let g₀ := (1 : Equiv.Perm (Fin 2)) * Equiv.swap ⟨0, hv.1⟩ (pivotArgmax vI 1 ⟨0, hv.1⟩)
          let t₀₀ := vI (g₀ ⟨0, hv.1⟩); let v₀ := t₀₀⁻¹ • vI
          ({ q := q₀, g := g₀, beta := β, U := U₀, V := appendCol 0 v₀, Z := 0, H := 0,
             T := Matrix.of fun _ _ ↦ t₀₀, zNext := P 0 *ᵥ v₀,
             stopped := false } : FlexGenHessState 4 2 0)
        else _
      else _) = _
    rw [dite_eq_left_of_eq_true (eq_true ⟨by decide, hr₀_ne⟩)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hv_init_cond),
      show (⟨0, _⟩ : Fin 2) = 0 from rfl, hq0 (by decide),
      show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hr₀]
    have h4 : ((![4, 0, 3, 0] : Fin 4 → ℝ) ((1 : Equiv.Perm (Fin 4)) 0)) = 4 := rfl
    have hg0' : (1 : Equiv.Perm (Fin 2)) *
        Equiv.swap 0 (pivotArgmax (![25 / 16, 0] : Fin 2 → ℝ) 1 0) = 1 := hg0 (by decide)
    rw [h4, hu₀, hvInit, hg0']
    have h25 : ((![25 / 16, 0] : Fin 2 → ℝ) ((1 : Equiv.Perm (Fin 2)) 0)) = 25 / 16 := rfl
    rw [h25, hv₀, hPz]
  have huStart : A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ) = ![1, 3 / 4, 3 / 4, 9 / 16] := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have huFinal : elimVec 1 (appendCol (0 : Matrix (Fin 4) (Fin 0) ℝ) ![1, 0, 3 / 4, 0])
      (A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)) 1 = ![0, 3 / 4, 0, 9 / 16] := by
    rw [elimVec_succ, elimVec_zero]
    change ((if hsr : 0 < 1 then if hsm : 0 < 4 then _ else _ else _) : ℝ × (Fin 4 → ℝ)).2 = _
    rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one),
      dite_eq_left_of_eq_true (eq_true (by decide)),
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl,
      show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, col_appendCol_last, huStart]
    ext i; fin_cases i <;> simp
  have huFinal_ne : (![0, 3 / 4, 0, 9 / 16] : Fin 4 → ℝ) ≠ 0 := by
    intro h; have h1 := congr_fun h 1; simp at h1
  have hu_cond : 1 < 4 ∧
      elimVec 1 (appendCol (0 : Matrix (Fin 4) (Fin 0) ℝ) ![1, 0, 3 / 4, 0])
        (A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)) 1 ≠ 0 := by
    rw [huFinal]; exact ⟨by decide, huFinal_ne⟩
  have hq1 : ∀ h : 0 + 1 < 4,
      pivotArgmax (![0, 3 / 4, 0, 9 / 16] : Fin 4 → ℝ) 1 ⟨0 + 1, h⟩ = 1 := fun h ↦ by
    rw [show (⟨0 + 1, h⟩ : Fin 4) = 1 from rfl]
    refine pivotArgmax_eq_of_unique_max le_rfl fun j hj hle ↦ ?_
    fin_cases j
    · simp at hj
    · rfl
    · dsimp at hle; simp at hle
    · dsimp at hle; norm_num at hle
  have hu₁ : (3 / 4 : ℝ)⁻¹ • (![0, 3 / 4, 0, 9 / 16] : Fin 4 → ℝ) = ![0, 1, 0, 3 / 4] := by
    ext i; fin_cases i <;> simp; norm_num
  have hvStart : Aᵀ *ᵥ (![0, 1, 0, 3 / 4] : Fin 4 → ℝ) = ![0, 25 / 16] := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hvFinal : elimVec 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0])
      (Aᵀ *ᵥ (![0, 1, 0, 3 / 4] : Fin 4 → ℝ)) 1 = ![0, 25 / 16] := by
    rw [elimVec_succ, elimVec_zero]
    change ((if hsr : 0 < 1 then if hsm : 0 < 2 then _ else _ else _) : ℝ × (Fin 2 → ℝ)).2 = _
    rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one),
      dite_eq_left_of_eq_true (eq_true (by decide)),
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, col_appendCol_last, hvStart]
    ext i; fin_cases i <;> simp
  have hvFinal_ne : (![0, 25 / 16] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have h1 := congr_fun h 1; simp at h1
  have hv_step_cond :
      let uF := elimVec 1 (appendCol (0 : Matrix (Fin 4) (Fin 0) ℝ) ![1, 0, 3 / 4, 0])
        (A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)) 1
      let q' := (1 : Equiv.Perm (Fin 4)) *
        Equiv.swap ⟨1, by decide⟩ (pivotArgmax uF 1 ⟨1, by decide⟩)
      let uNext := (uF (q' ⟨1, by decide⟩))⁻¹ • uF
      1 < 2 ∧ elimVec 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0]) (Aᵀ *ᵥ uNext) 1 ≠ 0 := by
    dsimp only
    rw [huFinal, hq1 (by decide), show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
      Equiv.swap_self, show Equiv.refl (Fin 4) = 1 from rfl, mul_one]
    have h34 : ((![0, 3 / 4, 0, 9 / 16] : Fin 4 → ℝ) ((1 : Equiv.Perm (Fin 4)) 1)) = 3 / 4 := rfl
    rw [h34, hu₁, hvFinal]
    exact ⟨by decide, hvFinal_ne⟩
  have hst_stop_and_UZ : st.stopped = false ∧ st.U = A ∧ st.Z = L_lu := by
    dsimp only [st]
    rw [flexGenHessRun_succ, hst0]
    change (let s := if false = true then _ else
      let uS := A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)
      let hC : Fin 1 → ℝ := _
      let uF := elimVec 1 (appendCol 0 ![1, 0, 3 / 4, 0]) uS 1
      if hu : 1 < 4 ∧ uF ≠ 0 then
        let q' := (1 : Equiv.Perm (Fin 4)) * Equiv.swap ⟨1, hu.1⟩ (pivotArgmax uF 1 ⟨1, hu.1⟩)
        let hSub := uF (q' ⟨1, hu.1⟩); let uNext := hSub⁻¹ • uF
        let vS := Aᵀ *ᵥ uNext; let tC : Fin 1 → ℝ := _
        let vF := elimVec 1 (appendCol 0 ![1, 0]) vS 1
        if hv : 1 < 2 ∧ vF ≠ 0 then
          let g' := (1 : Equiv.Perm (Fin 2)) * Equiv.swap ⟨1, hv.1⟩ (pivotArgmax vF 1 ⟨1, hv.1⟩)
          let tD := vF (g' ⟨1, hv.1⟩); let vNext := tD⁻¹ • vF
          ({ q := q', g := g', beta := 4,
             U := appendCol (appendCol 0 ![1, 0, 3 / 4, 0]) uNext,
             V := appendCol (appendCol 0 ![1, 0]) vNext,
             Z := appendCol 0 ![1, 3 / 4],
             H := extendHessenberg 0 hC hSub,
             T := extendUpperTri (Matrix.of fun _ _ ↦ 25 / 16) tC tD,
             zNext := P 1 *ᵥ vNext, stopped := false } : FlexGenHessState 4 2 1)
        else _
      else _
      s.stopped = false ∧ s.U = A ∧ s.Z = L_lu)
    rw [ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hu_cond)]
    rw [dite_eq_left_of_eq_true (eq_true hv_step_cond)]
    dsimp only
    refine ⟨rfl, ?_, ?_⟩
    · rw [show (⟨1, _⟩ : Fin 4) = 1 from rfl]
      have hq1' : pivotArgmax (![0, 3 / 4, 0, 9 / 16] : Fin 4 → ℝ) 1 1 = 1 := hq1 (by decide)
      rw [huFinal, hq1', Equiv.swap_self, show Equiv.refl (Fin 4) = 1 from rfl, mul_one]
      have h34 : ((![0, 3 / 4, 0, 9 / 16] : Fin 4 → ℝ) ((1 : Equiv.Perm (Fin 4)) 1)) = 3 / 4 := rfl
      rw [h34, hu₁]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hst_stop, hU_eq, hZ_eq⟩ := hst_stop_and_UZ
  have hspec := flexGenHessRun_spec (m := 4) (n := 2) (k := 1) (by decide) le_rfl
    A b.ofLp x₀.ofLp P hst_stop
  have hqU_trap : IsUnitLowerTrap (st.q.permMatrix ℝ * st.U) := hspec.2.2.2.2.2.1
  have hL_trap : IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu) := by
    rw [one_permMatrix_mul, isUnitLowerTrap_iff]
    refine ⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases j; simp at hij
    · fin_cases j; rfl
  have hLU_eq : L_lu * U_lu = W_k * L * st.Z := by
    rw [hWk_eq, hZ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L_lu, U_lu, L, Matrix.mul_apply]
  have hU_gram : st.Uᵀ * st.U = ((5 / 4 : ℝ) ^ 2) • 1 := by
    rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  obtain ⟨_, _, hU_min, _⟩ := spectral_of_transpose_mul_self_eq_sq_smul_one
    (by decide) (by norm_num : (0 : ℝ) < 5 / 4) hU_gram
  have hL_gram : L_luᵀ * L_lu = ((5 / 4 : ℝ) ^ 2) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [L_lu, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  obtain ⟨_, hL_norm, hL_min, _⟩ := spectral_of_transpose_mul_self_eq_sq_smul_one
    (by decide) (by norm_num : (0 : ℝ) < 5 / 4) hL_gram
  have hUpinv_norm : ‖st.U.pinv‖ = 4 / 5 := by
    rw [Matrix.l2_opNorm_pinv, hU_min]; norm_num
  have hLpinv_norm : ‖L_lu.pinv‖ = 4 / 5 := by
    rw [Matrix.l2_opNorm_pinv, hL_min]; norm_num
  have hLpinv_min : L_lu.pinv.minPosSingularValue = 4 / 5 := by
    rw [Matrix.minPosSingularValue_pinv, hL_norm]; norm_num
  have hk₁_eq : k₁ = 16 / 25 := by
    dsimp only [k₁]; rw [hUpinv_norm, hLpinv_norm]; norm_num
  have hUpinv_b : st.U.pinv.toEuclideanLin (-b) = WithLp.toLp 2 ![-4, 0] := by
    have hb_eq : (-b : EuclideanSpace ℝ (Fin 4)) =
        st.U.toEuclideanLin (WithLp.toLp 2 ![-4, 0]) := by
      rw [hU_eq]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp [A, b, toEuclideanLin, toLpLin_apply]
      · simp [A, b, toEuclideanLin, toLpLin_apply]
      · simp [A, b, toEuclideanLin, toLpLin_apply]; norm_num
      · simp [A, b, toEuclideanLin, toLpLin_apply]
    rw [hb_eq, pinv_toEuclideanLin_self_of_mulVec_injective hspec.2.2.2.2.2.2.2.1]
  have hqHat_x0 : qHat_k x₀ = 20 := by
    dsimp only [qHat_k, x₀]
    rw [map_zero, zero_sub, hUpinv_b, map_zero, map_zero, norm_zero, hck_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hqk_x0 : q_k x₀ = 29 := by
    dsimp only [q_k, x₀]
    rw [irwMajorantQuad_zero_eq, hck_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [b]; norm_num
  have hnot_le : ¬ (qHat_k x₀ ≤ k₁ * q_k x₀) := by
    rw [hqHat_x0, hk₁_eq, hqk_x0]; norm_num
  have hmax1 : ∀ x, qHat_k x ≤ max k₁ 1 * q_k x := fun x ↦ by
    have hmax_eq : max k₁ 1 = 1 := by rw [hk₁_eq]; norm_num
    rw [hmax_eq, one_mul]
    dsimp only [qHat_k, q_k, lam]
    rw [irwMajorantQuad_def]
    have h1 := norm_pinv_toEuclideanLin_sq_le st.U (A.toEuclideanLin x - b)
    have h2 := norm_pinv_toEuclideanLin_sq_le L_lu ((W_k * L).toEuclideanLin x)
    rw [hUpinv_norm] at h1
    rw [hLpinv_norm] at h2
    have hnn1 := sq_nonneg ‖A.toEuclideanLin x - b‖
    have hnn2 := sq_nonneg ‖(W_k * L).toEuclideanLin x‖
    linarith
  have hrun' := flexHessRun_smul_one_fin_two (α := 1) (b₀ := 5)
    (by norm_num) (by norm_num) P (by rw [hPz]; norm_num)
  have hA1 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := one_smul _ _
  have hst'_stop : st'.stopped = false := by
    simpa only [st', b', x₀, hA1, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun'.1
  have hst'_Z : st'.Z = L_lu := by
    have hz := hrun'.2.2.2.1
    rw [hPz, hA1] at hz
    simpa only [st', L_lu, b', x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hz
  have hst'_V : st'.V = 1 := by
    simpa only [st', b', x₀, hA1, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun'.2.2.2.2.1
  have hV_gram : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = ((1 : ℝ) ^ 2) • 1 := by simp
  obtain ⟨_, h1_norm, h1_min, _⟩ :=
    spectral_of_transpose_mul_self_eq_sq_smul_one (by decide) one_pos hV_gram
  have hVpinv_eq : st'.V.pinv = 1 := by rw [hst'_V, pinv_one]
  have hLpinv_ne : L_lu.pinv ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hLpinv_norm; norm_num at hLpinv_norm
  have hC'_cond_sq : posCondNumber C' ^ 2 - 1 = 9 / 16 := by
    dsimp only [C']
    have hVpinv_ne : st'.V.pinv ≠ 0 := by
      rw [hVpinv_eq]; intro h; have h00 := congr_fun (congr_fun h 0) 0; simp at h00
    rw [posCondNumber_fromBlocks_zero_sq hVpinv_ne hLpinv_ne, hVpinv_eq, h1_norm, h1_min,
      hLpinv_norm, hLpinv_min]
    norm_num
  have hL_inj : Function.Injective L_lu.mulVec := by
    have hL_only : IsUnitLowerTrap L_lu := by rwa [one_permMatrix_mul] at hL_trap
    exact IsUnitLowerTrap.mulVec_injective (by decide) hL_only
  have hqHat0'_x0 : qHat0' x₀ = 25 := by
    dsimp only [qHat0', x₀, lam, b']
    rw [hVpinv_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have hqHat0'_x1 : qHat0' x₁' = 625 / 41 := by
    dsimp only [qHat0', x₁', lam, b']
    have hWLZ : (W_k * L).toEuclideanLin (st'.Z.toEuclideanLin (WithLp.toLp 2 ![80 / 41])) =
        L_lu.toEuclideanLin (WithLp.toLp 2 ![80 / 41]) := by
      rw [hWk_eq, hst'_Z]; simp [L, toEuclideanLin]
    rw [hVpinv_eq, hWLZ, pinv_toEuclideanLin_self_of_mulVec_injective hL_inj, hst'_Z,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [L_lu, toEuclideanLin, toLpLin_one, LinearMap.id_apply, toLpLin_apply,
      mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have hrel_unshifted : posCondNumber C' ^ 2 - 1 ≤ (qHat0' x₀ - qHat0' x₁') / qHat0' x₁' := by
    rw [hC'_cond_sq, hqHat0'_x0, hqHat0'_x1]; norm_num
  have hrel_shifted : (qHat' x₀ - qHat' x₁') / qHat' x₁' < posCondNumber C' ^ 2 - 1 := by
    dsimp only [qHat']
    rw [hC'_cond_sq, hqHat0'_x0, hqHat0'_x1, hck_eq]; norm_num
  have hf_dec :
      variationalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) b' lam (lpSmoothReg 1 1 L) x₁' <
        variationalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) b' lam (lpSmoothReg 1 1 L) x₀ := by
    have hmaj' := isQuadTangentMajorant_lpSmoothReg (1 : Matrix (Fin 2) (Fin 2) ℝ) b'
      (by norm_num : (0 : ℝ) ≤ lam) one_pos (by norm_num) one_ne_zero L x₀
    have hdom := hmaj'.2.2.1 x₁'
    have htan := hmaj'.2.2.2.1
    change variationalObj 1 b' lam (lpSmoothReg 1 1 L) x₁' ≤
      irwMajorantQuad 1 b' lam L W_k c_k x₁' at hdom
    change irwMajorantQuad 1 b' lam L W_k c_k x₀ =
      variationalObj 1 b' lam (lpSmoothReg 1 1 L) x₀ at htan
    have hqd_lt : irwMajorantQuad (1 : Matrix (Fin 2) (Fin 2) ℝ) b' lam L W_k c_k x₁' <
        irwMajorantQuad (1 : Matrix (Fin 2) (Fin 2) ℝ) b' lam L W_k c_k x₀ := by
      rw [irwMajorantQuad_def, irwMajorantQuad_zero_eq, hWk_eq]
      dsimp only [x₁', lam, b']
      rw [hst'_Z, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [L, L_lu, Matrix.one_mul, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
        toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub, WithLp.ofLp_toLp,
        Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      norm_num
    linarith
  exact ⟨by linarith [hck_eq], hmaj, hst_stop, hqU_trap, hL_trap, hLU_eq,
    by linarith [hk₁_eq], hnot_le, hmax1, hst'_stop, hrel_unshifted, hrel_shifted, hf_dec⟩

end DiscrepancyProp3

/-! ### 4. Discrepancy 3: Unshifted `c_k` and Unscaled `√λ` Subspace Range in Corollary 3 -/

section DiscrepancyCor3

/-- **Statement discrepancies in Corollary 3 (`\eqref{eq:H_sketched_projection_IRW}`,
lines 421–429)**:
1. **Unshifted `c_k > 0` vs unshifted `qHat_k⁰`**: for `S₁ = (2 : ℝ) • 1` and `S₂ = (2 : ℝ) • 1`
   on `Fin 2`, `C = Matrix.fromBlocks S₁ 0 0 S₂` has `posCondNumber C = 1`
   (`posCondNumber C ^ 2 - 1 = 0`) and `C.minPosSingularValue ^ 2 = 4`. On smoothed `ℓ₁` (`p = 1`,
   `tau = 1`, `c_k > 0`), keeping an unsketched `+ c_k` inside `qHat_k = qHat_k⁰ + c_k` strictly
   violates the Proposition 3 lower bound `C.minPosSingularValue ^ 2 * q_k x ≤ qHat_k x` for every
   `x`, whereas the unshifted functional `qHat_k⁰(x) = ‖S₁(A x - b)‖₂² + lam * ‖S₂ W_k L x‖₂²` of
   `\eqref{eq:H_sketched_projection_IRW}` satisfies
   `C.minPosSingularValue ^ 2 * q_k⁰ x ≤ qHat_k⁰ x ∧ qHat_k⁰ x ≤ ‖C‖ ^ 2 * q_k⁰ x` identically.
2. **Missing `√λ` in the coupled subspace range `[[A Z_k, b]; [W_k L Z_k, 0]]`**: when `lam ≠ 1`
   (`lam = 907 / 25`), even for block-diagonal `C' = Matrix.fromBlocks S₁' 0 0 S₂'` with invertible
   `S₁' = diagonal ![21, 31]` and `S₂' = (5 : ℝ) • 1`, `C'` acts as `21` times an isometry on the
   unscaled subspace `range Q_paper = range [[A Z₁, b]; [W_k L Z₁, 0]]` so
   `posCondNumber (C' * Q_paper) = 1` (`posCondNumber (C' * Q_paper) ^ 2 - 1 = 0`) and
   `(qHat0' x₀ - qHat0' x₁) / qHat0' x₁ > 0`, yet the unique S&S-IRW-FCMRH minimizer
   `x₁ ∈ range Z₁` strictly increases `variationalObj A b lam (lpSmoothReg 1 1 L)` (`f x₀ < f x₁`)
   because the coupled range restriction requires `√lam` in the second block row
   `[[A Z₁, b]; [√lam • (W_k L Z₁), 0]]`. -/
theorem counterexample_cor3_unshifted_constant :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 907 / 25
    let W_k : Matrix (Fin 2) (Fin 2) ℝ := lpWeightDiag 1 1 (L.toEuclideanLin x₀)
    let c_k : ℝ := lam * (lpSmoothReg 1 1 L x₀ - ‖(W_k * L).toEuclideanLin x₀‖ ^ 2)
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let C := Matrix.fromBlocks S₁ 0 0 S₂
    let q0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2
    let q_k := irwMajorantQuad A b lam L W_k c_k
    let qHat0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2
    let qHat_k : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ qHat0 x + c_k
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then Matrix.of ![![1, 0], ![2, 1]] else 1
    let st₁ := flexHessRun A b.ofLp x₀.ofLp P 1
    let Z₁ := st₁.Z
    let B_paper : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | Sum.inl r, 0 => (A * Z₁) r 0
      | Sum.inl r, 1 => b.ofLp r
      | Sum.inr r, 0 => (W_k * L * Z₁) r 0
      | Sum.inr _, 1 => 0
    let Q_paper : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | Sum.inl 0, 0 => 1
      | Sum.inl 1, 1 => 2 / 3
      | Sum.inr 0, 1 => 1 / 3
      | Sum.inr 1, 1 => 2 / 3
      | _, _ => 0
    let S₁' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![21, 31]
    let S₂' : Matrix (Fin 2) (Fin 2) ℝ := (5 : ℝ) • 1
    let C' := Matrix.fromBlocks S₁' 0 0 S₂'
    let qHat0' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖S₁'.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖S₂'.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := Z₁.toEuclideanLin (WithLp.toLp 2 ![1])
    let f := variationalObj A b lam (lpSmoothReg 1 1 L)
    0 < c_k ∧ posCondNumber C = 1 ∧
      (∀ x, ¬ (C.minPosSingularValue ^ 2 * q_k x ≤ qHat_k x)) ∧
      (∀ x, C.minPosSingularValue ^ 2 * q0 x ≤ qHat0 x ∧ qHat0 x ≤ ‖C‖ ^ 2 * q0 x) ∧
      st₁.stopped = false ∧ Q_paper.IsUnitaryCols ∧
      LinearMap.range Q_paper.toEuclideanLin = LinearMap.range B_paper.toEuclideanLin ∧
      posCondNumber (C' * Q_paper) = 1 ∧
      IsLeast (qHat0' '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))))
        (qHat0' x₁) ∧
      0 < qHat0' x₁ ∧
      posCondNumber (C' * Q_paper) ^ 2 - 1 < (qHat0' x₀ - qHat0' x₁) / qHat0' x₁ ∧
      f x₀ < f x₁ := by
  intro A L b x₀ lam W_k c_k S₁ S₂ C q0 q_k qHat0 qHat_k P st₁ Z₁ B_paper Q_paper S₁' S₂' C'
    qHat0' x₁ f
  have hWk_eq : W_k = 1 := by
    dsimp only [W_k, L, x₀]; rw [map_zero]; exact lpWeightDiag_one_one_zero
  have hck_eq : c_k = 3628 / 25 := by
    dsimp only [c_k, lam, L, x₀]
    rw [lpSmoothReg_def, Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have hS_gram : S₁ᵀ * S₁ = ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁] <;> norm_num
  obtain ⟨hS_ne, hS_norm, hS_min, _⟩ := spectral_of_transpose_mul_self_eq_sq_smul_one
    (by decide) (by norm_num : (0 : ℝ) < 2) hS_gram
  have hC_norm : ‖C‖ = 2 := by
    dsimp only [C, S₂]
    rw [l2_opNorm_fromBlocks_zero, show ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = S₁ from rfl,
      hS_norm, max_self]
  have hC_min : C.minPosSingularValue = 2 := by
    dsimp only [C, S₂]
    rw [show ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = S₁ from rfl,
      minPosSingularValue_fromBlocks_zero hS_ne hS_ne, hS_min, min_self]
  have hC_cond : posCondNumber C = 1 := by
    rw [posCondNumber_def, hC_norm, hC_min]; norm_num
  have hqHat0_eq : ∀ x, qHat0 x = 4 * q0 x := fun x ↦ by
    dsimp only [qHat0, q0, S₁, S₂]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      norm_smul, Real.norm_ofNat]
    ring
  have hnot_lower : ∀ x, ¬ (C.minPosSingularValue ^ 2 * q_k x ≤ qHat_k x) := fun x ↦ by
    dsimp only [qHat_k, q_k]
    rw [hC_min, hqHat0_eq x, irwMajorantQuad_def,
      show ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 = q0 x from rfl,
      hck_eq]
    linarith
  have hsandwich0 : ∀ x, C.minPosSingularValue ^ 2 * q0 x ≤ qHat0 x ∧
      qHat0 x ≤ ‖C‖ ^ 2 * q0 x := fun x ↦ by
    rw [hC_min, hC_norm, hqHat0_eq x]; norm_num
  have hPz : P 0 *ᵥ ![1, 0] = ![1, 2] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hrun := flexHessRun_smul_one_fin_two (α := 1) (b₀ := 20)
    (by norm_num) (by norm_num) P (by rw [hPz]; norm_num)
  have hA_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = A := one_smul _ _
  have hstop : st₁.stopped = false := by
    simpa only [st₁, b, x₀, hA_eq, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hrun.1
  have hZ₁_eq : Z₁ = Matrix.of ![![1], ![2]] := by
    have hz := hrun.2.2.2.1
    rw [hPz, hA_eq] at hz
    simpa only [Z₁, st₁, b, x₀, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hz
  have hQ_unit : Q_paper.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_paper, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Function.swap]
    norm_num
  have hrange_eq :
      LinearMap.range Q_paper.toEuclideanLin = LinearMap.range B_paper.toEuclideanLin := by
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 20], ![3, 0]]
    let Rinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 3], ![1 / 20, -(1 / 60)]]
    have hBQ : B_paper = Q_paper * R := by
      ext i j
      rcases i with r | r <;> fin_cases r <;> fin_cases j <;>
        simp [B_paper, Q_paper, R, A, L, hWk_eq, hZ₁_eq, b, Matrix.mul_apply, Fin.sum_univ_two]
    have hQB : Q_paper = B_paper * Rinv := by
      rw [hBQ, Matrix.mul_assoc]
      have hRR : R * Rinv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      rw [hRR, Matrix.mul_one]
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨Rinv.toEuclideanLin y, by rw [← toEuclideanLin_mul_apply, ← hQB]⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨R.toEuclideanLin y, by rw [← toEuclideanLin_mul_apply, ← hBQ]⟩
  have hCQ_gram : (C' * Q_paper)ᵀ * (C' * Q_paper) =
      ((21 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C', S₁', S₂', Q_paper, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Function.swap] <;>
      norm_num
  obtain ⟨_, _, _, hCQ_cond⟩ := spectral_of_transpose_mul_self_eq_sq_smul_one
    (by decide) (by norm_num : (0 : ℝ) < 21) hCQ_gram
  have hqHat0'_poly : ∀ t : ℝ,
      qHat0' (Z₁.toEuclideanLin (WithLp.toLp 2 ![t])) =
        8820 * t ^ 2 - 2 * 8820 * t + 176400 := by
    intro t
    have hS₁'_eq : S₁' = Matrix.of ![![21, 0], ![0, 31]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₁']
    dsimp only [qHat0', S₂', A, L, b, lam]
    rw [hS₁'_eq, hWk_eq, hZ₁_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.one_mul, map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨hx₁_val, hmin, _⟩ :=
    unique_min_quad_fin_one Z₁ (by norm_num : (0 : ℝ) < 8820) hqHat0'_poly
  have h8820 : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 ![8820 / 8820] := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; norm_num
  have hmin' :
      IsLeast (qHat0' '' (LinearMap.range Z₁.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))))
        (qHat0' x₁) := by
    dsimp only [x₁]; rwa [h8820]
  have hqHat0'_x1 : qHat0' x₁ = 167580 := by
    dsimp only [x₁]; rw [h8820, hx₁_val]; norm_num
  have hqHat0'_x0 : qHat0' x₀ = 176400 := by
    have h0 : x₀ = Z₁.toEuclideanLin (WithLp.toLp 2 ![0]) := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x₀, hZ₁_eq, toEuclideanLin]
    rw [h0, hqHat0'_poly 0]; norm_num
  have hrel' : posCondNumber (C' * Q_paper) ^ 2 - 1 < (qHat0' x₀ - qHat0' x₁) / qHat0' x₁ := by
    rw [hCQ_cond, hqHat0'_x0, hqHat0'_x1]; norm_num
  have hf_inc : f x₀ < f x₁ := by
    have hf0 : f x₀ = 13628 / 25 := by
      dsimp only [f, A, b, lam, L, x₀]
      rw [variationalObj_def, lpSmoothReg_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [toEuclideanLin]; norm_num
    have hx₁_coords : x₁ = WithLp.toLp 2 ![1, 2] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        (dsimp only [x₁]; rw [hZ₁_eq]; simp [toEuclideanLin, toLpLin_apply])
    have hsqrt2 : (7 / 5 : ℝ) < ((1 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsqrt5 : (11 / 5 : ℝ) < ((2 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hf1_gt : (15654 / 25 : ℝ) < f x₁ := by
      dsimp only [f, A, b, lam, L]
      rw [hx₁_coords, variationalObj_def, lpSmoothReg_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, WithLp.ofLp_sub,
        WithLp.ofLp_toLp, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      linarith
    linarith
  exact ⟨by linarith [hck_eq], hC_cond, hnot_lower, hsandwich0, hstop, hQ_unit, hrange_eq,
    hCQ_cond, hmin', by linarith [hqHat0'_x1], hrel', hf_inc⟩

end DiscrepancyCor3

end Papers.arxiv_2510_18853
