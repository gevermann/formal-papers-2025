module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.FourierCharacterization

/-!
# Sobolev Spaces, Global Matrix Symbols, Quantization, and Left-Invariant Operators

This module formalizes the $L^2$-based Sobolev spaces $H^s(G, \mathbb{C}^n)$ (`\label{eqsobonorm}`),
their intersection and union characterizations $\bigcap_{s \in \mathbb{R}} H^s = C^\infty$ and
$\bigcup_{s \in \mathbb{R}} H^s = \mathcal{D}'$ (`\label{sobolev-cup-cap}`), the matrix-valued
global symbol $\sigma_D(i, j, x, \xi)$ (`\label{symbol}`), the vector quantization formula
(`\label{quantisation1}`), the characterization of left-invariant operators (`main.tex:419`), and
polynomial growth of left-invariant symbols (`\label{ineq-symbol-class}`).

## Main declarations

* `Papers.«arxiv-2505.16958».MemSobolevSpace`, `Papers.«arxiv-2505.16958».sobolevNormSq`,
  `Papers.«arxiv-2505.16958».sobolevNorm`,
  `Papers.«arxiv-2505.16958».memSobolevSpace_forall_iff_exists_smoothVec`,
  `Papers.«arxiv-2505.16958».exists_memSobolevSpace`: Sobolev spaces and `\label{sobolev-cup-cap}`.
* `Papers.«arxiv-2505.16958».opMatrixSymbol`, `Papers.«arxiv-2505.16958».opBlockSymbol`,
  `Papers.«arxiv-2505.16958».hasSum_quantisation1`: global symbols and `\label{quantisation1}`.
* `Papers.«arxiv-2505.16958».IsLeftInvariant`,
  `Papers.«arxiv-2505.16958».isLeftInvariant_iff_opMatrixSymbol_indep`,
  `Papers.«arxiv-2505.16958».vecSmoothFourierMatrix_of_isLeftInvariant`: left-invariance
  characterization and Fourier multiplier action.
* `Papers.«arxiv-2505.16958».exists_opMatrixSymbol_poly_growth`: symbol polynomial growth
  (`\label{ineq-symbol-class}`).

## Source correspondence

* `main.tex`, Section 2.1 (lines 376–420 and 645–649):
  `\label{eqsobonorm}`, `\label{sobolev-cup-cap}`, `\label{symbol}`, `\label{quantisation1}`,
  left-invariance, and `\label{ineq-symbol-class}`.
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

/-! ### 1. Sobolev Spaces $H^s(G, \mathbb{C}^n)$ and Intersection/Union Identities -/

section SobolevSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

/-- Membership $u \in H^s(G, \mathbb{C}^n)$ (`\label{eqsobonorm}`, `main.tex:376–381`):
the weighted Fourier series $\sum_{[\xi] \in \widehat{G}} d_\xi \langle\xi\rangle^{2s}
\|\widehat{u}(\xi)\|_{\mathrm{HS}}^2$ is summable. -/
def MemSobolevSpace {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) : Prop :=
  Summable fun ξ : TauCeti.IrrepClass ℂ G ↦
    (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
      ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2

theorem memSobolevSpace_def {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) :
    MemSobolevSpace u s ↔
      Summable fun ξ : TauCeti.IrrepClass ℂ G ↦
        (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
          ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 :=
  Iff.rfl

/-- Squared Sobolev norm $\|u\|_{H^s(G, \mathbb{C}^n)}^2$ (`\label{eqsobonorm}`,
`main.tex:378–380`). -/
noncomputable def sobolevNormSq {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) : ℝ :=
  ∑' ξ : TauCeti.IrrepClass ℂ G,
    (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
      ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2

theorem sobolevNormSq_def {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) :
    sobolevNormSq u s =
      ∑' ξ : TauCeti.IrrepClass ℂ G,
        (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
          ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 := by
  rfl

/-- Sobolev norm $\|u\|_{H^s(G, \mathbb{C}^n)}$ (`\label{eqsobonorm}`). -/
noncomputable def sobolevNorm {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) : ℝ :=
  Real.sqrt (sobolevNormSq u s)

theorem sobolevNorm_def {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) :
    sobolevNorm u s = Real.sqrt (sobolevNormSq u s) := by
  rfl

theorem sobolevNormSq_nonneg {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) :
    0 ≤ sobolevNormSq u s :=
  tsum_nonneg fun ξ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
    (sq_nonneg _)

theorem sobolevNormSq_eq_sum_components {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) (s : ℝ) :
    sobolevNormSq u s =
      ∑' ξ : TauCeti.IrrepClass ℂ G,
        (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
          ∑ i : Fin n, ‖vecDistribFourierMatrix u ξ i‖ ^ 2 := by
  simp only [sobolevNormSq_def, frobenius_norm_sq_blockColMatrix]

variable [MeasurableSpace G] [BorelSpace G]

/-- Every smooth vector-valued function $f \in C^\infty(G, \mathbb{C}^n)$ lies in
$H^s(G, \mathbb{C}^n)$ for all $s \in \mathbb{R}$. -/
theorem memSobolevSpace_vecSmoothToDistrib {n : ℕ} (f : SmoothVec E G n) (s : ℝ) :
    MemSobolevSpace (vecSmoothToDistrib f) s := by
  let d := Module.finrank ℝ E
  let N : ℝ := |s| + (d : ℝ) + 1
  obtain ⟨C, hC_pos, hC⟩ := (prop_fourier_smooth (vecSmoothFourierMatrix f)).mp ⟨f, fun _ _ ↦ rfl⟩
    N (by positivity)
  obtain ⟨CG, hCG_pos, hCG⟩ := exists_dim_le_japaneseBracket_rpow (E := E) (G := G)
  refine Summable.of_nonneg_of_le
    (fun ξ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)) (sq_nonneg _))
    (fun ξ ↦ ?_)
    ((summable_dim_sq_japaneseBracket_rpow (E := E) (G := G)
      (s := (d : ℝ) + 1) (by linarith)).mul_left (C ^ 2 * CG))
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hhs : ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2 ≤
      (C * japaneseBracket (E := E) ξ ^ (-N)) ^ 2 := by
    rw [frobenius_norm_sq_blockColMatrix]
    simp only [vecDistribFourierMatrix_vecSmoothToDistrib]
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC ξ) 2
  have hdim_le : (ξ.model.dim : ℝ) ≤ CG * japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2) := hCG ξ
  have hj2s_nn : 0 ≤ japaneseBracket (E := E) ξ ^ (2 * s) := Real.rpow_nonneg hj_pos.le _
  have hhs_nn : 0 ≤ ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2 :=
    sq_nonneg _
  calc (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
        ‖blockColMatrix (vecDistribFourierMatrix (vecSmoothToDistrib f) ξ)‖ ^ 2
      ≤ (CG * japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) * japaneseBracket (E := E) ξ ^ (2 * s) *
          (C * japaneseBracket (E := E) ξ ^ (-N)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hdim_le hj2s_nn) hhs hhs_nn (by positivity)
    _ = C ^ 2 * CG * (japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2) *
          japaneseBracket (E := E) ξ ^ (2 * s) * (japaneseBracket (E := E) ξ ^ (-N)) ^ 2) := by
        ring
    _ ≤ C ^ 2 * CG * ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) ^ 2 := by
          have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
          nlinarith
        have hpow : japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2) *
            japaneseBracket (E := E) ξ ^ (2 * s) * (japaneseBracket (E := E) ξ ^ (-N)) ^ 2 ≤
            japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ (-N)) 2,
            ← Real.rpow_mul hj_pos.le, ← Real.rpow_add hj_pos, ← Real.rpow_add hj_pos]
          refine Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) ?_
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          push_cast; dsimp [N]; linarith [le_abs_self s]
        calc japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2) * japaneseBracket (E := E) ξ ^ (2 * s) *
              (japaneseBracket (E := E) ξ ^ (-N)) ^ 2
            ≤ 1 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := by linarith
          _ ≤ (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hj_pos.le _)

/-- **Intersection characterization of $C^\infty$** (`\label{sobolev-cup-cap}`, `main.tex:384–387`):
$\bigcap_{s \in \mathbb{R}} H^s(G, \mathbb{C}^n) = C^\infty(G, \mathbb{C}^n)$. -/
theorem memSobolevSpace_forall_iff_exists_smoothVec {n : ℕ}
    (u : StrongDual ℂ (SmoothVec E G n)) :
    (∀ s : ℝ, MemSobolevSpace u s) ↔ ∃ f : SmoothVec E G n, vecSmoothToDistrib f = u := by
  refine ⟨fun hall ↦ ?_, fun ⟨f, hf⟩ s ↦ hf ▸ memSobolevSpace_vecSmoothToDistrib f s⟩
  have hrapid : ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      Real.sqrt (∑ i : Fin n, ‖vecDistribFourierMatrix u ξ i‖ ^ 2) ≤
        C * japaneseBracket (E := E) ξ ^ (-N) := fun N _hN ↦ by
    refine ⟨Real.sqrt (sobolevNormSq u N) + 1, by positivity, fun ξ ↦ ?_⟩
    have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
    have hterm_le : (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * N) *
        ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 ≤ sobolevNormSq u N :=
      (hall N).le_tsum ξ fun η _ ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos η).le _))
        (sq_nonneg _)
    have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
    have h1 : japaneseBracket (E := E) ξ ^ (2 * N) *
        ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 ≤ sobolevNormSq u N :=
      (le_mul_of_one_le_left
        (mul_nonneg (Real.rpow_nonneg hj_pos.le _) (sq_nonneg _)) hd1).trans <|
        hterm_le.trans_eq' (by ring)
    have hsq : ∑ i : Fin n, ‖vecDistribFourierMatrix u ξ i‖ ^ 2 ≤
        ((Real.sqrt (sobolevNormSq u N) + 1) * japaneseBracket (E := E) ξ ^ (-N)) ^ 2 := by
      rw [← frobenius_norm_sq_blockColMatrix, Real.rpow_neg hj_pos.le, mul_pow, inv_pow,
        ← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ N) 2, ← Real.rpow_mul hj_pos.le,
        show N * (2 : ℕ) = 2 * N by push_cast; ring, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _), mul_comm]
      have hsr : sobolevNormSq u N ≤ (Real.sqrt (sobolevNormSq u N) + 1) ^ 2 := by
        have h0 := Real.sq_sqrt (sobolevNormSq_nonneg u N)
        have hnn := Real.sqrt_nonneg (sobolevNormSq u N)
        nlinarith
      exact h1.trans hsr
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (by positivity) (Real.rpow_nonneg hj_pos.le _)))
  obtain ⟨f, hf⟩ := (prop_fourier_smooth (vecDistribFourierMatrix u)).mpr hrapid
  refine ⟨f, vecDistribFourierMatrix_injective (funext fun ξ ↦ funext fun i ↦ ?_)⟩
  rw [vecDistribFourierMatrix_vecSmoothToDistrib, hf ξ i]

/-- **Union characterization of $\mathcal{D}'$** (`\label{sobolev-cup-cap}`, `main.tex:384–387`):
$\bigcup_{s \in \mathbb{R}} H^s(G, \mathbb{C}^n) = \mathcal{D}'(G, \mathbb{C}^n)$. -/
theorem exists_memSobolevSpace {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) :
    ∃ s : ℝ, MemSobolevSpace u s := by
  obtain ⟨C, hC_pos, N, _hN_pos, hbd⟩ :=
    (prop_fourier_distrib (vecDistribFourierMatrix u)).mp ⟨u, fun _ _ ↦ rfl⟩
  let d := Module.finrank ℝ E
  let s : ℝ := -N - (d : ℝ) - 1
  refine ⟨s, Summable.of_nonneg_of_le
    (fun ξ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)) (sq_nonneg _))
    (fun ξ ↦ ?_)
    ((summable_dim_sq_japaneseBracket_rpow (E := E) (G := G)
      (s := (d : ℝ) + 1) (by linarith)).mul_left (C ^ 2))⟩
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hhs : ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2 ≤
      (C * japaneseBracket (E := E) ξ ^ N) ^ 2 := by
    rw [frobenius_norm_sq_blockColMatrix, ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbd ξ) 2
  have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
  have hpow : japaneseBracket (E := E) ξ ^ (2 * s) * (japaneseBracket (E := E) ξ ^ N) ^ 2 ≤
      japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ N) 2, ← Real.rpow_mul hj_pos.le,
      ← Real.rpow_add hj_pos]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) ?_
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    dsimp [s]; linarith
  have hdim_sq : (ξ.model.dim : ℝ) ≤ (ξ.model.dim : ℝ) ^ 2 := by nlinarith
  calc (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
        ‖blockColMatrix (vecDistribFourierMatrix u ξ)‖ ^ 2
      ≤ (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (2 * s) *
          (C * japaneseBracket (E := E) ξ ^ N) ^ 2 := by gcongr
    _ = C ^ 2 * ((ξ.model.dim : ℝ) *
          (japaneseBracket (E := E) ξ ^ (2 * s) * (japaneseBracket (E := E) ξ ^ N) ^ 2)) := by
        ring
    _ ≤ C ^ 2 * ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        calc (ξ.model.dim : ℝ) *
              (japaneseBracket (E := E) ξ ^ (2 * s) * (japaneseBracket (E := E) ξ ^ N) ^ 2)
            ≤ (ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          _ ≤ (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hdim_sq (Real.rpow_nonneg hj_pos.le _)

end SobolevSpaces

/-! ### 2. Global Matrix Symbols, Quantization, and Left-Invariance -/

section GlobalSymbols

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

/-- Global matrix-valued symbol $\sigma_D(i, j, x, \xi) = \xi(x)^* e_j^* [D(\xi \otimes e_i)(x)]$
(`\label{symbol}`, `main.tex:401–402`). -/
@[expose] noncomputable def opMatrixSymbol {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (i : Fin n) (j : Fin m) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  fun α β ↦ ∑ γ : Fin ξ.model.dim,
    starRingEnd ℂ (repMatrix ξ.model x γ α) *
      (D (smoothCoordIncl i (repEntrySmooth ξ.model γ β)) x).ofLp j

theorem opMatrixSymbol_def {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (i : Fin n) (j : Fin m) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    opMatrixSymbol D i j x ξ = fun α β ↦ ∑ γ : Fin ξ.model.dim,
      starRingEnd ℂ (repMatrix ξ.model x γ α) *
        (D (smoothCoordIncl i (repEntrySmooth ξ.model γ β)) x).ofLp j :=
  rfl

@[simp, grind =]
theorem opMatrixSymbol_apply {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (i : Fin n) (j : Fin m) (x : G) (ξ : TauCeti.IrrepClass ℂ G)
    (α β : Fin ξ.model.dim) :
    opMatrixSymbol D i j x ξ α β = ∑ γ : Fin ξ.model.dim,
      starRingEnd ℂ (repMatrix ξ.model x γ α) *
        (D (smoothCoordIncl i (repEntrySmooth ξ.model γ β)) x).ofLp j :=
  rfl

/-- Block matrix symbol $\sigma_D(x, \xi) \in (\mathbb{C}^{d_\xi \times d_\xi})^{m \times n}$
with $(j, i)$ block $\sigma_D(i, j, x, \xi)$ (`main.tex:413–415`). -/
@[expose] noncomputable def opBlockSymbol {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin m × Fin ξ.model.dim) (Fin n × Fin ξ.model.dim) ℂ :=
  blockMatrix fun j i ↦ opMatrixSymbol D i j x ξ

theorem opBlockSymbol_def {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (x : G) (ξ : TauCeti.IrrepClass ℂ G) :
    opBlockSymbol D x ξ = blockMatrix fun j i ↦ opMatrixSymbol D i j x ξ :=
  rfl

@[simp, grind =]
theorem opBlockSymbol_apply {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (x : G) (ξ : TauCeti.IrrepClass ℂ G)
    (p : Fin m × Fin ξ.model.dim) (q : Fin n × Fin ξ.model.dim) :
    opBlockSymbol D x ξ p q = opMatrixSymbol D q.1 p.1 x ξ p.2 q.2 := by
  rw [opBlockSymbol_def, blockMatrix_apply]

omit [CompactSpace G] in
private lemma repMatrix_unitary_mul_conj {m : TauCeti.IrrepModel ℂ G} (x : G) (β δ : Fin m.dim) :
    ∑ α : Fin m.dim,
      repMatrix m x β α * starRingEnd ℂ (repMatrix m x δ α) = if β = δ then 1 else 0 := by
  have hunit : repMatrix m x * (repMatrix m x)ᴴ = 1 := by
    rw [← repMatrix_inv, ← repMatrix_mul, mul_inv_cancel, repMatrix_one]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply] using
    congrFun (congrFun hunit β) δ

omit [CompactSpace G] in
private lemma repMatrix_unitary_conj_mul {m : TauCeti.IrrepModel ℂ G} (x : G) (α δ : Fin m.dim) :
    ∑ γ : Fin m.dim,
      starRingEnd ℂ (repMatrix m x γ α) * repMatrix m x γ δ = if α = δ then 1 else 0 := by
  have hunit : (repMatrix m x)ᴴ * repMatrix m x = 1 := by
    rw [← repMatrix_inv, ← repMatrix_mul, inv_mul_cancel, repMatrix_one]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply] using
    congrFun (congrFun hunit α) δ

/-- **Vector quantization formula** (`\label{quantisation1}`, `main.tex:405–408`):
$(Df)(x)_j = \sum_{[\xi] \in \widehat{G}} d_\xi \mathrm{Tr}\big[\sum_{i=1}^n \sigma_D(i, j, x, \xi)
\widehat{f_i}(\xi) \xi(x)\big]$. -/
theorem hasSum_quantisation1 [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (f : SmoothVec E G n) (x : G) (j : Fin m) :
    HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦
      (ξ.model.dim : ℂ) *
        ((∑ i : Fin n, opMatrixSymbol D i j x ξ * vecSmoothFourierMatrix f ξ i) *
          Matrix.of (fun α β ↦ repMatrix ξ.model x α β)).trace)
      ((D f x).ofLp j) := by
  let evalxj : SmoothVec E G m →+ ℂ :=
    { toFun := fun g ↦ (g x).ofLp j, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hevalxj_cont : Continuous evalxj :=
    (EuclideanSpace.proj j).continuous.comp
      (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney (I := 𝓘(ℝ, E)) (M := G)
        (F := EuclideanSpace ℂ (Fin m)) (n := ∞) x)
  have hfin_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothVec E G m),
      ((∑ a ∈ s, g a) x).ofLp j = ∑ a ∈ s, (g a x).ofLp j := by
    intro ι s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hcoord : ∀ i : Fin n,
      HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦
        (ξ.model.dim : ℂ) * ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
          vecSmoothFourierMatrix f ξ i β α *
            (D (smoothCoordIncl i (repEntrySmooth ξ.model α β)) x).ofLp j)
        ((D (smoothCoordIncl i (smoothCoordProj i f)) x).ofLp j) := fun i ↦ by
    have h1 := (hasSum_smoothFourierSynthesis_self (smoothCoordProj i f)).map
      (smoothCoordIncl i) (smoothCoordIncl i).continuous
    have h2 := h1.map D D.continuous
    have h3 := h2.map evalxj hevalxj_cont
    refine h3.congr_fun fun ξ ↦ ?_
    symm
    change ((D (smoothCoordIncl i ((ξ.model.dim : ℂ) • ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
      smoothFourierMatrix (smoothCoordProj i f) ξ β α • repEntrySmooth ξ.model α β))) x).ofLp j = _
    simp only [map_smul, map_sum, complex_smul_apply, PiLp.smul_apply, smul_eq_mul, hfin_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [vecSmoothFourierMatrix_def]
  have hsum_all := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    hcoord i
  have hsum_eq : ∑ i : Fin n, (D (smoothCoordIncl i (smoothCoordProj i f)) x).ofLp j =
      (D f x).ofLp j := by
    rw [← hfin_sum Finset.univ (fun i : Fin n ↦ D (smoothCoordIncl i (smoothCoordProj i f))),
      ← map_sum, sum_smoothCoordIncl_smoothCoordProj]
  rw [hsum_eq] at hsum_all
  refine hsum_all.congr_fun fun ξ ↦ ?_
  simp only [Matrix.sum_mul, Matrix.trace_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine congrArg ((ξ.model.dim : ℂ) * ·) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    opMatrixSymbol_apply]
  calc ∑ γ : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        (∑ ρ : Fin ξ.model.dim,
          (∑ δ : Fin ξ.model.dim, starRingEnd ℂ (repMatrix ξ.model x δ γ) *
            (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j) *
            vecSmoothFourierMatrix f ξ i ρ β) * repMatrix ξ.model x β γ
      = ∑ γ : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, ∑ ρ : Fin ξ.model.dim,
          ∑ δ : Fin ξ.model.dim,
            repMatrix ξ.model x β γ * starRingEnd ℂ (repMatrix ξ.model x δ γ) *
              vecSmoothFourierMatrix f ξ i ρ β *
              (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j := by
        refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ ↦ by ring
    _ = ∑ δ : Fin ξ.model.dim, ∑ ρ : Fin ξ.model.dim,
          (∑ β : Fin ξ.model.dim,
            (∑ γ : Fin ξ.model.dim,
              repMatrix ξ.model x β γ * starRingEnd ℂ (repMatrix ξ.model x δ γ)) *
              vecSmoothFourierMatrix f ξ i ρ β *
              (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j) := by
        rw [Finset.sum_comm]
        have hstep2 : ∀ β : Fin ξ.model.dim,
            (∑ γ : Fin ξ.model.dim, ∑ ρ : Fin ξ.model.dim, ∑ δ : Fin ξ.model.dim,
              repMatrix ξ.model x β γ * starRingEnd ℂ (repMatrix ξ.model x δ γ) *
                vecSmoothFourierMatrix f ξ i ρ β *
                (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j) =
            ∑ ρ : Fin ξ.model.dim, ∑ δ : Fin ξ.model.dim, ∑ γ : Fin ξ.model.dim,
              repMatrix ξ.model x β γ * starRingEnd ℂ (repMatrix ξ.model x δ γ) *
                vecSmoothFourierMatrix f ξ i ρ β *
                (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j := fun β ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.sum_comm]
        simp_rw [hstep2]
        rw [Finset.sum_comm]
        have hstep3 : ∀ ρ : Fin ξ.model.dim,
            (∑ β : Fin ξ.model.dim, ∑ δ : Fin ξ.model.dim, ∑ γ : Fin ξ.model.dim,
              repMatrix ξ.model x β γ * starRingEnd ℂ (repMatrix ξ.model x δ γ) *
                vecSmoothFourierMatrix f ξ i ρ β *
                (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j) =
            ∑ δ : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
              (∑ γ : Fin ξ.model.dim,
                repMatrix ξ.model x β γ * starRingEnd ℂ (repMatrix ξ.model x δ γ)) *
                vecSmoothFourierMatrix f ξ i ρ β *
                (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j := fun ρ ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [hstep3]
        rw [Finset.sum_comm]
    _ = ∑ δ : Fin ξ.model.dim, ∑ ρ : Fin ξ.model.dim,
          vecSmoothFourierMatrix f ξ i ρ δ *
            (D (smoothCoordIncl i (repEntrySmooth ξ.model δ ρ)) x).ofLp j := by
        refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp_rw [repMatrix_unitary_mul_conj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- Left-invariance of a continuous linear operator $D : C^\infty(G, \mathbb{C}^n) \to
$C^\infty(G, \mathbb{C}^m)$: $D(f(y \cdot -))(x) = (Df)(yx)$ (`main.tex:288, 419`). -/
def IsLeftInvariant {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) : Prop :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  ∀ (y : G) (f : SmoothVec E G n) (x : G),
    D ⟨fun z ↦ f (y * z), f.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ x = D f (y * x)

omit [FiniteDimensional ℝ E] [CompactSpace G] in
theorem isLeftInvariant_def {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) :
    IsLeftInvariant D ↔
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
      ∀ (y : G) (f : SmoothVec E G n) (x : G),
        D ⟨fun z ↦ f (y * z), f.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ x =
          D f (y * x) :=
  Iff.rfl

private lemma repEntrySmooth_mul_left (m : TauCeti.IrrepModel ℂ G)
    (y z : G) (γ β : Fin m.dim) :
    repEntrySmooth (E := E) m γ β (y * z) =
      ∑ δ : Fin m.dim, repMatrix m y γ δ * repEntrySmooth (E := E) m δ β z := by
  simpa [repEntrySmooth_apply, Matrix.mul_apply] using
    congrFun (congrFun (repMatrix_mul m y z) γ) β

/-- **Left-invariance symbol characterization** (`main.tex:288, 419`):
$D$ is left-invariant iff $\sigma_D(i, j, y, \xi) = \sigma_D(i, j, 1, \xi)$ for all $y \in G$. -/
theorem isLeftInvariant_iff_opMatrixSymbol_indep [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) :
    IsLeftInvariant D ↔
      ∀ (i : Fin n) (j : Fin m) (y : G) (ξ : TauCeti.IrrepClass ℂ G),
        opMatrixSymbol D i j y ξ = opMatrixSymbol D i j 1 ξ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine ⟨fun hinv i j y ξ ↦ Matrix.ext fun α β ↦ ?_, fun hindep y f x ↦ ?_⟩
  · have hshift : ∀ γ : Fin ξ.model.dim,
        (⟨fun z ↦ smoothCoordIncl i (repEntrySmooth (E := E) ξ.model γ β) (y * z),
          (smoothCoordIncl i (repEntrySmooth (E := E) ξ.model γ β)).contMDiff.comp
            (contMDiff_const.mul contMDiff_id)⟩ : SmoothVec E G n) =
        ∑ δ : Fin ξ.model.dim,
          repMatrix ξ.model y γ δ • smoothCoordIncl i (repEntrySmooth (E := E) ξ.model δ β) :=
      fun γ ↦ by
        ext z k
        have hsum_vec : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothVec E G n),
            ((∑ a ∈ s, g a) z).ofLp k = ∑ a ∈ s, (g a z).ofLp k := by
          intro ι s g; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        have hsum_val := hsum_vec Finset.univ (fun δ : Fin ξ.model.dim ↦
          repMatrix ξ.model y γ δ • smoothCoordIncl i (repEntrySmooth (E := E) ξ.model δ β))
        change (smoothCoordIncl i (repEntrySmooth (E := E) ξ.model γ β) (y * z)).ofLp k =
          ((∑ δ : Fin ξ.model.dim,
            repMatrix ξ.model y γ δ •
              smoothCoordIncl i (repEntrySmooth (E := E) ξ.model δ β)) z).ofLp k
        rw [hsum_val]
        simp only [smoothCoordIncl_apply, repEntrySmooth_mul_left,
          complex_smul_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
    have hD1 : ∀ γ : Fin ξ.model.dim,
        (D (smoothCoordIncl i (repEntrySmooth (E := E) ξ.model γ β)) (y * 1)).ofLp j =
          ∑ δ : Fin ξ.model.dim, repMatrix ξ.model y γ δ *
            (D (smoothCoordIncl i (repEntrySmooth (E := E) ξ.model δ β)) 1).ofLp j := fun γ ↦ by
      rw [← hinv y _ 1, hshift γ, map_sum]
      have hsum_vec : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothVec E G m),
          ((∑ a ∈ s, g a) 1).ofLp j = ∑ a ∈ s, (g a 1).ofLp j := by
        intro ι s g; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hsum_val := hsum_vec Finset.univ (fun δ : Fin ξ.model.dim ↦
        D (repMatrix ξ.model y γ δ • smoothCoordIncl i (repEntrySmooth (E := E) ξ.model δ β)))
      rw [hsum_val]
      refine Finset.sum_congr rfl fun δ _ ↦ by
        rw [map_smul, complex_smul_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [opMatrixSymbol_apply, mul_one] at hD1 ⊢
    have h1_rep : ∀ γ δ : Fin ξ.model.dim,
        repMatrix ξ.model 1 γ δ = if γ = δ then 1 else 0 := fun γ δ ↦ by
      rw [repMatrix_apply, map_one, one_apply_eq_self]
      by_cases h : γ = δ
      · subst h; simp [ξ.model.basis.orthonormal.1 γ]
      · simp [h, ξ.model.basis.orthonormal.2 h]
    calc ∑ γ : Fin ξ.model.dim, starRingEnd ℂ (repMatrix ξ.model y γ α) *
          (D (smoothCoordIncl i (repEntrySmooth ξ.model γ β)) y).ofLp j
        = ∑ δ : Fin ξ.model.dim,
            (∑ γ : Fin ξ.model.dim,
              starRingEnd ℂ (repMatrix ξ.model y γ α) * repMatrix ξ.model y γ δ) *
              (D (smoothCoordIncl i (repEntrySmooth ξ.model δ β)) 1).ofLp j := by
          simp_rw [hD1, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
      _ = (D (smoothCoordIncl i (repEntrySmooth ξ.model α β)) 1).ofLp j := by
          simp_rw [repMatrix_unitary_conj_mul]
          simp
      _ = ∑ γ : Fin ξ.model.dim, starRingEnd ℂ (repMatrix ξ.model 1 γ α) *
            (D (smoothCoordIncl i (repEntrySmooth ξ.model γ β)) 1).ofLp j := by
          simp_rw [h1_rep]
          simp
  · ext j
    let fy : SmoothVec E G n :=
      ⟨fun z ↦ f (y * z), f.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
    have hfy_four : ∀ (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n),
        vecSmoothFourierMatrix fy ξ i =
          vecSmoothFourierMatrix f ξ i * Matrix.of (fun α β ↦ repMatrix ξ.model y α β) :=
      fun ξ i ↦ by
        apply Matrix.ext; intro α β
        simp only [vecSmoothFourierMatrix_apply, Matrix.mul_apply, Matrix.of_apply]
        change ∫ x, (f (y * x)).ofLp i *
            starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep x (ξ.model.basis α)⟫_ℂ
            ∂TauCeti.haarProb G = _
        have hinv_int := integral_mul_left_eq_self (μ := TauCeti.haarProb G) (fun z ↦
          (f z).ofLp i *
            starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep (y⁻¹ * z) (ξ.model.basis α)⟫_ℂ) y
        have hch : ∀ z : G,
            (f (y * z)).ofLp i *
              starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep z (ξ.model.basis α)⟫_ℂ =
            (f (y * z)).ofLp i *
              starRingEnd ℂ
                ⟪ξ.model.basis β, ξ.model.rep (y⁻¹ * (y * z)) (ξ.model.basis α)⟫_ℂ :=
          fun z ↦ by rw [inv_mul_cancel_left]
        have heq_int : ∫ x, (f (y * x)).ofLp i *
            starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep x (ξ.model.basis α)⟫_ℂ
            ∂TauCeti.haarProb G =
          ∫ x, (f (y * x)).ofLp i *
            starRingEnd ℂ
              ⟪ξ.model.basis β, ξ.model.rep (y⁻¹ * (y * x)) (ξ.model.basis α)⟫_ℂ
            ∂TauCeti.haarProb G :=
          integral_congr_ae (Eventually.of_forall fun z ↦ hch z)
        simp_rw [← integral_mul_const]
        rw [heq_int, hinv_int, ← integral_finsetSum Finset.univ]
        · refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          have hrep_inv : ⟪ξ.model.basis β, ξ.model.rep (y⁻¹ * z) (ξ.model.basis α)⟫_ℂ =
              ∑ γ : Fin ξ.model.dim,
                starRingEnd ℂ (repMatrix ξ.model y γ β) *
                  ⟪ξ.model.basis γ, ξ.model.rep z (ξ.model.basis α)⟫_ℂ := by
            have hmul : repMatrix ξ.model (y⁻¹ * z) β α =
                ∑ γ : Fin ξ.model.dim,
                  starRingEnd ℂ (repMatrix ξ.model y γ β) * repMatrix ξ.model z γ α := by
              simpa [Matrix.mul_apply, repMatrix_inv, Matrix.conjTranspose_apply, RCLike.star_def]
                using congrFun (congrFun (repMatrix_mul ξ.model y⁻¹ z) β) α
            simpa [repMatrix_apply] using hmul
          rw [hrep_inv, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        · intro γ _
          let φC : C(G, ℂ) := ⟨fun z ↦ (f z).ofLp i *
              starRingEnd ℂ ⟪ξ.model.basis γ, ξ.model.rep z (ξ.model.basis α)⟫_ℂ *
              repMatrix ξ.model y γ β,
            by
              convert (((EuclideanSpace.proj i).continuous.comp f.contMDiff.continuous).mul
                (continuous_star.comp
                  (repEntrySmooth (E := E) ξ.model γ α).contMDiff.continuous)).mul
                (continuous_const : Continuous fun _ : G ↦ repMatrix ξ.model y γ β) using 1
              ext z
              simp [repEntrySmooth_apply]⟩
          exact TauCeti.integrable_continuousMap G φC
    have hq1 := hasSum_quantisation1 D fy x j
    have hq2 := hasSum_quantisation1 D f (y * x) j
    have hterm_eq : ∀ ξ : TauCeti.IrrepClass ℂ G,
        (ξ.model.dim : ℂ) *
          ((∑ i : Fin n, opMatrixSymbol D i j x ξ * vecSmoothFourierMatrix fy ξ i) *
            Matrix.of (fun α β ↦ repMatrix ξ.model x α β)).trace =
        (ξ.model.dim : ℂ) *
          ((∑ i : Fin n, opMatrixSymbol D i j (y * x) ξ * vecSmoothFourierMatrix f ξ i) *
            Matrix.of (fun α β ↦ repMatrix ξ.model (y * x) α β)).trace := fun ξ ↦ by
      have hmat :
          (∑ i : Fin n, opMatrixSymbol D i j x ξ * vecSmoothFourierMatrix fy ξ i) *
            Matrix.of (fun α β ↦ repMatrix ξ.model x α β) =
          (∑ i : Fin n, opMatrixSymbol D i j (y * x) ξ * vecSmoothFourierMatrix f ξ i) *
            Matrix.of (fun α β ↦ repMatrix ξ.model (y * x) α β) := by
        simp_rw [hindep _ j x ξ, hindep _ j (y * x) ξ]
        have hmul_rep : Matrix.of (fun α β ↦ repMatrix ξ.model y α β) *
            Matrix.of (fun α β ↦ repMatrix ξ.model x α β) =
            Matrix.of (fun α β ↦ repMatrix ξ.model (y * x) α β) := by
          apply Matrix.ext; intro α β
          simpa [Matrix.mul_apply, Matrix.of_apply] using
            (congrFun (congrFun (repMatrix_mul ξ.model y x) α) β).symm
        simp_rw [hfy_four]
        calc (∑ i : Fin n, opMatrixSymbol D i j 1 ξ *
              (vecSmoothFourierMatrix f ξ i * Matrix.of (fun α β ↦ repMatrix ξ.model y α β))) *
              Matrix.of (fun α β ↦ repMatrix ξ.model x α β)
            = ((∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) *
              Matrix.of (fun α β ↦ repMatrix ξ.model y α β)) *
              Matrix.of (fun α β ↦ repMatrix ξ.model x α β) := by
              simp_rw [← Matrix.mul_assoc, ← Finset.sum_mul]
          _ = (∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) *
              (Matrix.of (fun α β ↦ repMatrix ξ.model y α β) *
                Matrix.of (fun α β ↦ repMatrix ξ.model x α β)) := Matrix.mul_assoc _ _ _
          _ = (∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) *
              Matrix.of (fun α β ↦ repMatrix ξ.model (y * x) α β) := by rw [hmul_rep]
      rw [hmat]
    dsimp only [fy] at hq1
    exact hq1.unique (hq2.congr_fun hterm_eq)

/-- Fourier multiplier action of a left-invariant operator (`main.tex:419–420`):
$\widehat{(Df)_j}(\xi) = \sum_{i=1}^n \sigma_D(i, j, 1, \xi) \widehat{f_i}(\xi)$. -/
theorem vecSmoothFourierMatrix_of_isLeftInvariant [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D)
    (f : SmoothVec E G n) (ξ : TauCeti.IrrepClass ℂ G) (j : Fin m) :
    vecSmoothFourierMatrix (D f) ξ j =
      ∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro γ δ
  rw [vecSmoothFourierMatrix_def]
  have hRHS_f : smoothCoordProj j (D f) =
      ∑ i : Fin n, smoothCoordProj j (D (smoothCoordIncl i (smoothCoordProj i f))) := by
    rw [← map_sum, ← map_sum, sum_smoothCoordIncl_smoothCoordProj]
  have hcomp : ∀ i : Fin n,
      smoothFourierMatrix (smoothCoordProj j (D (smoothCoordIncl i (smoothCoordProj i f)))) ξ γ δ =
        (opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) γ δ := fun i ↦ by
    let L : SmoothFun E G →L[ℂ] ℂ :=
      (smoothToDistrib (conjRepEntrySmooth ξ.model δ γ)).comp
        ((smoothCoordProj j).comp (D.comp (smoothCoordIncl i)))
    have hLi := (hasSum_smoothFourierSynthesis_self (smoothCoordProj i f)).map L L.continuous
    have hLval : L (smoothCoordProj i f) =
        smoothFourierMatrix
          (smoothCoordProj j (D (smoothCoordIncl i (smoothCoordProj i f)))) ξ γ δ := by
      change smoothToDistrib (conjRepEntrySmooth ξ.model δ γ)
        (smoothCoordProj j (D (smoothCoordIncl i (smoothCoordProj i f)))) = _
      rw [← smoothFourierMatrix_apply_eq]
    rw [hLval] at hLi
    classical
    have hL_orth : ∀ η : TauCeti.IrrepClass ℂ G,
        L ((η.model.dim : ℂ) • ∑ α : Fin η.model.dim, ∑ β : Fin η.model.dim,
          smoothFourierMatrix (smoothCoordProj i f) η β α •
            repEntrySmooth (E := E) η.model α β) =
        if η = ξ then
          (opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) γ δ
        else 0 := fun η ↦ by
      have hcol : ∀ α β : Fin η.model.dim, smoothCoordProj j
          (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β))) =
          ∑ μ : Fin η.model.dim,
            (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model μ β)) 1).ofLp j •
              repEntrySmooth (E := E) η.model α μ := fun α β ↦ by
        ext y
        have hy1 : (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β)) y).ofLp j =
            (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β)) (y * 1)).ofLp j :=
          by rw [mul_one]
        rw [smoothCoordProj_apply, hy1, ← hD y _ 1]
        have hshift :
            (⟨fun z ↦ smoothCoordIncl i (repEntrySmooth (E := E) η.model α β) (y * z),
              (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β)).contMDiff.comp
                (contMDiff_const.mul contMDiff_id)⟩ : SmoothVec E G n) =
            ∑ μ : Fin η.model.dim, repMatrix η.model y α μ •
              smoothCoordIncl i (repEntrySmooth (E := E) η.model μ β) := by
          ext z k
          change (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β) (y * z)).ofLp k =
            ((∑ μ : Fin η.model.dim, repMatrix η.model y α μ •
              smoothCoordIncl i (repEntrySmooth (E := E) η.model μ β)) z).ofLp k
          have hsum_v : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothVec E G n),
              ((∑ a ∈ s, g a) z).ofLp k = ∑ a ∈ s, (g a z).ofLp k := by
            intro ι s g; classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          rw [hsum_v Finset.univ (fun μ : Fin η.model.dim ↦
            repMatrix η.model y α μ • smoothCoordIncl i (repEntrySmooth (E := E) η.model μ β))]
          simp only [smoothCoordIncl_apply, repEntrySmooth_mul_left,
            complex_smul_apply, PiLp.smul_apply, smul_eq_mul]
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        rw [hshift, map_sum]
        have hsum_m : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothVec E G m),
            ((∑ a ∈ s, g a) 1).ofLp j = ∑ a ∈ s, (g a 1).ofLp j := by
          intro ι s g; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        have hsum_f : ∀ {ι : Type} (s : Finset ι) (g : ι → SmoothFun E G),
            (∑ a ∈ s, g a) y = ∑ a ∈ s, g a y := by
          intro ι s g; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_m Finset.univ _, hsum_f Finset.univ _]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [map_smul, complex_smul_apply, PiLp.smul_apply, smul_eq_mul,
          complex_smul_apply, smul_eq_mul, repEntrySmooth_apply, repMatrix_apply, mul_comm]
      by_cases hη : η = ξ
      · subst hη
        simp only [map_smul, map_sum, smul_eq_mul, L,
          ContinuousLinearMap.comp_apply, ← smoothFourierMatrix_apply_eq]
        have h1_rep : ∀ ρ α : Fin η.model.dim,
            repMatrix η.model 1 ρ α = if ρ = α then 1 else 0 := fun ρ α ↦ by
          rw [repMatrix_apply, map_one, one_apply_eq_self]
          by_cases h : ρ = α
          · subst h; simp [η.model.basis.orthonormal.1 ρ]
          · simp [h, η.model.basis.orthonormal.2 h]
        simp only [Matrix.mul_apply, opMatrixSymbol_apply, h1_rep, apply_ite (starRingEnd ℂ),
          map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, vecSmoothFourierMatrix_def]
        have hD_inv : ∀ α β : Fin η.model.dim,
            smoothFourierMatrix (smoothCoordProj j
              (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β)))) η γ δ =
            ∑ μ : Fin η.model.dim,
              (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model μ β)) 1).ofLp j *
                smoothFourierMatrix (repEntrySmooth (E := E) η.model α μ) η γ δ := fun α β ↦ by
          rw [hcol α β, smoothFourierMatrix_apply_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ by
            rw [map_smul, smul_eq_mul, ← smoothFourierMatrix_apply_eq]
        simp_rw [hD_inv, smoothFourierMatrix_repEntrySmooth]
        simp only [dite_eq_left]
        have hd : (η.model.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr η.model.dim_pos.ne'
        have hsum_αβ : ∑ α : Fin η.model.dim, ∑ β : Fin η.model.dim,
            smoothFourierMatrix (smoothCoordProj i f) η β α *
              ∑ μ : Fin η.model.dim,
                (D (smoothCoordIncl i (repEntrySmooth η.model μ β)) 1).ofLp j *
                  (if μ = γ ∧ α = δ then (η.model.dim : ℂ)⁻¹ else 0) =
            (η.model.dim : ℂ)⁻¹ *
              ∑ β : Fin η.model.dim,
                (D (smoothCoordIncl i (repEntrySmooth η.model γ β)) 1).ofLp j *
                  smoothFourierMatrix (smoothCoordProj i f) η β δ := by
          rw [Finset.sum_eq_single δ]
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm, Finset.sum_eq_single γ]
            · simp only [true_and, ite_true, mul_comm]
              refine Finset.sum_congr rfl fun β _ ↦ by ring
            · intro μ _ hμ
              refine Finset.sum_eq_zero fun β _ ↦ ?_
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hμ), mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ γ) h
          · intro α _ hα
            refine Finset.sum_eq_zero fun β _ ↦ mul_eq_zero_of_right _ ?_
            refine Finset.sum_eq_zero fun μ _ ↦ ?_
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hα), mul_zero]
          · intro h; exact absurd (Finset.mem_univ δ) h
        rw [hsum_αβ, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      · simp only [hη, ite_false, map_smul, map_sum, smul_eq_mul, L,
          ContinuousLinearMap.comp_apply, ← smoothFourierMatrix_apply_eq]
        have hzero : ∑ α : Fin η.model.dim, ∑ β : Fin η.model.dim,
            smoothFourierMatrix (smoothCoordProj i f) η β α *
              smoothFourierMatrix (smoothCoordProj j
                (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β)))) ξ γ δ = 0 := by
          refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
          have hterm_μ : smoothFourierMatrix (smoothCoordProj j
              (D (smoothCoordIncl i (repEntrySmooth (E := E) η.model α β)))) ξ γ δ = 0 := by
            rw [hcol α β, smoothFourierMatrix_apply_eq, map_sum]
            refine Finset.sum_eq_zero fun μ _ ↦ ?_
            rw [map_smul, smul_eq_mul, ← smoothFourierMatrix_apply_eq,
              smoothFourierMatrix_repEntrySmooth, dite_eq_right fun h ↦ absurd h hη, mul_zero]
          rw [hterm_μ, mul_zero]
        rw [hzero, mul_zero]
    have hLi' := hLi.congr_fun fun η ↦ (hL_orth η).symm
    exact hLi'.unique
      (hasSum_ite_eq ξ ((opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) γ δ))
  rw [hRHS_f, smoothFourierMatrix_apply_eq, map_sum]
  simp_rw [← smoothFourierMatrix_apply_eq, hcomp]
  simp only [Matrix.sum_apply]

/-- Block-matrix Fourier multiplier identity (`main.tex:420`):
$\widehat{Df}(\xi) = \sigma_D(\xi) \widehat{f}(\xi)$. -/
theorem blockColMatrix_vecSmoothFourierMatrix_of_isLeftInvariant
    [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D)
    (f : SmoothVec E G n) (ξ : TauCeti.IrrepClass ℂ G) :
    blockColMatrix (vecSmoothFourierMatrix (D f) ξ) =
      opBlockSymbol D 1 ξ * blockColMatrix (vecSmoothFourierMatrix f ξ) := by
  ext ⟨j, α⟩ ⟨k, β⟩
  fin_cases k
  simp only [blockColMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, opBlockSymbol_apply,
    vecSmoothFourierMatrix_of_isLeftInvariant hD, Matrix.sum_apply]

end GlobalSymbols

/-! ### 3. Symbol Polynomial Growth -/

section SymbolGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

private lemma l2OpNorm_le_frobenius_norm {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R R ℂ) :
    ‖Matrix.toEuclideanCLM (n := R) (𝕜 := ℂ) A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := R) (𝕜 := ℂ) A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ r : R, ‖(Matrix.toEuclideanCLM (n := R) (𝕜 := ℂ) A v).ofLp r‖ ^ 2 ≤
        (∑ s : R, ‖A r s‖ ^ 2) * ‖v‖ ^ 2 := fun r ↦ by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      have htri : ‖∑ s : R, A r s * v.ofLp s‖ ≤ ∑ s : R, ‖A r s‖ * ‖v.ofLp s‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_mul _ _).le)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
        (fun s ↦ ‖A r s‖) (fun s ↦ ‖v.ofLp s‖)
      calc ‖∑ s : R, A r s * v.ofLp s‖ ^ 2
          ≤ (∑ s : R, ‖A r s‖ * ‖v.ofLp s‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ s : R, ‖A r s‖ ^ 2) * ∑ s : R, ‖v.ofLp s‖ ^ 2 := hcs
        _ = (∑ s : R, ‖A r s‖ ^ 2) * ‖v‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]
    calc ∑ r : R, ‖(Matrix.toEuclideanCLM (n := R) (𝕜 := ℂ) A v).ofLp r‖ ^ 2
        ≤ ∑ r : R, (∑ s : R, ‖A r s‖ ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun r _ ↦ hrow r
      _ = ‖A‖ ^ 2 * ‖v‖ ^ 2 := by rw [← Finset.sum_mul, ← frobenius_norm_sq_eq_sum]
      _ = (‖A‖ * ‖v‖) ^ 2 := by rw [mul_pow]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg v))

/-- **Polynomial growth of left-invariant matrix symbols** (`\label{ineq-symbol-class}`,
`main.tex:646–648`): for every continuous linear operator $D : C^\infty(G, \mathbb{C}^n) \to
C^\infty(G, \mathbb{C}^m)$, there exist $C > 0$ and $\tau \in \mathbb{R}$ such that
$\|\sigma_D(i, j, 1, \xi)\|_{\mathrm{op}} \le C \langle\xi\rangle^\tau$ for all $i, j, \xi$. -/
theorem exists_opMatrixSymbol_poly_growth [MeasurableSpace G] [BorelSpace G] {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (i : Fin n) (j : Fin m) :
    ∃ C > (0 : ℝ), ∃ τ : ℝ, ∀ ξ : TauCeti.IrrepClass ℂ G,
      ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) (opMatrixSymbol D i j 1 ξ)‖ ≤
        C * japaneseBracket (E := E) ξ ^ τ := by
  let L : SmoothFun E G →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ (D (smoothCoordIncl i φ) 1).ofLp j
      map_add' := fun φ ψ ↦ by simp
      map_smul' := fun c φ ↦ by simp [complex_smul_apply] }
  have hL_cont : Continuous L :=
    (EuclideanSpace.proj j).continuous.comp
      ((ContMDiffMap.continuous_eval_const_manifoldWeakWhitney (I := 𝓘(ℝ, E)) (M := G)
        (F := EuclideanSpace ℂ (Fin m)) (n := ∞) 1).comp
        (D.continuous.comp (smoothCoordIncl i).continuous))
  obtain ⟨s, C₀, _, hbound⟩ := Seminorm.bound_of_continuous
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞))
    ((normSeminorm ℝ ℂ).comp (L.restrictScalars ℝ)) (continuous_norm.comp hL_cont)
  let k : ℕ := s.sup fun r ↦ r.2.1.1
  have hterm : ∀ r ∈ s, ∃ Cr > 0, ∀ (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim),
      ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞) r
        (repEntrySmooth ξ.model α β) ≤
        Cr * ((ξ.model.dim : ℝ) ^ 2 *
          (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k := fun r hr ↦ by
    obtain ⟨Cr, hCr_pos, hCr⟩ := exists_chartCkSeminorm_repEntrySmooth_bound (E := E) r.1 r.2.2 k
    refine ⟨Cr, hCr_pos, fun ξ α β ↦ ?_⟩
    rw [ContMDiffMap.chartSeminormFamily_apply]
    have hrk : r.2.1.1 ≤ k := Finset.le_sup (f := fun r ↦ r.2.1.1) hr
    have hder : ContMDiffMap.chartDerivativeSeminorm r.1 r.2.2 r.2.1.1 r.2.1.2
        (repEntrySmooth (E := E) ξ.model α β) ≤
        ContMDiffMap.chartCkSeminorm r.1 r.2.2 k (by simp)
          (repEntrySmooth (E := E) ξ.model α β) :=
      (ContMDiffMap.chartDerivativeSeminorm_le_iff _ _ _ _ _ (apply_nonneg _ _)).mpr fun z hz ↦
        (ContMDiffMap.chartCkSeminorm_le_iff _ _ _ _ _ (apply_nonneg _ _)).mp
          le_rfl r.2.1.1 hrk z hz
    exact hder.trans (hCr ξ.model α β)
  choose! Cs hCs_pos hCs using hterm
  let C_sum : ℝ := 1 + ∑ r ∈ s, Cs r
  have hC_sum_pos : 0 < C_sum := by
    have : 0 ≤ ∑ r ∈ s, Cs r := Finset.sum_nonneg fun r hr ↦ (hCs_pos r hr).le
    linarith
  obtain ⟨CG, hCG_pos, hCG⟩ := exists_dim_le_japaneseBracket_rpow (E := E) (G := G)
  let τ : ℝ := ((2 * k + 1 : ℕ) : ℝ) * ((Module.finrank ℝ E : ℝ) / 2) + (k : ℝ) + 1
  let C : ℝ := ((C₀ : ℝ) + 1) * C_sum * CG ^ (2 * k + 1)
  refine ⟨C, by positivity, τ, fun ξ ↦ ?_⟩
  have hsup_le : ∀ α β : Fin ξ.model.dim,
      (s.sup (ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞)))
        (repEntrySmooth ξ.model α β) ≤
        C_sum * (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k := fun α β ↦ by
    have hnn : 0 ≤ C_sum * (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k :=
      by have := japaneseBracket_pos (E := E) ξ; positivity
    refine Seminorm.finset_sup_apply_le hnn fun r hr ↦ (hCs r hr ξ α β).trans ?_
    rw [japaneseBracket_def, Real.sqrt_eq_rpow]
    have hCs_le : Cs r ≤ C_sum := by
      have h1 := Finset.single_le_sum (f := Cs) (fun r' hr' ↦ (hCs_pos r' hr').le) hr
      change Cs r ≤ 1 + ∑ r' ∈ s, Cs r'; linarith
    have hpow_nn : 0 ≤ ((ξ.model.dim : ℝ) ^ 2 *
        (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k := by
      have := laplaceEigenvalue_nonneg (E := E) ξ.model; positivity
    calc Cs r * ((ξ.model.dim : ℝ) ^ 2 *
            (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k
        ≤ C_sum * ((ξ.model.dim : ℝ) ^ 2 *
            (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k :=
          mul_le_mul_of_nonneg_right hCs_le hpow_nn
      _ = C_sum * ((ξ.model.dim : ℝ) ^ (2 * k) *
            ((1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k) := by
          rw [mul_pow, ← pow_mul]
      _ = C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
            ((1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k := by ring
  have hentry : ∀ α β : Fin ξ.model.dim, ‖opMatrixSymbol D i j 1 ξ α β‖ ≤
      ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k :=
    fun α β ↦ by
      have h1_rep : ∀ γ δ : Fin ξ.model.dim,
          repMatrix ξ.model 1 γ δ = if γ = δ then 1 else 0 := fun γ δ ↦ by
        rw [repMatrix_apply, map_one, one_apply_eq_self]
        by_cases h : γ = δ
        · subst h; simp [ξ.model.basis.orthonormal.1 γ]
        · simp [h, ξ.model.basis.orthonormal.2 h]
      have hsym_eq : opMatrixSymbol D i j 1 ξ α β = L (repEntrySmooth ξ.model α β) := by
        simp only [opMatrixSymbol_apply, h1_rep, apply_ite (starRingEnd ℂ), map_one, map_zero,
          ite_mul, one_mul, zero_mul, L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsym_eq]
      have hq := hbound (repEntrySmooth ξ.model α β)
      have h0 : 0 ≤ (s.sup (ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞)))
          (repEntrySmooth ξ.model α β) := apply_nonneg _ _
      calc ‖L (repEntrySmooth ξ.model α β)‖
          ≤ ((C₀ : ℝ) + 1) * (s.sup (ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ)
              (n := ∞))) (repEntrySmooth ξ.model α β) :=
            hq.trans (mul_le_mul_of_nonneg_right (by linarith) h0)
        _ ≤ ((C₀ : ℝ) + 1) * (C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
              japaneseBracket (E := E) ξ ^ k) :=
            mul_le_mul_of_nonneg_left (hsup_le α β) (by positivity)
        _ = ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
              japaneseBracket (E := E) ξ ^ k := by ring
  have hhs_nn : 0 ≤ ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
      japaneseBracket (E := E) ξ ^ k := by
    have := japaneseBracket_pos (E := E) ξ; positivity
  have hhs : ‖opMatrixSymbol D i j 1 ξ‖ ≤
      (ξ.model.dim : ℝ) * (((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
        japaneseBracket (E := E) ξ ^ k) := by
    have hsq : ‖opMatrixSymbol D i j 1 ξ‖ ^ 2 ≤
        ((ξ.model.dim : ℝ) * (((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
          japaneseBracket (E := E) ξ ^ k)) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum]
      calc ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, ‖opMatrixSymbol D i j 1 ξ α β‖ ^ 2
          ≤ ∑ _α : Fin ξ.model.dim, ∑ _β : Fin ξ.model.dim,
              (((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
                japaneseBracket (E := E) ξ ^ k) ^ 2 :=
            Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hentry α β) 2
        _ = ((ξ.model.dim : ℝ) * (((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
              japaneseBracket (E := E) ξ ^ k)) ^ 2 := by simp [sq]; ring
    rw [← Real.sqrt_sq (norm_nonneg (opMatrixSymbol D i j 1 ξ))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hhs_nn))
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hd_pow : (ξ.model.dim : ℝ) ^ (2 * k + 1) ≤
      (CG * japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hCG ξ) _
  have hpow_le : (japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) *
      japaneseBracket (E := E) ξ ^ k ≤ japaneseBracket (E := E) ξ ^ τ := by
    rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ _), ← Real.rpow_mul hj_pos.le,
      ← Real.rpow_natCast (japaneseBracket (E := E) ξ) k, ← Real.rpow_add hj_pos]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (by dsimp [τ]; linarith)
  calc ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) (opMatrixSymbol D i j 1 ξ)‖
      ≤ ‖opMatrixSymbol D i j 1 ξ‖ := l2OpNorm_le_frobenius_norm _
    _ ≤ ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k + 1) *
          japaneseBracket (E := E) ξ ^ k := hhs.trans_eq (by rw [pow_succ]; ring)
    _ ≤ ((C₀ : ℝ) + 1) * C_sum *
          (CG * japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) *
          japaneseBracket (E := E) ξ ^ k := by gcongr
    _ = C * ((japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) *
          japaneseBracket (E := E) ξ ^ k) := by rw [mul_pow]; dsimp [C]; ring
    _ ≤ C * japaneseBracket (E := E) ξ ^ τ := mul_le_mul_of_nonneg_left hpow_le (by positivity)

end SymbolGrowth

end Papers.arxiv_2505_16958
