module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_09165.OddPolynomials
public import Papers.arxiv_2507_09165.SpectralProjection

/-!
# Stage II ReLU Filters, Explicit Quintic Coefficients, and Paterson–Stockmeyer GEMMs

Formalization of Stage II composite ReLU filter construction, explicit single- and half-precision
odd quintic filter tables, damping schedules, and `3T + 1`-GEMM matrix evaluation for
`arXiv:2507.09165`:
1. **Stage II ReLU filter and loss**: `signToReluFilter`, uniform error transfer
   `abs_eval_signToReluFilter_sub_frelu_le_max`, `reluUniformError`, `compReluMinimaxError`,
   `compReluLoss`, and discretized `gridUniformError`.
2. **Explicit quintic filters (Tables 1 & 2)**: `oddDegFive`, `oddDegFiveList`,
   `stageOneSingleCoeffs`, `stageTwoSingleCoeffs`, `stageOneHalfCoeffs`, `stageTwoHalfCoeffs`, and
   single/half-precision damping schedules.
3. **Paterson–Stockmeyer `3T + 1`-GEMM evaluation**: `evalOddDegFive`, `evalCompositeOddDegFive`,
   `evalCompositeOddDegFiveDamped`, exact algebraic equivalence with `Polynomial.aeval`,
   `gemmCountOddDegFive`, and `explicitCompositeFilters_witness`.

## Main declarations

`Papers.arxiv_2507_09165.signToReluFilter`, `Papers.arxiv_2507_09165.reluUniformError`,
`Papers.arxiv_2507_09165.compReluMinimaxError`, `Papers.arxiv_2507_09165.compReluLoss`,
`Papers.arxiv_2507_09165.gridUniformError`,
`Papers.arxiv_2507_09165.abs_eval_signToReluFilter_sub_frelu_le_max`,
`Papers.arxiv_2507_09165.oddDegFive`, `Papers.arxiv_2507_09165.oddDegFiveList`,
`Papers.arxiv_2507_09165.stageOneSingleCoeffs`, `Papers.arxiv_2507_09165.stageTwoSingleCoeffs`,
`Papers.arxiv_2507_09165.stageOneHalfCoeffs`, `Papers.arxiv_2507_09165.stageTwoHalfCoeffs`,
`Papers.arxiv_2507_09165.evalOddDegFive`,
`Papers.arxiv_2507_09165.evalCompositeOddDegFive`,
`Papers.arxiv_2507_09165.evalCompositeOddDegFiveDamped`,
`Papers.arxiv_2507_09165.gemmCountOddDegFive`,
`Papers.arxiv_2507_09165.explicitCompositeFilters_witness`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/method_new.tex`: `\label{eq:comp:minimax-relu}`, `\label{eq:comp:fstar}`,
  `\label{eq:loss-gradient}`, `\label{eq:comp:fstar-tilde}`, `\label{eq:comp:error-approx}`, and
  finite-precision damping schedules (lines 172–183, 221–223).
- `tables/single_precision.tex` (`\label{tab:comp:single}`) and `tables/half_precision.tex`
  (`\label{tab:comp:half}`).
-/

public section

open scoped Polynomial Real Matrix

namespace Papers.arxiv_2507_09165

/-! ### 1. Stage II ReLU Filter, Sign-to-ReLU Identity, and Discretized Grid Error -/

section StageTwoReluFilter

/-- Affine-multiplicative map converting a scalar sign-approximating polynomial `p` into a scalar
ReLU-approximating polynomial $\frac{1}{2} x (1 + p(x))$. -/
noncomputable def signToReluFilter (p : ℝ[X]) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (1 + p)

/-- Definitional unfolding of `signToReluFilter`. -/
theorem signToReluFilter_def (p : ℝ[X]) :
    signToReluFilter p = Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (1 + p) := by rfl

/-- Pointwise evaluation of `signToReluFilter p`. -/
@[simp, grind =] theorem eval_signToReluFilter (p : ℝ[X]) (x : ℝ) :
    (signToReluFilter p).eval x = (1 / 2 : ℝ) * x * (1 + p.eval x) := by
  simp [signToReluFilter_def]

/-- `signToReluFilter p` vanishes at `0`. -/
theorem eval_zero_signToReluFilter (p : ℝ[X]) : (signToReluFilter p).eval 0 = 0 := by simp

/-- Algebra evaluation of `signToReluFilter p` equals `(1 / 2) • (X * (1 + aeval X p))`. -/
theorem aeval_signToReluFilter {A : Type*} [Semiring A] [Algebra ℝ A] (X : A) (p : ℝ[X]) :
    Polynomial.aeval X (signToReluFilter p) = (1 / 2 : ℝ) • (X * (1 + Polynomial.aeval X p)) := by
  rw [signToReluFilter_def, map_mul, map_mul, map_add, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- Evaluating `signToReluFilter (compPolyList fs)` folds polynomial evaluation over `fs` and
applies `X ↦ (1 / 2) • (X * (1 + X_T))`. -/
theorem aeval_signToReluFilter_compPolyList {A : Type*} [Semiring A] [Algebra ℝ A]
    (X : A) (fs : List ℝ[X]) : Polynomial.aeval X (signToReluFilter (compPolyList fs)) =
      (1 / 2 : ℝ) • (X * (1 + fs.foldl (fun Y f ↦ Polynomial.aeval Y f) X)) := by
  rw [aeval_signToReluFilter, aeval_compPolyList]

/-- If `p ∈ Polynomial.degreeLE ℝ d`, then `signToReluFilter p ∈ Polynomial.degreeLE ℝ (d + 1)`. -/
theorem signToReluFilter_mem_degreeLE {p : ℝ[X]} {d : ℕ}
    (hp : p ∈ Polynomial.degreeLE ℝ (d : ℕ)) :
    signToReluFilter p ∈ Polynomial.degreeLE ℝ (d + 1 : ℕ) := by
  have hone : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ (d : ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (Nat.cast_nonneg d))
  have h1p : 1 + p ∈ Polynomial.degreeLE ℝ (d : ℕ) := add_mem hone hp
  have hhalfX : Polynomial.C (1 / 2 : ℝ) * Polynomial.X ∈ Polynomial.degreeLE ℝ (1 : ℕ) := by
    rw [Polynomial.C_mul']
    exact Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr Polynomial.degree_X_le)
  rw [signToReluFilter_def, Polynomial.mem_degreeLE]
  refine (Polynomial.degree_mul_le _ _).trans ?_
  simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : WithBot ℕ)] using
    add_le_add (Polynomial.mem_degreeLE.mp hhalfX) (Polynomial.mem_degreeLE.mp h1p)

/-- Exact pointwise residual identity relating `(signToReluFilter p).eval x - frelu x` to
`p.eval x - signPaper x`. -/
theorem eval_signToReluFilter_sub_frelu (p : ℝ[X]) (x : ℝ) :
    (signToReluFilter p).eval x - frelu x = (1 / 2 : ℝ) * x * (p.eval x - signPaper x) := by
  rw [eval_signToReluFilter, frelu_eq_half_mul_one_add_signPaper]; ring

/-- Exact pointwise absolute error identity:
`|(signToReluFilter p).eval x - frelu x| = (1 / 2) * |x| * |p.eval x - signPaper x|`. -/
theorem abs_eval_signToReluFilter_sub_frelu (p : ℝ[X]) (x : ℝ) :
    |(signToReluFilter p).eval x - frelu x| = (1 / 2 : ℝ) * |x| * |p.eval x - signPaper x| := by
  rw [eval_signToReluFilter_sub_frelu, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]

/-- Whenever `p` is odd (`p.IsOdd`), the ReLU approximation residual
`x ↦ (signToReluFilter p).eval x - frelu x` is an even function on `ℝ`. -/
theorem eval_neg_signToReluFilter_sub_frelu_of_odd {p : ℝ[X]} (hodd : p.IsOdd) (x : ℝ) :
    (signToReluFilter p).eval (-x) - frelu (-x) = (signToReluFilter p).eval x - frelu x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [eval_signToReluFilter_sub_frelu, eval_signToReluFilter_sub_frelu,
      hodd.eval_neg x, signPaper_neg_of_ne_zero hx]; ring

/-- Uniform error transfer from a Stage I sign approximant on `[-1, -ε] ∪ [ε, 1]` to
`signToReluFilter p` across `[-1, 1]`: if `|p(x) - signPaper(x)| ≤ η` for `ε ≤ |x| ≤ 1` and
`|p(x)| ≤ 1` on `(-ε, ε)`, then `|(signToReluFilter p)(x) - frelu(x)| ≤ max (η / 2) ε` on
`[-1, 1]`. -/
theorem abs_eval_signToReluFilter_sub_frelu_le_max {p : ℝ[X]} {ε η : ℝ} (hε : 0 ≤ ε)
    (houter : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ε ≤ |x| → |p.eval x - signPaper x| ≤ η)
    (hinner : ∀ x : ℝ, |x| < ε → |p.eval x| ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(signToReluFilter p).eval x - frelu x| ≤ max (η / 2) ε := by
  rw [abs_eval_signToReluFilter_sub_frelu]
  by_cases hge : ε ≤ |x|
  · calc (1 / 2 : ℝ) * |x| * |p.eval x - signPaper x|
        ≤ (1 / 2 : ℝ) * 1 * η := mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr hx)
            (by positivity)) (houter x hx hge) (abs_nonneg _) (by positivity)
      _ = η / 2 := by ring
      _ ≤ max (η / 2) ε := le_max_left _ _
  · push Not at hge
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hε]
    · have hsign : |signPaper x| = 1 := by
        rcases lt_trichotomy x 0 with hneg | rfl | hpos
        · simp [signPaper_neg hneg]
        · exact absurd rfl hx0
        · simp [signPaper_pos hpos]
      have hdiff : |p.eval x - signPaper x| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hinner x hge])
      calc (1 / 2 : ℝ) * |x| * |p.eval x - signPaper x|
          ≤ (1 / 2 : ℝ) * ε * 2 := by gcongr
        _ = ε := by ring
        _ ≤ max (η / 2) ε := le_max_right _ _

/-- Uniform `L^∞([-1, 1])` ReLU approximation error
$e(f) = \max_{x \in [-1, 1]} |f(x) - \mathrm{f}_{\mathrm{ReLU}}(x)|$. -/
noncomputable def reluUniformError (f : ℝ[X]) : ℝ :=
  ‖f.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - freluIcc‖

/-- Definitional unfolding of `reluUniformError`. -/
theorem reluUniformError_def (f : ℝ[X]) :
    reluUniformError f = ‖f.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - freluIcc‖ := by rfl

/-- Symmetry of the `C([-1, 1])` norm expression for `reluUniformError`. -/
theorem reluUniformError_eq_norm_freluIcc_sub (f : ℝ[X]) :
    reluUniformError f = ‖freluIcc - f.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  rw [reluUniformError_def, norm_sub_rev]

/-- `reluUniformError f` is nonnegative. -/
theorem reluUniformError_nonneg (f : ℝ[X]) : 0 ≤ reluUniformError f := by
  rw [reluUniformError_def]; exact norm_nonneg _

/-- Pointwise bound on `[-1, 1]` by `reluUniformError f`. -/
theorem abs_eval_sub_frelu_le_reluUniformError (f : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |f.eval x - frelu x| ≤ reluUniformError f := by
  simpa only [reluUniformError_def, ContinuousMap.sub_apply, freluIcc_apply,
    Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (f.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - freluIcc) ⟨x, hx⟩

/-- Characterization of `reluUniformError f ≤ δ` (`0 ≤ δ`) via pointwise bounds on `[-1, 1]`. -/
theorem reluUniformError_le_iff (f : ℝ[X]) {δ : ℝ} (hδ : 0 ≤ δ) :
    reluUniformError f ≤ δ ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x - frelu x| ≤ δ := by
  rw [reluUniformError_def, ContinuousMap.norm_le _ hδ]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
  · simpa only [ContinuousMap.sub_apply, freluIcc_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using h ⟨x, hx⟩
  · simpa only [ContinuousMap.sub_apply, freluIcc_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using h x hx

/-- Compactness attainment: there exists `x ∈ [-1, 1]` where `|f.eval x - frelu x|` attains
`reluUniformError f`. -/
theorem exists_mem_Icc_abs_eval_sub_frelu_eq_reluUniformError (f : ℝ[X]) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x - frelu x| = reluUniformError f := by
  have hne : (Set.univ : Set (Set.Icc (-1 : ℝ) 1)).Nonempty := ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩
  let g := f.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - freluIcc
  obtain ⟨⟨x, hx⟩, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn hne (continuous_norm.comp g.continuous).continuousOn
  refine ⟨x, hx, le_antisymm (abs_eval_sub_frelu_le_reluUniformError f hx) ?_⟩
  rw [reluUniformError_le_iff f (abs_nonneg _)]; intro y hy
  have hyx : ‖g ⟨y, hy⟩‖ ≤ ‖g ⟨x, hx⟩‖ := hmax (Set.mem_univ (⟨y, hy⟩ : Set.Icc (-1 : ℝ) 1))
  simpa only [g, ContinuousMap.sub_apply, freluIcc_apply, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using hyx

/-- Every `f ∈ Polynomial.degreeLE ℝ d` has `reluUniformError f` at least the minimax degree-`d`
error `Polynomial.bestUniformError (-1) 1 d freluIcc`. -/
theorem bestUniformError_freluIcc_le_reluUniformError {f : ℝ[X]} {d : ℕ}
    (hf : f ∈ Polynomial.degreeLE ℝ (d : ℕ)) :
    Polynomial.bestUniformError (-1) 1 d freluIcc ≤ reluUniformError f := by
  rw [reluUniformError_eq_norm_freluIcc_sub]
  exact Polynomial.bestUniformError_le_of_mem_degreeLE freluIcc hf

/-- Composite ReLU minimax approximation infimum over degree-bounded polynomial lists `fs` with
`List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ d) fs ds`. -/
noncomputable def compReluMinimaxError (ds : List ℕ) : ℝ :=
  sInf {e : ℝ | ∃ fs : List ℝ[X],
    List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ (d : ℕ)) fs ds ∧
      e = reluUniformError (compPolyList fs)}

/-- Definitional unfolding of `compReluMinimaxError`. -/
theorem compReluMinimaxError_def (ds : List ℕ) :
    compReluMinimaxError ds = sInf {e : ℝ | ∃ fs : List ℝ[X],
      List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ (d : ℕ)) fs ds ∧
        e = reluUniformError (compPolyList fs)} := by rfl

/-- `compReluMinimaxError ds` is nonnegative for any degree list `ds`. -/
theorem compReluMinimaxError_nonneg (ds : List ℕ) : 0 ≤ compReluMinimaxError ds := by
  rw [compReluMinimaxError_def]
  refine le_csInf ⟨_, ds.map (fun _ ↦ (0 : ℝ[X])), List.forall₂_iff_get.mpr
    ⟨by simp, fun i _ _ ↦ by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact zero_mem _⟩, rfl⟩ ?_
  · rintro _ ⟨fs, -, rfl⟩; exact reluUniformError_nonneg _

/-- Any admissible polynomial list `fs` bounds `compReluMinimaxError ds` from above. -/
theorem compReluMinimaxError_le {ds : List ℕ} {fs : List ℝ[X]}
    (hfs : List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ (d : ℕ)) fs ds) :
    compReluMinimaxError ds ≤ reluUniformError (compPolyList fs) := by
  rw [compReluMinimaxError_def]
  exact csInf_le ⟨0, by rintro _ ⟨gs, -, rfl⟩; exact reluUniformError_nonneg _⟩ ⟨fs, hfs, rfl⟩

/-- The unstructured minimax polynomial approximation error at total degree `ds.prod` bounds the
composite minimax error `compReluMinimaxError ds` from below. -/
theorem bestUniformError_freluIcc_le_compReluMinimaxError (ds : List ℕ) :
    Polynomial.bestUniformError (-1) 1 ds.prod freluIcc ≤ compReluMinimaxError ds := by
  rw [compReluMinimaxError_def]
  refine le_csInf ⟨_, ds.map (fun _ ↦ (0 : ℝ[X])), List.forall₂_iff_get.mpr
    ⟨by simp, fun i _ _ ↦ by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact zero_mem _⟩, rfl⟩ ?_
  rintro _ ⟨fs, hfs, rfl⟩
  exact bestUniformError_freluIcc_le_reluUniformError (compPolyList_mem_degreeLE hfs)

/-- Stage II minimax refinement loss objective
$\ell(f_T, \dots, f_1) = \max_{x \in [-1, 1]} |\frac{1}{2} x (1 + f_T \circ \dots \circ f_1(x)) -
\mathrm{f}_{\mathrm{ReLU}}(x)|$. -/
noncomputable def compReluLoss (fs : List ℝ[X]) : ℝ :=
  reluUniformError (signToReluFilter (compPolyList fs))

/-- Definitional unfolding of `compReluLoss`. -/
theorem compReluLoss_def (fs : List ℝ[X]) :
    compReluLoss fs = reluUniformError (signToReluFilter (compPolyList fs)) := by rfl

/-- `compReluLoss fs` is nonnegative. -/
theorem compReluLoss_nonneg (fs : List ℝ[X]) : 0 ≤ compReluLoss fs := reluUniformError_nonneg _

/-- Pointwise ReLU error bound on `[-1, 1]` for `signToReluFilter (compPolyList fs)`. -/
theorem abs_eval_signToReluFilter_compPolyList_sub_frelu_le (fs : List ℝ[X]) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(signToReluFilter (compPolyList fs)).eval x - frelu x| ≤ compReluLoss fs := by
  rw [compReluLoss_def]; exact abs_eval_sub_frelu_le_reluUniformError _ hx

/-- Characterization of `compReluLoss fs ≤ δ` (`0 ≤ δ`) via pointwise bounds on `[-1, 1]`. -/
theorem compReluLoss_le_iff (fs : List ℝ[X]) {δ : ℝ} (hδ : 0 ≤ δ) :
    compReluLoss fs ≤ δ ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(signToReluFilter (compPolyList fs)).eval x - frelu x| ≤ δ := by
  rw [compReluLoss_def]; exact reluUniformError_le_iff _ hδ

/-- Discretized finite-grid ReLU approximation error
$e_{\mathrm{float}}(f) = \max_i |f(S_i) - \mathrm{f}_{\mathrm{ReLU}}(S_i)|$ over `S : ι → ℝ`. -/
noncomputable def gridUniformError {ι : Type*} [Fintype ι] (S : ι → ℝ) (f : ℝ[X]) : ℝ := by
  classical
  exact if h : Nonempty ι then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) fun i ↦ |f.eval (S i) - frelu (S i)|
  else 0

/-- Definitional unfolding of `gridUniformError`. -/
theorem gridUniformError_def {ι : Type*} [Fintype ι] (S : ι → ℝ) (f : ℝ[X]) :
    let _ := Classical.propDecidable (Nonempty ι)
    gridUniformError S f = if h : Nonempty ι then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) fun i ↦ |f.eval (S i) - frelu (S i)|
    else 0 := by rfl

/-- On a nonempty finite index type, `gridUniformError` equals `Finset.univ.sup'`. -/
theorem gridUniformError_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → ℝ) (f : ℝ[X]) :
    gridUniformError S f =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f.eval (S i) - frelu (S i)| := by
  classical rw [gridUniformError_def]; split_ifs; rfl

/-- On an empty index type, `gridUniformError` equals `0`. -/
@[simp] theorem gridUniformError_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (S : ι → ℝ) (f : ℝ[X]) : gridUniformError S f = 0 := by
  classical rw [gridUniformError_def]; split_ifs with h
  · exact absurd h (not_nonempty_iff.mpr inferInstance)
  · rfl

/-- `gridUniformError` is nonnegative. -/
theorem gridUniformError_nonneg {ι : Type*} [Fintype ι] (S : ι → ℝ) (f : ℝ[X]) :
    0 ≤ gridUniformError S f := by
  by_cases h : Nonempty ι
  · have _ : Nonempty ι := h; obtain ⟨i₀⟩ := h; rw [gridUniformError_eq_sup']
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |f.eval (S i) - frelu (S i)|) (Finset.mem_univ i₀))
  · have _ : IsEmpty ι := not_nonempty_iff.mp h; rw [gridUniformError_of_isEmpty]

/-- Every sample residual `|f.eval (S i) - frelu (S i)|` is bounded by `gridUniformError S f`. -/
theorem abs_eval_sub_frelu_le_gridUniformError {ι : Type*} [Fintype ι]
    (S : ι → ℝ) (f : ℝ[X]) (i : ι) : |f.eval (S i) - frelu (S i)| ≤ gridUniformError S f := by
  have _ : Nonempty ι := ⟨i⟩; rw [gridUniformError_eq_sup']
  exact Finset.le_sup' (fun j ↦ |f.eval (S j) - frelu (S j)|) (Finset.mem_univ i)

/-- Characterization of `gridUniformError S f ≤ δ` (`0 ≤ δ`) via sample-point bounds. -/
theorem gridUniformError_le_iff {ι : Type*} [Fintype ι] {S : ι → ℝ} {f : ℝ[X]} {δ : ℝ}
    (hδ : 0 ≤ δ) : gridUniformError S f ≤ δ ↔ ∀ i : ι, |f.eval (S i) - frelu (S i)| ≤ δ := by
  refine ⟨fun h i ↦ (abs_eval_sub_frelu_le_gridUniformError S f i).trans h, fun h ↦ ?_⟩
  by_cases hne : Nonempty ι
  · have _ : Nonempty ι := hne; rw [gridUniformError_eq_sup']
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne; rwa [gridUniformError_of_isEmpty]

/-- For any finite grid `S : ι → ℝ` contained in `[-1, 1]`, `gridUniformError S f` is bounded above
by the continuous uniform error `reluUniformError f`. -/
theorem gridUniformError_le_reluUniformError {ι : Type*} [Fintype ι] {S : ι → ℝ}
    (hS : ∀ i : ι, S i ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ[X]) :
    gridUniformError S f ≤ reluUniformError f :=
  (gridUniformError_le_iff (reluUniformError_nonneg f)).mpr
    fun i ↦ abs_eval_sub_frelu_le_reluUniformError f (hS i)

end StageTwoReluFilter

/-! ### 2. Explicit Single- and Half-Precision Odd Quintic Composite Filters -/

section ExplicitQuinticFilters

/-- Odd quintic polynomial $c_1 x + c_3 x^3 + c_5 x^5 \in \mathbb{R}_5^{\mathrm{odd}}[x]$. -/
noncomputable def oddDegFive (c₁ c₃ c₅ : ℝ) : ℝ[X] :=
  Polynomial.C c₁ * Polynomial.X + Polynomial.C c₃ * Polynomial.X ^ 3 +
    Polynomial.C c₅ * Polynomial.X ^ 5

/-- Definitional unfolding of `oddDegFive`. -/
theorem oddDegFive_def (c₁ c₃ c₅ : ℝ) :
    oddDegFive c₁ c₃ c₅ = Polynomial.C c₁ * Polynomial.X + Polynomial.C c₃ * Polynomial.X ^ 3 +
      Polynomial.C c₅ * Polynomial.X ^ 5 := by rfl

/-- Pointwise evaluation of `oddDegFive`. -/
@[simp, grind =] theorem eval_oddDegFive (c₁ c₃ c₅ x : ℝ) :
    (oddDegFive c₁ c₃ c₅).eval x = c₁ * x + c₃ * x ^ 3 + c₅ * x ^ 5 := by
  simp [oddDegFive_def]

/-- `oddDegFive c₁ c₃ c₅` vanishes at `0`. -/
theorem eval_zero_oddDegFive (c₁ c₃ c₅ : ℝ) : (oddDegFive c₁ c₃ c₅).eval 0 = 0 := by simp

/-- Oddness of `oddDegFive` under scalar negation. -/
theorem eval_neg_oddDegFive (c₁ c₃ c₅ x : ℝ) :
    (oddDegFive c₁ c₃ c₅).eval (-x) = -(oddDegFive c₁ c₃ c₅).eval x := by
  simp only [eval_oddDegFive]; ring

/-- `oddDegFive c₁ c₃ c₅` satisfies `Polynomial.IsOdd`. -/
theorem isOdd_oddDegFive (c₁ c₃ c₅ : ℝ) : (oddDegFive c₁ c₃ c₅).IsOdd := by
  rw [Polynomial.isOdd_iff_comp_neg_X, oddDegFive_def]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp]
  ring

/-- Scaling an odd quintic polynomial by `Polynomial.C d` scales all three coefficients by `d`. -/
theorem C_mul_oddDegFive (d c₁ c₃ c₅ : ℝ) :
    Polynomial.C d * oddDegFive c₁ c₃ c₅ = oddDegFive (d * c₁) (d * c₃) (d * c₅) := by
  simp only [oddDegFive_def, map_mul]; ring

/-- Every `oddDegFive c₁ c₃ c₅` has degree at most `5`. -/
theorem oddDegFive_mem_degreeLE (c₁ c₃ c₅ : ℝ) :
    oddDegFive c₁ c₃ c₅ ∈ Polynomial.degreeLE ℝ (5 : ℕ) := by
  rw [oddDegFive_def]
  have h1 : Polynomial.C c₁ * Polynomial.X ∈ Polynomial.degreeLE ℝ (5 : ℕ) := by
    rw [Polynomial.C_mul']
    exact Submodule.smul_mem _ _
      (Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_le.trans (by norm_num)))
  have h3 : Polynomial.C c₃ * Polynomial.X ^ 3 ∈ Polynomial.degreeLE ℝ (5 : ℕ) := by
    rw [Polynomial.C_mul']
    exact Submodule.smul_mem _ _
      (Polynomial.mem_degreeLE.mpr ((Polynomial.degree_X_pow_le 3).trans (by norm_num)))
  have h5 : Polynomial.C c₅ * Polynomial.X ^ 5 ∈ Polynomial.degreeLE ℝ (5 : ℕ) := by
    rw [Polynomial.C_mul']
    exact Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_pow_le 5))
  exact add_mem (add_mem h1 h3) h5

/-- Maps coefficient triples `(c₁, c₃, c₅)` to odd quintic polynomials `[f_1, ..., f_T]`. -/
noncomputable def oddDegFiveList (cs : List (ℝ × ℝ × ℝ)) : List ℝ[X] :=
  cs.map fun ⟨c₁, c₃, c₅⟩ ↦ oddDegFive c₁ c₃ c₅

/-- Definitional unfolding of `oddDegFiveList`. -/
theorem oddDegFiveList_def (cs : List (ℝ × ℝ × ℝ)) :
    oddDegFiveList cs = cs.map fun ⟨c₁, c₃, c₅⟩ ↦ oddDegFive c₁ c₃ c₅ := by rfl

/-- Length preservation for `oddDegFiveList`. -/
@[simp] theorem length_oddDegFiveList (cs : List (ℝ × ℝ × ℝ)) :
    (oddDegFiveList cs).length = cs.length := by rw [oddDegFiveList_def, List.length_map]

/-- Empty coefficient list maps to empty filter list. -/
@[simp] theorem oddDegFiveList_nil : oddDegFiveList [] = [] := by rfl

/-- Cons step for `oddDegFiveList`. -/
@[simp] theorem oddDegFiveList_cons (c : ℝ × ℝ × ℝ) (cs : List (ℝ × ℝ × ℝ)) :
    oddDegFiveList (c :: cs) = oddDegFive c.1 c.2.1 c.2.2 :: oddDegFiveList cs := by rfl

/-- Every composite polynomial built from `oddDegFiveList cs` is odd. -/
theorem isOdd_compPolyList_oddDegFiveList (cs : List (ℝ × ℝ × ℝ)) :
    (compPolyList (oddDegFiveList cs)).IsOdd := by
  refine compPolyList_isOdd fun f hf ↦ ?_
  rw [oddDegFiveList_def, List.mem_map] at hf
  obtain ⟨⟨c₁, c₃, c₅⟩, -, rfl⟩ := hf; exact isOdd_oddDegFive c₁ c₃ c₅

/-- Scalar oddness of `compPolyList (oddDegFiveList cs)`. -/
theorem eval_neg_compPolyList_oddDegFiveList (cs : List (ℝ × ℝ × ℝ)) (x : ℝ) :
    (compPolyList (oddDegFiveList cs)).eval (-x) =
      -(compPolyList (oddDegFiveList cs)).eval x :=
  (isOdd_compPolyList_oddDegFiveList cs).eval_neg x

/-- `compPolyList (oddDegFiveList cs)` vanishes at `0`. -/
@[simp] theorem eval_zero_compPolyList_oddDegFiveList (cs : List (ℝ × ℝ × ℝ)) :
    (compPolyList (oddDegFiveList cs)).eval 0 = 0 :=
  (isOdd_compPolyList_oddDegFiveList cs).eval_zero

/-- The composition of `T = cs.length` odd quintics has degree at most `5 ^ cs.length`. -/
theorem compPolyList_oddDegFiveList_mem_degreeLE (cs : List (ℝ × ℝ × ℝ)) :
    compPolyList (oddDegFiveList cs) ∈ Polynomial.degreeLE ℝ ((5 ^ cs.length : ℕ)) := by
  have hall : List.Forall₂ (fun f d ↦ f ∈ Polynomial.degreeLE ℝ (d : ℕ))
      (oddDegFiveList cs) (List.replicate cs.length 5) := by
    induction cs with
    | nil => simp
    | cons c cs ih => exact List.Forall₂.cons (oddDegFive_mem_degreeLE _ _ _) ih
  simpa only [List.prod_replicate] using compPolyList_mem_degreeLE hall

/-- The Stage II ReLU filter built from `oddDegFiveList cs` has degree `≤ 5 ^ cs.length + 1`. -/
theorem signToReluFilter_compPolyList_oddDegFiveList_mem_degreeLE (cs : List (ℝ × ℝ × ℝ)) :
    signToReluFilter (compPolyList (oddDegFiveList cs)) ∈
      Polynomial.degreeLE ℝ ((5 ^ cs.length + 1 : ℕ)) :=
  signToReluFilter_mem_degreeLE (compPolyList_oddDegFiveList_mem_degreeLE cs)

/-- Stage I single-precision (`T = 10`, `ε = 10⁻³`) sequential Remez odd quintic coefficients. -/
noncomputable def stageOneSingleCoeffs : List (ℝ × ℝ × ℝ) :=
  [(8.5098853026, -25.2643041908, 18.7535678997), (4.2495734789, -3.1549764881, 0.5858847825),
   (4.2251221908, -3.1380444351, 0.5839534551), (4.1248386870, -3.0683324528, 0.5760029536),
   (3.7580103358, -2.8092738924, 0.5464842066), (2.8561775413, -2.1340562332, 0.4701107692),
   (2.0206004158, -1.4037211505, 0.3906738969), (1.8758751005, -1.2509719905, 0.3750972123),
   (1.8750000000, -1.2500000000, 0.3750000000), (1.8750000000, -1.2500000000, 0.3750000000)]

/-- Stage II gradient-refined single-precision (`T = 10`, `31` GEMMs) odd quintic coefficients. -/
noncomputable def stageTwoSingleCoeffs : List (ℝ × ℝ × ℝ) :=
  [(8.3119043343, -23.0739115930, 16.4664144722), (4.1439360087, -2.9176674704, 0.5246212487),
   (4.0257813209, -2.9025002398, 0.5334261214), (3.5118574347, -2.5740236523, 0.5050097282),
   (2.4398158400, -1.7586675341, 0.4191290613), (1.9779835097, -1.3337358510, 0.3772169049),
   (1.9559726949, -1.3091355170, 0.3746734515), (1.9282822454, -1.2823649693, 0.3704626545),
   (1.9220135179, -1.2812524618, 0.3707011753), (1.8942192942, -1.2613293407, 0.3676616051)]

/-- Stage I half-precision (`T = 7`, `ε = 10⁻³`) sequential Remez odd quintic coefficients. -/
noncomputable def stageOneHalfCoeffs : List (ℝ × ℝ × ℝ) :=
  [(8.4703288038, -25.1080747067, 18.6292755991), (4.1828341833, -3.1087011099, 0.5806066814),
   (3.9618572790, -2.9540637464, 0.5629761180), (3.2865862170, -2.4647201345, 0.5073576939),
   (2.2737499945, -1.6446603679, 0.4161909275), (1.8887161973, -1.2651572253, 0.3765189256),
   (1.8750008858, -1.2500009843, 0.3750000984)]

/-- Stage II gradient-refined half-precision (`T = 7`, `22` GEMMs) odd quintic coefficients. -/
noncomputable def stageTwoHalfCoeffs : List (ℝ × ℝ × ℝ) :=
  [(8.2885332412, -22.5927099246, 15.8201383114), (4.1666196466, -2.9679004036, 0.5307623217),
   (4.0611848147, -2.9698947955, 0.5492133813), (3.6678301399, -2.7561018955, 0.5421513305),
   (2.7632556383, -2.0607754898, 0.4695405857), (2.0527445797, -1.4345145882, 0.4070669182),
   (1.8804816691, -1.2583997294, 0.3779501813)]

/-- Stage I single-precision polynomial filter list `[f_1^⋆, ..., f_{10}^⋆]`. -/
noncomputable def stageOneSingleFilters : List ℝ[X] := oddDegFiveList stageOneSingleCoeffs

/-- Stage II refined single-precision filter list `[\tilde{f}_1^⋆, ..., \tilde{f}_{10}^⋆]`. -/
noncomputable def stageTwoSingleFilters : List ℝ[X] := oddDegFiveList stageTwoSingleCoeffs

/-- Stage I half-precision polynomial filter list `[f_1^⋆, ..., f_7^⋆]`. -/
noncomputable def stageOneHalfFilters : List ℝ[X] := oddDegFiveList stageOneHalfCoeffs

/-- Stage II refined half-precision filter list `[\tilde{f}_1^⋆, ..., \tilde{f}_7^⋆]`. -/
noncomputable def stageTwoHalfFilters : List ℝ[X] := oddDegFiveList stageTwoHalfCoeffs

/-- Definitional unfolding of `stageOneSingleFilters`. -/
theorem stageOneSingleFilters_def :
    stageOneSingleFilters = oddDegFiveList stageOneSingleCoeffs := by rfl

/-- Definitional unfolding of `stageTwoSingleFilters`. -/
theorem stageTwoSingleFilters_def :
    stageTwoSingleFilters = oddDegFiveList stageTwoSingleCoeffs := by rfl

/-- Definitional unfolding of `stageOneHalfFilters`. -/
theorem stageOneHalfFilters_def :
    stageOneHalfFilters = oddDegFiveList stageOneHalfCoeffs := by rfl

/-- Definitional unfolding of `stageTwoHalfFilters`. -/
theorem stageTwoHalfFilters_def :
    stageTwoHalfFilters = oddDegFiveList stageTwoHalfCoeffs := by rfl

@[simp] theorem length_stageOneSingleCoeffs : stageOneSingleCoeffs.length = 10 := by rfl
@[simp] theorem length_stageTwoSingleCoeffs : stageTwoSingleCoeffs.length = 10 := by rfl
@[simp] theorem length_stageOneHalfCoeffs : stageOneHalfCoeffs.length = 7 := by rfl
@[simp] theorem length_stageTwoHalfCoeffs : stageTwoHalfCoeffs.length = 7 := by rfl
@[simp] theorem length_stageOneSingleFilters : stageOneSingleFilters.length = 10 := by rfl
@[simp] theorem length_stageTwoSingleFilters : stageTwoSingleFilters.length = 10 := by rfl
@[simp] theorem length_stageOneHalfFilters : stageOneHalfFilters.length = 7 := by rfl
@[simp] theorem length_stageTwoHalfFilters : stageTwoHalfFilters.length = 7 := by rfl

/-- Single-precision damping schedule: `1 / 1.001` on iterations `1..8`, `1` on `9..10`. -/
noncomputable def singlePrecisionDamping : List ℝ := List.replicate 8 (1 / 1.001 : ℝ) ++ [1, 1]

/-- Half-precision damping schedule: `1 / 1.01` after every iteration (`1..7`). -/
noncomputable def halfPrecisionDamping : List ℝ := List.replicate 7 (1 / 1.01 : ℝ)

/-- Definitional unfolding of `singlePrecisionDamping`. -/
theorem singlePrecisionDamping_def :
    singlePrecisionDamping = List.replicate 8 (1 / 1.001 : ℝ) ++ [1, 1] := by rfl

/-- Definitional unfolding of `halfPrecisionDamping`. -/
theorem halfPrecisionDamping_def :
    halfPrecisionDamping = List.replicate 7 (1 / 1.01 : ℝ) := by rfl

@[simp] theorem length_singlePrecisionDamping : singlePrecisionDamping.length = 10 := by rfl
@[simp] theorem length_halfPrecisionDamping : halfPrecisionDamping.length = 7 := by rfl

end ExplicitQuinticFilters

/-! ### 3. Paterson–Stockmeyer `3T + 1`-GEMM Matrix Evaluation and Damped Iteration -/

section GemmEvaluation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Paterson–Stockmeyer `3`-GEMM matrix evaluation of an odd quintic polynomial
`c₁ Y + c₃ Y³ + c₅ Y⁵ = Y * (c₁ I + c₃ Y² + c₅ (Y²)²)`. -/
def evalOddDegFive (c₁ c₃ c₅ : ℝ) (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  let Y₂ := Y * Y; let Y₄ := Y₂ * Y₂; Y * (c₁ • (1 : Matrix n n ℝ) + c₃ • Y₂ + c₅ • Y₄)

/-- Definitional unfolding of `evalOddDegFive`. -/
theorem evalOddDegFive_def (c₁ c₃ c₅ : ℝ) (Y : Matrix n n ℝ) : evalOddDegFive c₁ c₃ c₅ Y =
    Y * (c₁ • (1 : Matrix n n ℝ) + c₃ • (Y * Y) + c₅ • ((Y * Y) * (Y * Y))) := by rfl

/-- `evalOddDegFive` agrees identically with `Polynomial.aeval Y (oddDegFive c₁ c₃ c₅)`. -/
theorem evalOddDegFive_eq_aeval (c₁ c₃ c₅ : ℝ) (Y : Matrix n n ℝ) :
    evalOddDegFive c₁ c₃ c₅ Y = Polynomial.aeval Y (oddDegFive c₁ c₃ c₅) := by
  rw [evalOddDegFive_def, oddDegFive_def]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, Matrix.mul_one, smul_mul_assoc,
    Matrix.one_mul]
  have h3 : Y * (Y * Y) = Y ^ 3 := by simp [pow_succ, pow_zero, Matrix.mul_assoc]
  have h5 : Y * ((Y * Y) * (Y * Y)) = Y ^ 5 := by simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [h3, h5]

/-- Scaling the output of `evalOddDegFive` by `d` fuses into scaling `(c₁, c₃, c₅)`. -/
theorem smul_evalOddDegFive (d c₁ c₃ c₅ : ℝ) (Y : Matrix n n ℝ) :
    d • evalOddDegFive c₁ c₃ c₅ Y = evalOddDegFive (d * c₁) (d * c₃) (d * c₅) Y := by
  rw [evalOddDegFive_eq_aeval, evalOddDegFive_eq_aeval, ← C_mul_oddDegFive,
    map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

/-- Composite `3T + 1`-GEMM matrix ReLU filter evaluation (`31` GEMMs for `T = 10`, `22` GEMMs for
`T = 7`), folding `evalOddDegFive` over `cs` and finishing with `(1 / 2) • (X₀ * (1 + X_T))`. -/
noncomputable def evalCompositeOddDegFive (cs : List (ℝ × ℝ × ℝ)) (X₀ : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (1 / 2 : ℝ) • (X₀ * (1 + cs.foldl (fun Y ⟨c₁, c₃, c₅⟩ ↦ evalOddDegFive c₁ c₃ c₅ Y) X₀))

/-- Definitional unfolding of `evalCompositeOddDegFive`. -/
theorem evalCompositeOddDegFive_def (cs : List (ℝ × ℝ × ℝ)) (X₀ : Matrix n n ℝ) :
    evalCompositeOddDegFive cs X₀ =
      (1 / 2 : ℝ) • (X₀ * (1 + cs.foldl (fun Y ⟨c₁, c₃, c₅⟩ ↦ evalOddDegFive c₁ c₃ c₅ Y) X₀)) :=
  by rfl

private lemma foldl_evalOddDegFive_eq_foldl_aeval (cs : List (ℝ × ℝ × ℝ)) (Y : Matrix n n ℝ) :
    cs.foldl (fun Z ⟨c₁, c₃, c₅⟩ ↦ evalOddDegFive c₁ c₃ c₅ Z) Y =
      (oddDegFiveList cs).foldl (fun Z f ↦ Polynomial.aeval Z f) Y := by
  induction cs generalizing Y with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨c₁, c₃, c₅⟩; simp only [List.foldl_cons, oddDegFiveList_cons]
    exact ih (evalOddDegFive c₁ c₃ c₅ Y) ▸ by rw [evalOddDegFive_eq_aeval]

/-- `evalCompositeOddDegFive cs X₀` computes
`Polynomial.aeval X₀ (signToReluFilter (compPolyList (oddDegFiveList cs)))`. -/
theorem evalCompositeOddDegFive_eq_aeval (cs : List (ℝ × ℝ × ℝ)) (X₀ : Matrix n n ℝ) :
    evalCompositeOddDegFive cs X₀ =
      Polynomial.aeval X₀ (signToReluFilter (compPolyList (oddDegFiveList cs))) := by
  rw [evalCompositeOddDegFive_def, aeval_signToReluFilter_compPolyList,
    foldl_evalOddDegFive_eq_foldl_aeval]

/-- Damped composite `3T + 1`-GEMM matrix evaluation multiplying the `t`-th iterate by `d_t`. -/
noncomputable def evalCompositeOddDegFiveDamped (ds : List ℝ) (cs : List (ℝ × ℝ × ℝ))
    (X₀ : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (X₀ * (1 +
    (cs.zip ds).foldl (fun Y ⟨⟨c₁, c₃, c₅⟩, d⟩ ↦ d • evalOddDegFive c₁ c₃ c₅ Y) X₀))

/-- Definitional unfolding of `evalCompositeOddDegFiveDamped`. -/
theorem evalCompositeOddDegFiveDamped_def (ds : List ℝ) (cs : List (ℝ × ℝ × ℝ))
    (X₀ : Matrix n n ℝ) :
    evalCompositeOddDegFiveDamped ds cs X₀ = (1 / 2 : ℝ) • (X₀ * (1 +
      (cs.zip ds).foldl (fun Y ⟨⟨c₁, c₃, c₅⟩, d⟩ ↦ d • evalOddDegFive c₁ c₃ c₅ Y) X₀)) := by
  rfl

private lemma foldl_damped_eq_zipWith (ds : List ℝ) (cs : List (ℝ × ℝ × ℝ)) (Y : Matrix n n ℝ) :
    (cs.zip ds).foldl (fun Z ⟨⟨c₁, c₃, c₅⟩, d⟩ ↦ d • evalOddDegFive c₁ c₃ c₅ Z) Y =
      (List.zipWith (fun ⟨c₁, c₃, c₅⟩ d ↦ (d * c₁, d * c₃, d * c₅)) cs ds).foldl
        (fun Z ⟨c₁, c₃, c₅⟩ ↦ evalOddDegFive c₁ c₃ c₅ Z) Y := by
  induction cs generalizing ds Y with
  | nil => simp
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      rcases c with ⟨c₁, c₃, c₅⟩
      simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.foldl_cons]
      rw [smul_evalOddDegFive]; exact ih ds _

/-- Damped composite evaluation fuses into `evalCompositeOddDegFive` with rescaled quintic
coefficients `(d_t * c₁, d_t * c₃, d_t * c₅)` at zero extra GEMM cost. -/
theorem evalCompositeOddDegFiveDamped_eq_rescaled (ds : List ℝ) (cs : List (ℝ × ℝ × ℝ))
    (X₀ : Matrix n n ℝ) :
    evalCompositeOddDegFiveDamped ds cs X₀ = evalCompositeOddDegFive
      (List.zipWith (fun ⟨c₁, c₃, c₅⟩ d ↦ (d * c₁, d * c₃, d * c₅)) cs ds) X₀ := by
  rw [evalCompositeOddDegFiveDamped_def, evalCompositeOddDegFive_def, foldl_damped_eq_zipWith]

private lemma oddDegFiveList_zipWith_eq (cs : List (ℝ × ℝ × ℝ)) (ds : List ℝ) :
    oddDegFiveList (List.zipWith (fun ⟨c₁, c₃, c₅⟩ d ↦ (d * c₁, d * c₃, d * c₅)) cs ds) =
      List.zipWith (fun f d ↦ Polynomial.C d * f) (oddDegFiveList cs) ds := by
  induction cs generalizing ds with
  | nil => simp
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      rcases c with ⟨c₁, c₃, c₅⟩
      simp only [List.zipWith_cons_cons, oddDegFiveList_cons, C_mul_oddDegFive]; rw [ih]

/-- Exact polynomial functional-calculus characterization of `evalCompositeOddDegFiveDamped`
via `compPolyList` of the damped component polynomials `C d_t * f_t`. -/
theorem evalCompositeOddDegFiveDamped_eq_aeval (ds : List ℝ) (cs : List (ℝ × ℝ × ℝ))
    (X₀ : Matrix n n ℝ) : evalCompositeOddDegFiveDamped ds cs X₀ =
      Polynomial.aeval X₀ (signToReluFilter (compPolyList
        (List.zipWith (fun f d ↦ Polynomial.C d * f) (oddDegFiveList cs) ds))) := by
  rw [evalCompositeOddDegFiveDamped_eq_rescaled, evalCompositeOddDegFive_eq_aeval,
    oddDegFiveList_zipWith_eq]

/-- Total GEMM count `3 * T + 1` of Paterson–Stockmeyer `T`-stage odd quintic evaluation (`3` GEMMs
per quintic stage plus `1` final `X₀ * (1 + X_T)` multiplication). -/
def gemmCountOddDegFive (T : ℕ) : ℕ := 3 * T + 1

/-- Definitional unfolding of `gemmCountOddDegFive`. -/
theorem gemmCountOddDegFive_def (T : ℕ) : gemmCountOddDegFive T = 3 * T + 1 := by rfl

/-- Concrete structural, parity, degree, fixed-point, and GEMM-count witness for the explicit
single- and half-precision composite polynomial filter tables. -/
theorem explicitCompositeFilters_witness :
    (compPolyList stageTwoSingleFilters).eval (-1 / 2) =
        -(compPolyList stageTwoSingleFilters).eval (1 / 2) ∧
      |(signToReluFilter (compPolyList stageTwoHalfFilters)).eval (-1 / 2) - frelu (-1 / 2)| =
        |(signToReluFilter (compPolyList stageTwoHalfFilters)).eval (1 / 2) - frelu (1 / 2)| ∧
      signToReluFilter (compPolyList stageTwoSingleFilters) ∈
        Polynomial.degreeLE ℝ ((5 ^ 10 + 1 : ℕ)) ∧
      signToReluFilter (compPolyList stageTwoHalfFilters) ∈
        Polynomial.degreeLE ℝ ((5 ^ 7 + 1 : ℕ)) ∧
      (oddDegFive 1.8750000000 (-1.2500000000) 0.3750000000).eval 1 = 1 ∧
      (oddDegFive 1.8750000000 (-1.2500000000) 0.3750000000).eval (-1) = -1 ∧
      gemmCountOddDegFive stageTwoSingleCoeffs.length = 31 ∧
      gemmCountOddDegFive stageTwoHalfCoeffs.length = 22 := by
  have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hneg, stageTwoSingleFilters_def]
    exact eval_neg_compPolyList_oddDegFiveList stageTwoSingleCoeffs (1 / 2)
  · rw [hneg, stageTwoHalfFilters_def, eval_neg_signToReluFilter_sub_frelu_of_odd
      (isOdd_compPolyList_oddDegFiveList stageTwoHalfCoeffs)]
  · simpa only [stageTwoSingleFilters_def, length_stageTwoSingleCoeffs] using
      signToReluFilter_compPolyList_oddDegFiveList_mem_degreeLE stageTwoSingleCoeffs
  · simpa only [stageTwoHalfFilters_def, length_stageTwoHalfCoeffs] using
      signToReluFilter_compPolyList_oddDegFiveList_mem_degreeLE stageTwoHalfCoeffs
  · rw [eval_oddDegFive]; norm_num
  · rw [eval_oddDegFive]; norm_num
  · rw [length_stageTwoSingleCoeffs, gemmCountOddDegFive_def]
  · rw [length_stageTwoHalfCoeffs, gemmCountOddDegFive_def]

end GemmEvaluation

end Papers.arxiv_2507_09165
