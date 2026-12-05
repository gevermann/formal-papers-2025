module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.Algorithms

import Mathlib.Analysis.PSeries

/-!
# Nonsmooth Fractional Subgradient Splitting: Subgradient Supremum and Single-Step Descent

Supremum squared subgradient norm, pointwise single-step descent prior to taking a supremum,
incomparability of FSSM iterate objective values with the fixed-point optimum, and the initial-range
counterexample for Section 3.1 of *Subgradient Splitting Methods for Nonsmooth Fractional
Programming with Fixed-Point Constraints* (`arXiv:2509.01151`,
`PN_FSSM_submitted.tex`):

1. **Supremum squared subgradient norm**: `fssmGradSqSup` with nonnegativity, `BddAbove`-guarded
   pointwise upper bound, and finite-dimensional boundedness (`bddAbove_range_fssmGradSq`,
   `IsFSSMSeq.bddAbove_range_fssmGradSq`) under a uniform positive denominator lower bound
   $g \ge m_g > 0$ on $\mathrm{im}(T)$ (without requiring $x_0 \in \mathrm{im}(T)$, since
   $g(x_0) > 0$ by Algorithm 1 and $x_{n+1} \in \mathrm{im}(T)$).
2. **Pointwise single-step FSSM inequality**: `norm_fssm_succ_sub_sq_le` proving the exact
   single-step descent estimate with $\|df_n + \theta_n dh_n\|^2 \eta_n^2$ prior to taking a
   supremum over $n$.
3. **Iterate-optimum incomparability**: `exists_isFSSMSeq_fractionalRatio_lt_fractionalOptVal`
   witnessing an FSSM trajectory whose iterates in $\mathrm{im}(T) \setminus \mathrm{Fix}(T)$
   attain strictly smaller fractional ratio than `fractionalOptVal`.
4. **Initial-range sharpness counterexample**:
   `exists_isFSSMSeq_not_mem_range_init_lemma5_counterexample` showing that the single-step descent
   inequality can fail at $n = 0$ when $x_0 \notin \mathrm{im}(T)$ has $g(x_0) > 0$ and
   $f(x_0) < 0$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **Supremum squared subgradient norm**: `fssmGradSqSup`, `fssmGradSqSup_def`,
  `fssmGradSqSup_nonneg`, `norm_add_fractionalRatio_smul_sq_le_fssmGradSqSup`,
  `bddAbove_range_fssmGradSq`, `IsFSSMSeq.bddAbove_range_fssmGradSq`.
- **Pointwise single-step inequality**: `norm_fssm_succ_sub_sq_le`.
- **Incomparability witness**: `exists_isFSSMSeq_fractionalRatio_lt_fractionalOptVal`.
- **Initial-range counterexample**: `exists_isFSSMSeq_not_mem_range_init_lemma5_counterexample`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 1, Problem (P) (`\label{main-FP}`, lines 176–192) and Section 3.1, Algorithm 1
  (`\label{main-algor}`, lines 379–402): `IsFSSMSeq.bddAbove_range_fssmGradSq`,
  `exists_isFSSMSeq_not_mem_range_init_lemma5_counterexample`.
- Section 3.1, Remark (`\label{main-algor}`, lines 413–421):
  `exists_isFSSMSeq_fractionalRatio_lt_fractionalOptVal`.
- Section 3.1, single-step descent (`\label{lm-1-bdd}`, lines 436–464): `fssmGradSqSup`,
  `norm_add_fractionalRatio_smul_sq_le_fssmGradSqSup`, `bddAbove_range_fssmGradSq`,
  `norm_fssm_succ_sub_sq_le`, `exists_isFSSMSeq_not_mem_range_init_lemma5_counterexample`.

## Formalization notes

- **Statement discrepancy on initial iterate range membership in Lemma 5 at $n = 0$
  (`\label{main-algor}`, line 382; `\label{lm-1-bdd}`, lines 456–459)**: Algorithm 1 allows
  $x^1 \in \mathbb{R}^k$ with $g(x^1) > 0$, whereas `(A2)` assumes $f \ge 0$ on $\mathrm{im}(T)$.
  When $x^1 \notin \mathrm{im}(T)$ satisfies $f(x^1) < 0$, $\theta_1 < 0$ reverses the sign of
  $-2 \eta_1 \theta_1 \langle x^1 - z, h'(x^1) \rangle$, so the single-step bound of Lemma 5 can
  fail at $n = 0$ (`exists_isFSSMSeq_not_mem_range_init_lemma5_counterexample`), while holding
  unconditionally for all successor steps $n + 1$ (since $x_{n+1} \in \mathrm{im}(T)$) and at
  $n = 0$ whenever $x_0 \in \mathrm{im}(T)$ (or $f(x_0) \ge 0$). Downstream objective-rate and
  subsequential-convergence theorems in Section 3.1 hold without $x_0 \in \mathrm{im}(T)$.
-/

@[expose] public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Supremum Squared Subgradient Norm `fssmGradSqSup` -/

section GradSqSup
variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Supremum $B = \sup_{n \in \mathbb{N}} \|df_n + (f(x_n)/g(x_n)) \cdot dh_n\|^2$ of the squared
combined subgradient norms along sequences $x, df, dh : \mathbb{N} \to H$. -/
noncomputable def fssmGradSqSup (f g : H → ℝ) (x df dh : ℕ → H) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2)

theorem fssmGradSqSup_def (f g : H → ℝ) (x df dh : ℕ → H) :
    fssmGradSqSup f g x df dh =
      sSup (Set.range fun n : ℕ ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2) := rfl

/-- Nonnegativity $0 \le \mathrm{fssmGradSqSup}(f, g, x, df, dh)$. -/
theorem fssmGradSqSup_nonneg (f g : H → ℝ) (x df dh : ℕ → H) :
    0 ≤ fssmGradSqSup f g x df dh := by
  rw [fssmGradSqSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨n, rfl⟩
  exact sq_nonneg _

/-- Pointwise upper bound
$\|df_n + (f(x_n)/g(x_n)) \cdot dh_n\|^2 \le \mathrm{fssmGradSqSup}(f, g, x, df, dh)$ when the
range of squared combined subgradient norms is bounded above. -/
theorem norm_add_fractionalRatio_smul_sq_le_fssmGradSqSup {f g : H → ℝ} {x df dh : ℕ → H}
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2))
    (n : ℕ) :
    ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2 ≤ fssmGradSqSup f g x df dh :=
  le_csSup hbdd ⟨n, rfl⟩

end GradSqSup

section GradSqBddAbove
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On a finite-dimensional real inner product space, if $f$ is globally convex, $g$ is globally
concave, $x : \mathbb{N} \to H$ has bounded range with $g(x_n) \ge m_g > 0$ for all $n$, and
$df_n \in \partial f(x_n)$, $dh_n \in \partial(-g)(x_n)$, then the range of squared combined
subgradient norms $\|df_n + (f(x_n)/g(x_n)) \cdot dh_n\|^2$ is bounded above. -/
theorem bddAbove_range_fssmGradSq {f g : H → ℝ} {x df dh : ℕ → H} {mg : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hdf : ∀ n, df n ∈ hilbertSubdiff f (x n))
    (hdh : ∀ n, dh n ∈ hilbertSubdiff (-g) (x n))
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hmg : 0 < mg) (hg_lb : ∀ n, mg ≤ g (x n)) :
    BddAbove (Set.range fun n : ℕ ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2) := by
  obtain ⟨Mf, hMf⟩ := ConvexOn.exists_abs_le_of_isBounded hf hx_bdd
  obtain ⟨Rf, hRf⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hf hx_bdd
  obtain ⟨Rh, hRh⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hg.neg hx_bdd
  set Mf' : ℝ := max Mf 0
  set Rf' : ℝ := max Rf 0
  set Rh' : ℝ := max Rh 0
  refine ⟨(Rf' + (Mf' / mg) * Rh') ^ 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmem : x n ∈ Set.range x := ⟨n, rfl⟩
  have hgx_pos : 0 < g (x n) := hmg.trans_le (hg_lb n)
  have hfn : |f (x n)| ≤ Mf' := (hMf (x n) hmem).trans (le_max_left _ _)
  have hdfn : ‖df n‖ ≤ Rf' := (hRf (x n) hmem (df n) (hdf n)).trans (le_max_left _ _)
  have hdhn : ‖dh n‖ ≤ Rh' := (hRh (x n) hmem (dh n) (hdh n)).trans (le_max_left _ _)
  have hθ_abs : |fractionalRatio f g (x n)| ≤ Mf' / mg := by
    rw [fractionalRatio_apply, abs_div, abs_of_pos hgx_pos]
    calc |f (x n)| / g (x n)
        ≤ Mf' / g (x n) := div_le_div_of_nonneg_right hfn hgx_pos.le
      _ ≤ Mf' / mg := div_le_div_of_nonneg_left (le_max_right Mf 0) hmg (hg_lb n)
  have hnorm_le : ‖df n + fractionalRatio f g (x n) • dh n‖ ≤ Rf' + (Mf' / mg) * Rh' := by
    calc ‖df n + fractionalRatio f g (x n) • dh n‖
        ≤ ‖df n‖ + ‖fractionalRatio f g (x n) • dh n‖ := norm_add_le _ _
      _ = ‖df n‖ + |fractionalRatio f g (x n)| * ‖dh n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Rf' + (Mf' / mg) * Rh' :=
        add_le_add hdfn (mul_le_mul hθ_abs hdhn (norm_nonneg _) (by positivity))
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- For any bounded FSSM trajectory on a finite-dimensional real inner product space with globally
convex $f$, globally concave $g$, and uniform denominator lower bound $g(w) \ge m_g > 0$ on
$\mathrm{im}(T)$, the range of squared combined subgradient norms is bounded above. -/
theorem IsFSSMSeq.bddAbove_range_fssmGradSq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {mg : ℝ} (h : IsFSSMSeq T f g η x df dh)
    (hf : ConvexOn ℝ Set.univ f) (hg : ConcaveOn ℝ Set.univ g)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w) :
    BddAbove (Set.range fun n : ℕ ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2) := by
  refine Papers.arxiv_2509_01151.bddAbove_range_fssmGradSq hf hg h.df_mem h.dh_mem hx_bdd
    (lt_min hmg h.g_init_pos) fun n ↦ ?_
  cases n with
  | zero => exact min_le_right mg (g (x 0))
  | succ k => exact (min_le_left mg (g (x 0))).trans (hg_lb (x (k + 1)) (h.mem_range_succ k))

end GradSqBddAbove

/-! ### 2. Pointwise Single-Step FSSM Inequality -/

section SingleStepPointwise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise single-step FSSM squared-norm inequality prior to taking a supremum over subgradient
norms: if $T$ is $\rho$-strongly quasi-nonexpansive, $z \in \mathrm{Fix}(T)$,
`IsFSSMSeq T f g η x df dh`, $f(x_n)/g(x_n) \ge 0$, $g(x_n) \ne 0$, and $g(z) \ne 0$, then
$\|x_{n+1} - z\|^2 \le \|x_n - z\|^2 + 2 g(z) \eta_n (f(z)/g(z) - f(x_n)/g(x_n)) +
\|df_n + (f(x_n)/g(x_n)) \cdot dh_n\|^2 \eta_n^2 - \rho \|T(y_n) - y_n\|^2$. -/
theorem norm_fssm_succ_sub_sq_le {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {ρ : ℝ} {z : H} {n : ℕ}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (h : IsFSSMSeq T f g η x df dh)
    (hθ : 0 ≤ fractionalRatio f g (x n))
    (hgx : g (x n) ≠ 0) (hgz : g z ≠ 0) :
    ‖x (n + 1) - z‖ ^ 2 ≤
      ‖x n - z‖ ^ 2 + 2 * g z * η n * (fractionalRatio f g z - fractionalRatio f g (x n)) +
        ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2 * (η n) ^ 2 -
        ρ * ‖T (fssmAux f g (η n) (x n) (df n) (dh n)) -
          fssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 := by
  set y : H := fssmAux f g (η n) (x n) (df n) (dh n)
  set d : H := df n + fractionalRatio f g (x n) • dh n
  have hη_pos : 0 < η n := h.eta_pos n
  have hsqne := MonotoneOperator.isStronglyQuasiNonexpansive_iff.mp hT y z hz
  rw [norm_sub_rev y (T y)] at hsqne
  have hsqne' : ‖x (n + 1) - z‖ ^ 2 + ρ * ‖T y - y‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rwa [h.step n]
  have hy_sub : y - z = (x n - z) - η n • d := by
    dsimp only [y, d]
    rw [fssmAux_eq_sub_smul, sub_right_comm]
  have hexp : ‖y - z‖ ^ 2 =
      ‖x n - z‖ ^ 2 + 2 * η n * ⟪d, z - x n⟫_ℝ + ‖d‖ ^ 2 * (η n) ^ 2 := by
    rw [hy_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm d (x n - z),
      show x n - z = -(z - x n) by abel, inner_neg_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hsub := inner_add_smul_sub_le_of_mem_hilbertSubdiff (h.df_mem n) (h.dh_mem n) hθ hgx hgz
  have hmul : 2 * η n * ⟪d, z - x n⟫_ℝ ≤
      2 * g z * η n * (fractionalRatio f g z - fractionalRatio f g (x n)) := by
    have h2η : 0 ≤ 2 * η n := by positivity
    linarith [mul_le_mul_of_nonneg_left hsub h2η]
  linarith

end SingleStepPointwise

/-! ### 3. 1D Euclidean and Step-Size Helpers -/

section E1Helpers

private lemma e1_ext {u v : EuclideanSpace ℝ (Fin 1)} (h : u.ofLp 0 = v.ofLp 0) : u = v := by
  ext i
  rw [Subsingleton.elim i 0]
  exact h

private lemma e1_single_ofLp (a : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a).ofLp 0 = a := by
  simp [EuclideanSpace.single]

private lemma e1_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma e1_norm_sq_eq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e1_inner_eq, sq]

private lemma e1_norm_eq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ = |u.ofLp 0| := by
  have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by rw [e1_norm_sq_eq, sq_abs]
  have h1 := sq_le_sq.mp hsq.le
  have h2 := sq_le_sq.mp hsq.ge
  rw [abs_of_nonneg (norm_nonneg u), abs_abs] at h1 h2
  exact le_antisymm h1 h2

private lemma continuous_e1_lift {s : ℝ → ℝ} (hs : Continuous s) :
    Continuous
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (s (v.ofLp 0))) := by
  have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hto : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ s (v.ofLp 0))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ hs.comp hproj)
  exact hto.congr
    (g := fun v : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (s (v.ofLp 0)))
    fun v ↦ e1_ext (e1_single_ofLp _).symm

private lemma convexOn_e1_coord :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp

private lemma concaveOn_e1_const_sub_sq (c : ℝ) :
    ConcaveOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 1) ↦ c - (v.ofLp 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq] at hb ⊢
  have hdiff : c - (a * x.ofLp 0 + (1 - a) * y.ofLp 0) ^ 2 -
      (a * (c - (x.ofLp 0) ^ 2) + (1 - a) * (c - (y.ofLp 0) ^ 2)) =
      a * (1 - a) * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
  nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), mul_nonneg ha hb]

private noncomputable def etaShiftTwo (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma etaShiftTwo_pos (n : ℕ) : 0 < etaShiftTwo n := by
  rw [etaShiftTwo]; positivity

private lemma not_summable_etaShiftTwo : ¬ Summable etaShiftTwo := by
  intro h
  have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) :=
    h.congr fun n ↦ by simp [etaShiftTwo]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 2).mp hshift)

private lemma summable_etaShiftTwo_sq : Summable (fun n ↦ (etaShiftTwo n) ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hsum.congr fun n ↦ ?_
  simp [etaShiftTwo]

end E1Helpers

/-! ### 4. Iterate-Optimum Incomparability Witness -/

section IncomparabilityWitness

private noncomputable def remark4Scalar (y : ℝ) : ℝ := (max 0 (min y 1) + 1) / 2

private noncomputable def remark4Op (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (remark4Scalar (v.ofLp 0))

private lemma remark4Scalar_bounds (y : ℝ) :
    1 / 2 ≤ remark4Scalar y ∧ remark4Scalar y ≤ 1 := by
  rw [remark4Scalar]
  have h0 : 0 ≤ max 0 (min y 1) := le_max_left _ _
  have h1 : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right y 1)
  constructor <;> linarith

private lemma remark4Op_fixedPoints :
    Function.fixedPoints remark4Op = {EuclideanSpace.single 0 1} := by
  ext v
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have h0 : remark4Scalar (v.ofLp 0) = v.ofLp 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hv
      simpa only [remark4Op, e1_single_ofLp] using this
    have hb := remark4Scalar_bounds (v.ofLp 0)
    have hclamp : max 0 (min (v.ofLp 0) 1) = v.ofLp 0 := by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [remark4Scalar, hclamp] at h0
    exact e1_ext (by rw [e1_single_ofLp]; linarith)
  · rw [hv]
    refine e1_ext ?_
    simp [remark4Op, remark4Scalar]

private lemma isStronglyQuasiNonexpansive_remark4Op :
    MonotoneOperator.IsStronglyQuasiNonexpansive 1 remark4Op := by
  rw [MonotoneOperator.isStronglyQuasiNonexpansive_iff, remark4Op_fixedPoints]
  intro v z hz
  rw [Set.mem_singleton_iff.mp hz]
  simp only [one_mul, e1_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply, remark4Op, e1_single_ofLp]
  set y : ℝ := v.ofLp 0
  rcases le_total y 0 with hy0 | hy0
  · have hs : remark4Scalar y = 1 / 2 := by
      rw [remark4Scalar, min_eq_left (hy0.trans zero_le_one), max_eq_left hy0]
      norm_num
    rw [hs]; nlinarith
  · rcases le_total y 1 with hy1 | hy1
    · have hs : remark4Scalar y = (y + 1) / 2 := by
        rw [remark4Scalar, min_eq_left hy1, max_eq_right hy0]
      rw [hs]; nlinarith [sq_nonneg (y - 1)]
    · have hs : remark4Scalar y = 1 := by
        rw [remark4Scalar, min_eq_right hy1, max_eq_right zero_le_one]
        norm_num
      rw [hs]; ring_nf; rfl

/-- Witness that FSSM iterate objective values `fractionalRatio f g (x n)` need not be bounded
below by `fractionalOptVal T f g`: under $1$-strong quasi-nonexpansiveness, demiclosedness at zero,
global convexity and nonnegativity of $f$, global concavity and uniform positive bounds
$1 \le g \le 2$ on $\mathrm{im}(T)$, nonempty solution set, non-summable square-summable step sizes,
bounded iterates, and $x_0 \in \mathrm{im}(T)$, there exists an FSSM iterate $x_n \in
\mathrm{im}(T) \setminus \mathrm{Fix}(T)$ with `fractionalRatio f g (x n) < fractionalOptVal T f g`.
-/
theorem exists_isFSSMSeq_fractionalRatio_lt_fractionalOptVal :
    ∃ (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsStronglyQuasiNonexpansive 1 T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      ConvexOn ℝ Set.univ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
      ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 1 ≤ g w ∧ g w ≤ 2) ∧
      (fractionalSolSet T f g).Nonempty ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      IsFSSMSeq T f g η x df dh ∧
      x 0 ∈ Set.range T ∧
      Bornology.IsBounded (Set.range x) ∧
      ∃ n : ℕ, x n ∈ Set.range T ∧ x n ∉ Function.fixedPoints T ∧
        fractionalRatio f g (x n) < fractionalOptVal T f g := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ |v.ofLp 0|
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ 2 - (v.ofLp 0) ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := remark4Op 0
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [f, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x.ofLp 0 + b * y.ofLp 0|
        ≤ |a * x.ofLp 0| + |b * y.ofLp 0| := abs_add_le _ _
      _ = a * |x.ofLp 0| + b * |y.ofLp 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hg_conc : ConcaveOn ℝ Set.univ g := concaveOn_e1_const_sub_sq 2
  have hg_range : ∀ w ∈ Set.range remark4Op, 1 ≤ g w ∧ g w ≤ 2 := by
    rintro _ ⟨u, rfl⟩
    have hb := remark4Scalar_bounds (u.ofLp 0)
    simp only [g, remark4Op, e1_single_ofLp]
    constructor <;> nlinarith
  have hx₀_range : x₀ ∈ Set.range remark4Op := ⟨0, rfl⟩
  have hx₀_val : x₀.ofLp 0 = 1 / 2 := by
    simp [x₀, remark4Op, remark4Scalar]
  have hg₀ : 0 < g x₀ := by linarith [(hg_range x₀ hx₀_range).1]
  obtain ⟨x, df, dh, hx0_eq, hseq⟩ :=
    exists_isFSSMSeq remark4Op hf_conv hg_conc etaShiftTwo_pos hg₀
  have hz_sol : EuclideanSpace.single 0 1 ∈ fractionalSolSet remark4Op f g := by
    refine ⟨by rw [remark4Op_fixedPoints]; rfl, fun z hz ↦ ?_⟩
    rw [remark4Op_fixedPoints] at hz
    rw [Set.mem_singleton_iff.mp hz]
    exact le_rfl
  have hopt : fractionalOptVal remark4Op f g = 1 := by
    rw [← fractionalRatio_eq_fractionalOptVal_of_mem_fractionalSolSet hz_sol]
    simp only [fractionalRatio_apply, f, g, e1_single_ofLp]
    norm_num
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨u, hu⟩ := hseq.mem_range (hx0_eq ▸ hx₀_range) n
    have hb := remark4Scalar_bounds (u.ofLp 0)
    rw [Metric.mem_closedBall, dist_zero_right, ← hu, e1_norm_eq, remark4Op, e1_single_ofLp,
      abs_of_nonneg (by linarith)]
    exact hb.2
  have hcont_s : Continuous remark4Scalar := by
    rw [show remark4Scalar = fun y : ℝ ↦ (max 0 (min y 1) + 1) / 2 from rfl]
    fun_prop
  have hcont_op : Continuous remark4Op := by
    rw [show remark4Op = fun v ↦ EuclideanSpace.single 0 (remark4Scalar (v.ofLp 0)) from rfl]
    exact continuous_e1_lift hcont_s
  refine ⟨remark4Op, f, g, etaShiftTwo, x, df, dh,
    isStronglyQuasiNonexpansive_remark4Op,
    hcont_op.isDemiclosedAtZero,
    hf_conv, fun w _ ↦ abs_nonneg _, hg_conc, hg_range,
    ⟨EuclideanSpace.single 0 1, hz_sol⟩,
    not_summable_etaShiftTwo, summable_etaShiftTwo_sq,
    hseq, hx0_eq ▸ hx₀_range, hx_bdd,
    0, hx0_eq ▸ hx₀_range, ?_, ?_⟩
  · rw [hx0_eq, remark4Op_fixedPoints, Set.mem_singleton_iff]
    intro hbad
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hbad
    rw [hx₀_val, e1_single_ofLp] at this
    norm_num at this
  · rw [hx0_eq, hopt, fractionalRatio_apply]
    simp only [f, g, hx₀_val]
    norm_num

end IncomparabilityWitness

/-! ### 5. Initial-Range Sharpness Counterexample -/

section Erratum1a

/-- Counterexample showing that initializing FSSM at $x_0 \notin \mathrm{im}(T)$ with $g(x_0) > 0$
can violate the single-step FSSM squared-norm descent inequality at $n = 0$ even when $T$ is
$1$-strongly quasi-nonexpansive and demiclosed at zero, $f$ is globally convex with $f \ge 0$ on
$\mathrm{im}(T)$, $g$ is globally concave with $1 \le g \le 1$ on $\mathrm{im}(T)$,
$0 \in \mathrm{fractionalSolSet}(T, f, g)$, $\sum_n \eta_n = \infty$, $\sum_n \eta_n^2 < \infty$,
and both `Set.range x` and the squared combined subgradient norms are bounded. -/
theorem exists_isFSSMSeq_not_mem_range_init_lemma5_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsStronglyQuasiNonexpansive 1 T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      ConvexOn ℝ Set.univ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
      ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 1 ≤ g w ∧ g w ≤ 1) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ fractionalSolSet T f g ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      IsFSSMSeq T f g η x df dh ∧
      x 0 ∉ Set.range T ∧
      Bornology.IsBounded (Set.range x) ∧
      BddAbove (Set.range fun n ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2) ∧
      ‖x 1 - 0‖ ^ 2 >
        ‖x 0 - 0‖ ^ 2 +
          2 * g 0 * η 0 * (fractionalRatio f g 0 - fractionalRatio f g (x 0)) +
          fssmGradSqSup f g x df dh * (η 0) ^ 2 -
          1 * ‖T (fssmAux f g (η 0) (x 0) (df 0) (dh 0)) -
            fssmAux f g (η 0) (x 0) (df 0) (dh 0)‖ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v.ofLp 0
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ 1 - (v.ofLp 0) ^ 2
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    match n with
    | 0 => EuclideanSpace.single 0 (-1 / 2)
    | _ + 1 => 0
  let df : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  let dh : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    match n with
    | 0 => EuclideanSpace.single 0 (-1)
    | _ + 1 => 0
  have hT_fix : Function.fixedPoints T = {0} := by
    ext v
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_singleton_iff, T]
    exact eq_comm
  have hT_range : Set.range T = {0} := by
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff, T, exists_const]
    exact eq_comm
  have hT_sqne : MonotoneOperator.IsStronglyQuasiNonexpansive 1 T := by
    rw [MonotoneOperator.isStronglyQuasiNonexpansive_iff, hT_fix]
    intro v z hz
    rw [Set.mem_singleton_iff.mp hz]
    simp [T]
  have hseq : IsFSSMSeq T f g etaShiftTwo x df dh := by
    refine ⟨etaShiftTwo_pos, ?_, ?_, ?_, fun _ ↦ rfl⟩
    · simp only [g, x, e1_single_ofLp]; norm_num
    · intro n
      rw [mem_hilbertSubdiff_iff]
      intro y
      simp [f, df, e1_inner_eq]
    · intro n
      rw [mem_hilbertSubdiff_iff]
      intro y
      cases n with
      | zero =>
        simp only [Pi.neg_apply, g, x, dh, e1_inner_eq, WithLp.ofLp_sub, Pi.sub_apply,
          e1_single_ofLp]
        nlinarith [sq_nonneg (y.ofLp 0 + 1 / 2)]
      | succ k =>
        simp only [Pi.neg_apply, g, x, dh, inner_zero_left, add_zero, WithLp.ofLp_zero,
          Pi.zero_apply]
        nlinarith [sq_nonneg (y.ofLp 0)]
  have hgrad_zero : ‖df 0 + fractionalRatio f g (x 0) • dh 0‖ ^ 2 = 25 / 9 := by
    rw [e1_norm_sq_eq]
    simp only [df, dh, x, f, g, fractionalRatio_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1_single_ofLp]
    norm_num
  have hgrad_succ : ∀ k : ℕ, ‖df (k + 1) + fractionalRatio f g (x (k + 1)) • dh (k + 1)‖ ^ 2 = 1 :=
    fun k ↦ by
      rw [e1_norm_sq_eq]
      simp [df, dh, x, f, g, fractionalRatio_apply]
  have hgrad_greatest :
      IsGreatest (Set.range fun n ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2) (25 / 9) := by
    refine ⟨⟨0, hgrad_zero⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    cases n with
    | zero => rw [hgrad_zero]
    | succ k => rw [hgrad_succ k]; norm_num
  have hB_eq : fssmGradSqSup f g x df dh = 25 / 9 := by
    rw [fssmGradSqSup_def]
    exact hgrad_greatest.csSup_eq
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, e1_norm_eq]
    cases n with
    | zero => simp [x]; norm_num
    | succ k => simp [x]
  refine ⟨T, f, g, etaShiftTwo, x, df, dh, hT_sqne, continuous_const.isDemiclosedAtZero,
    convexOn_e1_coord, ?_, concaveOn_e1_const_sub_sq 1, ?_, ?_,
    not_summable_etaShiftTwo, summable_etaShiftTwo_sq, hseq, ?_, hx_bdd,
    hgrad_greatest.bddAbove, ?_⟩
  · intro w hw
    rw [hT_range, Set.mem_singleton_iff] at hw
    simp [hw, f]
  · intro w hw
    rw [hT_range, Set.mem_singleton_iff] at hw
    simp [hw, g]
  · refine ⟨by rw [hT_fix]; rfl, fun z hz ↦ ?_⟩
    rw [hT_fix] at hz
    rw [Set.mem_singleton_iff.mp hz]
    exact le_rfl
  · rw [hT_range, Set.mem_singleton_iff]
    intro hbad
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hbad
    simp only [x, e1_single_ofLp, WithLp.ofLp_zero, Pi.zero_apply] at this
    norm_num at this
  · rw [hB_eq]
    have haux : ‖T (fssmAux f g (etaShiftTwo 0) (x 0) (df 0) (dh 0)) -
        fssmAux f g (etaShiftTwo 0) (x 0) (df 0) (dh 0)‖ ^ 2 = 16 / 9 := by
      rw [e1_norm_sq_eq]
      simp only [T, fssmAux_def, etaShiftTwo, Nat.cast_zero, zero_add, x, df, dh, f, g,
        fractionalRatio_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.sub_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e1_single_ofLp]
      norm_num
    have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 / 4 := by
      rw [sub_zero, e1_norm_sq_eq]
      simp only [x, e1_single_ofLp]; norm_num
    have hx1_sq : ‖x 1 - 0‖ ^ 2 = 0 := by simp [x]
    rw [hx1_sq, hx0_sq, haux]
    simp only [g, f, x, etaShiftTwo, Nat.cast_zero, zero_add, fractionalRatio_apply,
      WithLp.ofLp_zero, Pi.zero_apply, e1_single_ofLp]
    norm_num

end Erratum1a

end Papers.arxiv_2509_01151
