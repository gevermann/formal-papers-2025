module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.Defs

/-!
# Section 2.1: Complex Reflections, BNN Factorization, and Sphere Monomials (`arXiv:2510.21186v1`)

This module formalizes Section 2.1 of Benoît Collins and Sho Matsumoto, *"Weingarten Calculus with
Virtual Isometries"* (`arXiv:2510.21186v1`, *SIGMA* 22 (2026), 077):
- Existence and uniqueness of complex reflections carrying a unit vector $e$ to a distinct unit
  vector $m$, expressed in the paper's first-argument-linear scalar product (`paperInner`);
- The dimension-$n$ complex reflection matrix $R_n(x)$ and rank-one matrix
  $P_n(x) = I_n - R_n(x)$, together with all case-by-case entry formulas;
- **Lemma 2.1** (`haar_factorization_reflection`): Haar factorization
  $U = R_n(X)(V \oplus 1)$ on $\mathrm{U}(n)$ for $n \ge 2$;
- **Lemma 2.2** (`sphere_monomial_moment_eq_zero_of_ne`, `sphere_monomial_norm_sq_moment`, and the
  Weingarten row-sum proof identity `sum_weingartenFun_eq_inv_risingFactorial`).

## Main declarations

- `existsUnique_isComplexReflection_paperInner`: unique complex reflection carrying unit vector $e$
  to $m \ne e$, with explicit eigenvalue $\alpha = -(1 - \langle m, e \rangle) / (1 - \langle e, m
  \rangle)$.
- `reflectionMatrix`, `rankOneDiffMatrix`, `reflectionUnitaryN`, `unitaryBlockPred`: $R_n(x)$,
  $P_n(x)$, and $V \oplus 1$.
- `haar_factorization_reflection`: Lemma 2.1.
- `sphere_monomial_moment_eq_zero_of_ne`, `sphere_monomial_norm_sq_moment`,
  `sum_weingartenFun_eq_inv_risingFactorial`: Lemma 2.2.

## Source correspondence

- `CollinsMatsumoto20251024.tex:282-292`: `complexReflectionLinear_paperInner`,
  `existsUnique_isComplexReflection_paperInner`.
- `CollinsMatsumoto20251024.tex:303-310`: `reflectionMatrix`,
  `reflectionMatrix_apply_lt_lt`, `reflectionMatrix_apply_last_lt`, `reflectionMatrix_apply_last`.
- `CollinsMatsumoto20251024.tex:315-324`: `haar_factorization_reflection`.
- `CollinsMatsumoto20251024.tex:329-355`:
  `sphere_monomial_moment_eq_zero_of_ne`, `sphere_monomial_norm_sq_moment`,
  `sum_weingartenFun_eq_inv_risingFactorial`.
- `CollinsMatsumoto20251024.tex:379-388`: `rankOneDiffMatrix`,
  `rankOneDiffMatrix_apply_lt_lt`, `rankOneDiffMatrix_apply_last_lt`,
  `rankOneDiffMatrix_apply_lt_last`, `rankOneDiffMatrix_apply_last_last`.

## Formalization Notes

None in Section 2.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. General Complex Reflections in the Paper's Inner Product Convention -/

/-- Formula for $\mathcal{R}_{a, \alpha}(v) = v - (1 - \alpha)
\frac{\langle v, a \rangle}{\langle a, a \rangle} a$ in terms of `paperInner`
(`CollinsMatsumoto20251024.tex:285`). -/
theorem complexReflectionLinear_paperInner {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    Matrix.complexReflectionLinear a α v =
      v - ((1 - α) * (paperInner v a / paperInner a a)) • a := by
  simp [Matrix.complexReflectionLinear_apply]

/-- Existence and uniqueness of the complex reflection carrying unit vector $e$ to a distinct unit
vector $m$, with explicit formula $\mathcal{R}_{m - e, \alpha}$ where
$\alpha = -\frac{1 - \langle m, e \rangle}{1 - \langle e, m \rangle}$
(`CollinsMatsumoto20251024.tex:290-292`). -/
theorem existsUnique_isComplexReflection_paperInner {n : ℕ} {e m : EuclideanSpace ℂ (Fin n)}
    (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e) :
    (∃! R : Matrix (Fin n) (Fin n) ℂ, Matrix.IsComplexReflection R ∧ R *ᵥ e.ofLp = m.ofLp) ∧
      Matrix.IsComplexReflection
        (Matrix.complexReflectionMat (m - e) (-((1 - paperInner m e) / (1 - paperInner e m)))) ∧
      Matrix.complexReflectionMat (m - e) (-((1 - paperInner m e) / (1 - paperInner e m))) *ᵥ
        e.ofLp = m.ofLp := by
  simp only [paperInner_eq_inner]
  exact ⟨Matrix.existsUnique_isComplexReflection_mulVec_eq he hm hne,
    Matrix.isComplexReflection_sub he hm hne,
    Matrix.complexReflectionMat_sub_mulVec_eq he hm hne⟩

/-! ### 2. Complex Reflection Matrix $R_n(x)$ and Rank-One Difference $P_n(x) = I_n - R_n(x)$ -/

/-- The last index $n - 1$ in `Fin n` for $n \ge 1$ (representing $n$ in $1$-based indexing). -/
def lastIndex {n : ℕ} (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

theorem lastIndex_val {n : ℕ} (hn : 1 ≤ n) : (lastIndex hn).1 = n - 1 := by
  rfl

@[simp]
theorem lastIndex_succ (m : ℕ) : lastIndex (Nat.succ_pos m) = Fin.last m := by
  rfl

/-- The $n \times n$ complex reflection matrix $R_n(x)$ (`\label{matrixR}`,
`CollinsMatsumoto20251024.tex:303-309`) sending $e_n$ to $x \in S^{2n-1}$ (and equal to $I_n$ when
$x = e_n$ or $n = 0$). -/
def reflectionMatrix : ∀ {n : ℕ}, EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 1
  | _ + 1, x => Matrix.reflectionMat x

theorem reflectionMatrix_zero (x : EuclideanSpace ℂ (Fin 0)) :
    reflectionMatrix x = 1 := by
  rfl

@[simp]
theorem reflectionMatrix_succ {m : ℕ} (x : EuclideanSpace ℂ (Fin (m + 1))) :
    reflectionMatrix x = Matrix.reflectionMat x := by
  rfl

/-- The rank-one difference matrix $P_n(x) = I_n - R_n(x)$ (`\label{matrixP}`,
`CollinsMatsumoto20251024.tex:379-388`). -/
def rankOneDiffMatrix {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  1 - reflectionMatrix x

theorem rankOneDiffMatrix_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    rankOneDiffMatrix x = 1 - reflectionMatrix x := by
  rfl

@[simp]
theorem rankOneDiffMatrix_succ {m : ℕ} (x : EuclideanSpace ℂ (Fin (m + 1))) :
    rankOneDiffMatrix x = Matrix.reflectionDiffMat x := by
  rfl

theorem reflectionMatrix_apply_eq_one_sub {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    reflectionMatrix x i j = (if i = j then 1 else 0) - rankOneDiffMatrix x i j := by
  simp [rankOneDiffMatrix_def, Matrix.one_apply]

theorem reflectionMatrix_mem_unitaryGroup {n : ℕ} {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    reflectionMatrix x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  cases n with
  | zero => exact one_mem _
  | succ m => exact Matrix.reflectionMat_mem_unitaryGroup hx

theorem isComplexReflection_reflectionMatrix {n : ℕ} {x : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) : Matrix.IsComplexReflection (reflectionMatrix x) := by
  cases n with
  | zero => exact Matrix.isComplexReflection_one
  | succ m => exact Matrix.isComplexReflection_reflectionMat hx

/-- Unitary group element $R_n(x) \in \mathrm{U}(n)$ for $x \in S^{2n-1}$ ($n \ge 1$, and $1 \in
\mathrm{U}(0)$ when $n = 0$). -/
def reflectionUnitaryN :
    ∀ {n : ℕ}, Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → Matrix.unitaryGroup (Fin n) ℂ
  | 0, _ => 1
  | _ + 1, x => Matrix.reflectionUnitary x

@[simp]
theorem coe_reflectionUnitaryN {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (reflectionUnitaryN x : Matrix (Fin n) (Fin n) ℂ) =
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) := by
  cases n with
  | zero => exact isEmptyElim x
  | succ m => rfl

@[fun_prop]
theorem measurable_reflectionMatrix {n : ℕ} :
    Measurable (reflectionMatrix (n := n)) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact Matrix.measurable_reflectionMat

@[fun_prop]
theorem measurable_rankOneDiffMatrix {n : ℕ} :
    Measurable (rankOneDiffMatrix (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hm : Measurable (fun x : EuclideanSpace ℂ (Fin n) ↦ reflectionMatrix x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_reflectionMatrix)
  have hfun :
      (fun x : EuclideanSpace ℂ (Fin n) ↦ rankOneDiffMatrix x i j) =
        (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j) -
          fun x ↦ reflectionMatrix x i j := rfl
  rw [hfun]
  exact measurable_const.sub hm

@[fun_prop]
theorem measurable_reflectionUnitaryN {n : ℕ} :
    Measurable (reflectionUnitaryN (n := n)) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact Matrix.measurable_reflectionUnitary

/-- Entrywise formula (`\label{matrixR}`, case 1) for $R_n(x)$ when $i, j < n - 1$ and
$x_{n-1} \ne 1$. -/
theorem reflectionMatrix_apply_lt_lt {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : x (lastIndex hn) ≠ 1) {i j : Fin n} (hi : i < lastIndex hn) (hj : j < lastIndex hn) :
    reflectionMatrix x i j =
      (if i = j then 1 else 0) -
        x i * starRingEnd ℂ (x j) / (1 - starRingEnd ℂ (x (lastIndex hn))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hl : lastIndex hn = Fin.last m := rfl
  rw [hl] at hx hi hj
  have hi' : i ≠ Fin.last m := ne_of_lt hi
  have hj' : j ≠ Fin.last m := ne_of_lt hj
  rw [reflectionMatrix_succ, Matrix.reflectionMat_apply]
  simp [hx, hi', hj']

/-- Entrywise formula (`\label{matrixR}`, case 2) for $R_n(x)$ when $i = n - 1$, $j < n - 1$, and
$x_{n-1} \ne 1$. -/
theorem reflectionMatrix_apply_last_lt {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : x (lastIndex hn) ≠ 1) {j : Fin n} (hj : j < lastIndex hn) :
    reflectionMatrix x (lastIndex hn) j =
      ((1 - x (lastIndex hn)) / (1 - starRingEnd ℂ (x (lastIndex hn)))) *
        starRingEnd ℂ (x j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hl : lastIndex hn = Fin.last m := rfl
  rw [hl] at hx hj ⊢
  have hj' : j ≠ Fin.last m := ne_of_lt hj
  rw [reflectionMatrix_succ, Matrix.reflectionMat_apply]
  simp [hx, hj']

/-- Entrywise formula (`\label{matrixR}`, case 3) for the last column of $R_n(x)$ when
$\|x\| = 1$. -/
theorem reflectionMatrix_apply_last {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (i : Fin n) :
    reflectionMatrix x i (lastIndex hn) = x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Matrix.reflectionMat_apply_last hx i

/-- Entrywise formula (`\label{matrixP}`, case 1) for $P_n(x)$ when $i, j < n - 1$ and
$x_{n-1} \ne 1$. -/
theorem rankOneDiffMatrix_apply_lt_lt {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : x (lastIndex hn) ≠ 1) {i j : Fin n} (hi : i < lastIndex hn) (hj : j < lastIndex hn) :
    rankOneDiffMatrix x i j =
      x i * starRingEnd ℂ (x j) / (1 - starRingEnd ℂ (x (lastIndex hn))) := by
  rw [rankOneDiffMatrix_def, Matrix.sub_apply, Matrix.one_apply,
    reflectionMatrix_apply_lt_lt hn hx hi hj]
  ring

/-- Entrywise formula (`\label{matrixP}`, case 2) for $P_n(x)$ when $i = n - 1$, $j < n - 1$, and
$x_{n-1} \ne 1$. -/
theorem rankOneDiffMatrix_apply_last_lt {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : x (lastIndex hn) ≠ 1) {j : Fin n} (hj : j < lastIndex hn) :
    rankOneDiffMatrix x (lastIndex hn) j =
      -((1 - x (lastIndex hn)) / (1 - starRingEnd ℂ (x (lastIndex hn)))) *
        starRingEnd ℂ (x j) := by
  have hne : lastIndex hn ≠ j := (ne_of_lt hj).symm
  rw [rankOneDiffMatrix_def, Matrix.sub_apply, Matrix.one_apply, ite_eq_right hne,
    reflectionMatrix_apply_last_lt hn hx hj]
  ring

/-- Entrywise formula (`\label{matrixP}`, case 3) for $P_n(x)$ when $i < n - 1$, $j = n - 1$, and
$\|x\| = 1$. -/
theorem rankOneDiffMatrix_apply_lt_last {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) {i : Fin n} (hi : i < lastIndex hn) :
    rankOneDiffMatrix x i (lastIndex hn) = -x i := by
  have hne : i ≠ lastIndex hn := ne_of_lt hi
  rw [rankOneDiffMatrix_def, Matrix.sub_apply, Matrix.one_apply, ite_eq_right hne,
    reflectionMatrix_apply_last hn hx i]
  ring

/-- Entrywise formula (`\label{matrixP}`, case 4) for $P_n(x)$ at $(n - 1, n - 1)$ when
$\|x\| = 1$. -/
theorem rankOneDiffMatrix_apply_last_last {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) :
    rankOneDiffMatrix x (lastIndex hn) (lastIndex hn) = 1 - x (lastIndex hn) := by
  rw [rankOneDiffMatrix_def, Matrix.sub_apply, Matrix.one_apply, ite_eq_left rfl,
    reflectionMatrix_apply_last hn hx (lastIndex hn)]

/-- Every entry of $P_n(x) = I_n - R_n(x)$ has modulus at most $2$ on the unit sphere $S^{2n-1}$. -/
theorem norm_rankOneDiffMatrix_apply_le_two {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1} (i j : Fin n) :
    ‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j‖ ≤ 2 := by
  have hx : ‖(x : EuclideanSpace ℂ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hU : reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    reflectionMatrix_mem_unitaryGroup hx
  have hrow := Matrix.mem_unitaryGroup_iff.mp hU
  have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i i).re) hrow
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Complex.mul_conj,
    Matrix.one_apply, ↓reduceIte, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hdiag
  have hsq : Complex.normSq (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j) ≤ 1 := by
    have hle := Finset.single_le_sum
      (fun k _ ↦ Complex.normSq_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i k))
      (Finset.mem_univ j)
    linarith
  have hr : ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j)]
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc
    ‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j‖
      = ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j -
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j‖ := rfl
    _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ +
          ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 hr
    _ = 2 := by norm_num

/-! ### 3. Lemma 2.1 and Lemma 2.2 -/

/-- Block embedding $\tilde{V} = V \oplus (1) \in \mathrm{U}(n)$ from $\mathrm{U}(n - 1)$
(`\label{eq:V}`, `CollinsMatsumoto20251024.tex:319`). -/
def unitaryBlockPred (n : ℕ) :
    Matrix.unitaryGroup (Fin (n - 1)) ℂ →* Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.blockEmbed (Nat.sub_le n 1)

/-- **Lemma 2.1** (`\label{lem:BNN}`, `CollinsMatsumoto20251024.tex:315-324`): for $n \ge 2$, if
$X$ is uniform on the unit sphere of $\mathbb{C}^n$ and $V$ is Haar-distributed on
$\mathrm{U}(n - 1)$ independently of $X$, then $U = R_n(X) (V \oplus 1)$ follows the Haar
probability measure on $\mathrm{U}(n)$. -/
theorem haar_factorization_reflection {n : ℕ} (hn : 2 ≤ n) :
    ((uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).prod
      (haarProb (Matrix.unitaryGroup (Fin (n - 1)) ℂ))).map
        (fun p ↦ reflectionUnitaryN p.1 * unitaryBlockPred n p.2) =
      haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le hn)
  have hfn :
      (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 ×
          Matrix.unitaryGroup (Fin m) ℂ ↦
        reflectionUnitaryN p.1 * unitaryBlockPred (m + 1) p.2) =
      Matrix.reflectionBlockEquiv := by
    ext ⟨x, V⟩ i j
    simp [reflectionUnitaryN, unitaryBlockPred, Matrix.blockEmbed_succ]
  simpa [hfn] using map_reflectionBlockEquiv_uniformSphereMeasure_prod_haarProb m

private lemma norm_pow_two_mul_eq_mul_conj_pow (z : ℂ) (k : ℕ) :
    ((‖z‖ : ℂ)) ^ (2 * k) = z ^ k * starRingEnd ℂ (z ^ k) := by
  rw [pow_mul, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    mul_pow, map_pow]

/-- **Lemma 2.2, vanishing part** (`\label{lem:Wg_for_R}`, `CollinsMatsumoto20251024.tex:329-335`):
for $n \ge 1$ and exponent tuples $m, l : \mathrm{Fin}\,n \to \mathbb{N}$ with $m \ne l$, the
complex sphere monomial moment $\mathbb{E}[\prod_j x_j^{m_j} \overline{x_j}^{l_j}]$ vanishes. -/
theorem sphere_monomial_moment_eq_zero_of_ne {n : ℕ} (hn : 1 ≤ n) {m l : Fin n → ℕ}
    (hml : m ≠ l) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ j : Fin n, ((x : EuclideanSpace ℂ (Fin n)) j) ^ m j *
          starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) j) ^ l j))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  rw [integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex_eq_div_prod hn m l,
    ite_eq_right hml]

/-- **Lemma 2.2, diagonal part** (`\label{lem:Wg_for_R}`, `CollinsMatsumoto20251024.tex:336-342`):
for $n \ge 1$ and $m : \mathrm{Fin}\,n \to \mathbb{N}$,
$\mathbb{E}[\prod_j |x_j|^{2 m_j}] = (\prod_j m_j!) / n^{\uparrow (\sum_j m_j)}$. -/
theorem sphere_monomial_norm_sq_moment {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℕ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ j : Fin n, (((‖(x : EuclideanSpace ℂ (Fin n)) j‖ : ℂ)) ^ (2 * m j)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ j : Fin n, ((m j).factorial : ℂ)) / risingFactorial (n : ℂ) (∑ j : Fin n, m j) := by
  have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ j : Fin n, (((‖(x : EuclideanSpace ℂ (Fin n)) j‖ : ℂ)) ^ (2 * m j))) =
        ∏ j : Fin n, ((x : EuclideanSpace ℂ (Fin n)) j) ^ m j *
          starRingEnd ℂ (((x : EuclideanSpace ℂ (Fin n)) j) ^ m j) := fun x ↦
    Finset.prod_congr rfl fun j _ ↦ norm_pow_two_mul_eq_mul_conj_pow _ _
  simp_rw [hcongr]
  rw [integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex_eq_div_prod hn m m,
    ite_eq_left rfl, risingFactorial_def]

/-- Weingarten row-sum identity used in the paper's proof of Lemma 2.2
(`CollinsMatsumoto20251024.tex:351-355`): for $n \ge 1$ and $m \in \mathbb{N}$,
$\sum_{\sigma \in S_m} \mathrm{Wg}_{m, n}(\sigma) = 1 / n^{\uparrow m}$. -/
theorem sum_weingartenFun_eq_inv_risingFactorial {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (∑ σ : Equiv.Perm (Fin m), weingartenFun (n : ℂ) σ) =
      1 / risingFactorial (n : ℂ) m := by
  have hpos : 0 < n := hn
  let idx0 : Fin m → Fin n := fun _ ↦ ⟨0, hpos⟩
  have hwg := unitaryWeingarten_formula n m idx0 idx0 idx0 idx0
  simp only [idx0, ↓reduceIte, Finset.prod_const_one, one_mul] at hwg
  have hsum_pair :
      (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), weingartenFun (n : ℂ) (σ * τ⁻¹)) =
        (m.factorial : ℂ) * ∑ ρ : Equiv.Perm (Fin m), weingartenFun (n : ℂ) ρ := by
    have hinner : ∀ σ : Equiv.Perm (Fin m),
        (∑ τ : Equiv.Perm (Fin m), weingartenFun (n : ℂ) (σ * τ⁻¹)) =
          ∑ ρ : Equiv.Perm (Fin m), weingartenFun (n : ℂ) ρ := fun σ ↦
      Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin m))).trans (Equiv.mulLeft σ))
        (fun ρ ↦ weingartenFun (n : ℂ) ρ)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_pair] at hwg
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hent : ∀ (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)
      (V : Matrix.unitaryGroup (Fin d) ℂ),
      (Matrix.reflectionBlockEquiv (x, V)).1 (Fin.last d) (Fin.last d) =
        (x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) := fun x V ↦ by
    rw [← Matrix.lastColSphere_apply, Matrix.reflectionBlockEquiv_apply,
      Matrix.reflectionUnitary_mul_unitaryBlockDiagOne_lastColSphere]
  have hcol :
      ∫ U : Matrix.unitaryGroup (Fin (d + 1)) ℂ,
          (∏ _r : Fin m, U.1 ⟨0, hpos⟩ ⟨0, hpos⟩) *
            (∏ _r : Fin m, starRingEnd ℂ (U.1 ⟨0, hpos⟩ ⟨0, hpos⟩))
          ∂haarProb (Matrix.unitaryGroup (Fin (d + 1)) ℂ) =
        (m.factorial : ℂ) / risingFactorial ((d + 1 : ℕ) : ℂ) m := by
    have hlast :
        ∫ U : Matrix.unitaryGroup (Fin (d + 1)) ℂ,
            (∏ _r : Fin m, U.1 (Fin.last d) (Fin.last d)) *
              (∏ _r : Fin m, starRingEnd ℂ (U.1 (Fin.last d) (Fin.last d)))
            ∂haarProb (Matrix.unitaryGroup (Fin (d + 1)) ℂ) =
          (m.factorial : ℂ) / risingFactorial ((d + 1 : ℕ) : ℂ) m := by
      have hmp := measurePreserving_reflectionBlockEquiv d
      rw [← hmp.integral_comp']
      have hint : Integrable
          (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ×
              Matrix.unitaryGroup (Fin d) ℂ ↦
            (∏ _r : Fin m, (Matrix.reflectionBlockEquiv p).1 (Fin.last d) (Fin.last d)) *
              (∏ _r : Fin m,
                starRingEnd ℂ ((Matrix.reflectionBlockEquiv p).1 (Fin.last d) (Fin.last d))))
          ((uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1)))).prod
            (haarProb (Matrix.unitaryGroup (Fin d) ℂ))) := by
        refine Continuous.integrable_of_hasCompactSupport ?_
          (HasCompactSupport.of_compactSpace _)
        have hentry : Continuous fun p :
            Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ×
              Matrix.unitaryGroup (Fin d) ℂ ↦
            (p.1 : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d) :=
          (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (Fin.last d)).comp
            (continuous_subtype_val.comp continuous_fst)
        have heq_fn :
            (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ×
                Matrix.unitaryGroup (Fin d) ℂ ↦
              (∏ _r : Fin m, (Matrix.reflectionBlockEquiv p).1 (Fin.last d) (Fin.last d)) *
                (∏ _r : Fin m, starRingEnd ℂ
                  ((Matrix.reflectionBlockEquiv p).1 (Fin.last d) (Fin.last d)))) =
            fun p ↦ ((p.1 : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d)) ^ m *
              (starRingEnd ℂ ((p.1 : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d))) ^ m := by
          ext ⟨x, V⟩
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hent]
        rw [heq_fn]
        exact (hentry.pow m).mul ((Complex.continuous_conj.comp hentry).pow m)
      rw [integral_prod _ hint]
      have hsimpl : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
          (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
            (∏ _r : Fin m, (Matrix.reflectionBlockEquiv (x, V)).1 (Fin.last d) (Fin.last d)) *
              (∏ _r : Fin m, starRingEnd ℂ
                ((Matrix.reflectionBlockEquiv (x, V)).1 (Fin.last d) (Fin.last d)))
            ∂haarProb (Matrix.unitaryGroup (Fin d) ℂ)) =
          ∏ j : Fin (d + 1), (((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ)) ^
            (2 * (if j = Fin.last d then m else 0))) := fun x ↦ by
        simp_rw [hent, Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_const,
          probReal_univ, one_smul]
        have hprod : (∏ j : Fin (d + 1), (((‖(x : EuclideanSpace ℂ (Fin (d + 1))) j‖ : ℂ)) ^
            (2 * (if j = Fin.last d then m else 0)))) =
            ((‖(x : EuclideanSpace ℂ (Fin (d + 1))) (Fin.last d)‖ : ℂ)) ^ (2 * m) := by
          rw [Finset.prod_eq_single (Fin.last d)]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod, norm_pow_two_mul_eq_mul_conj_pow, map_pow]
      simp_rw [hsimpl]
      rw [sphere_monomial_norm_sq_moment (Nat.succ_pos d)]
      congr 1
      · rw [Finset.prod_eq_single (Fin.last d)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · congr 1
        simp
    have hwg_0 := unitaryWeingarten_formula (d + 1) m
      (fun _ ↦ ⟨0, hpos⟩) (fun _ ↦ ⟨0, hpos⟩) (fun _ ↦ ⟨0, hpos⟩) (fun _ ↦ ⟨0, hpos⟩)
    have hwg_last := unitaryWeingarten_formula (d + 1) m
      (fun _ ↦ Fin.last d) (fun _ ↦ Fin.last d) (fun _ ↦ Fin.last d) (fun _ ↦ Fin.last d)
    simp only [↓reduceIte, Finset.prod_const_one, one_mul] at hwg_0 hwg_last
    rw [hwg_0, ← hwg_last, hlast]
  rw [hcol] at hwg
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  apply mul_left_cancel₀ hfac_ne
  rw [← hwg, div_eq_mul_one_div]

end Papers.arxiv_2510_21186

end
