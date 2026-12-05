module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_04676.OptimalRatios
public import Papers.arxiv_2501_04676.SlowSpectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Kinematic Similarity and Non-Invariance of Nonuniform Dichotomy Spectra

Formalizes Section 5 of `arXiv:2501.04676v1`:

- **Subsection 5.1 (Continuous Nonuniform Kinematic Similarity)**:
  - Continuous growth rates (`ContinuousGrowthRate`, `contExpGrowthRate`), continuous linear
    differential systems $\dot{x} = A(t)x$ (`IsContSolution`), differentiable evolution families
    (`IsContEvolutionFamily`), nonuniform Lyapunov matrix functions (`IsNonuniformLyapunovMatrix`),
    and $(\mu, \varepsilon)$-kinematic similarity (`AreContKinematicallySimilar`).
  - **Lemma 5.2 (`\cite[Lemma 13]{Silva}`)**: three-way equivalence (`List.TFAE`) between
    bidirectional solution transport, evolution-operator intertwining $\Phi(t, s)S(s) =
    S(t)\Psi(t, s)$, and the matrix differential equation $\dot{S} = A(t)S - S B(t)$.
- **Subsection 5.2 (Discrete Weak Kinematic Similarity and Counterexample)**:
  - Weakly nondegenerate matrix sequences (`IsWeaklyNondegenerate`),
    $\mu$-weakly nondegenerate matrix sequences (`IsMuWeaklyNondegenerate`, `Remark 5.4`), and
    discrete weak kinematic similarity (`AreWeaklyKinematicallySimilar`,
    `AreMuWeaklyKinematicallySimilar`).
  - **Example 5.8 (`\label{773}`, Claims 1–4 and Conclusion)**: complete formalization of the
    cosine-oscillation shift counterexample ($0 < a < \omega < 3a$, $S(n) = e^{-an}$), including
    $(\mathrm{N}\mu, 2a)$-bounded growth (`Claim 1`), explicit evaluation of
    $\Sigma_{\mathrm{NED}}(A) = [-\omega - 3a, -\omega + 3a]$ and the optimal ratio maps
    $\mathfrak{st}_1^\gamma = -\omega - \gamma + 3a$ and $\mathfrak{un}_0^\gamma =
    -\omega - \gamma - 3a$ (`Claim 2`), weak kinematic similarity with exact nonuniform error
    $\theta = 2a$ (`Claim 3`), and spectral non-invariance
    $\Sigma_{\mathrm{NED}}(A) \neq [-\omega - 2a, -\omega + 4a] = \Sigma_{\mathrm{NED}}(B)$
    (`Claim 4` & Conclusion), refuting `\cite[Cor.~3.9]{Chu2}` both under
    Definition 2.2 ($\alpha + \theta < 0$) and under Chu et al.'s stricter condition
    ($\alpha + 2\theta < 0$), as well as for $\Sigma_{\mathrm{sNED}}$ and
    $\Sigma_{\mathrm{sNED}}^{\mathrm{UPP}}$ (`Remark 5.11`).
- **Subsection 5.3 (`\label{774}`, The Non-Invariance Problem)**:
  - **Lemma 5.9**: conditional transfer of $\mathrm{N}\mu\mathrm{D}$ from
    $(\mathcal{P}; \alpha, \beta, \theta, \theta)$ to $(\mathcal{Q}; \alpha + \theta,
    \beta - \theta, 3\theta, 3\theta)$ with $\mathcal{Q}(n) = S(n)^{-1}\mathcal{P}(n)S(n)$ when
    $\min\{-\alpha, \beta\} > 4\theta$.
  - **Lemma 5.10**: invariance of $\mu$-weak kinematic similarity under simultaneous
    $\gamma$-weighting with the same matrix sequence $S$.
  - **Near-spectrum failure of `\eqref{747}` (`Newintroresumida.tex:1431–1440`)**: both the
    disproof of the literal sign typo $\mathfrak{un}_{\mathcal{P}_i}^\gamma + 3\theta < 0$ at
    `Newintroresumida.tex:1431` and the repaired Theorem 4.10 obstruction showing that near right
    and left spectral-band endpoints one has $\mathfrak{st}_{\mathcal{P}_i}^\gamma + 3\theta > 0$
    and $\mathfrak{un}_{\mathcal{P}_i}^\gamma - 3\theta < 0$, forcing $(\alpha + \theta, 3\theta)
    \notin \mathrm{St}_{\mathcal{Q}_i}^\gamma$ and $(\beta - \theta, 3\theta) \notin
    \mathrm{Un}_{\mathcal{Q}_i}^\gamma$.

## Main declarations

- `Papers.arxiv_2501_04676.ContinuousGrowthRate`,
  `Papers.arxiv_2501_04676.AreContKinematicallySimilar`,
  `Papers.arxiv_2501_04676.cont_kinematic_similarity_tfae`
- `Papers.arxiv_2501_04676.IsWeaklyNondegenerate`,
  `Papers.arxiv_2501_04676.IsMuWeaklyNondegenerate`,
  `Papers.arxiv_2501_04676.AreWeaklyKinematicallySimilar`,
  `Papers.arxiv_2501_04676.AreMuWeaklyKinematicallySimilar`
- `Papers.arxiv_2501_04676.cosOsc_hasBoundedGrowthWith`,
  `Papers.arxiv_2501_04676.cosOsc_nmuSpectrum_and_optimalRatios`,
  `Papers.arxiv_2501_04676.cosOsc_shift_weaklyKinematicallySimilar`,
  `Papers.arxiv_2501_04676.cosOsc_shift_spectra_noninvariance`,
  `Papers.arxiv_2501_04676.not_chuWeakKSInvarianceClaim`
- `Papers.arxiv_2501_04676.admitsNMuDWith_of_muWeaklyKinematicallySimilar`,
  `Papers.arxiv_2501_04676.muWeaklyKinematicallySimilar_weightedSystem`,
  `Papers.arxiv_2501_04676.not_weightedOptimalUnstableRatio_add_three_mul_neg`,
  `Papers.arxiv_2501_04676.near_spectrum_lemma_5_9_obstruction`

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Section 5 (`\label{KS}`,
`\label{731}`–`\label{735}`, and `\label{752}`).

## Formalization Notes

At `Newintroresumida.tex:1431`, the prose writes $\mathfrak{un}_{\mathcal{P}_i}^\gamma + 3\theta
< 0$ before immediately deducing $\beta - 4\theta < 0$ from $\beta - \theta \le
\mathfrak{un}_{\mathcal{P}_i}^\gamma$ on line 1437; since $\mathfrak{un}_{\mathcal{P}_i}^\gamma > 0$
and $\theta > 0$, the literal `+` sign is impossible
(`not_weightedOptimalUnstableRatio_add_three_mul_neg`) and the intended condition is
$\mathfrak{un}_{\mathcal{P}_i}^\gamma - 3\theta < 0$ (`near_spectrum_lemma_5_9_obstruction`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_04676

open Filter
open scoped Matrix.Norms.L2Operator Topology

private lemma toEuclideanLin_mul_apply_ks {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp]

private lemma toEuclideanLin_one_apply_ks {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

/-! ### Subsection 5.1: Continuous nonuniform kinematic similarity (`\label{KS}`, Lemma 5.2) -/

/-- Sign function `sgn : ℝ → ℝ` taking values `1` on `(0, +∞)`, `-1` on `(-∞, 0)`, and `0` at `0`.
-/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

@[simp, grind =]
lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

@[simp, grind =]
lemma realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by simp [realSign, ht]

@[simp, grind =]
lemma realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  simp [realSign, not_lt.mpr ht.le, ht]

/-- A continuous growth rate `μ : ℝ → (0, +∞)` (`Silva`, `Newintroresumida.tex:1207`): strictly
positive, monotone, normalized by `μ 0 = 1`, with `lim_{t → +∞} μ t = +∞` and
`lim_{t → -∞} μ t = 0`. -/
structure ContinuousGrowthRate where
  /-- Underlying function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Strict positivity `0 < μ t` for all `t ∈ ℝ`. -/
  pos : ∀ t : ℝ, 0 < toFun t
  /-- Monotonicity on `ℝ`. -/
  mono : Monotone toFun
  /-- Normalization `μ 0 = 1`. -/
  at_zero : toFun 0 = 1
  /-- Divergence to `+∞` at `+∞`. -/
  tendsto_atTop : Tendsto toFun atTop atTop
  /-- Convergence to `0` at `-∞`. -/
  tendsto_atBot : Tendsto toFun atBot (𝓝 0)

instance : CoeFun ContinuousGrowthRate (fun _ ↦ ℝ → ℝ) := ⟨ContinuousGrowthRate.toFun⟩

/-- Standard continuous exponential growth rate `t ↦ exp t` (`Remark 5.3`,
`Newintroresumida.tex:1235–1237`). -/
noncomputable def contExpGrowthRate : ContinuousGrowthRate where
  toFun := Real.exp
  pos := Real.exp_pos
  mono := Real.exp_monotone
  at_zero := Real.exp_zero
  tendsto_atTop := Real.tendsto_exp_atTop
  tendsto_atBot := Real.tendsto_exp_atBot

@[simp, grind =]
lemma contExpGrowthRate_apply (t : ℝ) : contExpGrowthRate t = Real.exp t := by rfl

/-- Differentiable solution `x : ℝ → ℝ^d` of the continuous linear system `x'(t) = A(t) x(t)`. -/
def IsContSolution {d : ℕ} (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Differentiable ℝ x ∧ ∀ t : ℝ, deriv x t = Matrix.toEuclideanLin (A t) (x t)

@[simp, grind =]
lemma isContSolution_iff {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsContSolution A x ↔
      Differentiable ℝ x ∧ ∀ t : ℝ, deriv x t = Matrix.toEuclideanLin (A t) (x t) := by rfl

/-- Differentiable two-parameter evolution operator family `Φ : ℝ → ℝ → ℝ^{d × d}` associated with
`x'(t) = A(t) x(t)`: differentiable in its first variable, normalized by `Φ(t, t) = 1`, satisfying
the cocycle law `Φ(t, r) * Φ(r, s) = Φ(t, s)` and `(d/dt) Φ(t, s) = A(t) * Φ(t, s)`. -/
def IsContEvolutionFamily {d : ℕ} (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Φ : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ s : ℝ, Differentiable ℝ (fun t ↦ Φ t s)) ∧
    (∀ t : ℝ, Φ t t = 1) ∧
    (∀ t r s : ℝ, Φ t r * Φ r s = Φ t s) ∧
    ∀ t s : ℝ, deriv (fun u ↦ Φ u s) t = A t * Φ t s

@[simp, grind =]
lemma isContEvolutionFamily_iff {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Φ : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsContEvolutionFamily A Φ ↔
      (∀ s : ℝ, Differentiable ℝ (fun t ↦ Φ t s)) ∧
        (∀ t : ℝ, Φ t t = 1) ∧
        (∀ t r s : ℝ, Φ t r * Φ r s = Φ t s) ∧
        ∀ t s : ℝ, deriv (fun u ↦ Φ u s) t = A t * Φ t s := by rfl

/-- Nonuniform Lyapunov matrix function `S : ℝ → GL_d(ℝ)` with respect to `μ` and parameter
`ε ≥ 0` (`Definition 5.1(i)–(ii)` and `Newintroresumida.tex:1222`). -/
def IsNonuniformLyapunovMatrix {d : ℕ} (μ : ContinuousGrowthRate) (ε M : ℝ)
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 ≤ ε ∧ 0 < M ∧ Differentiable ℝ S ∧ (∀ t : ℝ, IsUnit (S t)) ∧
    ∀ t : ℝ, ‖S t‖ ≤ M * (μ t) ^ (realSign t * ε) ∧ ‖(S t)⁻¹‖ ≤ M * (μ t) ^ (realSign t * ε)

@[simp, grind =]
lemma isNonuniformLyapunovMatrix_iff {d : ℕ} {μ : ContinuousGrowthRate} {ε M : ℝ}
    {S : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsNonuniformLyapunovMatrix μ ε M S ↔
      0 ≤ ε ∧ 0 < M ∧ Differentiable ℝ S ∧ (∀ t : ℝ, IsUnit (S t)) ∧
        ∀ t : ℝ,
          ‖S t‖ ≤ M * (μ t) ^ (realSign t * ε) ∧
            ‖(S t)⁻¹‖ ≤ M * (μ t) ^ (realSign t * ε) := by rfl

/-- Continuous $(\mu, \varepsilon)$-kinematic similarity of `x' = A(t)x` and `y' = B(t)y` witnessed
by a specific Lyapunov matrix function `S` (`Definition 5.1`). -/
def AreContKinematicallySimilarWith {d : ℕ} (μ : ContinuousGrowthRate) (ε : ℝ)
    (A B S : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∃ M : ℝ, IsNonuniformLyapunovMatrix μ ε M S) ∧
    (∀ y, IsContSolution B y → IsContSolution A (fun t ↦ Matrix.toEuclideanLin (S t) (y t))) ∧
    ∀ x, IsContSolution A x → IsContSolution B (fun t ↦ Matrix.toEuclideanLin ((S t)⁻¹) (x t))

/-- Continuous $(\mu, \varepsilon)$-kinematic similarity (`Definition 5.1`). -/
def AreContKinematicallySimilar {d : ℕ} (μ : ContinuousGrowthRate) (ε : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ S : ℝ → Matrix (Fin d) (Fin d) ℝ, AreContKinematicallySimilarWith μ ε A B S

/-- Uniform continuous kinematic similarity (`ε = 0` in `Definition 5.1`). -/
def AreUniformlyContKinematicallySimilar {d : ℕ} (μ : ContinuousGrowthRate)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  AreContKinematicallySimilar μ 0 A B

private noncomputable def toEuclideanCLMLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M
      map_add' := map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
      map_smul' := map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) }
    1 fun M ↦ by
      rw [one_mul]
      exact (Matrix.l2_opNorm_toEuclideanCLM M).le

private lemma toEuclideanCLMLM_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLMLM d M v = Matrix.toEuclideanLin M v :=
  Matrix.toEuclideanCLM_apply M v

private lemma hasDerivAt_toEuclideanLin {d : ℕ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ} {M' : Matrix (Fin d) (Fin d) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} {v' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun u ↦ Matrix.toEuclideanLin (M u) (v u))
      (Matrix.toEuclideanLin M' (v t) + Matrix.toEuclideanLin (M t) v') t := by
  have h1 : HasDerivAt (fun u ↦ toEuclideanCLMLM d (M u)) (toEuclideanCLMLM d M') t :=
    (toEuclideanCLMLM d).hasFDerivAt.comp_hasDerivAt t hM
  simpa only [toEuclideanCLMLM_apply] using h1.clm_apply hv

private lemma ringInverse_eq_nonsing_inv {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (hN : IsUnit N) : Ring.inverse N = N⁻¹ := by
  have hdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN
  calc Ring.inverse N = Ring.inverse N * (N * N⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, mul_one]
    _ = (Ring.inverse N * N) * N⁻¹ := (mul_assoc _ _ _).symm
    _ = N⁻¹ := by rw [Ring.inverse_mul_cancel _ hN, one_mul]

private lemma differentiable_nonsing_inv {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hM : Differentiable ℝ M) (hU : ∀ t : ℝ, IsUnit (M t)) :
    Differentiable ℝ (fun t ↦ (M t)⁻¹) := by
  have heq : (fun t ↦ (M t)⁻¹) = fun t ↦ Ring.inverse (M t) :=
    funext fun t ↦ (ringInverse_eq_nonsing_inv (hU t)).symm
  rw [heq]
  exact hM.inverse hU

private lemma hasDerivAt_nonsing_inv {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hM : Differentiable ℝ M) (hU : ∀ t : ℝ, IsUnit (M t)) (t : ℝ) :
    HasDerivAt (fun u ↦ (M u)⁻¹) (-(M t)⁻¹ * deriv M t * (M t)⁻¹) t := by
  let Minv : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u ↦ (M u)⁻¹
  have hMinv : Differentiable ℝ Minv := differentiable_nonsing_inv hM hU
  have hprod : HasDerivAt (fun u ↦ M u * Minv u)
      (deriv M t * Minv t + M t * deriv Minv t) t :=
    (hM t).hasDerivAt.mul (hMinv t).hasDerivAt
  have hone : (fun u ↦ M u * Minv u) = fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) :=
    funext fun u ↦ Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hU u))
  have hzero : deriv M t * Minv t + M t * deriv Minv t = 0 := by
    rw [hone] at hprod
    exact hprod.unique (hasDerivAt_const t 1)
  have hdet : IsUnit (M t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hU t)
  have hderiv_eq : deriv Minv t = -(M t)⁻¹ * deriv M t * (M t)⁻¹ := by
    have hmul : Minv t * (deriv M t * Minv t + M t * deriv Minv t) = 0 := by
      rw [hzero, mul_zero]
    rw [mul_add, ← mul_assoc (Minv t) (M t), Matrix.nonsing_inv_mul _ hdet, one_mul,
      add_eq_zero_iff_eq_neg] at hmul
    rw [← neg_eq_iff_eq_neg.mpr hmul]
    simp only [Minv, neg_mul, mul_assoc]
  rw [← hderiv_eq]
  exact (hMinv t).hasDerivAt

private lemma isContEvolutionFamily_isContSolution_col {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Φ : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hΦ : IsContEvolutionFamily A Φ) (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    IsContSolution A (fun t ↦ Matrix.toEuclideanLin (Φ t s) v) := by
  rcases isContEvolutionFamily_iff.mp hΦ with ⟨hdiff, _, _, hderiv⟩
  have hderiv_at : ∀ t : ℝ,
      HasDerivAt (fun u ↦ Matrix.toEuclideanLin (Φ u s) v)
        (Matrix.toEuclideanLin (A t) (Matrix.toEuclideanLin (Φ t s) v)) t := by
    intro t
    have hM : HasDerivAt (fun u ↦ Φ u s) (A t * Φ t s) t := by
      rw [← hderiv t s]
      exact (hdiff s t).hasDerivAt
    simpa only [mul_zero, map_zero, add_zero, toEuclideanLin_mul_apply_ks] using
      hasDerivAt_toEuclideanLin hM (hasDerivAt_const t v)
  exact ⟨fun t ↦ (hderiv_at t).differentiableAt, fun t ↦ (hderiv_at t).deriv⟩

private lemma isContEvolutionFamily_unique {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Φ : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hΦ : IsContEvolutionFamily A Φ) {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsContSolution A x) (t s : ℝ) :
    x t = Matrix.toEuclideanLin (Φ t s) (x s) := by
  rcases isContEvolutionFamily_iff.mp hΦ with ⟨hdiff, hself, hcoc, hderiv⟩
  rcases isContSolution_iff.mp hx with ⟨hxdiff, hxderiv⟩
  have hU : ∀ u : ℝ, IsUnit (Φ u s) := fun u ↦
    ⟨⟨Φ u s, Φ s u, by rw [hcoc, hself], by rw [hcoc, hself]⟩, rfl⟩
  have hinv_eq : ∀ u : ℝ, Φ s u = (Φ u s)⁻¹ := fun u ↦ by
    have hdet : IsUnit (Φ u s).det := (Matrix.isUnit_iff_isUnit_det _).mp (hU u)
    calc Φ s u = Φ s u * (Φ u s * (Φ u s)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, mul_one]
      _ = (Φ s u * Φ u s) * (Φ u s)⁻¹ := (mul_assoc _ _ _).symm
      _ = (Φ u s)⁻¹ := by rw [hcoc, hself, one_mul]
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ Matrix.toEuclideanLin (Φ s u) (x u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have hΦ_inv_deriv : HasDerivAt (fun w ↦ Φ s w) (-Φ s u * A u) u := by
      have h1 := hasDerivAt_nonsing_inv (hdiff s) hU u
      have hdet : IsUnit (Φ u s).det := (Matrix.isUnit_iff_isUnit_det _).mp (hU u)
      have heq_fun : (fun w ↦ (Φ w s)⁻¹) = fun w ↦ Φ s w := funext fun w ↦ (hinv_eq w).symm
      have heq_val : -(Φ u s)⁻¹ * deriv (fun w ↦ Φ w s) u * (Φ u s)⁻¹ = -Φ s u * A u := by
        rw [hderiv u s, ← hinv_eq u]
        calc -Φ s u * (A u * Φ u s) * Φ s u
            = -Φ s u * A u * (Φ u s * Φ s u) := by simp only [neg_mul, mul_assoc]
          _ = -Φ s u * A u := by rw [hcoc, hself, mul_one]
      rwa [heq_fun, heq_val] at h1
    have hx_at : HasDerivAt x (Matrix.toEuclideanLin (A u) (x u)) u := by
      rw [← hxderiv u]
      exact (hxdiff u).hasDerivAt
    have hg_at := hasDerivAt_toEuclideanLin hΦ_inv_deriv hx_at
    have hcancel :
        Matrix.toEuclideanLin (-Φ s u * A u) (x u) +
          Matrix.toEuclideanLin (Φ s u) (Matrix.toEuclideanLin (A u) (x u)) = 0 := by
      rw [← toEuclideanLin_mul_apply_ks, neg_mul, map_neg, LinearMap.neg_apply, neg_add_cancel]
    rwa [hcancel] at hg_at
  have hg_const : g t = g s :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg_deriv u).differentiableAt)
      (fun u ↦ (hg_deriv u).deriv) t s
  have hgs : g s = x s := by simp only [g, hself, toEuclideanLin_one_apply_ks]
  calc x t = Matrix.toEuclideanLin (Φ t s * Φ s t) (x t) := by
        rw [hcoc, hself, toEuclideanLin_one_apply_ks]
    _ = Matrix.toEuclideanLin (Φ t s) (g t) := toEuclideanLin_mul_apply_ks _ _ _
    _ = Matrix.toEuclideanLin (Φ t s) (x s) := by rw [hg_const, hgs]

/-- **Lemma 5.2 (`\cite[Lemma 13]{Silva}`, `Newintroresumida.tex:1226–1233`)**: for continuous
systems `x' = A(t)x` and `y' = B(t)y` with evolution families `Φ` and `Ψ` and a nonuniform Lyapunov
matrix function `S`, bidirectional solution transport, evolution-operator intertwining
`Φ(t, s) S(s) = S(t) Ψ(t, s)`, and the matrix differential equation `S'(t) = A(t) S(t) - S(t) B(t)`
are pairwise equivalent (`List.TFAE`). -/
theorem cont_kinematic_similarity_tfae {d : ℕ} {μ : ContinuousGrowthRate} {ε M : ℝ}
    {A B S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Φ Ψ : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hΦ : IsContEvolutionFamily A Φ) (hΨ : IsContEvolutionFamily B Ψ)
    (hS : IsNonuniformLyapunovMatrix μ ε M S) :
    List.TFAE
      [(∀ y, IsContSolution B y →
          IsContSolution A (fun t ↦ Matrix.toEuclideanLin (S t) (y t))) ∧
        (∀ x, IsContSolution A x →
          IsContSolution B (fun t ↦ Matrix.toEuclideanLin ((S t)⁻¹) (x t))),
       ∀ t s : ℝ, Φ t s * S s = S t * Ψ t s,
       ∀ t : ℝ, deriv S t = A t * S t - S t * B t] := by
  rcases isNonuniformLyapunovMatrix_iff.mp hS with ⟨_, _, hSdiff, hSunit, _⟩
  rcases isContEvolutionFamily_iff.mp hΦ with ⟨hΦdiff, hΦself, _, hΦderiv⟩
  rcases isContEvolutionFamily_iff.mp hΨ with ⟨hΨdiff, hΨself, _, hΨderiv⟩
  tfae_have 1 → 2 := by
    rintro ⟨hBA, _⟩ t s
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    let y : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ Matrix.toEuclideanLin (Ψ u s) v
    have hy : IsContSolution B y := isContEvolutionFamily_isContSolution_col hΨ s v
    have hz : IsContSolution A (fun u ↦ Matrix.toEuclideanLin (S u) (y u)) := hBA y hy
    have huniq := isContEvolutionFamily_unique hΦ hz t s
    dsimp only [y] at huniq
    rw [hΨself s, toEuclideanLin_one_apply_ks, ← toEuclideanLin_mul_apply_ks,
      ← toEuclideanLin_mul_apply_ks] at huniq
    exact huniq.symm
  tfae_have 2 → 3 := by
    intro hinter t
    have hlhs : HasDerivAt (fun u ↦ Φ u t * S t) (A t * S t) t := by
      have h1 : HasDerivAt (fun u ↦ Φ u t) (A t * Φ t t) t := by
        rw [← hΦderiv t t]
        exact (hΦdiff t t).hasDerivAt
      simpa only [hΦself t, mul_one] using h1.mul_const (S t)
    have hrhs : HasDerivAt (fun u ↦ S u * Ψ u t) (deriv S t + S t * B t) t := by
      have h1 : HasDerivAt (fun u ↦ Ψ u t) (B t * Ψ t t) t := by
        rw [← hΨderiv t t]
        exact (hΨdiff t t).hasDerivAt
      have hprod : HasDerivAt (fun u ↦ S u * Ψ u t)
          (deriv S t * Ψ t t + S t * (B t * Ψ t t)) t :=
        (hSdiff t).hasDerivAt.mul h1
      rwa [hΨself t, mul_one, mul_one] at hprod
    have heq_fun : (fun u ↦ Φ u t * S t) = fun u ↦ S u * Ψ u t :=
      funext fun u ↦ hinter u t
    rw [heq_fun] at hlhs
    have heq_deriv := hrhs.unique hlhs
    exact eq_sub_of_add_eq heq_deriv
  tfae_have 3 → 1 := by
    intro hode
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · rcases isContSolution_iff.mp hy with ⟨hydiff, hyderiv⟩
      have h_at : ∀ t : ℝ,
          HasDerivAt (fun u ↦ Matrix.toEuclideanLin (S u) (y u))
            (Matrix.toEuclideanLin (A t) (Matrix.toEuclideanLin (S t) (y t))) t := by
        intro t
        have hSt : HasDerivAt S (A t * S t - S t * B t) t := by
          rw [← hode t]
          exact (hSdiff t).hasDerivAt
        have hyt : HasDerivAt y (Matrix.toEuclideanLin (B t) (y t)) t := by
          rw [← hyderiv t]
          exact (hydiff t).hasDerivAt
        have hsum := hasDerivAt_toEuclideanLin hSt hyt
        have halg :
            Matrix.toEuclideanLin (A t * S t - S t * B t) (y t) +
              Matrix.toEuclideanLin (S t) (Matrix.toEuclideanLin (B t) (y t)) =
              Matrix.toEuclideanLin (A t) (Matrix.toEuclideanLin (S t) (y t)) := by
          rw [map_sub, LinearMap.sub_apply, ← toEuclideanLin_mul_apply_ks (S t) (B t),
            sub_add_cancel, toEuclideanLin_mul_apply_ks]
        rwa [halg] at hsum
      exact ⟨fun t ↦ (h_at t).differentiableAt, fun t ↦ (h_at t).deriv⟩
    · rcases isContSolution_iff.mp hx with ⟨hxdiff, hxderiv⟩
      have h_at : ∀ t : ℝ,
          HasDerivAt (fun u ↦ Matrix.toEuclideanLin ((S u)⁻¹) (x u))
            (Matrix.toEuclideanLin (B t) (Matrix.toEuclideanLin ((S t)⁻¹) (x t))) t := by
        intro t
        have hSinv_t := hasDerivAt_nonsing_inv hSdiff hSunit t
        have hdet : IsUnit (S t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hSunit t)
        have hinv_alg :
            -(S t)⁻¹ * deriv S t * (S t)⁻¹ = B t * (S t)⁻¹ - (S t)⁻¹ * A t := by
          have h1 : (S t)⁻¹ * (S t * B t) * (S t)⁻¹ = B t * (S t)⁻¹ := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
          have h2 : (S t)⁻¹ * (A t * S t) * (S t)⁻¹ = (S t)⁻¹ * A t := by
            rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]
          calc -(S t)⁻¹ * deriv S t * (S t)⁻¹
              = -((S t)⁻¹ * (A t * S t) * (S t)⁻¹ - (S t)⁻¹ * (S t * B t) * (S t)⁻¹) := by
                  rw [hode t, neg_mul, neg_mul, mul_sub, sub_mul]
            _ = B t * (S t)⁻¹ - (S t)⁻¹ * A t := by rw [h2, h1, neg_sub]
        rw [hinv_alg] at hSinv_t
        have hxt : HasDerivAt x (Matrix.toEuclideanLin (A t) (x t)) t := by
          rw [← hxderiv t]
          exact (hxdiff t).hasDerivAt
        have hsum := hasDerivAt_toEuclideanLin hSinv_t hxt
        have halg :
            Matrix.toEuclideanLin (B t * (S t)⁻¹ - (S t)⁻¹ * A t) (x t) +
              Matrix.toEuclideanLin ((S t)⁻¹) (Matrix.toEuclideanLin (A t) (x t)) =
              Matrix.toEuclideanLin (B t) (Matrix.toEuclideanLin ((S t)⁻¹) (x t)) := by
          rw [map_sub, LinearMap.sub_apply, ← toEuclideanLin_mul_apply_ks ((S t)⁻¹) (A t),
            sub_add_cancel, toEuclideanLin_mul_apply_ks]
        rwa [halg] at hsum
      exact ⟨fun t ↦ (h_at t).differentiableAt, fun t ↦ (h_at t).deriv⟩
  tfae_finish

/-- Concrete scalar-multiple autonomous evolution family `Φ(t, s) = exp (c * (t - s)) • 1`
witnessing non-vacuity of `IsContEvolutionFamily` and `AreUniformlyContKinematicallySimilar`. -/
noncomputable def contScalarEvolutionFamily (d : ℕ) (c : ℝ) (t s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (c * (t - s)) • 1

/-- `contScalarEvolutionFamily d c` is a valid continuous evolution family for the constant system
`t ↦ c • 1`, and every system is uniformly kinematically similar to itself via `S(t) = 1`. -/
theorem isContEvolutionFamily_contScalar_and_refl (d : ℕ) (c : ℝ) (μ : ContinuousGrowthRate)
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsContEvolutionFamily (fun _ ↦ c • (1 : Matrix (Fin d) (Fin d) ℝ))
        (contScalarEvolutionFamily d c) ∧
      AreUniformlyContKinematicallySimilar μ A A := by
  refine ⟨?_, ?_⟩
  · rw [isContEvolutionFamily_iff]
    have hlin : ∀ t s : ℝ,
        HasDerivAt (fun u ↦ Real.exp (c * (u - s)) • (1 : Matrix (Fin d) (Fin d) ℝ))
          ((c * Real.exp (c * (t - s))) • 1) t := by
      intro t s
      have h1 : HasDerivAt (fun u ↦ c * (u - s)) (c * 1) t :=
        ((hasDerivAt_id' t).sub_const s).const_mul c
      rw [mul_one] at h1
      have h2 : HasDerivAt (fun u ↦ Real.exp (c * (u - s))) (Real.exp (c * (t - s)) * c) t :=
        h1.exp
      have h3 := h2.smul_const (1 : Matrix (Fin d) (Fin d) ℝ)
      rwa [mul_comm] at h3
    refine ⟨fun s u ↦ (hlin u s).differentiableAt, fun t ↦ by simp [contScalarEvolutionFamily],
      fun t r s ↦ ?_, fun t s ↦ ?_⟩
    · simp only [contScalarEvolutionFamily, smul_mul_smul_comm, mul_one, ← Real.exp_add]
      congr 2
      ring
    · rw [show contScalarEvolutionFamily d c =
          fun u v ↦ Real.exp (c * (u - v)) • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl,
        (hlin t s).deriv]
      simp only [smul_mul_smul_comm, mul_one]
  · have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by simp
    refine ⟨fun _ ↦ 1, ⟨max 1 ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖, le_rfl,
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), differentiable_const 1, fun _ ↦ isUnit_one,
      fun t ↦ ?_⟩, ?_, ?_⟩
    · simp only [mul_zero, Real.rpow_zero, mul_one, hinv1]
      exact ⟨le_max_right _ _, le_max_right _ _⟩
    · intro y hy
      simpa only [toEuclideanLin_one_apply_ks] using hy
    · intro x hx
      simpa only [hinv1, toEuclideanLin_one_apply_ks] using hx

/-! ### Subsection 5.2: Discrete weak kinematic similarity and Example 5.8 -/

/-- A discrete matrix sequence `S : ℤ → GL_d(ℝ)` is **weakly nondegenerate** with growth base
`ε ≥ 1` and constant `M > 0` (`Definition 5.3`,
`\cite[Def.~3.3]{Chu2}`) if `‖S k‖ ≤ M * ε ^ |k|` and `‖(S k)⁻¹‖ ≤ M * ε ^ |k|` for all `k ∈ ℤ`. -/
def IsWeaklyNondegenerate {d : ℕ} (ε M : ℝ) (S : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  1 ≤ ε ∧ 0 < M ∧ (∀ k : ℤ, IsUnit (S k)) ∧
    ∀ k : ℤ, ‖S k‖ ≤ M * ε ^ |(k : ℝ)| ∧ ‖(S k)⁻¹‖ ≤ M * ε ^ |(k : ℝ)|

@[simp, grind =]
lemma isWeaklyNondegenerate_iff {d : ℕ} {ε M : ℝ} {S : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    IsWeaklyNondegenerate ε M S ↔
      1 ≤ ε ∧ 0 < M ∧ (∀ k : ℤ, IsUnit (S k)) ∧
        ∀ k : ℤ, ‖S k‖ ≤ M * ε ^ |(k : ℝ)| ∧ ‖(S k)⁻¹‖ ≤ M * ε ^ |(k : ℝ)| := by rfl

/-- A discrete matrix sequence `S : ℤ → GL_d(ℝ)` is **`μ`-weakly nondegenerate** with error
exponent `θ ≥ 0` and constant `M > 0` (`Remark 5.4`, and Subsection 5.3) if
`‖S k‖ ≤ M * μ(k)^{sgn(k) θ}` and `‖(S k)⁻¹‖ ≤ M * μ(k)^{sgn(k) θ}` for all `k ∈ ℤ`. -/
def IsMuWeaklyNondegenerate {d : ℕ} (μ : DiscreteGrowthRate) (θ M : ℝ)
    (S : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 ≤ θ ∧ 0 < M ∧ (∀ k : ℤ, IsUnit (S k)) ∧
    ∀ k : ℤ, ‖S k‖ ≤ M * (μ k) ^ (intSign k * θ) ∧ ‖(S k)⁻¹‖ ≤ M * (μ k) ^ (intSign k * θ)

@[simp, grind =]
lemma isMuWeaklyNondegenerate_iff {d : ℕ} {μ : DiscreteGrowthRate} {θ M : ℝ}
    {S : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    IsMuWeaklyNondegenerate μ θ M S ↔
      0 ≤ θ ∧ 0 < M ∧ (∀ k : ℤ, IsUnit (S k)) ∧
        ∀ k : ℤ,
          ‖S k‖ ≤ M * (μ k) ^ (intSign k * θ) ∧
            ‖(S k)⁻¹‖ ≤ M * (μ k) ^ (intSign k * θ) := by rfl

/-- **Remark 5.4**: for `μ = expGrowthRate` and `ε = exp θ`, `μ`-weak
nondegeneracy coincides with multiplicative weak nondegeneracy `M * ε ^ |k|`. -/
theorem isMuWeaklyNondegenerate_expGrowthRate_iff {d : ℕ} {θ M : ℝ}
    {S : ℤ → Matrix (Fin d) (Fin d) ℝ} :
    IsMuWeaklyNondegenerate expGrowthRate θ M S ↔ IsWeaklyNondegenerate (Real.exp θ) M S := by
  rw [isMuWeaklyNondegenerate_iff, isWeaklyNondegenerate_iff, Real.one_le_exp_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun k ↦ ?_
  have heq : (expGrowthRate k) ^ (intSign k * θ) = (Real.exp θ) ^ |(k : ℝ)| := by
    rw [expGrowthRate_rpow_intSign, ← Real.exp_mul]
  rw [heq]

/-- Discrete weak kinematic similarity with growth base `ε ≥ 1` (`Definition 5.5`,
`Newintroresumida.tex:1263–1268`). -/
def AreWeaklyKinematicallySimilar {d : ℕ} (ε : ℝ)
    (A B : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (S : ℤ → Matrix (Fin d) (Fin d) ℝ) (M : ℝ),
    IsWeaklyNondegenerate ε M S ∧ ∀ k : ℤ, S (k + 1) * B k = A k * S k

/-- Discrete `μ`-weak kinematic similarity with error exponent `θ` witnessed by `S`
(Subsection 5.3, `Newintroresumida.tex:1408`). -/
def AreMuWeaklyKinematicallySimilarWith {d : ℕ} (μ : DiscreteGrowthRate) (θ : ℝ)
    (A B S : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∃ M : ℝ, IsMuWeaklyNondegenerate μ θ M S) ∧ ∀ k : ℤ, S (k + 1) * B k = A k * S k

/-- Discrete `μ`-weak kinematic similarity with error exponent `θ`. -/
def AreMuWeaklyKinematicallySimilar {d : ℕ} (μ : DiscreteGrowthRate) (θ : ℝ)
    (A B : ℤ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ S : ℤ → Matrix (Fin d) (Fin d) ℝ, AreMuWeaklyKinematicallySimilarWith μ θ A B S

/-- The false invariance assertion of `\cite[Cor.~3.9]{Chu2}` (`Corollary 5.6`):
weak kinematic similarity (even with the exact nonuniform error parameter `ε = exp θ` of `NED`)
preserves `Σ_NED`. -/
def ChuWeakKSInvarianceClaim : Prop :=
  ∀ (d : ℕ) (A B : ℤ → Matrix (Fin d) (Fin d) ℝ) (θ : ℝ),
    HasNMuBoundedGrowth expGrowthRate θ A →
    AreWeaklyKinematicallySimilar (Real.exp θ) A B →
    nmuSpectrum expGrowthRate A = nmuSpectrum expGrowthRate B

/-- **Example 5.8, Claim 1**: for `0 ≤ ω` and `0 ≤ a`, the scalar
cosine-oscillation system `x(n + 1) = cosOscStep ω a n * x(n)` satisfies nonuniform exponential
bounded growth with constants `K_hat = exp (2 * a)`, growth rate `ω + a`, and nonuniform error
exponent `2 * a`. -/
theorem cosOsc_hasBoundedGrowthWith {ω a : ℝ} (hω : 0 ≤ ω) (ha : 0 ≤ a) :
    HasBoundedGrowthWith expGrowthRate (2 * a) (Real.exp (2 * a)) (ω + a)
      (scalarSystem (cosOscStep ω a)) := by
  have hne : ∀ m : ℤ, cosOscStep ω a m ≠ 0 := cosOscStep_ne_zero ω a
  rw [hasBoundedGrowthWith_iff]
  refine ⟨fun i ↦ isUnit_scalarSystem (hne i), by linarith,
    Real.one_le_exp (by linarith), by linarith, fun k n ↦ ?_⟩
  have hcos_div : cosOscEvol ω a k 0 / cosOscEvol ω a n 0 = cosOscEvol ω a k n := by
    rw [div_eq_iff (cosOscEvol_ne_zero ω a n 0), cosOscEvol_comp]
  rw [norm_evolOp_scalarSystem_of_fundamental hne (fun m ↦ cosOscEvol_pos ω a m 0)
      (fun m ↦ cosOscEvol_add_one_left ω a m 0),
    hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
  rcases lt_trichotomy (k - n) 0 with hlt | heq | hgt
  · have hkn : k ≤ n := (sub_neg.mp hlt).le
    rw [intSign_of_neg hlt]
    have hexp : (-1 * (ω + a)) * ((k : ℝ) - (n : ℝ)) = (-ω - a) * ((k : ℝ) - (n : ℝ)) := by ring
    rw [hexp]
    exact cosOscEvol_le_of_ge ha hkn
  · have hkn_eq : k = n := sub_eq_zero.mp heq
    subst hkn_eq
    rw [sub_self, intSign_zero, zero_mul, sub_self, mul_zero, Real.exp_zero,
      mul_one, cosOscEvol_self]
    exact le_trans (Real.one_le_exp (by linarith))
      (le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp (mul_nonneg (by linarith) (abs_nonneg _))))
  · have hnk : n ≤ k := (sub_pos.mp hgt).le
    rw [intSign_of_pos hgt, one_mul]
    exact le_trans (cosOscEvol_le_of_le ha hnk)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (Int.cast_le.mpr hnk))))
          (Real.exp_pos _).le)
        (Real.exp_pos _).le)

/-- **Example 5.8, Claim 2 (`\label{773}`, `Newintroresumida.tex:1351–1368`)**: for `0 < a`, the
nonuniform exponential dichotomy spectrum of `A = scalarSystem (cosOscStep ω a)` is
`[-ω - 3a, -ω + 3a]`, with optimal stable ratio `st_1^γ = -ω - γ + 3a` for `γ > -ω + 3a` and
optimal unstable ratio `un_0^γ = -ω - γ - 3a` for `γ < -ω - 3a`. -/
theorem cosOsc_nmuSpectrum_and_optimalRatios {ω a : ℝ} (ha : 0 < a) :
    nmuSpectrum expGrowthRate (scalarSystem (cosOscStep ω a)) =
        Set.Icc (-ω - 3 * a) (-ω + 3 * a) ∧
      (∀ γ : ℝ, -ω + 3 * a < γ →
        weightedOptimalStableRatio expGrowthRate (scalarSystem (cosOscStep ω a))
          (fun _ ↦ 1) γ = -ω - γ + 3 * a) ∧
      (∀ γ : ℝ, γ < -ω - 3 * a →
        weightedOptimalUnstableRatio expGrowthRate (scalarSystem (cosOscStep ω a))
          (fun _ ↦ 0) γ = -ω - γ - 3 * a) := by
  refine ⟨(cosOsc_spectra ha).2.2.1, fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [weightedOptimalStableRatio_eq, weightedSystem_expGrowthRate_cosOsc,
      optimalStableRatio_eq]
    have hne_step : ∀ m : ℤ, cosOscStep (ω + γ) a m ≠ 0 := cosOscStep_ne_zero (ω + γ) a
    have hmem_witness : (-ω - γ + 3 * a) ∈
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ''
          stableRegion expGrowthRate (scalarSystem (cosOscStep (ω + γ) a)) (fun _ ↦ 1) := by
      refine ⟨(-(ω + γ) + a, 2 * a), mem_stableRegion_iff.mpr ⟨1, 0, admitsNMuDWith_iff.mpr
        ⟨by linarith, zero_lt_one, by linarith, le_rfl, by linarith, by norm_num,
          Real.exp (2 * a),
          hasDichotomyBounds_one_of_fwd (Real.one_le_exp (by linarith)) (fun k n hnk ↦ ?_) 1 0⟩⟩,
        by ring⟩
      have hcos_div : cosOscEvol (ω + γ) a k 0 / cosOscEvol (ω + γ) a n 0 =
          cosOscEvol (ω + γ) a k n := by
        rw [div_eq_iff (cosOscEvol_ne_zero (ω + γ) a n 0), cosOscEvol_comp]
      rw [← evolOp_of_le _ hnk,
        norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω + γ) a m 0)
          (fun m ↦ cosOscEvol_add_one_left (ω + γ) a m 0),
        hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
      exact cosOscEvol_le_of_le ha.le hnk
    have hlb : ∀ r ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) ''
        stableRegion expGrowthRate (scalarSystem (cosOscStep (ω + γ) a)) (fun _ ↦ 1),
        -ω - γ + 3 * a ≤ r := by
      rintro _ ⟨⟨α, θ⟩, hmem_st, rfl⟩
      rcases mem_stableRegion_iff.mp hmem_st with ⟨β, ν, hD⟩
      rcases admitsNMuDWith_iff.mp hD with ⟨_, _, _, _, _, _, K, hB⟩
      rcases hasDichotomyBounds_iff.mp hB with ⟨_, hK, hfwd, _⟩
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hle : ∀ k n : ℤ, n ≤ k →
          Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol (ω + γ) a k n ≤
            K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|) := by
        intro k n hnk
        have hf := hfwd k n hnk
        have hcos_div : cosOscEvol (ω + γ) a k 0 / cosOscEvol (ω + γ) a n 0 =
            cosOscEvol (ω + γ) a k n := by
          rw [div_eq_iff (cosOscEvol_ne_zero (ω + γ) a n 0), cosOscEvol_comp]
        rw [mul_one, ← evolOp_of_le _ hnk,
          norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω + γ) a m 0)
            (fun m ↦ cosOscEvol_add_one_left (ω + γ) a m 0),
          hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hf
        simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hf
      have h1 := le_alpha_of_cosOsc_fwd hK0 hle
      have h2 := two_mul_le_theta_of_cosOsc_fwd hK0 hle
      linarith
    exact le_antisymm (csInf_le ⟨-ω - γ + 3 * a, hlb⟩ hmem_witness)
      (le_csInf ⟨_, hmem_witness⟩ hlb)
  · rw [weightedOptimalUnstableRatio_eq, weightedSystem_expGrowthRate_cosOsc,
      optimalUnstableRatio_eq]
    have hne_step : ∀ m : ℤ, cosOscStep (ω + γ) a m ≠ 0 := cosOscStep_ne_zero (ω + γ) a
    have hA_unit : ∀ m : ℤ, IsUnit (scalarSystem (cosOscStep (ω + γ) a) m) := fun m ↦
      isUnit_scalarSystem (hne_step m)
    have hmem_witness : (-ω - γ - 3 * a) ∈
        (fun p : ℝ × ℝ ↦ p.1 - p.2) ''
          unstableRegion expGrowthRate (scalarSystem (cosOscStep (ω + γ) a)) (fun _ ↦ 0) := by
      refine ⟨(-(ω + γ) - a, 2 * a), mem_unstableRegion_iff.mpr ⟨-1, 0, admitsNMuDWith_iff.mpr
        ⟨by norm_num, by linarith, le_rfl, by linarith, by norm_num, by linarith,
          Real.exp (2 * a),
          hasDichotomyBounds_zero_of_bwd hA_unit (Real.one_le_exp (by linarith))
            (fun k n hkn ↦ ?_) (-1) 0⟩⟩,
        by ring⟩
      have hcos_div : cosOscEvol (ω + γ) a k 0 / cosOscEvol (ω + γ) a n 0 =
          cosOscEvol (ω + γ) a k n := by
        rw [div_eq_iff (cosOscEvol_ne_zero (ω + γ) a n 0), cosOscEvol_comp]
      rw [norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω + γ) a m 0)
          (fun m ↦ cosOscEvol_add_one_left (ω + γ) a m 0),
        hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
      exact cosOscEvol_le_of_ge ha.le hkn
    have hub : ∀ r ∈ (fun p : ℝ × ℝ ↦ p.1 - p.2) ''
        unstableRegion expGrowthRate (scalarSystem (cosOscStep (ω + γ) a)) (fun _ ↦ 0),
        r ≤ -ω - γ - 3 * a := by
      rintro _ ⟨⟨β, ν⟩, hmem_un, rfl⟩
      rcases mem_unstableRegion_iff.mp hmem_un with ⟨α, θ, hD⟩
      rcases admitsNMuDWith_iff.mp hD with ⟨_, _, _, _, _, _, K, hB⟩
      rw [hasDichotomyBounds_iff_evolOp hA_unit] at hB
      rcases hB with ⟨_, hK, _, hbwd⟩
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hle : ∀ k n : ℤ, k ≤ n →
          Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol (ω + γ) a k n ≤
            K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|) := by
        intro k n hkn
        have hb := hbwd k n hkn
        have hcos_div : cosOscEvol (ω + γ) a k 0 / cosOscEvol (ω + γ) a n 0 =
            cosOscEvol (ω + γ) a k n := by
          rw [div_eq_iff (cosOscEvol_ne_zero (ω + γ) a n 0), cosOscEvol_comp]
        rw [sub_zero, mul_one,
          norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω + γ) a m 0)
            (fun m ↦ cosOscEvol_add_one_left (ω + γ) a m 0),
          hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hb
        simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hb
      have h1 := beta_le_of_cosOsc_bwd hK0 hle
      have h2 := two_mul_le_nu_of_cosOsc_bwd hK0 hle
      linarith
    exact le_antisymm (csSup_le ⟨_, hmem_witness⟩ hub)
      (le_csSup ⟨-ω - γ - 3 * a, hub⟩ hmem_witness)

/-- **Example 5.8, Claim 3**: for `0 ≤ a`, `S(n) = exp (-a * n)`
makes `A = scalarSystem (cosOscStep ω a)` and `B = scalarSystem (cosOscStep (ω - a) a)` both
weakly kinematically similar with base `exp (2 * a)` and `expGrowthRate`-weakly kinematically
similar with exact nonuniform error exponent `θ = 2 * a` and constant `M = 1`. -/
theorem cosOsc_shift_weaklyKinematicallySimilar (ω : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    let A := scalarSystem (cosOscStep ω a)
    let B := scalarSystem (cosOscStep (ω - a) a)
    let S := scalarSystem (fun n : ℤ ↦ Real.exp (-a * (n : ℝ)))
    IsWeaklyNondegenerate (Real.exp (2 * a)) 1 S ∧
      AreMuWeaklyKinematicallySimilarWith expGrowthRate (2 * a) A B S ∧
      AreWeaklyKinematicallySimilar (Real.exp (2 * a)) A B := by
  intro A B S
  have hS_mu : IsMuWeaklyNondegenerate expGrowthRate (2 * a) 1 S := by
    rw [isMuWeaklyNondegenerate_iff]
    refine ⟨by linarith, zero_lt_one,
      fun k ↦ isUnit_scalarSystem (Real.exp_ne_zero _), fun k ↦ ?_⟩
    have hnorm : ‖S k‖ = Real.exp (-a * (k : ℝ)) := by
      rw [norm_scalarSystem, abs_of_pos (Real.exp_pos _)]
    have hinv_eq : (S k)⁻¹ = scalarSystem (fun n : ℤ ↦ Real.exp (a * (n : ℝ))) k := by
      dsimp only [S]
      rw [scalarSystem_inv (Real.exp_ne_zero _)]
      simp only [scalarSystem_apply, ← Real.exp_neg, neg_mul, neg_neg]
    have hnorm_inv : ‖(S k)⁻¹‖ = Real.exp (a * (k : ℝ)) := by
      rw [hinv_eq, norm_scalarSystem, abs_of_pos (Real.exp_pos _)]
    rw [hnorm, hnorm_inv, one_mul, expGrowthRate_rpow_intSign]
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · have h1 : -(k : ℝ) ≤ |(k : ℝ)| := neg_le_abs (k : ℝ)
      nlinarith [abs_nonneg (k : ℝ)]
    · have h1 : (k : ℝ) ≤ |(k : ℝ)| := le_abs_self (k : ℝ)
      nlinarith [abs_nonneg (k : ℝ)]
  have hinter : ∀ k : ℤ, S (k + 1) * B k = A k * S k := by
    intro k
    dsimp only [S, A, B]
    rw [scalarSystem_apply, scalarSystem_apply, scalarSystem_apply, scalarSystem_apply,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.diagonal_apply_eq]
    exact cosOscStep_intertwine_shift ω a k
  have hS_weak : IsWeaklyNondegenerate (Real.exp (2 * a)) 1 S :=
    isMuWeaklyNondegenerate_expGrowthRate_iff.mp hS_mu
  exact ⟨hS_weak, ⟨⟨1, hS_mu⟩, hinter⟩, ⟨S, 1, hS_weak, hinter⟩⟩

/-- Chu et al.'s stricter nonuniform exponential dichotomy spectrum (`\cite{Chu2}`,
`Newintroresumida.tex:1243, 1276`), defined using `α + 2 * θ < 0` and `0 < β - 2 * ν`. -/
def chuSpectrum {d : ℕ} (A : ℤ → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | ¬ ∃ P α β θ ν,
    AdmitsSNMuDWith expGrowthRate (weightedSystem expGrowthRate γ A) P α β θ ν ∧
      α + 2 * θ < 0 ∧ 0 < β - 2 * ν}

@[grind =]
lemma mem_chuSpectrum_iff {d : ℕ} {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ chuSpectrum A ↔ ¬ ∃ P α β θ ν,
      AdmitsSNMuDWith expGrowthRate (weightedSystem expGrowthRate γ A) P α β θ ν ∧
        α + 2 * θ < 0 ∧ 0 < β - 2 * ν := by rfl

/-- **Example 5.8, Claim 4, Conclusion, and Remark 5.11 (`\label{773}`, `Newintroresumida.tex:1276,
1384–1396, 1448`)**: for `0 < a < ω < 3a`, `A = scalarSystem (cosOscStep ω a)` and
`B = scalarSystem (cosOscStep (ω - a) a)` are weakly kinematically similar with exact nonuniform
error `ε = exp (2a)`, yet fail to share ANY of their nonuniform spectra (`Σ_NED`, `Σ_sNED`,
`Σ_sNED^UPP`, or Chu et al.'s stricter `chuSpectrum`). -/
theorem cosOsc_shift_spectra_noninvariance {ω a : ℝ} (ha : 0 < a) (haω : a < ω) :
    let A := scalarSystem (cosOscStep ω a)
    let B := scalarSystem (cosOscStep (ω - a) a)
    HasNMuBoundedGrowth expGrowthRate (2 * a) A ∧
      AreWeaklyKinematicallySimilar (Real.exp (2 * a)) A B ∧
      nmuSpectrum expGrowthRate A = Set.Icc (-ω - 3 * a) (-ω + 3 * a) ∧
      nmuSpectrum expGrowthRate B = Set.Icc (-ω - 2 * a) (-ω + 4 * a) ∧
      nmuSpectrum expGrowthRate A ≠ nmuSpectrum expGrowthRate B ∧
      sNmuSpectrum expGrowthRate A ≠ sNmuSpectrum expGrowthRate B ∧
      uppSNmuSpectrum expGrowthRate A ≠ uppSNmuSpectrum expGrowthRate B ∧
      chuSpectrum A = Set.Icc (-ω - 5 * a) (-ω + 5 * a) ∧
      chuSpectrum B = Set.Icc (-ω - 4 * a) (-ω + 6 * a) ∧
      chuSpectrum A ≠ chuSpectrum B := by
  intro A B
  have hBG : HasNMuBoundedGrowth expGrowthRate (2 * a) A :=
    hasNMuBoundedGrowth_iff.mpr ⟨by linarith, Real.exp (2 * a), ω + a,
      cosOsc_hasBoundedGrowthWith (by linarith) ha.le⟩
  have hWKS : AreWeaklyKinematicallySimilar (Real.exp (2 * a)) A B :=
    (cosOsc_shift_weaklyKinematicallySimilar ω ha.le).2.2
  obtain ⟨hsA, huppA, hnmuA, _⟩ := cosOsc_spectra (ω := ω) ha
  obtain ⟨hsB, huppB, hnmuB, _⟩ := cosOsc_spectra (ω := ω - a) ha
  have hnmuB' : nmuSpectrum expGrowthRate B = Set.Icc (-ω - 2 * a) (-ω + 4 * a) := by
    dsimp only [B]
    rw [hnmuB]
    congr 1 <;> ring
  have hnmu_ne : nmuSpectrum expGrowthRate A ≠ nmuSpectrum expGrowthRate B := by
    intro heq
    have hmem : -ω - 3 * a ∈ Set.Icc (-ω - 3 * a) (-ω + 3 * a) := ⟨le_rfl, by linarith⟩
    rw [← hnmuA, heq, hnmuB', Set.mem_Icc] at hmem
    linarith [hmem.1]
  have hs_ne : sNmuSpectrum expGrowthRate A ≠ sNmuSpectrum expGrowthRate B := by
    intro heq
    have hmem : -ω - a ∈ Set.Icc (-ω - a) (-ω + a) := ⟨le_rfl, by linarith⟩
    dsimp only [A, B] at heq
    rw [← hsA, heq, hsB, Set.mem_Icc] at hmem
    linarith [hmem.1]
  have hupp_ne : uppSNmuSpectrum expGrowthRate A ≠ uppSNmuSpectrum expGrowthRate B := by
    intro heq
    have hmem : -ω - a ∈ Set.Icc (-ω - a) (-ω + a) := ⟨le_rfl, by linarith⟩
    dsimp only [A, B] at heq
    rw [← huppA, heq, huppB, Set.mem_Icc] at hmem
    linarith [hmem.1]
  have hchu : ∀ ω' : ℝ,
      chuSpectrum (scalarSystem (cosOscStep ω' a)) = Set.Icc (-ω' - 5 * a) (-ω' + 5 * a) := by
    intro ω'
    ext γ
    rw [mem_chuSpectrum_iff, weightedSystem_expGrowthRate_cosOsc, Set.mem_Icc]
    have hne_step : ∀ m : ℤ, cosOscStep (ω' + γ) a m ≠ 0 := cosOscStep_ne_zero (ω' + γ) a
    have hA_unit : ∀ m : ℤ, IsUnit (scalarSystem (cosOscStep (ω' + γ) a) m) := fun m ↦
      isUnit_scalarSystem (hne_step m)
    constructor
    · intro hnot
      by_contra! hout
      by_cases hge : -ω' - 5 * a ≤ γ
      · have hgt : -ω' + 5 * a < γ := hout hge
        refine hnot ⟨fun _ ↦ 1, -(ω' + γ) + a, 1, 2 * a, 0, admitsSNMuDWith_iff.mpr
          ⟨by linarith, zero_lt_one, by linarith, le_rfl, Real.exp (2 * a),
            hasDichotomyBounds_one_of_fwd (Real.one_le_exp (by linarith)) (fun k n hnk ↦ ?_) 1 0⟩,
          by linarith, by norm_num⟩
        have hcos_div : cosOscEvol (ω' + γ) a k 0 / cosOscEvol (ω' + γ) a n 0 =
            cosOscEvol (ω' + γ) a k n := by
          rw [div_eq_iff (cosOscEvol_ne_zero (ω' + γ) a n 0), cosOscEvol_comp]
        rw [← evolOp_of_le _ hnk,
          norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω' + γ) a m 0)
            (fun m ↦ cosOscEvol_add_one_left (ω' + γ) a m 0),
          hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
        exact cosOscEvol_le_of_le ha.le hnk
      · have hlt : γ < -ω' - 5 * a := not_le.mp hge
        refine hnot ⟨fun _ ↦ 0, -1, -(ω' + γ) - a, 0, 2 * a, admitsSNMuDWith_iff.mpr
          ⟨by norm_num, by linarith, le_rfl, by linarith, Real.exp (2 * a),
            hasDichotomyBounds_zero_of_bwd hA_unit (Real.one_le_exp (by linarith))
              (fun k n hkn ↦ ?_) (-1) 0⟩,
          by norm_num, by linarith⟩
        have hcos_div : cosOscEvol (ω' + γ) a k 0 / cosOscEvol (ω' + γ) a n 0 =
            cosOscEvol (ω' + γ) a k n := by
          rw [div_eq_iff (cosOscEvol_ne_zero (ω' + γ) a n 0), cosOscEvol_comp]
        rw [norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω' + γ) a m 0)
            (fun m ↦ cosOscEvol_add_one_left (ω' + γ) a m 0),
          hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign]
        exact cosOscEvol_le_of_ge ha.le hkn
    · rintro ⟨hlo, hhi⟩ ⟨P, α, β, θ, ν, hsD, hα2, hβ2⟩
      rcases admitsSNMuDWith_iff.mp hsD with ⟨_, _, _, _, K, hB⟩
      have hP := (hasDichotomyBounds_iff.mp hB).1
      have hK := (hasDichotomyBounds_iff.mp hB).2.1
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      rcases eq_one_or_eq_zero_of_isInvariantProjector_fin_one hP with rfl | rfl
      · have hfwd := (hasDichotomyBounds_iff.mp hB).2.2.1
        have hle : ∀ k n : ℤ, n ≤ k →
            Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol (ω' + γ) a k n ≤
              K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|) := by
          intro k n hnk
          have hf := hfwd k n hnk
          have hcos_div : cosOscEvol (ω' + γ) a k 0 / cosOscEvol (ω' + γ) a n 0 =
              cosOscEvol (ω' + γ) a k n := by
            rw [div_eq_iff (cosOscEvol_ne_zero (ω' + γ) a n 0), cosOscEvol_comp]
          rw [mul_one, ← evolOp_of_le _ hnk,
            norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω' + γ) a m 0)
              (fun m ↦ cosOscEvol_add_one_left (ω' + γ) a m 0),
            hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hf
          simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hf
        linarith [le_alpha_of_cosOsc_fwd hK0 hle, two_mul_le_theta_of_cosOsc_fwd hK0 hle]
      · have hbwd := ((hasDichotomyBounds_iff_evolOp hA_unit).mp hB).2.2.2
        have hle : ∀ k n : ℤ, k ≤ n →
            Real.exp (-0 * ((k : ℝ) - (n : ℝ))) * cosOscEvol (ω' + γ) a k n ≤
              K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|) := by
          intro k n hkn
          have hb := hbwd k n hkn
          have hcos_div : cosOscEvol (ω' + γ) a k 0 / cosOscEvol (ω' + γ) a n 0 =
              cosOscEvol (ω' + γ) a k n := by
            rw [div_eq_iff (cosOscEvol_ne_zero (ω' + γ) a n 0), cosOscEvol_comp]
          rw [sub_zero, mul_one,
            norm_evolOp_scalarSystem_of_fundamental hne_step (fun m ↦ cosOscEvol_pos (ω' + γ) a m 0)
              (fun m ↦ cosOscEvol_add_one_left (ω' + γ) a m 0),
            hcos_div, expGrowthRate_div_rpow, expGrowthRate_rpow_intSign] at hb
          simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hb
        linarith [beta_le_of_cosOsc_bwd hK0 hle, two_mul_le_nu_of_cosOsc_bwd hK0 hle]
  have hchuA : chuSpectrum A = Set.Icc (-ω - 5 * a) (-ω + 5 * a) := hchu ω
  have hchuB : chuSpectrum B = Set.Icc (-ω - 4 * a) (-ω + 6 * a) := by
    dsimp only [B]
    rw [hchu (ω - a)]
    congr 1 <;> ring
  have hchu_ne : chuSpectrum A ≠ chuSpectrum B := by
    intro heq
    have hmem : -ω - 5 * a ∈ Set.Icc (-ω - 5 * a) (-ω + 5 * a) := ⟨le_rfl, by linarith⟩
    rw [← hchuA, heq, hchuB, Set.mem_Icc] at hmem
    linarith [hmem.1]
  exact ⟨hBG, hWKS, hnmuA, hnmuB', hnmu_ne, hs_ne, hupp_ne, hchuA, hchuB, hchu_ne⟩

/-- Refutation of `\cite[Cor.~3.9]{Chu2}` (`Corollary 5.6`). -/
theorem not_chuWeakKSInvarianceClaim : ¬ ChuWeakKSInvarianceClaim := by
  intro hclaim
  have h := cosOsc_shift_spectra_noninvariance (ω := 2) (a := 1) zero_lt_one one_lt_two
  exact h.2.2.2.2.1 (hclaim 1 _ _ (2 * 1) h.1 h.2.1)

/-! ### Subsection 5.3: The non-invariance problem (`\label{774}`, Lemmas 5.9 & 5.10) -/

private lemma fwdEvol_intertwine_of_weakKS {d : ℕ}
    {A B S : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k : ℤ, IsUnit (S k))
    (hinter : ∀ k : ℤ, S (k + 1) * B k = A k * S k)
    {k n : ℤ} (hnk : n ≤ k) :
    fwdEvol B k n = (S k)⁻¹ * fwdEvol A k n * S n := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hnk
  induction m with
  | zero =>
      have hdet : IsUnit (S n).det := (Matrix.isUnit_iff_isUnit_det _).mp (hS n)
      simp [Matrix.nonsing_inv_mul _ hdet]
  | succ m ih =>
      have hle : n ≤ n + (m : ℤ) := by omega
      have hstep : n + ((m + 1 : ℕ) : ℤ) = n + (m : ℤ) + 1 := by omega
      have hdet_m : IsUnit (S (n + m)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hS (n + m))
      have hdet_s : IsUnit (S (n + m + 1)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hS (n + m + 1))
      have hB_eq : B (n + m) = (S (n + m + 1))⁻¹ * A (n + m) * S (n + m) := by
        calc B (n + m) = (S (n + m + 1))⁻¹ * (S (n + m + 1) * B (n + m)) := by
              rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet_s, one_mul]
          _ = (S (n + m + 1))⁻¹ * A (n + m) * S (n + m) := by
              rw [hinter (n + m), mul_assoc]
      rw [hstep, fwdEvol_add_one_left B hle, fwdEvol_add_one_left A hle, ih hle, hB_eq]
      calc ((S (n + ↑m + 1))⁻¹ * A (n + ↑m) * S (n + ↑m)) *
              ((S (n + ↑m))⁻¹ * fwdEvol A (n + ↑m) n * S n)
          = (S (n + ↑m + 1))⁻¹ * A (n + ↑m) * (S (n + ↑m) * (S (n + ↑m))⁻¹) *
              fwdEvol A (n + ↑m) n * S n := by simp only [mul_assoc]
        _ = (S (n + ↑m + 1))⁻¹ * (A (n + ↑m) * fwdEvol A (n + ↑m) n) * S n := by
              rw [Matrix.mul_nonsing_inv _ hdet_m, mul_one]
              simp only [mul_assoc]

private lemma rpow_intSign_fwd_transfer (μ : DiscreteGrowthRate) {θ : ℝ} (hθ : 0 ≤ θ)
    {k n : ℤ} (hnk : n ≤ k) :
    (μ k) ^ (intSign k * θ) * (μ n) ^ (intSign n * θ) ≤
      (μ k / μ n) ^ θ * (μ n) ^ (intSign n * (2 * θ)) := by
  have hk_le : (μ k) ^ (intSign k * θ) ≤ (μ k / μ n) ^ θ * (μ n) ^ (intSign n * θ) := by
    rw [Real.div_rpow (μ.nonneg k) (μ.nonneg n), div_eq_mul_inv, ← Real.rpow_neg (μ.nonneg n),
      mul_assoc, ← Real.rpow_add (μ.pos n)]
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · rw [intSign_of_neg hn_neg, neg_one_mul]
      have hneg_add : -θ + -θ = -(2 * θ) := by ring
      rw [hneg_add]
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · rw [intSign_of_neg hk_neg, neg_one_mul]
        calc (μ k) ^ (-θ)
            = (μ k) ^ (-θ) * 1 := (mul_one _).symm
          _ ≤ (μ k) ^ (-θ) * (μ k / μ n) ^ (2 * θ) :=
              mul_le_mul_of_nonneg_left
                (Real.one_le_rpow (μ.one_le_div_of_le hnk) (by linarith))
                (Real.rpow_nonneg (μ.nonneg k) _)
          _ = (μ k) ^ θ * (μ n) ^ (-(2 * θ)) := by
              rw [Real.div_rpow (μ.nonneg k) (μ.nonneg n), div_eq_mul_inv,
                ← Real.rpow_neg (μ.nonneg n), ← mul_assoc, ← Real.rpow_add (μ.pos k)]
              ring_nf
      · simp only [intSign_zero, zero_mul, Real.rpow_zero, μ.apply_zero, Real.one_rpow, one_mul,
          Real.rpow_neg (μ.nonneg n), ← Real.inv_rpow (μ.nonneg n)]
        exact Real.one_le_rpow ((one_le_inv₀ (μ.pos n)).mpr (μ.le_one_of_nonpos hn_neg.le))
          (by linarith)
      · rw [intSign_of_pos hk_pos, one_mul, Real.rpow_neg (μ.nonneg n),
          ← Real.inv_rpow (μ.nonneg n)]
        exact le_mul_of_one_le_right (Real.rpow_nonneg (μ.nonneg k) _)
          (Real.one_le_rpow ((one_le_inv₀ (μ.pos n)).mpr (μ.le_one_of_nonpos hn_neg.le))
            (by linarith))
    · simp only [intSign_zero, zero_mul, μ.apply_zero, Real.one_rpow, mul_one]
      rcases eq_or_lt_of_le hnk with rfl | hk_pos
      · simp
      · rw [intSign_of_pos hk_pos, one_mul]
    · have hk_pos : 0 < k := lt_of_lt_of_le hn_pos hnk
      rw [intSign_of_pos hn_pos, intSign_of_pos hk_pos, one_mul, neg_add_cancel, Real.rpow_zero,
        mul_one]
  calc (μ k) ^ (intSign k * θ) * (μ n) ^ (intSign n * θ)
      ≤ ((μ k / μ n) ^ θ * (μ n) ^ (intSign n * θ)) * (μ n) ^ (intSign n * θ) :=
        mul_le_mul_of_nonneg_right hk_le (Real.rpow_nonneg (μ.nonneg n) _)
    _ = (μ k / μ n) ^ θ * ((μ n) ^ (intSign n * θ) * (μ n) ^ (intSign n * θ)) := by ring
    _ = (μ k / μ n) ^ θ * (μ n) ^ (intSign n * (2 * θ)) := by
        rw [← Real.rpow_add (μ.pos n)]
        congr 2
        ring

private lemma rpow_intSign_bwd_transfer (μ : DiscreteGrowthRate) {θ : ℝ} (hθ : 0 ≤ θ)
    {k n : ℤ} (hkn : k ≤ n) :
    (μ k) ^ (intSign k * θ) * (μ n) ^ (intSign n * θ) ≤
      (μ k / μ n) ^ (-θ) * (μ n) ^ (intSign n * (2 * θ)) := by
  have hk_le : (μ k) ^ (intSign k * θ) ≤ (μ k / μ n) ^ (-θ) * (μ n) ^ (intSign n * θ) := by
    rw [Real.div_rpow (μ.nonneg k) (μ.nonneg n), div_eq_mul_inv, ← Real.rpow_neg (μ.nonneg n),
      neg_neg, mul_assoc, ← Real.rpow_add (μ.pos n)]
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have hk_neg : k < 0 := lt_of_le_of_lt hkn hn_neg
      rw [intSign_of_neg hn_neg, intSign_of_neg hk_neg, neg_one_mul, add_neg_cancel,
        Real.rpow_zero, mul_one]
    · simp only [intSign_zero, zero_mul, μ.apply_zero, Real.one_rpow, mul_one]
      rcases eq_or_lt_of_le hkn with rfl | hk_neg
      · simp
      · rw [intSign_of_neg hk_neg, neg_one_mul]
    · rw [intSign_of_pos hn_pos, one_mul]
      have hadd : θ + θ = 2 * θ := by ring
      rw [hadd]
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · rw [intSign_of_neg hk_neg, neg_one_mul]
        exact le_mul_of_one_le_right (Real.rpow_nonneg (μ.nonneg k) _)
          (Real.one_le_rpow (μ.one_le_of_nonneg hn_pos.le) (by linarith))
      · simp only [intSign_zero, zero_mul, Real.rpow_zero, μ.apply_zero, Real.one_rpow, one_mul]
        exact Real.one_le_rpow (μ.one_le_of_nonneg hn_pos.le) (by linarith)
      · rw [intSign_of_pos hk_pos, one_mul]
        calc (μ k) ^ θ
            = (μ k) ^ (-θ) * (μ k) ^ (2 * θ) := by
              rw [← Real.rpow_add (μ.pos k)]
              congr 1; ring
          _ ≤ (μ k) ^ (-θ) * (μ n) ^ (2 * θ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (μ.nonneg k) (μ.mono hkn) (by linarith))
                (Real.rpow_nonneg (μ.nonneg k) _)
  calc (μ k) ^ (intSign k * θ) * (μ n) ^ (intSign n * θ)
      ≤ ((μ k / μ n) ^ (-θ) * (μ n) ^ (intSign n * θ)) * (μ n) ^ (intSign n * θ) :=
        mul_le_mul_of_nonneg_right hk_le (Real.rpow_nonneg (μ.nonneg n) _)
    _ = (μ k / μ n) ^ (-θ) * ((μ n) ^ (intSign n * θ) * (μ n) ^ (intSign n * θ)) := by ring
    _ = (μ k / μ n) ^ (-θ) * (μ n) ^ (intSign n * (2 * θ)) := by
        rw [← Real.rpow_add (μ.pos n)]
        congr 2
        ring

/-- **Lemma 5.9**: if `x(k + 1) = A(k) x(k)` admits `NμD` with parameters
`(P; α, β, θ, θ)`, is `μ`-weakly kinematically similar to `y(k + 1) = B(k) y(k)` via `S` with the
same error exponent `θ`, and satisfies `4 * θ < min (-α) β`, then `B` admits
`NμD` with parameters `(Q; α + θ, β - θ, 3 * θ, 3 * θ)`, where `Q(n) = (S n)⁻¹ * P n * S n`. -/
theorem admitsNMuDWith_of_muWeaklyKinematicallySimilar {d : ℕ} {μ : DiscreteGrowthRate}
    {A B P S : ℤ → Matrix (Fin d) (Fin d) ℝ} {α β θ : ℝ}
    (hD : AdmitsNMuDWith μ A P α β θ θ)
    (hKS : AreMuWeaklyKinematicallySimilarWith μ θ A B S)
    (hcond : 4 * θ < min (-α) β) :
    AdmitsNMuDWith μ B (fun n ↦ (S n)⁻¹ * P n * S n) (α + θ) (β - θ) (3 * θ) (3 * θ) := by
  rcases admitsNMuDWith_iff.mp hD with ⟨hα, hβ, hθ, _, _, _, K, hBA⟩
  rcases hasDichotomyBounds_iff.mp hBA with ⟨hP, hK, hfwd, hbwd⟩
  rcases hKS with ⟨⟨M, hS_wnd⟩, hinter⟩
  rcases isMuWeaklyNondegenerate_iff.mp hS_wnd with ⟨_, hM, hS, hS_norm⟩
  let Q : ℤ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ (S n)⁻¹ * P n * S n
  have hdet : ∀ n : ℤ, IsUnit (S n).det := fun n ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hS n)
  have hlt_min := lt_min_iff.mp hcond
  have hQ_proj : IsInvariantProjector B Q := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [Q]
      calc ((S n)⁻¹ * P n * S n) * ((S n)⁻¹ * P n * S n)
          = (S n)⁻¹ * P n * (S n * (S n)⁻¹) * P n * S n := by simp only [mul_assoc]
        _ = (S n)⁻¹ * (P n * P n) * S n := by
              rw [Matrix.mul_nonsing_inv _ (hdet n), mul_one]
              simp only [mul_assoc]
        _ = (S n)⁻¹ * P n * S n := by rw [hP.idem n]
    · dsimp only [Q]
      have hB_eq : B n = (S (n + 1))⁻¹ * A n * S n := by
        calc B n = (S (n + 1))⁻¹ * (S (n + 1) * B n) := by
              rw [← mul_assoc, Matrix.nonsing_inv_mul _ (hdet (n + 1)), one_mul]
          _ = (S (n + 1))⁻¹ * A n * S n := by rw [hinter n, mul_assoc]
      rw [hB_eq]
      calc ((S (n + 1))⁻¹ * A n * S n) * ((S n)⁻¹ * P n * S n)
          = (S (n + 1))⁻¹ * A n * (S n * (S n)⁻¹) * P n * S n := by simp only [mul_assoc]
        _ = (S (n + 1))⁻¹ * (A n * P n) * S n := by
              rw [Matrix.mul_nonsing_inv _ (hdet n), mul_one]
              simp only [mul_assoc]
        _ = (S (n + 1))⁻¹ * (P (n + 1) * A n) * S n := by rw [hP.comm n]
        _ = ((S (n + 1))⁻¹ * P (n + 1) * S (n + 1)) *
              ((S (n + 1))⁻¹ * A n * S n) := by
              calc (S (n + 1))⁻¹ * (P (n + 1) * A n) * S n
                  = (S (n + 1))⁻¹ * P (n + 1) * (S (n + 1) * (S (n + 1))⁻¹) * A n * S n := by
                      rw [Matrix.mul_nonsing_inv _ (hdet (n + 1)), mul_one]
                      simp only [mul_assoc]
                _ = ((S (n + 1))⁻¹ * P (n + 1) * S (n + 1)) *
                      ((S (n + 1))⁻¹ * A n * S n) := by simp only [mul_assoc]
    · have hker_iff : ∀ m : ℤ, ∀ v : EuclideanSpace ℝ (Fin d),
          v ∈ LinearMap.ker (Matrix.toEuclideanLin (Q m)) ↔
            Matrix.toEuclideanLin (S m) v ∈ LinearMap.ker (Matrix.toEuclideanLin (P m)) := by
        intro m v
        simp only [Q, LinearMap.mem_ker, toEuclideanLin_mul_apply_ks]
        constructor
        · intro hv
          have := congrArg (Matrix.toEuclideanLin (S m)) hv
          rwa [← toEuclideanLin_mul_apply_ks, Matrix.mul_nonsing_inv _ (hdet m),
            toEuclideanLin_one_apply_ks, map_zero] at this
        · intro hv
          rw [hv, map_zero]
      have hB_eq : B n = (S (n + 1))⁻¹ * A n * S n := by
        calc B n = (S (n + 1))⁻¹ * (S (n + 1) * B n) := by
              rw [← mul_assoc, Matrix.nonsing_inv_mul _ (hdet (n + 1)), one_mul]
          _ = (S (n + 1))⁻¹ * A n * S n := by rw [hinter n, mul_assoc]
      refine ⟨fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_, fun w hw ↦ ?_⟩
      · rw [SetLike.mem_coe, hker_iff] at hv ⊢
        rw [hB_eq, toEuclideanLin_mul_apply_ks, toEuclideanLin_mul_apply_ks,
          ← toEuclideanLin_mul_apply_ks (S (n + 1)) ((S (n + 1))⁻¹),
          Matrix.mul_nonsing_inv _ (hdet (n + 1)), toEuclideanLin_one_apply_ks]
        exact (hP.bij_ker n).mapsTo hv
      · rw [SetLike.mem_coe, hker_iff] at hu hv
        rw [hB_eq] at huv
        have huv' := congrArg (Matrix.toEuclideanLin (S (n + 1))) huv
        rw [← toEuclideanLin_mul_apply_ks, ← toEuclideanLin_mul_apply_ks] at huv'
        have hcancel : S (n + 1) * ((S (n + 1))⁻¹ * A n * S n) = A n * S n := by
          calc S (n + 1) * ((S (n + 1))⁻¹ * A n * S n)
              = (S (n + 1) * (S (n + 1))⁻¹) * (A n * S n) := by simp only [mul_assoc]
            _ = A n * S n := by rw [Matrix.mul_nonsing_inv _ (hdet (n + 1)), one_mul]
        rw [hcancel, toEuclideanLin_mul_apply_ks, toEuclideanLin_mul_apply_ks] at huv'
        have hSuv := (hP.bij_ker n).injOn hu hv huv'
        have hSuv' := congrArg (Matrix.toEuclideanLin (S n)⁻¹) hSuv
        rwa [← toEuclideanLin_mul_apply_ks, ← toEuclideanLin_mul_apply_ks,
          Matrix.nonsing_inv_mul _ (hdet n), toEuclideanLin_one_apply_ks,
          toEuclideanLin_one_apply_ks] at hSuv'
      · rw [SetLike.mem_coe, hker_iff] at hw
        obtain ⟨z, hz, hzw⟩ := (hP.bij_ker n).surjOn hw
        refine ⟨Matrix.toEuclideanLin ((S n)⁻¹) z, ?_, ?_⟩
        · rw [SetLike.mem_coe, hker_iff, ← toEuclideanLin_mul_apply_ks,
            Matrix.mul_nonsing_inv _ (hdet n), toEuclideanLin_one_apply_ks]
          exact hz
        · rw [hB_eq, ← toEuclideanLin_mul_apply_ks]
          have hcancel : ((S (n + 1))⁻¹ * A n * S n) * (S n)⁻¹ = (S (n + 1))⁻¹ * A n := by
            calc ((S (n + 1))⁻¹ * A n * S n) * (S n)⁻¹
                = (S (n + 1))⁻¹ * A n * (S n * (S n)⁻¹) := by simp only [mul_assoc]
              _ = (S (n + 1))⁻¹ * A n := by rw [Matrix.mul_nonsing_inv _ (hdet n), mul_one]
          rw [hcancel, toEuclideanLin_mul_apply_ks, hzw,
            ← toEuclideanLin_mul_apply_ks, Matrix.nonsing_inv_mul _ (hdet (n + 1)),
            toEuclideanLin_one_apply_ks]
  have hbwd_eq : ∀ k n : ℤ, k ≤ n →
      bwdComplEvol B Q k n = (S k)⁻¹ * bwdComplEvol A P k n * S n := by
    intro k n hkn
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    have hker_lhs :
        Matrix.toEuclideanLin (bwdComplEvol B Q k n) v ∈
          LinearMap.ker (Matrix.toEuclideanLin (Q k)) := by
      rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply_ks, hQ_proj.mul_bwdComplEvol hkn,
        map_zero, LinearMap.zero_apply]
    have hker_rhs :
        Matrix.toEuclideanLin ((S k)⁻¹ * bwdComplEvol A P k n * S n) v ∈
          LinearMap.ker (Matrix.toEuclideanLin (Q k)) := by
      rw [LinearMap.mem_ker, ← toEuclideanLin_mul_apply_ks]
      have h0 : Q k * ((S k)⁻¹ * bwdComplEvol A P k n * S n) = 0 := by
        dsimp only [Q]
        calc ((S k)⁻¹ * P k * S k) * ((S k)⁻¹ * bwdComplEvol A P k n * S n)
            = (S k)⁻¹ * P k * (S k * (S k)⁻¹) * bwdComplEvol A P k n * S n := by
                simp only [mul_assoc]
          _ = (S k)⁻¹ * (P k * bwdComplEvol A P k n) * S n := by
                rw [Matrix.mul_nonsing_inv _ (hdet k), mul_one]
                simp only [mul_assoc]
          _ = 0 := by rw [hP.mul_bwdComplEvol hkn, mul_zero, zero_mul]
      rw [h0, map_zero, LinearMap.zero_apply]
    refine (hQ_proj.bijOn_fwdEvol_ker hkn).injOn hker_lhs hker_rhs ?_
    rw [← toEuclideanLin_mul_apply_ks, ← toEuclideanLin_mul_apply_ks,
      hQ_proj.fwdEvol_mul_bwdComplEvol hkn, fwdEvol_intertwine_of_weakKS hS hinter hkn]
    have hrhs_id :
        ((S n)⁻¹ * fwdEvol A n k * S k) * ((S k)⁻¹ * bwdComplEvol A P k n * S n) = 1 - Q n := by
      dsimp only [Q]
      calc ((S n)⁻¹ * fwdEvol A n k * S k) * ((S k)⁻¹ * bwdComplEvol A P k n * S n)
          = (S n)⁻¹ * fwdEvol A n k * (S k * (S k)⁻¹) * bwdComplEvol A P k n * S n := by
              simp only [mul_assoc]
        _ = (S n)⁻¹ * (fwdEvol A n k * bwdComplEvol A P k n) * S n := by
              rw [Matrix.mul_nonsing_inv _ (hdet k), mul_one]
              simp only [mul_assoc]
        _ = (S n)⁻¹ * (1 - P n) * S n := by rw [hP.fwdEvol_mul_bwdComplEvol hkn]
        _ = 1 - (S n)⁻¹ * P n * S n := by
              rw [mul_sub, mul_one, sub_mul, Matrix.nonsing_inv_mul _ (hdet n)]
    rw [hrhs_id]
  rw [admitsNMuDWith_iff]
  refine ⟨by linarith [hlt_min.1], by linarith [hlt_min.2], by linarith, by linarith,
    by linarith [hlt_min.1], by linarith [hlt_min.2], max 1 (K * M ^ 2),
    hasDichotomyBounds_iff.mpr ⟨hQ_proj, le_max_left _ _, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩⟩
  · have hprod : fwdEvol B k n * Q n = (S k)⁻¹ * (fwdEvol A k n * P n) * S n := by
      dsimp only [Q]
      rw [fwdEvol_intertwine_of_weakKS hS hinter hnk]
      calc ((S k)⁻¹ * fwdEvol A k n * S n) * ((S n)⁻¹ * P n * S n)
          = (S k)⁻¹ * fwdEvol A k n * (S n * (S n)⁻¹) * P n * S n := by simp only [mul_assoc]
        _ = (S k)⁻¹ * (fwdEvol A k n * P n) * S n := by
              rw [Matrix.mul_nonsing_inv _ (hdet n), mul_one]
              simp only [mul_assoc]
    rw [hprod]
    have hnorm1 : ‖(S k)⁻¹ * (fwdEvol A k n * P n) * S n‖ ≤
        ‖(S k)⁻¹‖ * ‖fwdEvol A k n * P n‖ * ‖S n‖ :=
      le_trans (norm_mul_le _ _)
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hbound1 :
        ‖(S k)⁻¹‖ * ‖fwdEvol A k n * P n‖ * ‖S n‖ ≤
          (M * (μ k) ^ (intSign k * θ)) *
            (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) *
            (M * (μ n) ^ (intSign n * θ)) :=
      mul_le_mul
        (mul_le_mul (hS_norm k).2 (hfwd k n hnk) (norm_nonneg _)
          (mul_nonneg hM.le (Real.rpow_nonneg (μ.nonneg k) _)))
        (hS_norm n).1 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hM.le (Real.rpow_nonneg (μ.nonneg k) _))
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))
            (Real.rpow_nonneg (μ.nonneg n) _)))
    have htrans := rpow_intSign_fwd_transfer μ hθ hnk
    calc ‖(S k)⁻¹ * (fwdEvol A k n * P n) * S n‖
        ≤ (M * (μ k) ^ (intSign k * θ)) *
            (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) *
            (M * (μ n) ^ (intSign n * θ)) := le_trans hnorm1 hbound1
      _ = (K * M ^ 2) * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) *
            ((μ k) ^ (intSign k * θ) * (μ n) ^ (intSign n * θ)) := by ring
      _ ≤ (K * M ^ 2) * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) *
            ((μ k / μ n) ^ θ * (μ n) ^ (intSign n * (2 * θ))) :=
          mul_le_mul_of_nonneg_left htrans
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg M))
                (Real.rpow_nonneg (μ.div_nonneg k n) _))
              (Real.rpow_nonneg (μ.nonneg n) _))
      _ = (K * M ^ 2) * ((μ k / μ n) ^ α * (μ k / μ n) ^ θ) *
            ((μ n) ^ (intSign n * θ) * (μ n) ^ (intSign n * (2 * θ))) := by ring
      _ = (K * M ^ 2) * (μ k / μ n) ^ (α + θ) * (μ n) ^ (intSign n * (3 * θ)) := by
          rw [← Real.rpow_add (μ.div_pos k n), ← Real.rpow_add (μ.pos n)]
          congr 2; ring
      _ ≤ max 1 (K * M ^ 2) * (μ k / μ n) ^ (α + θ) * (μ n) ^ (intSign n * (3 * θ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (μ.div_nonneg k n) _))
            (Real.rpow_nonneg (μ.nonneg n) _)
  · rw [hbwd_eq k n hkn]
    have hnorm1 : ‖(S k)⁻¹ * bwdComplEvol A P k n * S n‖ ≤
        ‖(S k)⁻¹‖ * ‖bwdComplEvol A P k n‖ * ‖S n‖ :=
      le_trans (norm_mul_le _ _)
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hbound1 :
        ‖(S k)⁻¹‖ * ‖bwdComplEvol A P k n‖ * ‖S n‖ ≤
          (M * (μ k) ^ (intSign k * θ)) *
            (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * θ)) *
            (M * (μ n) ^ (intSign n * θ)) :=
      mul_le_mul
        (mul_le_mul (hS_norm k).2 (hbwd k n hkn) (norm_nonneg _)
          (mul_nonneg hM.le (Real.rpow_nonneg (μ.nonneg k) _)))
        (hS_norm n).1 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hM.le (Real.rpow_nonneg (μ.nonneg k) _))
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))
            (Real.rpow_nonneg (μ.nonneg n) _)))
    have htrans := rpow_intSign_bwd_transfer μ hθ hkn
    calc ‖(S k)⁻¹ * bwdComplEvol A P k n * S n‖
        ≤ (M * (μ k) ^ (intSign k * θ)) *
            (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * θ)) *
            (M * (μ n) ^ (intSign n * θ)) := le_trans hnorm1 hbound1
      _ = (K * M ^ 2) * (μ k / μ n) ^ β * (μ n) ^ (intSign n * θ) *
            ((μ k) ^ (intSign k * θ) * (μ n) ^ (intSign n * θ)) := by ring
      _ ≤ (K * M ^ 2) * (μ k / μ n) ^ β * (μ n) ^ (intSign n * θ) *
            ((μ k / μ n) ^ (-θ) * (μ n) ^ (intSign n * (2 * θ))) :=
          mul_le_mul_of_nonneg_left htrans
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg M))
                (Real.rpow_nonneg (μ.div_nonneg k n) _))
              (Real.rpow_nonneg (μ.nonneg n) _))
      _ = (K * M ^ 2) * ((μ k / μ n) ^ β * (μ k / μ n) ^ (-θ)) *
            ((μ n) ^ (intSign n * θ) * (μ n) ^ (intSign n * (2 * θ))) := by ring
      _ = (K * M ^ 2) * (μ k / μ n) ^ (β - θ) * (μ n) ^ (intSign n * (3 * θ)) := by
          rw [← Real.rpow_add (μ.div_pos k n), ← Real.rpow_add (μ.pos n)]
          congr 2; ring
      _ ≤ max 1 (K * M ^ 2) * (μ k / μ n) ^ (β - θ) * (μ n) ^ (intSign n * (3 * θ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (μ.div_nonneg k n) _))
            (Real.rpow_nonneg (μ.nonneg n) _)

/-- **Lemma 5.10**: `μ`-weak kinematic similarity is preserved under simultaneous
`γ`-weighting of both systems with the exact same `μ`-weakly nondegenerate matrix sequence `S`. -/
theorem muWeaklyKinematicallySimilar_weightedSystem {d : ℕ} (μ : DiscreteGrowthRate) (γ : ℝ)
    {θ : ℝ} {A B S : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hKS : AreMuWeaklyKinematicallySimilarWith μ θ A B S) :
    AreMuWeaklyKinematicallySimilarWith μ θ (weightedSystem μ γ A) (weightedSystem μ γ B) S := by
  refine ⟨hKS.1, fun k ↦ ?_⟩
  simp only [weightedSystem_apply, mul_smul_comm, smul_mul_assoc, hKS.2 k]

/-- **Disproof of the literal sign typo at `Newintroresumida.tex:1431`**: whenever `weightedSystem
μ γ A` admits `NμD` with projector `P ≠ 1` under `(Nμ, ε)`-bounded growth and `0 < θ`, the literal
inequality `un_P^γ + 3 * θ < 0` written in prose at line 1431 is impossible because `un_P^γ > 0`
and `3 * θ > 0`. -/
theorem not_weightedOptimalUnstableRatio_add_three_mul_neg {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε K_hat a γ θ : ℝ}
    (hG : HasBoundedGrowthWith μ ε K_hat a A) (hP_ne : P ≠ fun _ ↦ 1)
    (hγ : AdmitsNMuDProj μ (weightedSystem μ γ A) P) (hθ : 0 < θ) :
    ¬ (weightedOptimalUnstableRatio μ A P γ + 3 * θ < 0) := by
  have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
  rcases admitsNMuDProj_iff.mp hγ with ⟨α₀, β₀, θ₀, ν₀, hD₀⟩
  rcases admitsNMuDWith_iff.mp hD₀ with ⟨_, _, _, _, _, hβν₀, _, _⟩
  have hbdd : BddAbove
      ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ (weightedSystem μ γ A) P) := by
    refine ⟨a + |γ| + ε, ?_⟩
    rintro _ ⟨⟨β, ν⟩, hp, rfl⟩
    rcases (unstableRegion_subset_of_boundedGrowth hGγ hP_ne).1 hp with ⟨_, hν, _, hle⟩
    linarith
  have hpos : 0 < weightedOptimalUnstableRatio μ A P γ := by
    rw [weightedOptimalUnstableRatio_eq, optimalUnstableRatio_eq]
    exact lt_of_lt_of_le hβν₀
      (le_csSup hbdd ⟨(β₀, ν₀), mem_unstableRegion_iff.mpr ⟨α₀, θ₀, hD₀⟩, rfl⟩)
  linarith

/-- **Near-spectrum obstruction to Lemma 5.9 (`Newintroresumida.tex:1431–1440`, repaired with
`un_P^γ - 3 * θ < 0`)**: under `(Nμ, ε)`-bounded growth and `0 < θ`, Theorem 4.10 guarantees one-
sided neighborhoods `(b_pt, min v (b_pt + δ))` near a right spectral endpoint (with `P ≠ 0`) where
`st_P^γ + 3 * θ > 0` — forcing `0 < α + 4 * θ` and `(α + θ, 3 * θ) ∉ St_Q^γ` for all `(α, θ) ∈
St_P^γ` — and `(max u (a_pt - δ), a_pt)` near a left spectral endpoint (with `P ≠ 1`) where
`un_P^γ - 3 * θ < 0` — forcing `β - 4 * θ < 0` and `(β - θ, 3 * θ) ∉ Un_Q^γ` for all `(β, θ) ∈
Un_P^γ`. -/
theorem near_spectrum_lemma_5_9_obstruction {d : ℕ} {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} {ε θ : ℝ}
    (hBG : HasNMuBoundedGrowth μ ε A) (hθ : 0 < θ) :
    (∀ (P : ℤ → Matrix (Fin d) (Fin d) ℝ) (b_pt v : ℝ),
      P ≠ (fun _ ↦ 0) → b_pt < v → b_pt ∈ nmuSpectrum μ A →
      (∀ γ ∈ Set.Ioo b_pt v, AdmitsNMuDProj μ (weightedSystem μ γ A) P) →
      ∃ δ > 0, ∀ γ ∈ Set.Ioo b_pt (min v (b_pt + δ)),
        0 < weightedOptimalStableRatio μ A P γ + 3 * θ ∧
          ∀ α : ℝ, (α, θ) ∈ stableRegion μ (weightedSystem μ γ A) P →
            0 < α + 4 * θ ∧
              ∀ (B Q : ℤ → Matrix (Fin d) (Fin d) ℝ),
                (α + θ, 3 * θ) ∉ stableRegion μ (weightedSystem μ γ B) Q) ∧
    (∀ (P : ℤ → Matrix (Fin d) (Fin d) ℝ) (u a_pt : ℝ),
      P ≠ (fun _ ↦ 1) → u < a_pt → a_pt ∈ nmuSpectrum μ A →
      (∀ γ ∈ Set.Ioo u a_pt, AdmitsNMuDProj μ (weightedSystem μ γ A) P) →
      ∃ δ > 0, ∀ γ ∈ Set.Ioo (max u (a_pt - δ)) a_pt,
        weightedOptimalUnstableRatio μ A P γ - 3 * θ < 0 ∧
          ∀ β : ℝ, (β, θ) ∈ unstableRegion μ (weightedSystem μ γ A) P →
            β - 4 * θ < 0 ∧
              ∀ (B Q : ℤ → Matrix (Fin d) (Fin d) ℝ),
                (β - θ, 3 * θ) ∉ unstableRegion μ (weightedSystem μ γ B) Q) := by
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨hε_pos, K_hat, a, hG⟩
  refine ⟨fun P b_pt v hP0 hv hb_spec hG_proj ↦ ?_, fun P u a_pt hP1 hu ha_spec hG_proj ↦ ?_⟩
  · have hlim := tendsto_weightedOptimalStableRatio_right_zero
      (hasNMuBoundedGrowth_iff.mpr ⟨hε_pos, K_hat, a, hG⟩) hP0 hv hG_proj hb_spec
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hlim (3 * θ) (by linarith)
    refine ⟨δ, hδ_pos, fun γ hγ ↦ ?_⟩
    have hγ_ball : dist γ b_pt < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hγ.1)]
      linarith [lt_of_lt_of_le hγ.2 (min_le_right _ _)]
    have hdist : dist (weightedOptimalStableRatio μ A P γ) 0 < 3 * θ :=
      hδ hγ.1 hγ_ball
    rw [Real.dist_eq, sub_zero] at hdist
    have hst_gt : -(3 * θ) < weightedOptimalStableRatio μ A P γ := (abs_lt.mp hdist).1
    refine ⟨by linarith, fun α hα_mem ↦ ?_⟩
    have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
    have hbdd : BddBelow
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' stableRegion μ (weightedSystem μ γ A) P) := by
      refine ⟨-(a + |γ| + ε), ?_⟩
      rintro _ ⟨⟨α', θ'⟩, hp, rfl⟩
      rcases (stableRegion_subset_of_boundedGrowth hGγ hP0).1 hp with ⟨_, hθ', hge, _, _⟩
      linarith
    have hle_st : weightedOptimalStableRatio μ A P γ ≤ α + θ := by
      rw [weightedOptimalStableRatio_eq, optimalStableRatio_eq]
      exact csInf_le hbdd ⟨(α, θ), hα_mem, rfl⟩
    refine ⟨by linarith, fun B Q hmem_Q ↦ ?_⟩
    rcases mem_stableRegion_iff.mp hmem_Q with ⟨βQ, νQ, hDQ⟩
    rcases admitsNMuDWith_iff.mp hDQ with ⟨_, _, _, _, hneg, _, _, _⟩
    linarith
  · have hlim := tendsto_weightedOptimalUnstableRatio_left_zero
      (hasNMuBoundedGrowth_iff.mpr ⟨hε_pos, K_hat, a, hG⟩) hP1 hu hG_proj ha_spec
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hlim (3 * θ) (by linarith)
    refine ⟨δ, hδ_pos, fun γ hγ ↦ ?_⟩
    have hγ_ball : dist γ a_pt < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hγ.2)]
      linarith [lt_of_le_of_lt (le_max_right u (a_pt - δ)) hγ.1]
    have hdist : dist (weightedOptimalUnstableRatio μ A P γ) 0 < 3 * θ :=
      hδ hγ.2 hγ_ball
    rw [Real.dist_eq, sub_zero] at hdist
    have hun_lt : weightedOptimalUnstableRatio μ A P γ < 3 * θ := (abs_lt.mp hdist).2
    refine ⟨by linarith, fun β hβ_mem ↦ ?_⟩
    have hGγ := hasBoundedGrowthWith_weightedSystem hG γ
    have hbdd : BddAbove
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' unstableRegion μ (weightedSystem μ γ A) P) := by
      refine ⟨a + |γ| + ε, ?_⟩
      rintro _ ⟨⟨β', ν'⟩, hp, rfl⟩
      rcases (unstableRegion_subset_of_boundedGrowth hGγ hP1).1 hp with ⟨_, hν', _, hle⟩
      linarith
    have hle_un : β - θ ≤ weightedOptimalUnstableRatio μ A P γ := by
      rw [weightedOptimalUnstableRatio_eq, optimalUnstableRatio_eq]
      exact le_csSup hbdd ⟨(β, θ), hβ_mem, rfl⟩
    refine ⟨by linarith, fun B Q hmem_Q ↦ ?_⟩
    rcases mem_unstableRegion_iff.mp hmem_Q with ⟨αQ, θQ, hDQ⟩
    rcases admitsNMuDWith_iff.mp hDQ with ⟨_, _, _, _, _, hpos, _, _⟩
    linarith

end Papers.arxiv_2501_04676
