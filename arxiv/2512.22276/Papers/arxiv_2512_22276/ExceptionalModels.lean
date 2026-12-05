module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Susanto, N. Karjanto, "Discrete
   equations and auto-traveling kinks of the $ϕ^6$ model", arXiv:2512.22276 (v1),
   https://arxiv.org/abs/2512.22276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exceptional Lattice Discretizations of the $\phi^6$ Model

Formalization of Section II and Appendix A of H. Susanto and N. Karjanto,
*Discrete equations and auto-traveling kinks of the $\phi^6$ model*, `arXiv:2512.22276v1`.

## Main declarations

- Continuum $\phi^6$ potential and PDE: `phi6Potential`, `phi6PotentialDeriv`,
  `phi6ContinuumNonlinearity`, `IsContinuumPhi6Solution`, `hasDerivAt_phi6Potential`.
- Discretized first-integral method: `discreteLaplacian`, `IsConsistentNonlinearity`,
  `IsDiscretePhi6Solution`, `IsStaticDiscretePhi6Solution`, `SatisfiesFirstIntegralMap`,
  `SatisfiesSymmetryContinuity`, `firstIntegralMap_difference_identity`.
- Cubic polynomial family: `cubicPoly`, `cubicConservationLaw`,
  `siteAverage`, `cubicNonlinearity`, `cubicPoly_satisfiesSymmetryContinuity`,
  `symmetric_cubic_classification`, `cubicConservationLaw_vanishes_on_map`,
  `cubicNonlinearity_identity`, `cubicNonlinearity_consistent`,
  `cubic_map_implies_static_solution`.
- Hexic polynomial family and complete-square specialization:
  `HexicParams`, `HexicParams.IsAdmissible`, `hexicPoly`, `hexicNonlinearity`,
  `hexicNonlinearity_identity`, `hexicNonlinearity_consistent`,
  `hexic_map_implies_static_solution_at`, `hexic_vacuum_static_solution`,
  `completeSquareHexicParams`, `completeSquareCoeff`, `hexicPoly_completeSquare_double_sum`,
  `hexicPoly_completeSquare_eq`, `hexicNonlinearity_completeSquare_eq`,
  `hexicNonlinearity_eq_cubicNonlinearity_iff`.

## Source correspondence

- `25Christmas-arXiv.tex`:
  - Section II (`\label{model}`, `\eqref{continuumlimit}`–`\eqref{sym}`, lines 61–100):
    `phi6Potential`, `IsContinuumPhi6Solution`, `IsDiscretePhi6Solution`,
    `SatisfiesFirstIntegralMap`, `firstIntegralMap_difference_identity`,
    `SatisfiesSymmetryContinuity`.
  - Section II.A (`\label{cubicp}`, `\eqref{conlaw}`–`\eqref{H3quintic}`, lines 102–143):
    `cubicPoly`, `symmetric_cubic_classification`, `cubicConservationLaw`, `siteAverage`,
    `cubicNonlinearity`, `cubicNonlinearity_identity`, `cubic_map_implies_static_solution`.
  - Section II.B (`\label{hexicp}`, `\eqref{genhex}`–`\eqref{H6quintic}`, lines 144–176) and
    Appendix A (`\label{app}`, lines 304–325): `HexicParams`, `hexicPoly`, `hexicNonlinearity`,
    `hexicNonlinearity_identity`, `hexic_map_implies_static_solution_at`,
    `completeSquareHexicParams`, `completeSquareCoeff`, `hexicPoly_completeSquare_double_sum`,
    `hexicPoly_completeSquare_eq`, `hexicNonlinearity_completeSquare_eq`,
    `hexicNonlinearity_eq_cubicNonlinearity_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_22276

/-- The continuum $\phi^6$ potential $U(\phi) = \frac{1}{2}\phi^2(1 - \phi^2)^2$
(Eq. `\eqref{continuumlimit}`). -/
def phi6Potential (φ : ℝ) : ℝ :=
  (1 / 2) * φ ^ 2 * (1 - φ ^ 2) ^ 2

/-- The derivative $U'(\phi) = \phi(1 - \phi^2)(1 - 3\phi^2)$ of the $\phi^6$ potential
(Eq. `\eqref{continuumlimit}`). -/
def phi6PotentialDeriv (φ : ℝ) : ℝ :=
  φ * (1 - φ ^ 2) * (1 - 3 * φ ^ 2)

/-- The continuum nonlinearity $-U'(\phi) = -\phi + 4\phi^3 - 3\phi^5$. -/
def phi6ContinuumNonlinearity (φ : ℝ) : ℝ :=
  -phi6PotentialDeriv φ

lemma phi6Potential_def (φ : ℝ) :
    phi6Potential φ = (1 / 2) * φ ^ 2 * (1 - φ ^ 2) ^ 2 := rfl

lemma phi6PotentialDeriv_def (φ : ℝ) :
    phi6PotentialDeriv φ = φ * (1 - φ ^ 2) * (1 - 3 * φ ^ 2) := rfl

lemma phi6ContinuumNonlinearity_def (φ : ℝ) :
    phi6ContinuumNonlinearity φ = -phi6PotentialDeriv φ := rfl

/-- Polynomial expansion $-U'(\phi) = -\phi + 4\phi^3 - 3\phi^5$. -/
theorem phi6ContinuumNonlinearity_eq_poly (φ : ℝ) :
    phi6ContinuumNonlinearity φ = -φ + 4 * φ ^ 3 - 3 * φ ^ 5 := by
  unfold phi6ContinuumNonlinearity phi6PotentialDeriv
  ring

/-- Derivative of the $\phi^6$ potential $U(\phi) = \frac{1}{2}\phi^2(1 - \phi^2)^2$. -/
theorem hasDerivAt_phi6Potential (φ : ℝ) :
    HasDerivAt phi6Potential (phi6PotentialDeriv φ) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 2) ((1 / 2) * (2 * φ)) φ := by
    simpa using (hasDerivAt_pow 2 φ).const_mul (1 / 2 : ℝ)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * φ)) φ := by
    simpa using (hasDerivAt_pow 2 φ).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2)
      (2 * (1 - φ ^ 2) ^ 1 * (-(2 * φ))) φ :=
    HasDerivAt.pow hinner 2
  have hmul : HasDerivAt phi6Potential
      (((1 / 2) * (2 * φ)) * (1 - φ ^ 2) ^ 2 +
        ((1 / 2) * φ ^ 2) * (2 * (1 - φ ^ 2) ^ 1 * (-(2 * φ)))) φ := by
    convert h1.mul h2 using 1
    ext x
    simp [phi6Potential]
  convert hmul using 1
  unfold phi6PotentialDeriv
  ring

/-- Second-order central finite-difference operator
$\frac{\phi_{n+1} - 2\phi_n + \phi_{n-1}}{h^2}$ (Eq. `\eqref{discrete}`). -/
def discreteLaplacian (h φm φ0 φp : ℝ) : ℝ :=
  (φp - 2 * φ0 + φm) / h ^ 2

lemma discreteLaplacian_def (h φm φ0 φp : ℝ) :
    discreteLaplacian h φm φ0 φp = (φp - 2 * φ0 + φm) / h ^ 2 := rfl

/-- Consistency of a three-point lattice nonlinearity $f(\phi_{n-1}, \phi_n, \phi_{n+1})$
with the continuum limit $f(\phi, \phi, \phi) = -\phi(1 - \phi^2)(1 - 3\phi^2)$. -/
def IsConsistentNonlinearity (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ, f φ φ φ = phi6ContinuumNonlinearity φ

/-- A real-valued scalar field $\phi(x, t)$ solves the continuum $(1+1)$-dimensional
$\phi^6$ PDE $\phi_{tt} = \phi_{xx} - U'(\phi)$ (Eq. `\eqref{continuumlimit}`). -/
def IsContinuumPhi6Solution (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, iteratedDeriv 2 (fun τ ↦ φ x τ) t =
    iteratedDeriv 2 (fun ξ ↦ φ ξ t) x - phi6PotentialDeriv (φ x t)

/-- A lattice trajectory $\phi_n(t)$ solves the discrete $\phi^6$ equation
$\ddot{\phi}_n = \frac{\phi_{n+1} - 2\phi_n + \phi_{n-1}}{h^2} + f(\phi_{n-1}, \phi_n, \phi_{n+1})$
(Eq. `\eqref{discrete}`). -/
def IsDiscretePhi6Solution (h : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℤ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), iteratedDeriv 2 (fun τ ↦ φ n τ) t =
    discreteLaplacian h (φ (n - 1) t) (φ n t) (φ (n + 1) t) +
      f (φ (n - 1) t) (φ n t) (φ (n + 1) t)

/-- A static lattice profile $(\phi_n)_{n \in \mathbb{Z}}$ solves the time-independent
discrete $\phi^6$ equation $\frac{\phi_{n+1} - 2\phi_n + \phi_{n-1}}{h^2}
+ f(\phi_{n-1}, \phi_n, \phi_{n+1}) = 0$. -/
def IsStaticDiscretePhi6Solution (h : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (φ : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, discreteLaplacian h (φ (n - 1)) (φ n) (φ (n + 1)) +
    f (φ (n - 1)) (φ n) (φ (n + 1)) = 0

/-- A static lattice profile satisfies the discretized first integral
$\phi_{n+1} - \phi_n = h H(\phi_{n+1}, \phi_n)$ for all $n \in \mathbb{Z}$
(Eq. `\eqref{map}`). -/
def SatisfiesFirstIntegralMap (h : ℝ) (H : ℝ → ℝ → ℝ) (φ : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, φ (n + 1) - φ n = h * H (φ (n + 1)) (φ n)

/-- Symmetry and diagonal continuity condition $p_{3m}(\phi, \varphi) = p_{3m}(\varphi, \phi)$
and $p_{3m}(\phi, \phi) = \phi^m(1 - \phi^2)^m$ (Eq. `\eqref{sym}`). -/
def SatisfiesSymmetryContinuity (m : ℕ) (p : ℝ → ℝ → ℝ) : Prop :=
  (∀ φ ψ : ℝ, p φ ψ = p ψ φ) ∧ (∀ φ : ℝ, p φ φ = φ ^ m * (1 - φ ^ 2) ^ m)

/-- Squaring the forward and backward steps of the discretized first integral
$\phi_{n+1} - \phi_n = h H(\phi_{n+1}, \phi_n)$ and subtracting yields
Eq. `\eqref{discreta}`. -/
theorem firstIntegralMap_difference_identity {h : ℝ} (hh : h ≠ 0)
    {H : ℝ → ℝ → ℝ} {φ : ℤ → ℝ} (hmap : SatisfiesFirstIntegralMap h H φ)
    (n : ℤ) (hne : φ (n + 1) ≠ φ (n - 1)) :
    discreteLaplacian h (φ (n - 1)) (φ n) (φ (n + 1)) =
      (H (φ (n + 1)) (φ n) ^ 2 - H (φ n) (φ (n - 1)) ^ 2) /
        (φ (n + 1) - φ (n - 1)) := by
  have hf := hmap n
  have hb := hmap (n - 1)
  have hsub : (n - 1 : ℤ) + 1 = n := sub_add_cancel n 1
  rw [hsub] at hb
  have hsq : (φ (n + 1) - φ n) ^ 2 - (φ n - φ (n - 1)) ^ 2 =
      h ^ 2 * (H (φ (n + 1)) (φ n) ^ 2 - H (φ n) (φ (n - 1)) ^ 2) := by
    rw [hf, hb]
    ring
  have hfac : (φ (n + 1) - φ n) ^ 2 - (φ n - φ (n - 1)) ^ 2 =
      (φ (n + 1) - 2 * φ n + φ (n - 1)) * (φ (n + 1) - φ (n - 1)) := by
    ring
  have hdiff_ne : φ (n + 1) - φ (n - 1) ≠ 0 := sub_ne_zero.mpr hne
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  unfold discreteLaplacian
  rw [div_eq_div_iff hh2 hdiff_ne]
  calc
    (φ (n + 1) - 2 * φ n + φ (n - 1)) * (φ (n + 1) - φ (n - 1))
        = (φ (n + 1) - φ n) ^ 2 - (φ n - φ (n - 1)) ^ 2 := hfac.symm
    _ = h ^ 2 * (H (φ (n + 1)) (φ n) ^ 2 - H (φ n) (φ (n - 1)) ^ 2) := hsq
    _ = (H (φ (n + 1)) (φ n) ^ 2 - H (φ n) (φ (n - 1)) ^ 2) * h ^ 2 := by ring

/-! ### Section II.A: Cubic Polynomial Family -/

/-- General symmetric cubic polynomial $p_3(\phi, \varphi)$ of Eq. (7) in
Section `\ref{cubicp}`. -/
def cubicPoly (α₁ α₂ α₃ φ ψ : ℝ) : ℝ :=
  (1 / 2) * (φ + ψ) + α₁ * (φ - ψ) ^ 2 -
    (1 / 2) * (α₂ * (φ ^ 3 + ψ ^ 3) + α₃ * φ * ψ * (φ + ψ))

lemma cubicPoly_def (α₁ α₂ α₃ φ ψ : ℝ) :
    cubicPoly α₁ α₂ α₃ φ ψ = (1 / 2) * (φ + ψ) + α₁ * (φ - ψ) ^ 2 -
      (1 / 2) * (α₂ * (φ ^ 3 + ψ ^ 3) + α₃ * φ * ψ * (φ + ψ)) := rfl

/-- Symmetry $p_3(\phi, \varphi) = p_3(\varphi, \phi)$. -/
theorem cubicPoly_symm (α₁ α₂ α₃ φ ψ : ℝ) :
    cubicPoly α₁ α₂ α₃ φ ψ = cubicPoly α₁ α₂ α₃ ψ φ := by
  unfold cubicPoly
  ring

/-- Diagonal restriction $p_3(\phi, \phi) = \phi(1 - \phi^2)$ when $\alpha_2 + \alpha_3 = 1$. -/
theorem cubicPoly_diag {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1) (φ : ℝ) :
    cubicPoly α₁ α₂ α₃ φ φ = φ * (1 - φ ^ 2) := by
  unfold cubicPoly
  calc
    (1 / 2) * (φ + φ) + α₁ * (φ - φ) ^ 2 -
        (1 / 2) * (α₂ * (φ ^ 3 + φ ^ 3) + α₃ * φ * φ * (φ + φ))
        = φ - (α₂ + α₃) * φ ^ 3 := by ring
    _ = φ - 1 * φ ^ 3 := by rw [hα]
    _ = φ * (1 - φ ^ 2) := by ring

/-- When $\alpha_2 + \alpha_3 = 1$, $p_3$ satisfies Eq. `\eqref{sym}` with $m = 1$. -/
theorem cubicPoly_satisfiesSymmetryContinuity {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1) :
    SatisfiesSymmetryContinuity 1 (cubicPoly α₁ α₂ α₃) := by
  refine ⟨cubicPoly_symm α₁ α₂ α₃, fun φ ↦ ?_⟩
  simpa using cubicPoly_diag (α₁ := α₁) hα φ

/-- Every symmetric bivariate polynomial $P \in \mathbb{R}[X, Y]$ of total degree at most $3$
satisfying $P(X, X) = X(1 - X^2)$ is uniquely of the form `cubicPoly α₁ α₂ α₃` with
$\alpha_2 + \alpha_3 = 1$. -/
theorem symmetric_cubic_classification (P : MvPolynomial (Fin 2) ℝ)
    (hdeg : P.totalDegree ≤ 3)
    (hsymm : ∀ φ ψ : ℝ,
      MvPolynomial.eval ![φ, ψ] P = MvPolynomial.eval ![ψ, φ] P)
    (hdiag : ∀ φ : ℝ,
      MvPolynomial.eval ![φ, φ] P = φ * (1 - φ ^ 2)) :
    ∃! t : ℝ × ℝ × ℝ,
      t.2.1 + t.2.2 = 1 ∧
        ∀ φ ψ : ℝ, MvPolynomial.eval ![φ, ψ] P = cubicPoly t.1 t.2.1 t.2.2 φ ψ := by
  let c20 := P.coeff (Finsupp.single 0 2)
  let c30 := P.coeff (Finsupp.single 0 3)
  let c21 := P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
  have hP_expand : ∀ φ ψ : ℝ, MvPolynomial.eval ![φ, ψ] P =
      P.coeff 0 + P.coeff (Finsupp.single 0 1) * φ + P.coeff (Finsupp.single 1 1) * ψ +
      P.coeff (Finsupp.single 0 2) * φ ^ 2 +
      P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (φ * ψ) +
      P.coeff (Finsupp.single 1 2) * ψ ^ 2 +
      P.coeff (Finsupp.single 0 3) * φ ^ 3 +
      P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) * (φ ^ 2 * ψ) +
      P.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) * (φ * ψ ^ 2) +
      P.coeff (Finsupp.single 1 3) * ψ ^ 3 := by
    intro φ ψ
    rw [MvPolynomial.eval_eq']
    let S : Finset (Fin 2 →₀ ℕ) :=
      {0, Finsupp.single 0 1, Finsupp.single 1 1,
       Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2,
       Finsupp.single 0 3, Finsupp.single 0 2 + Finsupp.single 1 1,
       Finsupp.single 0 1 + Finsupp.single 1 2, Finsupp.single 1 3}
    have hsub : P.support ⊆ S := by
      intro d hd
      have hd3 : d 0 + d 1 ≤ 3 := by
        have h1 := MvPolynomial.le_totalDegree hd
        have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
          rw [Finsupp.sum_fintype] <;> simp [Fin.sum_univ_two]
        omega
      have heq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
        ext i; fin_cases i <;> simp
      have h0 : d 0 ≤ 3 := by omega
      have h1 : d 1 ≤ 3 := by omega
      interval_cases h0v : d 0 <;> interval_cases h1v : d 1
      all_goals first | omega | (rw [heq]; simp [S])
    have hsum_eq :
        ∑ d ∈ P.support, P.coeff d * ∏ i : Fin 2, ![φ, ψ] i ^ d i =
        ∑ d ∈ S, P.coeff d * ∏ i : Fin 2, ![φ, ψ] i ^ d i :=
      Finset.sum_subset hsub (fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul])
    rw [hsum_eq]
    dsimp [S]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton]
    · simp [Fin.prod_univ_two, pow_two, pow_three, mul_assoc, mul_left_comm, mul_comm]; ring
    all_goals
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      repeat'
        obtain h | hmem := hmem
        · simp [Finsupp.ext_iff, Fin.forall_fin_two] at h
      simp [Finsupp.ext_iff, Fin.forall_fin_two] at hmem
  have h00 : P.coeff 0 = 0 := by
    have := hdiag 0
    rw [hP_expand 0 0] at this
    simpa using this
  have h2 : P.coeff (Finsupp.single 0 2) +
      P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) +
      P.coeff (Finsupp.single 1 2) = 0 := by
    have hp := hdiag 1
    have hm := hdiag (-1)
    rw [hP_expand 1 1] at hp
    rw [hP_expand (-1) (-1)] at hm
    ring_nf at hp hm
    linarith
  have h3 : P.coeff (Finsupp.single 0 3) +
      P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) +
      P.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) +
      P.coeff (Finsupp.single 1 3) = -1 := by
    have hp1 := hdiag 1
    have hm1 := hdiag (-1)
    have hp2 := hdiag 2
    have hm2 := hdiag (-2)
    rw [hP_expand 1 1] at hp1
    rw [hP_expand (-1) (-1)] at hm1
    rw [hP_expand 2 2] at hp2
    rw [hP_expand (-2) (-2)] at hm2
    ring_nf at hp1 hm1 hp2 hm2
    linarith
  have h1 : P.coeff (Finsupp.single 0 1) + P.coeff (Finsupp.single 1 1) = 1 := by
    have hp := hdiag 1
    have hm := hdiag (-1)
    rw [hP_expand 1 1] at hp
    rw [hP_expand (-1) (-1)] at hm
    ring_nf at hp hm
    linarith
  have hs2 : P.coeff (Finsupp.single 0 2) = P.coeff (Finsupp.single 1 2) := by
    have h10 := hsymm 1 0
    have hm10 := hsymm (-1) 0
    rw [hP_expand 1 0, hP_expand 0 1] at h10
    rw [hP_expand (-1) 0, hP_expand 0 (-1)] at hm10
    ring_nf at h10 hm10
    linarith
  have hs3a : P.coeff (Finsupp.single 0 3) = P.coeff (Finsupp.single 1 3) := by
    have h10 := hsymm 1 0
    have h20 := hsymm 2 0
    rw [hP_expand 1 0, hP_expand 0 1] at h10
    rw [hP_expand 2 0, hP_expand 0 2] at h20
    ring_nf at h10 h20
    linarith
  have hs1 : P.coeff (Finsupp.single 0 1) = P.coeff (Finsupp.single 1 1) := by
    have h10 := hsymm 1 0
    rw [hP_expand 1 0, hP_expand 0 1] at h10
    ring_nf at h10
    linarith
  have hs3b : P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
      P.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) := by
    have h21 := hsymm 2 1
    rw [hP_expand 2 1, hP_expand 1 2] at h21
    ring_nf at h21
    linarith
  refine ⟨⟨c20, -2 * c30, -2 * c21⟩, ⟨?_, ?_⟩, ?_⟩
  · dsimp [c30, c21]
    linarith
  · intro φ ψ
    rw [hP_expand φ ψ]
    unfold cubicPoly
    dsimp [c20, c30, c21]
    have hc10 : P.coeff (Finsupp.single 0 1) = 1 / 2 := by linarith
    have hc11 : P.coeff (Finsupp.single 1 1) = 1 / 2 := by linarith
    have hc12 : P.coeff (Finsupp.single 1 2) = P.coeff (Finsupp.single 0 2) := hs2.symm
    have hcmix2 : P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
        -2 * P.coeff (Finsupp.single 0 2) := by linarith
    have hc13 : P.coeff (Finsupp.single 1 3) = P.coeff (Finsupp.single 0 3) := hs3a.symm
    have hcmix3 : P.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) =
        P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) := hs3b.symm
    rw [h00, hc10, hc11, hc12, hcmix2, hc13, hcmix3]
    ring
  · rintro ⟨a1, a2, a3⟩ ⟨_, heq⟩
    have e10 := heq 1 0
    have em10 := heq (-1) 0
    have e20 := heq 2 0
    have e21 := heq 2 1
    rw [hP_expand] at e10 em10 e20 e21
    unfold cubicPoly at e10 em10 e20 e21
    ring_nf at e10 em10 e20 e21
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [c20, c30, c21] <;> linarith

/-- The discrete conservation law $I_3 = p_3(\phi_{n+1}, \phi_n)(\phi_n - \phi_{n-1})
- p_3(\phi_n, \phi_{n-1})(\phi_{n+1} - \phi_n)$ (Eq. `\eqref{conlaw}`). -/
def cubicConservationLaw (α₁ α₂ α₃ φm φ0 φp : ℝ) : ℝ :=
  cubicPoly α₁ α₂ α₃ φp φ0 * (φ0 - φm) - cubicPoly α₁ α₂ α₃ φ0 φm * (φp - φ0)

lemma cubicConservationLaw_def (α₁ α₂ α₃ φm φ0 φp : ℝ) :
    cubicConservationLaw α₁ α₂ α₃ φm φ0 φp =
      cubicPoly α₁ α₂ α₃ φp φ0 * (φ0 - φm) - cubicPoly α₁ α₂ α₃ φ0 φm * (φp - φ0) := rfl

/-- Along any solution of the one-dimensional map $\phi_{n+1} - \phi_n = h p_3(\phi_{n+1}, \phi_n)$,
the conservation law $I_3(\phi_{n-1}, \phi_n, \phi_{n+1})$ vanishes identically. -/
theorem cubicConservationLaw_vanishes_on_map {h α₁ α₂ α₃ : ℝ} {φ : ℤ → ℝ}
    (hmap : SatisfiesFirstIntegralMap h (cubicPoly α₁ α₂ α₃) φ) (n : ℤ) :
    cubicConservationLaw α₁ α₂ α₃ (φ (n - 1)) (φ n) (φ (n + 1)) = 0 := by
  have hf := hmap n
  have hb := hmap (n - 1)
  have hsub : (n - 1 : ℤ) + 1 = n := sub_add_cancel n 1
  rw [hsub] at hb
  unfold cubicConservationLaw
  rw [hf, hb]
  ring

/-- Two-site power average $\phi_{\mathrm{av}}^{(k)} = \frac{1}{2}(\phi_{n+1}^k + \phi_{n-1}^k)$
(Eq. `\eqref{phiave}`). -/
def siteAverage (k : ℕ) (φm φp : ℝ) : ℝ :=
  (1 / 2) * (φp ^ k + φm ^ k)

lemma siteAverage_def (k : ℕ) (φm φp : ℝ) :
    siteAverage k φm φp = (1 / 2) * (φp ^ k + φm ^ k) := rfl

/-- Quintic lattice nonlinearity $f(\phi_{n-1}, \phi_n, \phi_{n+1})$ generated from the cubic
polynomial $p_3$ and conservation law $\gamma I_3$ (Eq. `\eqref{H3quintic}`). -/
def cubicNonlinearity (α₁ α₂ α₃ γ φm φ0 φp : ℝ) : ℝ :=
  let av1 := siteAverage 1 φm φp;
  let av2 := siteAverage 2 φm φp;
  let av3 := siteAverage 3 φm φp;
  let av4 := siteAverage 4 φm φp;
  -(1 / 2) * (φ0 + av1)
    + α₁ * φ0 * (φ0 + 2 * av1)
    + (1 / 2) * (8 * α₁ ^ 2 + α₂ + α₃) * φ0 ^ 3
    - 2 * (2 * α₁ ^ 2 - α₂) * av1 * av2
    - 2 * (6 * α₁ ^ 2 - α₃) * av1 * φ0 ^ 2
    + 2 * α₁ * (α₂ - α₃) * av1 * φ0 ^ 3
    - α₁ * (2 * α₂ - α₃) * φ0 * (φ0 ^ 3 + 4 * av1 * av2)
    - (1 / 2) * α₂ * α₃ * φ0 ^ 5
    - (1 / 2) * (2 * α₁ - (8 * α₁ ^ 2 + α₂ + α₃) * φ0 - 2 * α₁ * (α₂ - α₃) * φ0 ^ 2 +
        (α₂ ^ 2 + α₃ ^ 2) * φ0 ^ 3 + α₂ ^ 2 * av3) * (2 * av2 + φp * φm)
    - (1 / 2) * α₃ * (2 * α₂ + α₃) * av1 * φ0 ^ 2 * (φ0 ^ 2 + 2 * av2)
    + (1 / 2) * α₂ * (2 * α₁ - α₃ * φ0) *
        (2 * av4 + 2 * av2 * φp * φm + φp ^ 2 * φm ^ 2)
    - γ * (φ0 ^ 2 - φp * φm)
    + 2 * γ * α₁ * (av1 * (3 * φ0 ^ 2 + φp * φm) - av2 * φ0 - φ0 ^ 3 - 2 * φp * φ0 * φm)
    - γ * α₂ * (av1 * φ0 ^ 3 + av2 * φp * φm - av3 * φ0 - φ0 ^ 4)
    + γ * α₃ * (av1 * φ0 ^ 3 + av2 * φ0 ^ 2 - (av1 + φ0) * φp * φ0 * φm)

lemma cubicNonlinearity_def (α₁ α₂ α₃ γ φm φ0 φp : ℝ) :
    cubicNonlinearity α₁ α₂ α₃ γ φm φ0 φp =
      let av1 := siteAverage 1 φm φp;
      let av2 := siteAverage 2 φm φp;
      let av3 := siteAverage 3 φm φp;
      let av4 := siteAverage 4 φm φp;
      -(1 / 2) * (φ0 + av1)
        + α₁ * φ0 * (φ0 + 2 * av1)
        + (1 / 2) * (8 * α₁ ^ 2 + α₂ + α₃) * φ0 ^ 3
        - 2 * (2 * α₁ ^ 2 - α₂) * av1 * av2
        - 2 * (6 * α₁ ^ 2 - α₃) * av1 * φ0 ^ 2
        + 2 * α₁ * (α₂ - α₃) * av1 * φ0 ^ 3
        - α₁ * (2 * α₂ - α₃) * φ0 * (φ0 ^ 3 + 4 * av1 * av2)
        - (1 / 2) * α₂ * α₃ * φ0 ^ 5
        - (1 / 2) * (2 * α₁ - (8 * α₁ ^ 2 + α₂ + α₃) * φ0 - 2 * α₁ * (α₂ - α₃) * φ0 ^ 2 +
            (α₂ ^ 2 + α₃ ^ 2) * φ0 ^ 3 + α₂ ^ 2 * av3) * (2 * av2 + φp * φm)
        - (1 / 2) * α₃ * (2 * α₂ + α₃) * av1 * φ0 ^ 2 * (φ0 ^ 2 + 2 * av2)
        + (1 / 2) * α₂ * (2 * α₁ - α₃ * φ0) *
            (2 * av4 + 2 * av2 * φp * φm + φp ^ 2 * φm ^ 2)
        - γ * (φ0 ^ 2 - φp * φm)
        + 2 * γ * α₁ * (av1 * (3 * φ0 ^ 2 + φp * φm) - av2 * φ0 - φ0 ^ 3 - 2 * φp * φ0 * φm)
        - γ * α₂ * (av1 * φ0 ^ 3 + av2 * φp * φm - av3 * φ0 - φ0 ^ 4)
        + γ * α₃ * (av1 * φ0 ^ 3 + av2 * φ0 ^ 2 - (av1 + φ0) * φp * φ0 * φm) := rfl

/-- Exact polynomial factorization relating Eq. `\eqref{H3quintic}` to Eq. `\eqref{discreta}`
and the conservation law Eq. `\eqref{conlaw}` when $\alpha_2 + \alpha_3 = 1$. -/
theorem cubicNonlinearity_identity {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1)
    (γ φm φ0 φp : ℝ) :
    cubicNonlinearity α₁ α₂ α₃ γ φm φ0 φp * (φp - φm) =
      -(cubicPoly α₁ α₂ α₃ φp φ0 ^ 2 - cubicPoly α₁ α₂ α₃ φ0 φm ^ 2) -
        γ * cubicConservationLaw α₁ α₂ α₃ φm φ0 φp * (φp - φm) := by
  have hα3 : α₃ = 1 - α₂ := by linarith
  subst hα3
  unfold cubicNonlinearity cubicConservationLaw cubicPoly siteAverage
  ring

/-- Continuum consistency of `cubicNonlinearity` when $\alpha_2 + \alpha_3 = 1$. -/
theorem cubicNonlinearity_consistent {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1) (γ : ℝ) :
    IsConsistentNonlinearity (cubicNonlinearity α₁ α₂ α₃ γ) := by
  intro φ
  have hα3 : α₃ = 1 - α₂ := by linarith
  subst hα3
  unfold cubicNonlinearity siteAverage phi6ContinuumNonlinearity phi6PotentialDeriv
  ring

/-- Any orbit of the cubic first-integral map $\phi_{n+1} - \phi_n = h p_3(\phi_{n+1}, \phi_n)$
($h \neq 0$, $\alpha_2 + \alpha_3 = 1$) is an exact static solution of the discrete $\phi^6$
equation with nonlinearity `cubicNonlinearity α₁ α₂ α₃ γ` for every $\gamma \in \mathbb{R}$. -/
theorem cubic_map_implies_static_solution {h α₁ α₂ α₃ : ℝ} (hh : h ≠ 0)
    (hα : α₂ + α₃ = 1) (γ : ℝ) {φ : ℤ → ℝ}
    (hmap : SatisfiesFirstIntegralMap h (cubicPoly α₁ α₂ α₃) φ) :
    IsStaticDiscretePhi6Solution h (cubicNonlinearity α₁ α₂ α₃ γ) φ := by
  intro n
  have hI3 := cubicConservationLaw_vanishes_on_map hmap n
  by_cases hne : φ (n + 1) = φ (n - 1)
  · have hf := hmap n
    have hb := hmap (n - 1)
    have hsub : (n - 1 : ℤ) + 1 = n := sub_add_cancel n 1
    rw [hsub] at hb
    have hp_eq : cubicPoly α₁ α₂ α₃ (φ (n + 1)) (φ n) =
        cubicPoly α₁ α₂ α₃ (φ n) (φ (n - 1)) := by
      rw [hne, cubicPoly_symm]
    have hstep : φ (n + 1) - φ n = φ n - φ (n - 1) := by
      rw [hf, hb, hp_eq]
    have hmid : φ n = φ (n - 1) := by linarith
    have hdiag0 : φ (n - 1) * (1 - φ (n - 1) ^ 2) = 0 := by
      have hp0 : cubicPoly α₁ α₂ α₃ (φ (n - 1)) (φ (n - 1)) = 0 := by
        have h0 : h * cubicPoly α₁ α₂ α₃ (φ (n - 1)) (φ (n - 1)) = 0 := by
          rw [hne, hmid] at hf
          linarith [hf]
        exact (mul_eq_zero.mp h0).resolve_left hh
      rwa [cubicPoly_diag hα] at hp0
    have hcons := cubicNonlinearity_consistent (α₁ := α₁) hα γ (φ (n - 1))
    unfold discreteLaplacian
    rw [hne, hmid, hcons, phi6ContinuumNonlinearity_eq_poly]
    linear_combination -(1 - 3 * φ (n - 1) ^ 2) * hdiag0
  · have hlap := firstIntegralMap_difference_identity hh hmap n hne
    have hid := cubicNonlinearity_identity (α₁ := α₁) hα γ (φ (n - 1)) (φ n) (φ (n + 1))
    have hdiff_ne : φ (n + 1) - φ (n - 1) ≠ 0 := sub_ne_zero.mpr hne
    have hf_eq : cubicNonlinearity α₁ α₂ α₃ γ (φ (n - 1)) (φ n) (φ (n + 1)) =
        -(cubicPoly α₁ α₂ α₃ (φ (n + 1)) (φ n) ^ 2 -
          cubicPoly α₁ α₂ α₃ (φ n) (φ (n - 1)) ^ 2) /
          (φ (n + 1) - φ (n - 1)) := by
      rw [hI3] at hid
      rw [eq_div_iff hdiff_ne]
      linarith
    rw [hlap, hf_eq]
    ring

/-! ### Section II.B & Appendix A: Hexic Polynomial Family and Complete Square -/

/-- Parameter tuple $(\beta_2, \beta_4, \dots, \beta_{15})$ for the symmetric hexic polynomial
$p_6(\phi, \varphi)$ of Eq. `\eqref{genhex}`. -/
@[ext]
structure HexicParams where
  /-- Coefficient of $-(\phi - \varphi)^2$. -/
  β₂ : ℝ
  /-- Coefficient of $-2(\phi^4 + \varphi^4)$. -/
  β₄ : ℝ
  /-- Coefficient of $-2\phi\varphi(\phi^2 + \varphi^2)$. -/
  β₅ : ℝ
  /-- Coefficient of $-2\phi^2\varphi^2$. -/
  β₆ : ℝ
  /-- Coefficient of $\phi^6 + \varphi^6$. -/
  β₇ : ℝ
  /-- Coefficient of $\phi\varphi(\phi^4 + \varphi^4)$. -/
  β₈ : ℝ
  /-- Coefficient of $\phi^2\varphi^2(\phi^2 + \varphi^2)$. -/
  β₉ : ℝ
  /-- Coefficient of $\phi^3\varphi^3$. -/
  β₁₀ : ℝ
  /-- Coefficient of $\phi^3 + \varphi^3$. -/
  β₁₁ : ℝ
  /-- Coefficient of $\phi\varphi(\phi + \varphi)$. -/
  β₁₂ : ℝ
  /-- Coefficient of $\phi^5 + \varphi^5$. -/
  β₁₃ : ℝ
  /-- Coefficient of $\phi\varphi(\phi^3 + \varphi^3)$. -/
  β₁₄ : ℝ
  /-- Coefficient of $\phi^2\varphi^2(\phi + \varphi)$. -/
  β₁₅ : ℝ

/-- Linear parameter constraints ensuring $p_6(\phi, \phi) = \phi^2(1 - \phi^2)^2$
in Eq. `\eqref{genhex}`. -/
def HexicParams.IsAdmissible (β : HexicParams) : Prop :=
  2 * β.β₄ + 2 * β.β₅ + β.β₆ = 1 ∧
  2 * β.β₇ + 2 * β.β₈ + 2 * β.β₉ + β.β₁₀ = 1 ∧
  β.β₁₁ + β.β₁₂ = 0 ∧
  β.β₁₃ + β.β₁₄ + β.β₁₅ = 0

/-- General symmetric hexic polynomial $p_6(\phi, \varphi)$ of Eq. `\eqref{genhex}`. -/
def hexicPoly (β : HexicParams) (φ ψ : ℝ) : ℝ :=
  φ * ψ - β.β₂ * (φ - ψ) ^ 2
    - 2 * (β.β₄ * (φ ^ 4 + ψ ^ 4) + β.β₅ * φ * ψ * (φ ^ 2 + ψ ^ 2) + β.β₆ * φ ^ 2 * ψ ^ 2)
    + β.β₇ * (φ ^ 6 + ψ ^ 6) + β.β₈ * φ * ψ * (φ ^ 4 + ψ ^ 4)
    + β.β₉ * φ ^ 2 * ψ ^ 2 * (φ ^ 2 + ψ ^ 2) + β.β₁₀ * φ ^ 3 * ψ ^ 3
    + β.β₁₁ * (φ ^ 3 + ψ ^ 3) + β.β₁₂ * φ * ψ * (φ + ψ)
    + β.β₁₃ * (φ ^ 5 + ψ ^ 5) + β.β₁₄ * φ * ψ * (φ ^ 3 + ψ ^ 3)
    + β.β₁₅ * φ ^ 2 * ψ ^ 2 * (φ + ψ)

lemma hexicPoly_def (β : HexicParams) (φ ψ : ℝ) :
    hexicPoly β φ ψ =
      φ * ψ - β.β₂ * (φ - ψ) ^ 2
        - 2 * (β.β₄ * (φ ^ 4 + ψ ^ 4) + β.β₅ * φ * ψ * (φ ^ 2 + ψ ^ 2) + β.β₆ * φ ^ 2 * ψ ^ 2)
        + β.β₇ * (φ ^ 6 + ψ ^ 6) + β.β₈ * φ * ψ * (φ ^ 4 + ψ ^ 4)
        + β.β₉ * φ ^ 2 * ψ ^ 2 * (φ ^ 2 + ψ ^ 2) + β.β₁₀ * φ ^ 3 * ψ ^ 3
        + β.β₁₁ * (φ ^ 3 + ψ ^ 3) + β.β₁₂ * φ * ψ * (φ + ψ)
        + β.β₁₃ * (φ ^ 5 + ψ ^ 5) + β.β₁₄ * φ * ψ * (φ ^ 3 + ψ ^ 3)
        + β.β₁₅ * φ ^ 2 * ψ ^ 2 * (φ + ψ) := rfl

/-- Symmetry $p_6(\phi, \varphi) = p_6(\varphi, \phi)$. -/
theorem hexicPoly_symm (β : HexicParams) (φ ψ : ℝ) :
    hexicPoly β φ ψ = hexicPoly β ψ φ := by
  unfold hexicPoly
  ring

/-- Diagonal restriction $p_6(\phi, \phi) = \phi^2(1 - \phi^2)^2$ for admissible parameters. -/
theorem hexicPoly_diag {β : HexicParams} (hβ : β.IsAdmissible) (φ : ℝ) :
    hexicPoly β φ φ = φ ^ 2 * (1 - φ ^ 2) ^ 2 := by
  rcases hβ with ⟨h4, h6, h3, h5⟩
  unfold hexicPoly
  linear_combination -2 * φ ^ 4 * h4 + φ ^ 6 * h6 + 2 * φ ^ 3 * h3 + 2 * φ ^ 5 * h5

/-- Admissible hexic polynomials satisfy Eq. `\eqref{sym}` with $m = 2$. -/
theorem hexicPoly_satisfiesSymmetryContinuity {β : HexicParams} (hβ : β.IsAdmissible) :
    SatisfiesSymmetryContinuity 2 (hexicPoly β) :=
  ⟨hexicPoly_symm β, hexicPoly_diag hβ⟩

/-- Quintic lattice nonlinearity $f(\phi_{n-1}, \phi_n, \phi_{n+1})$ generated from the hexic
polynomial $p_6$ (Eq. `\eqref{H6quintic}`). -/
def hexicNonlinearity (β : HexicParams) (φm φ0 φp : ℝ) : ℝ :=
  let av1 := siteAverage 1 φm φp;
  let av2 := siteAverage 2 φm φp;
  let av3 := siteAverage 3 φm φp;
  let av4 := siteAverage 4 φm φp;
  -φ0 + 2 * β.β₂ * (av1 - φ0) + 8 * β.β₄ * av1 * av2
    + 2 * β.β₅ * φ0 ^ 3 + 4 * β.β₆ * av1 * φ0 ^ 2 - β.β₈ * φ0 ^ 5
    + (2 * β.β₅ * φ0 - 2 * β.β₇ * av3 - β.β₁₀ * φ0 ^ 3 - β.β₁₁ - β.β₁₅ * φ0 ^ 2) *
        (2 * av2 + φp * φm)
    - (β.β₈ * φ0 + β.β₁₃) * (2 * av4 + 2 * av2 * φp * φm + φp ^ 2 * φm ^ 2)
    - 2 * β.β₉ * av1 * φ0 ^ 2 * (2 * av2 + φ0 ^ 2)
    - β.β₁₂ * φ0 * (2 * av1 + φ0)
    - β.β₁₄ * φ0 * (4 * av1 * av2 + φ0 ^ 3)
    - 2 * β.β₁₅ * av1 * φ0 ^ 3

lemma hexicNonlinearity_def (β : HexicParams) (φm φ0 φp : ℝ) :
    hexicNonlinearity β φm φ0 φp =
      let av1 := siteAverage 1 φm φp;
      let av2 := siteAverage 2 φm φp;
      let av3 := siteAverage 3 φm φp;
      let av4 := siteAverage 4 φm φp;
      -φ0 + 2 * β.β₂ * (av1 - φ0) + 8 * β.β₄ * av1 * av2
        + 2 * β.β₅ * φ0 ^ 3 + 4 * β.β₆ * av1 * φ0 ^ 2 - β.β₈ * φ0 ^ 5
        + (2 * β.β₅ * φ0 - 2 * β.β₇ * av3 - β.β₁₀ * φ0 ^ 3 - β.β₁₁ - β.β₁₅ * φ0 ^ 2) *
            (2 * av2 + φp * φm)
        - (β.β₈ * φ0 + β.β₁₃) * (2 * av4 + 2 * av2 * φp * φm + φp ^ 2 * φm ^ 2)
        - 2 * β.β₉ * av1 * φ0 ^ 2 * (2 * av2 + φ0 ^ 2)
        - β.β₁₂ * φ0 * (2 * av1 + φ0)
        - β.β₁₄ * φ0 * (4 * av1 * av2 + φ0 ^ 3)
        - 2 * β.β₁₅ * av1 * φ0 ^ 3 := rfl

/-- Exact polynomial factorization relating Eq. `\eqref{H6quintic}` to Eq. `\eqref{discreta}`. -/
theorem hexicNonlinearity_identity (β : HexicParams) (φm φ0 φp : ℝ) :
    hexicNonlinearity β φm φ0 φp * (φp - φm) =
      -(hexicPoly β φp φ0 - hexicPoly β φ0 φm) := by
  unfold hexicNonlinearity hexicPoly siteAverage
  ring

/-- Continuum consistency of `hexicNonlinearity` for admissible hexic parameters. -/
theorem hexicNonlinearity_consistent {β : HexicParams} (hβ : β.IsAdmissible) :
    IsConsistentNonlinearity (hexicNonlinearity β) := by
  intro φ
  rcases hβ with ⟨h4, h6, h3, h5⟩
  unfold hexicNonlinearity siteAverage phi6ContinuumNonlinearity phi6PotentialDeriv
  linear_combination 4 * φ ^ 3 * h4 - 3 * φ ^ 5 * h6 - 3 * φ ^ 2 * h3 - 5 * φ ^ 4 * h5

/-- Any static profile satisfying $(\phi_{n+1} - \phi_n)^2 = h^2 p_6(\phi_{n+1}, \phi_n)$
($h \neq 0$) solves the static discrete $\phi^6$ equation with nonlinearity
`hexicNonlinearity β` at every site with $\phi_{n+1} \neq \phi_{n-1}$ (in particular,
along any strictly monotone kink profile). -/
theorem hexic_map_implies_static_solution_at {h : ℝ} (hh : h ≠ 0)
    (β : HexicParams) {φ : ℤ → ℝ}
    (hsq : ∀ n : ℤ, (φ (n + 1) - φ n) ^ 2 = h ^ 2 * hexicPoly β (φ (n + 1)) (φ n))
    (n : ℤ) (hne : φ (n + 1) ≠ φ (n - 1)) :
    discreteLaplacian h (φ (n - 1)) (φ n) (φ (n + 1)) +
      hexicNonlinearity β (φ (n - 1)) (φ n) (φ (n + 1)) = 0 := by
  have hf := hsq n
  have hb := hsq (n - 1)
  have hsub : (n - 1 : ℤ) + 1 = n := sub_add_cancel n 1
  rw [hsub] at hb
  have hdiff_ne : φ (n + 1) - φ (n - 1) ≠ 0 := sub_ne_zero.mpr hne
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hid := hexicNonlinearity_identity β (φ (n - 1)) (φ n) (φ (n + 1))
  have hsq_diff : (φ (n + 1) - 2 * φ n + φ (n - 1)) * (φ (n + 1) - φ (n - 1)) =
      h ^ 2 * (hexicPoly β (φ (n + 1)) (φ n) - hexicPoly β (φ n) (φ (n - 1))) := by
    calc
      (φ (n + 1) - 2 * φ n + φ (n - 1)) * (φ (n + 1) - φ (n - 1))
          = (φ (n + 1) - φ n) ^ 2 - (φ n - φ (n - 1)) ^ 2 := by ring
      _ = h ^ 2 * (hexicPoly β (φ (n + 1)) (φ n) - hexicPoly β (φ n) (φ (n - 1))) := by
            rw [hf, hb]; ring
  have hf_eq : hexicNonlinearity β (φ (n - 1)) (φ n) (φ (n + 1)) =
      -(hexicPoly β (φ (n + 1)) (φ n) - hexicPoly β (φ n) (φ (n - 1))) /
        (φ (n + 1) - φ (n - 1)) := by
    rw [eq_div_iff hdiff_ne]
    linarith
  unfold discreteLaplacian
  rw [hf_eq, div_add_div _ _ hh2 hdiff_ne, div_eq_zero_iff]
  left
  linarith

/-- Homogeneous states $\phi \in \{-1, 0, 1\}$ are exact static solutions of every admissible
hexic discrete $\phi^6$ model. -/
theorem hexic_vacuum_static_solution {h : ℝ} {β : HexicParams} (hβ : β.IsAdmissible)
    {φ₀ : ℝ} (hvac : φ₀ = 0 ∨ φ₀ = 1 ∨ φ₀ = -1) :
    IsStaticDiscretePhi6Solution h (hexicNonlinearity β) (fun _ ↦ φ₀) := by
  intro n
  unfold discreteLaplacian
  rw [hexicNonlinearity_consistent hβ φ₀, phi6ContinuumNonlinearity_eq_poly]
  rcases hvac with rfl | rfl | rfl <;> ring

/-- Complete-square hexic parameter specialization $p_6 = p_3^2$ from Appendix `\ref{app}`
(Eq. `\eqref{comsq}`), expressed in terms of $(\alpha_1, \alpha_2, \alpha_3)$ with
$\alpha_2 + \alpha_3 = 1$. -/
def completeSquareHexicParams (α₁ α₂ α₃ : ℝ) : HexicParams where
  β₂ := -(1 / 4)
  β₄ := -(1 / 4) * (2 * α₁ ^ 2 - α₂)
  β₅ := (1 / 4) * (8 * α₁ ^ 2 + 1)
  β₆ := -(1 / 2) * (6 * α₁ ^ 2 - α₃)
  β₇ := (1 / 4) * α₂ ^ 2
  β₈ := (1 / 2) * α₂ * α₃
  β₉ := (1 / 4) * α₃ * (2 * α₂ + α₃)
  β₁₀ := (1 / 2) * (α₂ ^ 2 + α₃ ^ 2)
  β₁₁ := α₁
  β₁₂ := -α₁
  β₁₃ := -α₁ * α₂
  β₁₄ := α₁ * (2 * α₂ - α₃)
  β₁₅ := α₁ * (α₃ - α₂)

/-- Coefficients $a_{ij}$ ($0 \le i \le 3$, $0 \le j \le 6 - 2i$) in the complete-square
expansion $p_6(\phi, \varphi) = \sum_{i=0}^{3} \sum_{j=0}^{6-2i} a_{ij} \phi^i \varphi^i
(\phi^{6 - 2i - j} + \varphi^{6 - 2i - j})$ of Eq. `\eqref{comsq}` and Appendix `\ref{app}`. -/
def completeSquareCoeff (α₁ α₂ α₃ : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => (1 / 4) * α₂ ^ 2
  | 0, 1 => -α₁ * α₂
  | 0, 2 => (1 / 2) * (2 * α₁ ^ 2 - α₂)
  | 0, 3 => α₁
  | 0, 4 => 1 / 4
  | 1, 0 => (1 / 2) * α₂ * α₃
  | 1, 1 => α₁ * (2 * α₂ - α₃)
  | 1, 2 => -(1 / 2) * (8 * α₁ ^ 2 + 1)
  | 1, 3 => -α₁
  | 1, 4 => 1 / 4
  | 2, 0 => (1 / 4) * α₃ * (2 * α₂ + α₃)
  | 2, 1 => α₁ * (α₃ - α₂)
  | 2, 2 => (1 / 2) * (6 * α₁ ^ 2 - α₃)
  | 3, 0 => (1 / 4) * (α₂ ^ 2 + α₃ ^ 2)
  | _, _ => 0

/-- Double-sum representation Eq. `\eqref{comsq}` of the complete-square hexic polynomial
$p_6(\phi, \varphi)$ in terms of the Appendix `\ref{app}` coefficients $a_{ij}$. -/
theorem hexicPoly_completeSquare_double_sum (α₁ α₂ α₃ φ ψ : ℝ) :
    hexicPoly (completeSquareHexicParams α₁ α₂ α₃) φ ψ =
      ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (7 - 2 * i),
        completeSquareCoeff α₁ α₂ α₃ i j * φ ^ i * ψ ^ i *
          (φ ^ (6 - 2 * i - j) + ψ ^ (6 - 2 * i - j)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold hexicPoly completeSquareHexicParams completeSquareCoeff
  norm_num
  ring

/-- When $\alpha_2 + \alpha_3 = 1$, the complete-square parameters satisfy all four admissibility
constraints of Eq. `\eqref{genhex}`. -/
theorem completeSquareHexicParams_admissible {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1) :
    (completeSquareHexicParams α₁ α₂ α₃).IsAdmissible := by
  have hα3 : α₃ = 1 - α₂ := by linarith
  subst hα3
  unfold HexicParams.IsAdmissible completeSquareHexicParams
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Complete-square polynomial identity $p_6(\phi, \varphi) = p_3(\phi, \varphi)^2$
(Eq. `\eqref{comsq}` and Appendix `\ref{app}`) for $\alpha_2 + \alpha_3 = 1$. -/
theorem hexicPoly_completeSquare_eq {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1) (φ ψ : ℝ) :
    hexicPoly (completeSquareHexicParams α₁ α₂ α₃) φ ψ =
      cubicPoly α₁ α₂ α₃ φ ψ ^ 2 := by
  have hα3 : α₃ = 1 - α₂ := by linarith
  subst hα3
  unfold hexicPoly completeSquareHexicParams cubicPoly
  ring

/-- When $\gamma = 0$ and the Appendix `\ref{app}` parameter relations hold, the cubic model
Eq. `\eqref{H3quintic}` coincides identically with the hexic model Eq. `\eqref{H6quintic}`
(Section `\ref{hexicp}`). -/
theorem hexicNonlinearity_completeSquare_eq {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1)
    (φm φ0 φp : ℝ) :
    hexicNonlinearity (completeSquareHexicParams α₁ α₂ α₃) φm φ0 φp =
      cubicNonlinearity α₁ α₂ α₃ 0 φm φ0 φp := by
  have hα3 : α₃ = 1 - α₂ := by linarith
  subst hα3
  unfold hexicNonlinearity completeSquareHexicParams cubicNonlinearity siteAverage
  ring

/-- Converse characterization (Section `\ref{hexicp}` and Appendix `\ref{app}`): for
$\alpha_2 + \alpha_3 = 1$, the cubic model Eq. `\eqref{H3quintic}` coincides identically with
a hexic model Eq. `\eqref{H6quintic}` if and only if $\gamma = 0$ and the hexic parameters
satisfy the complete-square relations of Appendix `\ref{app}`. -/
private lemma hexicNonlinearity_ray_00 (β : HexicParams) (t : ℝ) :
    hexicNonlinearity β 0 0 t =
      β.β₂ * t - β.β₁₁ * t ^ 2 + 2 * β.β₄ * t ^ 3 - β.β₁₃ * t ^ 4 - β.β₇ * t ^ 5 := by
  unfold hexicNonlinearity siteAverage; ring

private lemma hexicNonlinearity_ray_10 (β : HexicParams) (t : ℝ) :
    hexicNonlinearity β 1 0 t =
      (β.β₂ - β.β₁₁ + 2 * β.β₄ - β.β₁₃ - β.β₇) +
      (β.β₂ - β.β₁₁ + 2 * β.β₄ - β.β₁₃ - β.β₇) * t +
      (-β.β₁₁ + 2 * β.β₄ - β.β₁₃ - β.β₇) * t ^ 2 +
      (2 * β.β₄ - β.β₁₃ - β.β₇) * t ^ 3 - (β.β₁₃ + β.β₇) * t ^ 4 - β.β₇ * t ^ 5 := by
  unfold hexicNonlinearity siteAverage; ring

private lemma hexicNonlinearity_ray_0t0 (β : HexicParams) (t : ℝ) :
    hexicNonlinearity β 0 t 0 =
      -(1 + 2 * β.β₂) * t - β.β₁₂ * t ^ 2 + 2 * β.β₅ * t ^ 3 -
        β.β₁₄ * t ^ 4 - β.β₈ * t ^ 5 := by
  unfold hexicNonlinearity siteAverage; ring

private lemma hexicNonlinearity_ray_01t (β : HexicParams) (t : ℝ) :
    hexicNonlinearity β 0 1 t =
      (-1 - 2 * β.β₂ + 2 * β.β₅ - β.β₈ - β.β₁₂ - β.β₁₄) +
      (β.β₂ + 2 * β.β₆ - β.β₉ - β.β₁₂ - β.β₁₅) * t +
      (2 * β.β₅ - β.β₁₀ - β.β₁₁ - β.β₁₅) * t ^ 2 +
      (2 * β.β₄ - β.β₉ - β.β₁₄) * t ^ 3 - (β.β₈ + β.β₁₃) * t ^ 4 - β.β₇ * t ^ 5 := by
  unfold hexicNonlinearity siteAverage; ring

private lemma hexicNonlinearity_val_1m11 (β : HexicParams) :
    hexicNonlinearity β 1 (-1) 1 =
      1 + 4 * β.β₂ + 8 * β.β₄ - 8 * β.β₅ + 4 * β.β₆ - 6 * β.β₇ + 6 * β.β₈ - 6 * β.β₉ +
        3 * β.β₁₀ - 3 * β.β₁₁ + β.β₁₂ - 5 * β.β₁₃ + 3 * β.β₁₄ - β.β₁₅ := by
  unfold hexicNonlinearity siteAverage; ring

private lemma hexicNonlinearity_diff_01 (β₀ β₁ : HexicParams)
    (h2 : β₀.β₂ = β₁.β₂) (h4 : β₀.β₄ = β₁.β₄) (h5 : β₀.β₅ = β₁.β₅)
    (h7 : β₀.β₇ = β₁.β₇) (h8 : β₀.β₈ = β₁.β₈) (h11 : β₀.β₁₁ = β₁.β₁₁)
    (h12 : β₀.β₁₂ = β₁.β₁₂) (h13 : β₀.β₁₃ = β₁.β₁₃) (h14 : β₀.β₁₄ = β₁.β₁₄)
    (e1 : hexicNonlinearity β₀ 0 1 1 = hexicNonlinearity β₁ 0 1 1)
    (em1 : hexicNonlinearity β₀ 0 1 (-1) = hexicNonlinearity β₁ 0 1 (-1))
    (e2 : hexicNonlinearity β₀ 0 1 2 = hexicNonlinearity β₁ 0 1 2)
    (e1m11 : hexicNonlinearity β₀ 1 (-1) 1 = hexicNonlinearity β₁ 1 (-1) 1) :
    β₀ = β₁ := by
  have d1 : (2 * (β₀.β₆ - β₁.β₆) - (β₀.β₉ - β₁.β₉) - (β₀.β₁₅ - β₁.β₁₅)) +
      (-(β₀.β₁₀ - β₁.β₁₀) - (β₀.β₁₅ - β₁.β₁₅)) - (β₀.β₉ - β₁.β₉) = 0 := by
    linarith [e1, hexicNonlinearity_ray_01t β₀ 1, hexicNonlinearity_ray_01t β₁ 1,
      h2, h4, h5, h7, h8, h11, h12, h13, h14]
  have dm1 : -(2 * (β₀.β₆ - β₁.β₆) - (β₀.β₉ - β₁.β₉) - (β₀.β₁₅ - β₁.β₁₅)) +
      (-(β₀.β₁₀ - β₁.β₁₀) - (β₀.β₁₅ - β₁.β₁₅)) + (β₀.β₉ - β₁.β₉) = 0 := by
    linarith [em1, hexicNonlinearity_ray_01t β₀ (-1), hexicNonlinearity_ray_01t β₁ (-1),
      h2, h4, h5, h7, h8, h11, h12, h13, h14]
  have d2 : 2 * (2 * (β₀.β₆ - β₁.β₆) - (β₀.β₉ - β₁.β₉) - (β₀.β₁₅ - β₁.β₁₅)) +
      4 * (-(β₀.β₁₀ - β₁.β₁₀) - (β₀.β₁₅ - β₁.β₁₅)) - 8 * (β₀.β₉ - β₁.β₉) = 0 := by
    linarith [e2, hexicNonlinearity_ray_01t β₀ 2, hexicNonlinearity_ray_01t β₁ 2,
      h2, h4, h5, h7, h8, h11, h12, h13, h14]
  have d4 : 4 * (β₀.β₆ - β₁.β₆) - 6 * (β₀.β₉ - β₁.β₉) +
      3 * (β₀.β₁₀ - β₁.β₁₀) - (β₀.β₁₅ - β₁.β₁₅) = 0 := by
    linarith [e1m11, hexicNonlinearity_val_1m11 β₀, hexicNonlinearity_val_1m11 β₁,
      h2, h4, h5, h7, h8, h11, h12, h13, h14]
  have h9 : β₀.β₉ = β₁.β₉ := by linarith
  have h10 : β₀.β₁₀ = β₁.β₁₀ := by linarith
  have h15 : β₀.β₁₅ = β₁.β₁₅ := by linarith
  have h6 : β₀.β₆ = β₁.β₆ := by linarith
  ext <;> assumption

private lemma cubicNonlinearity_ray_10_gamma {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1)
    (γ t : ℝ) :
    cubicNonlinearity α₁ α₂ α₃ γ 1 0 t =
      cubicNonlinearity α₁ α₂ α₃ 0 1 0 t +
        γ * t * (1 + α₁ * (t + 1) - (α₂ / 2) * (t ^ 2 + 1)) := by
  have hα3 : α₃ = 1 - α₂ := by linarith
  subst hα3
  unfold cubicNonlinearity siteAverage; ring

/-- Converse characterization (Section `\ref{hexicp}` and Appendix `\ref{app}`): for
$\alpha_2 + \alpha_3 = 1$, the cubic model Eq. `\eqref{H3quintic}` coincides identically with
a hexic model Eq. `\eqref{H6quintic}` if and only if $\gamma = 0$ and the hexic parameters
satisfy the complete-square relations of Appendix `\ref{app}`. -/
theorem hexicNonlinearity_eq_cubicNonlinearity_iff {β : HexicParams}
    {α₁ α₂ α₃ : ℝ} (hα : α₂ + α₃ = 1) (γ : ℝ) :
    (∀ φm φ0 φp : ℝ,
      hexicNonlinearity β φm φ0 φp = cubicNonlinearity α₁ α₂ α₃ γ φm φ0 φp) ↔
    (γ = 0 ∧ β = completeSquareHexicParams α₁ α₂ α₃) := by
  constructor
  · intro heq
    set β₀ := completeSquareHexicParams α₁ α₂ α₃
    have h00_eq : ∀ t : ℝ, hexicNonlinearity β 0 0 t = hexicNonlinearity β₀ 0 0 t := fun t ↦ by
      rw [heq 0 0 t, hexicNonlinearity_completeSquare_eq hα]
      have hα3 : α₃ = 1 - α₂ := by linarith
      subst hα3
      unfold cubicNonlinearity siteAverage; ring
    have r00 : ∀ t : ℝ,
        (β.β₂ - β₀.β₂) * t - (β.β₁₁ - β₀.β₁₁) * t ^ 2 + 2 * (β.β₄ - β₀.β₄) * t ^ 3 -
          (β.β₁₃ - β₀.β₁₃) * t ^ 4 - (β.β₇ - β₀.β₇) * t ^ 5 = 0 := fun t ↦ by
      linarith [h00_eq t, hexicNonlinearity_ray_00 β t, hexicNonlinearity_ray_00 β₀ t]
    have r1 := r00 1; have rm1 := r00 (-1); have r2 := r00 2
    have rm2 := r00 (-2); have r3 := r00 3
    ring_nf at r1 rm1 r2 rm2 r3
    have hb2 : β.β₂ = β₀.β₂ := by linarith
    have hb11 : β.β₁₁ = β₀.β₁₁ := by linarith
    have hb4 : β.β₄ = β₀.β₄ := by linarith
    have hb13 : β.β₁₃ = β₀.β₁₃ := by linarith
    have hb7 : β.β₇ = β₀.β₇ := by linarith
    have h10_eq : ∀ t : ℝ,
        γ * t * (1 + α₁ * (t + 1) - (α₂ / 2) * (t ^ 2 + 1)) = 0 := fun t ↦ by
      have h10_lhs := heq 1 0 t
      have hdiff : hexicNonlinearity β 1 0 t = hexicNonlinearity β₀ 1 0 t := by
        rw [hexicNonlinearity_ray_10 β t, hexicNonlinearity_ray_10 β₀ t,
          hb2, hb11, hb4, hb13, hb7]
      have hgam := cubicNonlinearity_ray_10_gamma (α₁ := α₁) hα γ t
      have hcs := hexicNonlinearity_completeSquare_eq (α₁ := α₁) hα 1 0 t
      linarith
    have hm1 := h10_eq (-1); have hp1 := h10_eq 1; have hp2 := h10_eq 2
    have hγ3 : 3 * γ = 0 := by linear_combination 3 * hp1 - hp2 - 2 * hm1
    have hγ : γ = 0 := by linarith
    subst hγ
    have hβ_eq : ∀ φm φ0 φp : ℝ,
        hexicNonlinearity β φm φ0 φp = hexicNonlinearity β₀ φm φ0 φp := fun φm φ0 φp ↦ by
      rw [heq φm φ0 φp, ← hexicNonlinearity_completeSquare_eq hα]
    have r0t0 : ∀ t : ℝ,
        -2 * (β.β₂ - β₀.β₂) * t - (β.β₁₂ - β₀.β₁₂) * t ^ 2 + 2 * (β.β₅ - β₀.β₅) * t ^ 3 -
          (β.β₁₄ - β₀.β₁₄) * t ^ 4 - (β.β₈ - β₀.β₈) * t ^ 5 = 0 := fun t ↦ by
      linarith [hβ_eq 0 t 0, hexicNonlinearity_ray_0t0 β t, hexicNonlinearity_ray_0t0 β₀ t]
    have s1 := r0t0 1; have sm1 := r0t0 (-1); have s2 := r0t0 2; have sm2 := r0t0 (-2)
    rw [hb2] at s1 sm1 s2 sm2
    ring_nf at s1 sm1 s2 sm2
    have hb12 : β.β₁₂ = β₀.β₁₂ := by linarith
    have hb5 : β.β₅ = β₀.β₅ := by linarith
    have hb14 : β.β₁₄ = β₀.β₁₄ := by linarith
    have hb8 : β.β₈ = β₀.β₈ := by linarith
    exact ⟨rfl, hexicNonlinearity_diff_01 β β₀ hb2 hb4 hb5 hb7 hb8 hb11 hb12 hb13 hb14
      (hβ_eq 0 1 1) (hβ_eq 0 1 (-1)) (hβ_eq 0 1 2) (hβ_eq 1 (-1) 1)⟩
  · rintro ⟨rfl, rfl⟩ φm φ0 φp
    exact hexicNonlinearity_completeSquare_eq hα φm φ0 φp

end Papers.arxiv_2512_22276
