module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abay Zhakenov, Pradip Kattel, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg
   chain", arXiv:2508.19334 (v1), https://arxiv.org/abs/2508.19334v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Bethe Ansatz Equations, String Configurations, and Boundary Strings

Formalizes the open-chain impurity Bethe Ansatz Equations (BAE), bulk $n$-string
configurations, fused scattering phase functions $\Theta_n$ and $\Theta_{nm}$, boundary
bound-mode roots $\mu_\gamma = i(\gamma - 1/2)$, higher-order boundary $m$-strings
$\mu_{\gamma, l}^{(m)} = \mu_\gamma - i l$, and the exact product-cancellation identities
that generate the boundary source terms in the logarithmic Bethe Ansatz equations.

## Main declarations

* `Papers.arxiv_2508_19334.SatisfiesImpurityBAE`,
  `Papers.arxiv_2508_19334.betheMagnetization`: open-chain Bethe Ansatz equations with
  boundary parameter $d$ and sector magnetization $S_z = (N + 1)/2 - M$.
* `Papers.arxiv_2508_19334.bulkStringRoot`,
  `Papers.arxiv_2508_19334.prod_bulkString_kinetic`: bulk $n$-string rapidities and the
  telescoping fusion identity $\prod_{j=0}^{n-1} (\mu_j - i/2)/(\mu_j + i/2) =
  (\Lambda - in/2)/(\Lambda + in/2)$.
* `Papers.arxiv_2508_19334.phaseTheta`, `Papers.arxiv_2508_19334.phaseThetaNM`,
  `Papers.arxiv_2508_19334.exp_I_mul_phaseTheta`: string scattering phase functions
  $\Theta_n(x) = 2\arctan(2x/n)$ and $\Theta_{nm}(x)$.
* `Papers.arxiv_2508_19334.boundaryRoot`, `Papers.arxiv_2508_19334.higherBoundaryStringOrder`,
  `Papers.arxiv_2508_19334.higherBoundaryStringRoot`,
  `Papers.arxiv_2508_19334.boundaryRoot_scattering_cancellation`,
  `Papers.arxiv_2508_19334.higherBoundaryString_scattering_cancellation`: boundary root
  and higher-order boundary $m$-string scattering cancellations.

## Source correspondence

* `main.tex` (`arXiv:2508.19334v1`):
  - Eq. `\eqref{BAE}` (lines 284–289): `SatisfiesImpurityBAE` and `betheMagnetization`.
  - Eq. `\eqref{strings}` (lines 293–297): `bulkStringRoot` and `prod_bulkString_kinetic`.
  - Line 303 & Subsecs. `Boundary string` / `Higher-order boundary string` (lines 729–803):
    `boundaryRoot`, `higherBoundaryStringOrder`, `higherBoundaryStringRoot`, and boundary
    scattering cancellation identities.
  - Eqs. (470), (475)–(480): `phaseTheta` and `phaseThetaNM`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2508_19334

/-! ### Open-Chain Impurity Bethe Ansatz Equations -/

/-- Rational scattering ratio $e_a(z) = \frac{z - i a / 2}{z + i a / 2}$. -/
noncomputable def baeRatio (a : ℂ) (z : ℂ) : ℂ :=
  (z - Complex.I * a / 2) / (z + Complex.I * a / 2)

theorem baeRatio_def (a z : ℂ) :
    baeRatio a z = (z - Complex.I * a / 2) / (z + Complex.I * a / 2) := by
  unfold baeRatio; exact (zero_add _).symm.trans (zero_add _)

/-- Open-chain Bethe Ansatz Equations for $N$ bulk sites, $M$ rapidities
$\mu : \mathrm{Fin}\,M \to \mathbb{C}$, and impurity parameter $d \in \mathbb{C}$
(Eq. `\eqref{BAE}`). -/
def SatisfiesImpurityBAE (N M : ℕ) (d : ℂ) (μ : Fin M → ℂ) : Prop :=
  ∀ j : Fin M,
    (baeRatio 1 (μ j)) ^ (2 * N) *
      baeRatio 1 (μ j - d) * baeRatio 1 (μ j + d) =
    ∏ l ∈ Finset.univ.erase j, baeRatio 2 (μ j - μ l) * baeRatio 2 (μ j + μ l)

/-- Total magnetization $S_z = \frac{N + 1}{2} - M$ associated with an $M$-rapidity Bethe
eigenstate on $N$ bulk sites plus one impurity site. -/
noncomputable def betheMagnetization (N M : ℕ) : ℝ :=
  ((N : ℝ) + 1) / 2 - (M : ℝ)

theorem betheMagnetization_def (N M : ℕ) :
    betheMagnetization N M = ((N : ℝ) + 1) / 2 - (M : ℝ) := by
  unfold betheMagnetization; exact (zero_add _).symm.trans (zero_add _)

/-! ### Bulk $n$-String Configurations and Fused Scattering Phases -/

/-- Individual root $\mu_{\alpha, j}^{(n)} = \Lambda + \frac{i}{2}(n - 1 - 2j)$ ($0 \le j < n$)
within a bulk $n$-string centered at $\Lambda \in \mathbb{C}$ (Eq. `\eqref{strings}`). -/
noncomputable def bulkStringRoot (Λ : ℂ) (n j : ℕ) : ℂ :=
  Λ + Complex.I * (((n : ℂ) - 1 - 2 * (j : ℂ)) / 2)

theorem bulkStringRoot_def (Λ : ℂ) (n j : ℕ) :
    bulkStringRoot Λ n j = Λ + Complex.I * (((n : ℂ) - 1 - 2 * (j : ℂ)) / 2) := by
  unfold bulkStringRoot; exact (zero_add _).symm.trans (zero_add _)

/-- Conjugation symmetry of a bulk $n$-string with real center $\Lambda \in \mathbb{R}$:
$\overline{\mu_j^{(n)}} = \mu_{n - 1 - j}^{(n)}$ for $j < n$. -/
theorem star_bulkStringRoot_of_real (Λ : ℝ) {n j : ℕ} (hj : j < n) :
    star (bulkStringRoot (Λ : ℂ) n j) = bulkStringRoot (Λ : ℂ) n (n - 1 - j) := by
  unfold bulkStringRoot
  have hcast : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - (j : ℂ) := by
    have : j ≤ n - 1 := by omega
    rw [Nat.cast_sub this, Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  simp only [hcast, Complex.star_def, map_add, map_mul, map_div₀, map_sub, map_one,
    map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma bulkStringRoot_shift (Λ : ℂ) (n j : ℕ) :
    bulkStringRoot Λ (n + 1) (j + 1) = bulkStringRoot (Λ - Complex.I / 2) n j := by
  unfold bulkStringRoot
  push_cast
  ring

private lemma bulkStringRoot_zero (Λ : ℂ) (n : ℕ) :
    bulkStringRoot Λ (n + 1) 0 = Λ + Complex.I * (n : ℂ) / 2 := by
  unfold bulkStringRoot
  push_cast
  ring

/-- Telescoping fusion identity for the bulk kinetic factor of an $n$-string ($n \ge 1$):
$\prod_{j=0}^{n-1} \frac{\mu_j^{(n)} - i/2}{\mu_j^{(n)} + i/2} =
\frac{\Lambda - i n / 2}{\Lambda + i n / 2}$, provided intermediate denominators do not vanish. -/
theorem prod_bulkString_kinetic :
    ∀ (n : ℕ) (Λ : ℂ), 1 ≤ n →
      (∀ k : ℕ, k ≤ n → Λ + Complex.I * (((n : ℂ) - 2 * (k : ℂ)) / 2) ≠ 0) →
      (∏ j ∈ Finset.range n, baeRatio 1 (bulkStringRoot Λ n j)) =
        baeRatio (n : ℂ) Λ
  | 0, _, h1, _ => by omega
  | 1, Λ, _, _ => by
    simp only [Finset.range_one, Finset.prod_singleton, bulkStringRoot, baeRatio]
    push_cast
    ring_nf
  | n + 2, Λ, _, hne => by
    rw [Finset.prod_range_succ']
    have h0 : baeRatio 1 (bulkStringRoot Λ (n + 2) 0) =
        (Λ + Complex.I * ((n : ℂ) / 2)) / (Λ + Complex.I * (((n : ℂ) + 2) / 2)) := by
      rw [bulkStringRoot_zero, baeRatio]
      push_cast
      ring_nf
    have hshift : ∀ j ∈ Finset.range (n + 1),
        baeRatio 1 (bulkStringRoot Λ (n + 2) (j + 1)) =
          baeRatio 1 (bulkStringRoot (Λ - Complex.I / 2) (n + 1) j) := by
      intro j _
      rw [bulkStringRoot_shift]
    rw [Finset.prod_congr rfl hshift, prod_bulkString_kinetic (n + 1) (Λ - Complex.I / 2)
      (by omega)]
    · rw [h0, baeRatio, baeRatio]
      have hden1 : Λ + Complex.I * ((n : ℂ) / 2) ≠ 0 := by
        have := hne 1 (by omega)
        convert this using 1
        push_cast
        ring
      push_cast
      have hnum : Λ - Complex.I / 2 - Complex.I * ((n : ℂ) + 1) / 2 =
          Λ - Complex.I * ((n : ℂ) + 2) / 2 := by ring
      have hden2 : Λ - Complex.I / 2 + Complex.I * ((n : ℂ) + 1) / 2 =
          Λ + Complex.I * ((n : ℂ) / 2) := by ring
      rw [hnum, hden2, div_mul_div_cancel₀ hden1]
      ring
    · intro k hk
      have := hne (k + 1) (by omega)
      convert this using 1
      push_cast
      ring

/-- Elementary string scattering phase $\Theta_n(x) = 2 \arctan(2 x / n)$ for $n \ge 1$
(Eq. (470)). -/
noncomputable def phaseTheta (n : ℕ) (x : ℝ) : ℝ :=
  2 * Real.arctan (2 * x / (n : ℝ))

theorem phaseTheta_def (n : ℕ) (x : ℝ) :
    phaseTheta n x = 2 * Real.arctan (2 * x / (n : ℝ)) := by
  unfold phaseTheta; exact (zero_add _).symm.trans (zero_add _)

/-- Composite string-string scattering phase $\Theta_{nm}(x)$ (Eqs. (475)–(480)). -/
noncomputable def phaseThetaNM (n m : ℕ) (x : ℝ) : ℝ :=
  if n = m then
    2 * (∑ k ∈ Finset.Icc 1 (n - 1), phaseTheta (2 * k) x) + phaseTheta (2 * n) x
  else
    phaseTheta (Int.natAbs ((n : ℤ) - (m : ℤ))) x +
      2 * (∑ k ∈ Finset.Icc 1 (min n m - 1),
        phaseTheta (Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * k) x) +
      phaseTheta (n + m) x

theorem phaseTheta_neg (n : ℕ) (x : ℝ) : phaseTheta n (-x) = -phaseTheta n x := by
  unfold phaseTheta
  rw [show 2 * (-x) / (n : ℝ) = -(2 * x / (n : ℝ)) by ring, Real.arctan_neg]
  ring

theorem phaseThetaNM_neg (n m : ℕ) (x : ℝ) : phaseThetaNM n m (-x) = -phaseThetaNM n m x := by
  unfold phaseThetaNM
  split_ifs
  · simp only [phaseTheta_neg, Finset.sum_neg_distrib]
    ring
  · simp only [phaseTheta_neg, Finset.sum_neg_distrib]
    ring

theorem phaseThetaNM_symm (n m : ℕ) (x : ℝ) : phaseThetaNM n m x = phaseThetaNM m n x := by
  unfold phaseThetaNM
  by_cases hnm : n = m
  · subst hnm; simp
  · have habs : Int.natAbs ((n : ℤ) - (m : ℤ)) = Int.natAbs ((m : ℤ) - (n : ℤ)) := by
      rw [← Int.natAbs_neg, neg_sub]
    split_ifs with heq
    · exact (hnm heq.symm).elim
    · rw [habs, min_comm, add_comm n m]

/-- Cayley-transform relation connecting the phase factor $\exp(i \Theta_n(x))$ with the
rational Bethe scattering ratio $(n/2 + i x)/(n/2 - i x)$ for $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem exp_I_mul_phaseTheta {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Complex.exp (Complex.I * (phaseTheta n x : ℂ)) =
      (((n : ℂ) / 2 + Complex.I * (x : ℂ)) / ((n : ℂ) / 2 - Complex.I * (x : ℂ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set t : ℝ := 2 * x / (n : ℝ)
  have hcos : Real.cos (Real.arctan t) ≠ 0 := (Real.cos_arctan_pos t).ne'
  have hcos' : (Real.cos (Real.arctan t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hsin : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  have h1 : Complex.exp (Complex.I * (Real.arctan t : ℂ)) =
      (1 + Complex.I * (t : ℂ)) * (Real.cos (Real.arctan t) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
    push_cast
    ring
  have h2 : Complex.exp (-Complex.I * (Real.arctan t : ℂ)) =
      (1 - Complex.I * (t : ℂ)) * (Real.cos (Real.arctan t) : ℂ) := by
    rw [show -Complex.I * (Real.arctan t : ℂ) = (-(Real.arctan t) : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hsin]
    push_cast
    ring
  have hsplit : Complex.exp (Complex.I * (phaseTheta n x : ℂ)) =
      Complex.exp (Complex.I * (Real.arctan t : ℂ)) /
        Complex.exp (-Complex.I * (Real.arctan t : ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1
    unfold phaseTheta
    change Complex.I * ↑(2 * Real.arctan t) =
      Complex.I * ↑(Real.arctan t) - -Complex.I * ↑(Real.arctan t)
    push_cast
    ring
  rw [hsplit, h1, h2, mul_div_mul_right _ _ hcos']
  have ht : (t : ℂ) = 2 * (x : ℂ) / (n : ℂ) := by
    unfold t
    push_cast
    ring
  rw [ht]
  field_simp [hn0']

/-! ### Boundary Bound-Mode Root and Higher-Order Boundary $m$-Strings -/

/-- Fundamental boundary bound-mode root $\mu_\gamma = i(\gamma - 1/2)$ appearing for
$\gamma > 1/2$ (line 303, Eq. `\eqref{log BAE gamma b 1}`). -/
noncomputable def boundaryRoot (γ : ℝ) : ℂ :=
  Complex.I * ((γ : ℂ) - 1 / 2)

theorem boundaryRoot_def (γ : ℝ) :
    boundaryRoot γ = Complex.I * ((γ : ℂ) - 1 / 2) := by
  unfold boundaryRoot; exact (zero_add _).symm.trans (zero_add _)

/-- Order $m = \lfloor \gamma + 1/2 \rfloor$ of the higher-order boundary string for $\gamma > 1$
(line 303, Subsec. `Higher-order boundary string`). -/
noncomputable def higherBoundaryStringOrder (γ : ℝ) : ℕ :=
  Nat.floor (γ + 1 / 2)

theorem higherBoundaryStringOrder_def (γ : ℝ) :
    higherBoundaryStringOrder γ = Nat.floor (γ + 1 / 2) := by
  unfold higherBoundaryStringOrder; exact (Nat.zero_add _).symm.trans (Nat.zero_add _)

/-- Individual root $\mu_{\gamma, l}^{(m)} = \mu_\gamma - i l = i(\gamma - 1/2 - l)$
($l = 0, \dots, m$) in the higher-order boundary $m$-string (line 303, line 794). -/
noncomputable def higherBoundaryStringRoot (γ : ℝ) (l : ℕ) : ℂ :=
  boundaryRoot γ - Complex.I * (l : ℂ)

theorem higherBoundaryStringRoot_def (γ : ℝ) (l : ℕ) :
    higherBoundaryStringRoot γ l = boundaryRoot γ - Complex.I * (l : ℂ) := by
  unfold higherBoundaryStringRoot; exact (zero_add _).symm.trans (zero_add _)

/-- **Boundary-root scattering cancellation** (Eq. `\eqref{log BAE gamma b 1}`, line 733):
dividing the bare impurity factor $e_1(\mu - i\gamma) e_1(\mu + i\gamma)$ by the scattering
factor $e_2(\mu - \mu_\gamma) e_2(\mu + \mu_\gamma)$ of the boundary root
$\mu_\gamma = i(\gamma - 1/2)$ replaces $\gamma$ with $\gamma - 1$ and inverts the factor. -/
theorem boundaryRoot_scattering_cancellation (μ : ℂ) (γ : ℝ)
    (h1 : μ - Complex.I * ((γ : ℂ) + 1 / 2) ≠ 0)
    (h2 : μ + Complex.I * ((γ : ℂ) + 1 / 2) ≠ 0)
    (h3 : μ - Complex.I * ((γ : ℂ) - 1 / 2) ≠ 0)
    (h4 : μ + Complex.I * ((γ : ℂ) - 1 / 2) ≠ 0)
    (h5 : μ - Complex.I * ((γ : ℂ) - 3 / 2) ≠ 0)
    (h6 : μ + Complex.I * ((γ : ℂ) - 3 / 2) ≠ 0) :
    (baeRatio 1 (μ - Complex.I * (γ : ℂ)) * baeRatio 1 (μ + Complex.I * (γ : ℂ))) /
      (baeRatio 2 (μ - boundaryRoot γ) * baeRatio 2 (μ + boundaryRoot γ)) =
    (baeRatio 1 (μ + Complex.I * ((γ : ℂ) - 1)) *
      baeRatio 1 (μ - Complex.I * ((γ : ℂ) - 1)))⁻¹ := by
  simp only [baeRatio, boundaryRoot]
  have e1 : μ - Complex.I * (γ : ℂ) - Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2) := by ring
  have e2 : μ - Complex.I * (γ : ℂ) + Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) - 1 / 2) := by ring
  have e3 : μ + Complex.I * (γ : ℂ) - Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) - 1 / 2) := by ring
  have e4 : μ + Complex.I * (γ : ℂ) + Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2) := by ring
  have e5 : μ - Complex.I * ((γ : ℂ) - 1 / 2) - Complex.I * 2 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2) := by ring
  have e6 : μ - Complex.I * ((γ : ℂ) - 1 / 2) + Complex.I * 2 / 2 =
      μ - Complex.I * ((γ : ℂ) - 3 / 2) := by ring
  have e7 : μ + Complex.I * ((γ : ℂ) - 1 / 2) - Complex.I * 2 / 2 =
      μ + Complex.I * ((γ : ℂ) - 3 / 2) := by ring
  have e8 : μ + Complex.I * ((γ : ℂ) - 1 / 2) + Complex.I * 2 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2) := by ring
  have e9 : μ + Complex.I * ((γ : ℂ) - 1) - Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) - 3 / 2) := by ring
  have e10 : μ + Complex.I * ((γ : ℂ) - 1) + Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) - 1 / 2) := by ring
  have e11 : μ - Complex.I * ((γ : ℂ) - 1) - Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) - 1 / 2) := by ring
  have e12 : μ - Complex.I * ((γ : ℂ) - 1) + Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) - 3 / 2) := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  set a1 := μ - Complex.I * ((γ : ℂ) + 1 / 2)
  set a2 := μ + Complex.I * ((γ : ℂ) + 1 / 2)
  set b1 := μ - Complex.I * ((γ : ℂ) - 1 / 2)
  set b2 := μ + Complex.I * ((γ : ℂ) - 1 / 2)
  set c1 := μ - Complex.I * ((γ : ℂ) - 3 / 2)
  set c2 := μ + Complex.I * ((γ : ℂ) - 3 / 2)
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_eq]
  field_simp [h1, h2, h3, h4, h5, h6]

private lemma higherBoundaryString_step_alg (μ : ℂ) (γ : ℝ) (m : ℕ) :
    ((baeRatio 1 (μ + Complex.I * ((γ : ℂ) - (m : ℂ) - 1)) *
        baeRatio 1 (μ - Complex.I * ((γ : ℂ) - (m : ℂ) - 1)))⁻¹) /
      (baeRatio 2 (μ - higherBoundaryStringRoot γ (m + 1)) *
        baeRatio 2 (μ + higherBoundaryStringRoot γ (m + 1))) =
    (((baeRatio 1 (μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ))) *
        baeRatio 1 (μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ)))) ^ 2) *
      (baeRatio 1 (μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1)) *
        baeRatio 1 (μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1))))⁻¹ := by
  simp only [baeRatio, higherBoundaryStringRoot, boundaryRoot]
  have ha : μ - (Complex.I * ((γ : ℂ) - 1 / 2) - Complex.I * ((m + 1 : ℕ) : ℂ)) -
      Complex.I * 2 / 2 = μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 1 : ℕ) : ℂ)) := by
    push_cast; ring
  have hb : μ - (Complex.I * ((γ : ℂ) - 1 / 2) - Complex.I * ((m + 1 : ℕ) : ℂ)) +
      Complex.I * 2 / 2 = μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 3 : ℕ) : ℂ)) := by
    push_cast; ring
  have hc : μ + (Complex.I * ((γ : ℂ) - 1 / 2) - Complex.I * ((m + 1 : ℕ) : ℂ)) -
      Complex.I * 2 / 2 = μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 3 : ℕ) : ℂ)) := by
    push_cast; ring
  have hd : μ + (Complex.I * ((γ : ℂ) - 1 / 2) - Complex.I * ((m + 1 : ℕ) : ℂ)) +
      Complex.I * 2 / 2 = μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 1 : ℕ) : ℂ)) := by
    push_cast; ring
  have he : μ + Complex.I * ((γ : ℂ) - (m : ℂ) - 1) - Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 2 : ℕ) : ℂ)) := by push_cast; ring
  have hf : μ + Complex.I * ((γ : ℂ) - (m : ℂ) - 1) + Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 1 : ℕ) : ℂ)) := by push_cast; ring
  have hg : μ - Complex.I * ((γ : ℂ) - (m : ℂ) - 1) - Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 1 : ℕ) : ℂ)) := by push_cast; ring
  have hh : μ - Complex.I * ((γ : ℂ) - (m : ℂ) - 1) + Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 2 : ℕ) : ℂ)) := by push_cast; ring
  have hi : μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ)) - Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 2 : ℕ) : ℂ)) := by push_cast; ring
  have hj : μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ)) + Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 1 : ℕ) : ℂ)) := by push_cast; ring
  have hk : μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ)) - Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 1 : ℕ) : ℂ)) := by push_cast; ring
  have hl : μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ)) + Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 2 : ℕ) : ℂ)) := by push_cast; ring
  have hm : μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1) - Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 3 : ℕ) : ℂ)) := by push_cast; ring
  have hn : μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1) + Complex.I * 1 / 2 =
      μ + Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 2 : ℕ) : ℂ)) := by push_cast; ring
  have ho : μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1) - Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 2 : ℕ) : ℂ)) := by push_cast; ring
  have hp : μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1) + Complex.I * 1 / 2 =
      μ - Complex.I * ((γ : ℂ) + 1 / 2 - ((m + 3 : ℕ) : ℂ)) := by push_cast; ring
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl, hm, hn, ho, hp]
  field_simp

/-- **Higher-order boundary $m$-string scattering telescope** (Eq. `\eqref{sigma_n^h gamma_a}`,
lines 796–803): dividing the bare impurity factor by the product of scattering factors over
the boundary $m$-string $\mu_{\gamma, l}^{(m)} = i(\gamma - 1/2 - l)$ ($l = 0, \dots, m$)
telescopes to the double-pole shifted impurity factor with parameters $\gamma - k$
($k = 1, \dots, m$) and single-pole parameter $\gamma - m - 1$. -/
theorem higherBoundaryString_scattering_cancellation (μ : ℂ) (γ : ℝ) :
    ∀ (m : ℕ),
      (∀ k : ℕ, k ≤ m + 2 →
        μ - Complex.I * ((γ : ℂ) + 1 / 2 - (k : ℂ)) ≠ 0 ∧
        μ + Complex.I * ((γ : ℂ) + 1 / 2 - (k : ℂ)) ≠ 0) →
      (baeRatio 1 (μ - Complex.I * (γ : ℂ)) * baeRatio 1 (μ + Complex.I * (γ : ℂ))) /
        (∏ l ∈ Finset.range (m + 1),
          baeRatio 2 (μ - higherBoundaryStringRoot γ l) *
            baeRatio 2 (μ + higherBoundaryStringRoot γ l)) =
      ((∏ k ∈ Finset.Icc 1 m,
          (baeRatio 1 (μ + Complex.I * ((γ : ℂ) - (k : ℂ))) *
            baeRatio 1 (μ - Complex.I * ((γ : ℂ) - (k : ℂ)))) ^ 2) *
        (baeRatio 1 (μ + Complex.I * ((γ : ℂ) - (m : ℂ) - 1)) *
          baeRatio 1 (μ - Complex.I * ((γ : ℂ) - (m : ℂ) - 1))))⁻¹
  | 0, hne => by
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [Finset.range_one, Finset.prod_singleton, hIcc, Finset.prod_empty, one_mul,
      Nat.cast_zero, sub_zero]
    simp only [higherBoundaryStringRoot, Nat.cast_zero, mul_zero, sub_zero]
    exact boundaryRoot_scattering_cancellation μ γ
      (by simpa using (hne 0 (by omega)).1)
      (by simpa using (hne 0 (by omega)).2)
      (by convert (hne 1 (by omega)).1 using 1; push_cast; ring)
      (by convert (hne 1 (by omega)).2 using 1; push_cast; ring)
      (by convert (hne 2 (by omega)).1 using 1; push_cast; ring)
      (by convert (hne 2 (by omega)).2 using 1; push_cast; ring)
  | m + 1, hne => by
    rw [Finset.prod_range_succ, ← div_div,
      higherBoundaryString_scattering_cancellation μ γ m (fun k hk ↦ hne k (by omega))]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hstep := higherBoundaryString_step_alg μ γ m
    set P := ∏ x ∈ Finset.Icc 1 m,
      (baeRatio 1 (μ + Complex.I * ((γ : ℂ) - (x : ℂ))) *
        baeRatio 1 (μ - Complex.I * ((γ : ℂ) - (x : ℂ)))) ^ 2
    set B := baeRatio 1 (μ + Complex.I * ((γ : ℂ) - (m : ℂ) - 1)) *
      baeRatio 1 (μ - Complex.I * ((γ : ℂ) - (m : ℂ) - 1))
    set D := baeRatio 2 (μ - higherBoundaryStringRoot γ (m + 1)) *
      baeRatio 2 (μ + higherBoundaryStringRoot γ (m + 1))
    set A := (baeRatio 1 (μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ))) *
      baeRatio 1 (μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ)))) ^ 2
    set B' := baeRatio 1 (μ + Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1)) *
      baeRatio 1 (μ - Complex.I * ((γ : ℂ) - ((m + 1 : ℕ) : ℂ) - 1))
    change (P * B)⁻¹ / D = (A * P * B')⁻¹
    have hstep' : B⁻¹ / D = (A * B')⁻¹ := hstep
    calc (P * B)⁻¹ / D
      _ = P⁻¹ * (B⁻¹ / D) := by rw [mul_inv, mul_div_assoc]
      _ = P⁻¹ * (A * B')⁻¹ := by rw [hstep']
      _ = (A * P * B')⁻¹ := by simp only [mul_inv]; ring

end Papers.arxiv_2508_19334
