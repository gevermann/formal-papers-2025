module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili, "A Novel Homotopy
   Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and
   Comparative Analysis", arXiv:2506.20457, https://arxiv.org/abs/2506.20457. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# He's and Adomian Polynomials on Normed Spaces and Banach Algebras

This module formalizes the nonlinear jet operators underlying the Homotopy Perturbation Sumudu
Transform Method (HPSTM) and the Adomian Decomposition Method (ADM) on real normed spaces and
commutative normed `ℝ`-algebras (covering both scalar functions and continuous-function Banach
algebras such as `C(Set.Icc a b, ℝ)`).

Given a nonlinear operator `N : E → F` between real normed spaces and a sequence `u : ℕ → E`,
both He's homotopy perturbation polynomials $H_n(u_0, \dots, u_n)$ and Adomian decomposition
polynomials $A_n(u_0, \dots, u_n)$ are defined by the scaled iterated derivative
$$\frac{1}{\Gamma(n + 1)} \left.\frac{\mathrm{d}^n}{\mathrm{d}p^n}
  N\!\left(\sum_{k=0}^n p^k u_k\right)\right|_{p=0}.$$
When `E` is complete, `N` is $C^n$ at `u 0`, and $\sum_{k=0}^\infty r^k \|u_k\| < \infty$ for
some radius $r > 0$, Faà di Bruno's formula shows that differentiating the infinite homotopy
series $N\!\left(\sum_{k=0}^\infty p^k u_k\right)$ at $p = 0$ produces the exact same polynomial
`adomianPoly N u n`.

## Main declarations

* `Papers.«arxiv-2506.20457».homotopyPartialSum`: the degree-`n` homotopy polynomial
  $p \mapsto \sum_{k=0}^n p^k u_k$, together with evaluation and low-degree expansion lemmas.
* `Papers.«arxiv-2506.20457».adomianPoly`: the $n$-th Adomian / He polynomial of `N` along `u`,
  defined via `Real.Gamma ((n : ℝ) + 1)` and `iteratedDeriv`.
* `Papers.«arxiv-2506.20457».seriesHomotopyPoly` and
  `Papers.«arxiv-2506.20457».seriesHomotopyPoly_eq_adomianPoly`: the infinite-series homotopy
  definition and its agreement with `adomianPoly` whenever `N` is $C^n$ at `u 0` and `u` has
  positive convergence radius.
* `Papers.«arxiv-2506.20457».adomianPoly_zero`, `Papers.«arxiv-2506.20457».adomianPoly_one`,
  `Papers.«arxiv-2506.20457».adomianPoly_two`, `Papers.«arxiv-2506.20457».adomianPoly_const`,
  `Papers.«arxiv-2506.20457».adomianPoly_continuousLinearMap`,
  `Papers.«arxiv-2506.20457».adomianPoly_add`, `Papers.«arxiv-2506.20457».adomianPoly_sub`,
  `Papers.«arxiv-2506.20457».adomianPoly_smul`: low-order Fréchet-derivative formulas and
  linearity rules.
* `Papers.«arxiv-2506.20457».adomianPoly_bilinear`: Cauchy-convolution formula
  $\sum_{j=0}^n B(u_j, v_{n-j})$ for any continuous bilinear map `B : E₁ →L[ℝ] E₂ →L[ℝ] F`, with
  explicit $n = 0, 1, 2$ specializations.
* `Papers.«arxiv-2506.20457».adomianPoly_sq`, `Papers.«arxiv-2506.20457».adomianPoly_cube`,
  `Papers.«arxiv-2506.20457».adomianPoly_fisher`: closed-form formulas at all orders
  $n \in \mathbb{N}$ and at $n = 0, 1, 2$ on any commutative normed `ℝ`-algebra, covering
  quadratic, cubic, and Fisher reaction nonlinearities.
* `Papers.«arxiv-2506.20457».hasSum_adomianPoly_sq`,
  `Papers.«arxiv-2506.20457».hasSum_adomianPoly_cube`,
  `Papers.«arxiv-2506.20457».hasSum_adomianPoly_fisher`,
  `Papers.«arxiv-2506.20457».hasSum_adomianPoly_cubic`: exact infinite-series summation identities
  $\sum_{n=0}^\infty A_n(u) = N\!\left(\sum_{k=0}^\infty u_k\right)$ in complete commutative
  normed `ℝ`-algebras for absolutely summable series.
* `Papers.«arxiv-2506.20457».geometricUnitIntervalSeq` and
  `Papers.«arxiv-2506.20457».hasSum_adomianPoly_fisher_geometricUnitIntervalSeq`: concrete
  non-degenerate witness in the Banach algebra `C(Set.Icc (0 : ℝ) 1, ℝ)`.

## Source correspondence

* Section 2.1 (`arXiv:2506.20457v2`): homotopy series and He's polynomials
  $H_n(u_0, \dots, u_n) = \frac{1}{\Gamma(n+1)} \partial_p^n N[\sum_{k=0}^\infty
  p^k u_k]|_{p=0}$, formalized by `homotopyPartialSum`, `adomianPoly`, `seriesHomotopyPoly`, and
  `seriesHomotopyPoly_eq_adomianPoly`.
* Section 2.3 (`arXiv:2506.20457v2`): Adomian series $N[u] = \sum_{n=0}^\infty A_n$ and the
  identical differential formula for $A_n$, together with exact series summation in
  `hasSum_adomianPoly_sq`, `hasSum_adomianPoly_cube`, `hasSum_adomianPoly_fisher`, and
  `hasSum_adomianPoly_cubic`.
* Section 3, Example 1 (`arXiv:2506.20457v2`): bilinear He polynomials
  $H_0 = u_0 u_{0x}$, $H_1 = u_0 u_{1x} + u_1 u_{0x}$, and
  $H_2 = u_0 u_{2x} + u_1 u_{1x} + u_2 u_{0x}$, formalized for general continuous bilinear maps in
  `adomianPoly_bilinear_zero`, `adomianPoly_bilinear_one`, and `adomianPoly_bilinear_two` (and for
  algebra multiplication in `adomianPoly_mul_zero`, `adomianPoly_mul_one`, and
  `adomianPoly_mul_two`).
* Section 3, Examples 2–3 (`arXiv:2506.20457v2`): cubic heat-transfer terms ($u^3$ at
  $n = 0, 1, 2$ in `adomianPoly_cube_zero`, `adomianPoly_cube_one`, `adomianPoly_cube_two`) and
  Fisher reaction terms ($6 u (1 - u)$ at $n = 0, 1, 2$ in `adomianPoly_fisher_zero`,
  `adomianPoly_fisher_one`, `adomianPoly_fisher_two`).
-/

public section

open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2506_20457

/-! ### Partial homotopy polynomials -/

section PartialSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The degree-`n` homotopy polynomial $\sum_{k=0}^n p^k u_k$ associated with a sequence
`u : ℕ → E` and homotopy parameter `p : ℝ`. -/
def homotopyPartialSum (u : ℕ → E) (n : ℕ) (p : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), p ^ k • u k

theorem homotopyPartialSum_def (u : ℕ → E) (n : ℕ) (p : ℝ) :
    homotopyPartialSum u n p = ∑ k ∈ Finset.range (n + 1), p ^ k • u k := by
  rfl

/-- Adding one more homotopy order appends the monomial $p^{n+1} u_{n+1}$. -/
theorem homotopyPartialSum_succ (u : ℕ → E) (n : ℕ) (p : ℝ) :
    homotopyPartialSum u (n + 1) p = homotopyPartialSum u n p + p ^ (n + 1) • u (n + 1) := by
  rw [homotopyPartialSum_def, Finset.sum_range_succ, homotopyPartialSum_def]

@[simp, grind =]
theorem homotopyPartialSum_at_zero (u : ℕ → E) (n : ℕ) :
    homotopyPartialSum u n 0 = u 0 := by
  induction n with
  | zero => simp [homotopyPartialSum_def]
  | succ n ih => simp [homotopyPartialSum_succ, ih]

@[simp, grind =]
theorem homotopyPartialSum_zero (u : ℕ → E) (p : ℝ) :
    homotopyPartialSum u 0 p = u 0 := by
  simp [homotopyPartialSum_def]

/-- First-order homotopy polynomial $u_0 + p u_1$. -/
theorem homotopyPartialSum_one (u : ℕ → E) (p : ℝ) :
    homotopyPartialSum u 1 p = u 0 + p • u 1 := by
  rw [homotopyPartialSum_succ, homotopyPartialSum_zero, pow_one]

/-- Second-order homotopy polynomial $u_0 + p u_1 + p^2 u_2$. -/
theorem homotopyPartialSum_two (u : ℕ → E) (p : ℝ) :
    homotopyPartialSum u 2 p = u 0 + p • u 1 + p ^ 2 • u 2 := by
  rw [homotopyPartialSum_succ, homotopyPartialSum_one]

/-- Every finite homotopy polynomial `p ↦ homotopyPartialSum u n p` is smooth on `ℝ`. -/
theorem contDiff_homotopyPartialSum (u : ℕ → E) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (homotopyPartialSum u n) := by
  rw [show homotopyPartialSum u n = fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1), p ^ k • u k from rfl]
  fun_prop

private lemma iteratedDeriv_pow_smul_zero (m k : ℕ) (x : E) :
    iteratedDeriv m (fun p : ℝ ↦ p ^ k • x) 0 =
      if m = k then (k.factorial : ℝ) • x else 0 := by
  have hpow : ContDiffAt ℝ m (fun p : ℝ ↦ p ^ k) 0 := by fun_prop
  rw [iteratedDeriv_smul_const hpow x, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma inv_factorial_smul_iteratedDeriv_pow_smul_zero (n k : ℕ) (x : E) :
    (n.factorial : ℝ)⁻¹ • iteratedDeriv n (fun p : ℝ ↦ p ^ k • x) 0 =
      if k = n then x else 0 := by
  rw [iteratedDeriv_pow_smul_zero]
  by_cases hkn : k = n
  · subst hkn
    have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · have hnk : n ≠ k := fun h ↦ hkn h.symm
    rw [ite_eq_right hnk, ite_eq_right hkn, smul_zero]

private lemma iteratedDeriv_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (m : ℕ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) 0) :
    iteratedDeriv m (fun p : ℝ ↦ ∑ i ∈ s, f i p) 0 =
      ∑ i ∈ s, iteratedDeriv m (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiffAt ℝ m (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ m (fun p : ℝ ↦ ∑ i ∈ s, f i p) 0 :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun p : ℝ ↦ ∑ i ∈ insert a s, f i p) =
        fun p : ℝ ↦ f a p + ∑ i ∈ s, f i p := by
      ext p
      exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- At $p = 0$, the $m$-th derivative of `homotopyPartialSum u n` equals $m! \, u_m$ for $m \le n$
and vanishes for $m > n$. -/
theorem iteratedDeriv_homotopyPartialSum_at_zero (u : ℕ → E) (n m : ℕ) :
    iteratedDeriv m (homotopyPartialSum u n) 0 =
      if m ≤ n then (m.factorial : ℝ) • u m else 0 := by
  rw [show homotopyPartialSum u n = fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1), p ^ k • u k from rfl,
    iteratedDeriv_sum_zero _ _ m (fun k _ ↦ by fun_prop)]
  simp_rw [iteratedDeriv_pow_smul_zero]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      exact ite_eq_right hkm.symm
    · intro hm
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm
  · rw [ite_eq_right hmn]
    refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega

end PartialSum

/-! ### Adomian and He polynomials on normed spaces -/

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The $n$-th Adomian / He polynomial of a nonlinear map `N : E → F` along `u : ℕ → E`, defined by
$\frac{1}{\Gamma(n + 1)} \left.\frac{\mathrm{d}^n}{\mathrm{d}p^n}
N\!\left(\sum_{k=0}^n p^k u_k\right)\right|_{p=0}$. Both He's homotopy perturbation polynomials
$H_n$ and Adomian decomposition polynomials $A_n$ apply this identical scaled jet operator at
$p = 0$. -/
noncomputable def adomianPoly (N : E → F) (u : ℕ → E) (n : ℕ) : F :=
  (Real.Gamma ((n : ℝ) + 1))⁻¹ •
    iteratedDeriv n (fun p : ℝ ↦ N (homotopyPartialSum u n p)) 0

theorem adomianPoly_def (N : E → F) (u : ℕ → E) (n : ℕ) :
    adomianPoly N u n =
      (Real.Gamma ((n : ℝ) + 1))⁻¹ •
        iteratedDeriv n (fun p : ℝ ↦ N (homotopyPartialSum u n p)) 0 := by
  rfl

/-- Reformulation of `adomianPoly` with the factorial denominator $(n!)^{-1}$ in place of
$\Gamma(n + 1)^{-1}$. -/
theorem adomianPoly_eq_inv_factorial_smul (N : E → F) (u : ℕ → E) (n : ℕ) :
    adomianPoly N u n =
      (n.factorial : ℝ)⁻¹ • iteratedDeriv n (fun p : ℝ ↦ N (homotopyPartialSum u n p)) 0 := by
  rw [adomianPoly_def, Real.Gamma_nat_eq_factorial]

/-- Infinite-series homotopy polynomial
$\frac{1}{\Gamma(n + 1)} \left.\frac{\mathrm{d}^n}{\mathrm{d}p^n}
N\!\left(\sum_{k=0}^\infty p^k u_k\right)\right|_{p=0}$ formed directly from the full power series
$\sum_{k=0}^\infty p^k u_k$. -/
noncomputable def seriesHomotopyPoly (N : E → F) (u : ℕ → E) (n : ℕ) : F :=
  (Real.Gamma ((n : ℝ) + 1))⁻¹ •
    iteratedDeriv n (fun p : ℝ ↦ N (∑' k : ℕ, p ^ k • u k)) 0

theorem seriesHomotopyPoly_def (N : E → F) (u : ℕ → E) (n : ℕ) :
    seriesHomotopyPoly N u n =
      (Real.Gamma ((n : ℝ) + 1))⁻¹ •
        iteratedDeriv n (fun p : ℝ ↦ N (∑' k : ℕ, p ^ k • u k)) 0 := by
  rfl

/-- Reformulation of `seriesHomotopyPoly` with $(n!)^{-1}$ in place of $\Gamma(n + 1)^{-1}$. -/
theorem seriesHomotopyPoly_eq_inv_factorial_smul (N : E → F) (u : ℕ → E) (n : ℕ) :
    seriesHomotopyPoly N u n =
      (n.factorial : ℝ)⁻¹ • iteratedDeriv n (fun p : ℝ ↦ N (∑' k : ℕ, p ^ k • u k)) 0 := by
  rw [seriesHomotopyPoly_def, Real.Gamma_nat_eq_factorial]

@[simp, grind =]
theorem seriesHomotopyPoly_zero (N : E → F) (u : ℕ → E) :
    seriesHomotopyPoly N u 0 = N (u 0) := by
  have hsum : (∑' k : ℕ, (0 : ℝ) ^ k • u k) = u 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  simp [seriesHomotopyPoly_def, Real.Gamma_one, hsum]

/-- Whenever `E` is a Banach space, `N` is $C^n$ at `u 0`, and $\sum_{k=0}^\infty r^k \|u_k\|$
converges for some $r > 0$, the infinite-series homotopy polynomial `seriesHomotopyPoly N u n`
coincides with the finite-truncation polynomial `adomianPoly N u n`. -/
theorem seriesHomotopyPoly_eq_adomianPoly [CompleteSpace E] {N : E → F} {u : ℕ → E} {n : ℕ}
    {r : ℝ} (hN : ContDiffAt ℝ n N (u 0)) (hr : 0 < r)
    (hu : Summable (fun k : ℕ ↦ r ^ k * ‖u k‖)) :
    seriesHomotopyPoly N u n = adomianPoly N u n := by
  let P : FormalMultilinearSeries ℝ ℝ E := fun k ↦
    ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (u k)
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  have hsum_eq (p : ℝ) : P.sum p = ∑' k : ℕ, p ^ k • u k := by
    simp [FormalMultilinearSeries.sum, P, ContinuousMultilinearMap.mkPiRing_apply]
  have hrad : (r₀ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable ?_
    refine hu.congr fun k ↦ ?_
    change r ^ k * ‖u k‖ = ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (u k)‖ * r ^ k
    rw [ContinuousMultilinearMap.norm_mkPiRing, mul_comm]
  have hr₀_pos : (0 : ℝ≥0) < r₀ := hr
  have hrad_pos : 0 < P.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr hr₀_pos) hrad
  have hP : HasFPowerSeriesOnBall P.sum P 0 P.radius := P.hasFPowerSeriesOnBall hrad_pos
  have hP_zero : P.sum 0 = u 0 := by
    rw [hsum_eq, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  have hP_smooth : ContDiffAt ℝ n P.sum 0 := hP.analyticAt.contDiffAt.of_le le_top
  have hpart_smooth : ContDiffAt ℝ n (homotopyPartialSum u n) 0 :=
    (contDiff_homotopyPartialSum u n (m := (n : ℕ∞))).contDiffAt
  have hP_deriv (m : ℕ) : iteratedDeriv m P.sum 0 = (m.factorial : ℝ) • u m := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      hP.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin m ↦ (1 : ℝ))]
    simp [P, ContinuousMultilinearMap.mkPiRing_apply, Finset.card_univ, Fintype.card_perm,
      Nat.cast_smul_eq_nsmul]
  rw [seriesHomotopyPoly_def, adomianPoly_def]
  congr 1
  have hcomp₁ : (fun p : ℝ ↦ N (∑' k : ℕ, p ^ k • u k)) = N ∘ P.sum := by
    ext p
    exact (congrArg N (hsum_eq p)).symm
  have hN₁ : ContDiffAt ℝ n N (P.sum 0) := hP_zero.symm ▸ hN
  have hN₂ : ContDiffAt ℝ n N (homotopyPartialSum u n 0) :=
    (homotopyPartialSum_at_zero u n).symm ▸ hN
  rw [hcomp₁, iteratedDeriv_vcomp_eq_sum_orderedFinpartition hN₁ hP_smooth le_rfl,
    show (fun p : ℝ ↦ N (homotopyPartialSum u n p)) = N ∘ homotopyPartialSum u n from rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hN₂ hpart_smooth le_rfl,
    hP_zero, homotopyPartialSum_at_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  ext j
  rw [hP_deriv, iteratedDeriv_homotopyPartialSum_at_zero, ite_eq_left (c.partSize_le j)]

/-- Specialization of `seriesHomotopyPoly_eq_adomianPoly` when $\sum_{k=0}^\infty \|u_k\|$
converges (radius $r = 1$). -/
theorem seriesHomotopyPoly_eq_adomianPoly_of_summable_norm [CompleteSpace E] {N : E → F}
    {u : ℕ → E} {n : ℕ} (hN : ContDiffAt ℝ n N (u 0)) (hu : Summable (fun k : ℕ ↦ ‖u k‖)) :
    seriesHomotopyPoly N u n = adomianPoly N u n :=
  seriesHomotopyPoly_eq_adomianPoly hN zero_lt_one (by simpa using hu)

/-! ### Low-order formulas and linearity -/

@[simp, grind =]
theorem adomianPoly_zero (N : E → F) (u : ℕ → E) :
    adomianPoly N u 0 = N (u 0) := by
  simp [adomianPoly_def, Real.Gamma_one]

/-- First Adomian / He polynomial of a map `N : E → F` differentiable at `u 0`:
$A_1(u) = \mathrm{D}N(u_0)(u_1)$. -/
theorem adomianPoly_one {N : E → F} (u : ℕ → E) (hN : DifferentiableAt ℝ N (u 0)) :
    adomianPoly N u 1 = fderiv ℝ N (u 0) (u 1) := by
  have hsum : HasDerivAt (homotopyPartialSum u 1) (u 1) 0 := by
    have hfun : homotopyPartialSum u 1 = fun p : ℝ ↦ u 0 + p • u 1 :=
      funext (homotopyPartialSum_one u)
    rw [hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (u 1) |>.const_add (u 0)
  have hN' : HasFDerivAt N (fderiv ℝ N (u 0)) (homotopyPartialSum u 1 0) := by
    simpa [homotopyPartialSum_at_zero] using hN.hasFDerivAt
  rw [adomianPoly_eq_inv_factorial_smul, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedDeriv_one]
  exact (hN'.comp_hasDerivAt 0 hsum).deriv

/-- Second Adomian / He polynomial of a map `N : E → F` that is $C^2$ at `u 0`:
$A_2(u) = \mathrm{D}N(u_0)(u_2) + \frac{1}{2} \mathrm{D}^2 N(u_0)(u_1, u_1)$. -/
theorem adomianPoly_two {N : E → F} (u : ℕ → E) (hN : ContDiffAt ℝ 2 N (u 0)) :
    adomianPoly N u 2 =
      fderiv ℝ N (u 0) (u 2) + (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 N (u 0) (fun _ ↦ u 1) := by
  rw [adomianPoly_eq_inv_factorial_smul]
  have hpart : ContDiffAt ℝ 2 (homotopyPartialSum u 2) 0 :=
    (contDiff_homotopyPartialSum u 2 (m := (2 : ℕ∞))).contDiffAt
  have hN₂ : ContDiffAt ℝ 2 N (homotopyPartialSum u 2 0) :=
    (homotopyPartialSum_at_zero u 2).symm ▸ hN
  have hd1 : deriv (homotopyPartialSum u 2) 0 = u 1 := by
    rw [← iteratedDeriv_one, iteratedDeriv_homotopyPartialSum_at_zero]
    simp
  have hd2 : iteratedDeriv 2 (homotopyPartialSum u 2) 0 = (2 : ℝ) • u 2 := by
    rw [iteratedDeriv_homotopyPartialSum_at_zero]
    simp [Nat.factorial_two]
  rw [show (fun p : ℝ ↦ N (homotopyPartialSum u 2 p)) = N ∘ homotopyPartialSum u 2 from rfl,
    iteratedDeriv_vcomp_two hN₂ hpart, homotopyPartialSum_at_zero, hd1, hd2,
    ContinuousLinearMap.map_smul, Nat.factorial_two, Nat.cast_two, smul_add, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, add_comm]

/-- Constant operators have vanishing Adomian / He polynomials in every positive degree. -/
theorem adomianPoly_const (c : F) (u : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    adomianPoly (fun _ ↦ c) u n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simp [adomianPoly_def, iteratedDeriv_const]

/-- Continuous linear operators commute with Adomian / He polynomial extraction at every order:
$A_n(L, u) = L(u_n)$. -/
@[simp, grind =]
theorem adomianPoly_continuousLinearMap (L : E →L[ℝ] F) (u : ℕ → E) (n : ℕ) :
    adomianPoly L u n = L (u n) := by
  rw [adomianPoly_eq_inv_factorial_smul]
  have hfun : (fun p : ℝ ↦ L (homotopyPartialSum u n p)) = homotopyPartialSum (L ∘ u) n := by
    ext p
    simp [homotopyPartialSum_def]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hfun, iteratedDeriv_homotopyPartialSum_at_zero, ite_eq_left le_rfl, Function.comp_apply,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

@[simp, grind =]
theorem adomianPoly_id (u : ℕ → E) (n : ℕ) :
    adomianPoly (fun x : E ↦ x) u n = u n :=
  adomianPoly_continuousLinearMap (ContinuousLinearMap.id ℝ E) u n

@[simp]
theorem adomianPoly_smul (c : ℝ) (N : E → F) (u : ℕ → E) (n : ℕ) :
    adomianPoly (fun x ↦ c • N x) u n = c • adomianPoly N u n := by
  rw [adomianPoly_def, adomianPoly_def, iteratedDeriv_fun_const_smul_field, smul_comm]

@[simp]
theorem adomianPoly_neg (N : E → F) (u : ℕ → E) (n : ℕ) :
    adomianPoly (fun x ↦ -N x) u n = -adomianPoly N u n := by
  rw [adomianPoly_def, adomianPoly_def, iteratedDeriv_fun_neg, smul_neg]

/-- Additivity of Adomian / He polynomials for operators that are $C^n$ at `u 0`. -/
theorem adomianPoly_add {N₁ N₂ : E → F} {u : ℕ → E} {n : ℕ}
    (hN₁ : ContDiffAt ℝ n N₁ (u 0)) (hN₂ : ContDiffAt ℝ n N₂ (u 0)) :
    adomianPoly (fun x ↦ N₁ x + N₂ x) u n = adomianPoly N₁ u n + adomianPoly N₂ u n := by
  have hpart : ContDiffAt ℝ n (homotopyPartialSum u n) 0 :=
    (contDiff_homotopyPartialSum u n (m := (n : ℕ∞))).contDiffAt
  have hc₁ : ContDiffAt ℝ n (fun p : ℝ ↦ N₁ (homotopyPartialSum u n p)) 0 :=
    ContDiffAt.comp 0 ((homotopyPartialSum_at_zero u n).symm ▸ hN₁) hpart
  have hc₂ : ContDiffAt ℝ n (fun p : ℝ ↦ N₂ (homotopyPartialSum u n p)) 0 :=
    ContDiffAt.comp 0 ((homotopyPartialSum_at_zero u n).symm ▸ hN₂) hpart
  rw [adomianPoly_def, adomianPoly_def, adomianPoly_def, iteratedDeriv_fun_add hc₁ hc₂, smul_add]

/-- Subtractivity of Adomian / He polynomials for operators that are $C^n$ at `u 0`. -/
theorem adomianPoly_sub {N₁ N₂ : E → F} {u : ℕ → E} {n : ℕ}
    (hN₁ : ContDiffAt ℝ n N₁ (u 0)) (hN₂ : ContDiffAt ℝ n N₂ (u 0)) :
    adomianPoly (fun x ↦ N₁ x - N₂ x) u n = adomianPoly N₁ u n - adomianPoly N₂ u n := by
  simpa only [sub_eq_add_neg, adomianPoly_neg] using adomianPoly_add hN₁ hN₂.neg

end NormedSpace

/-! ### Continuous bilinear operators -/

section Bilinear

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For any continuous bilinear operator `B : E₁ →L[ℝ] E₂ →L[ℝ] F`, the $n$-th Adomian / He
polynomial of $(x, y) \mapsto B(x, y)$ along $k \mapsto (u_k, v_k)$ is the Cauchy convolution
$\sum_{j=0}^n B(u_j, v_{n-j})$. -/
theorem adomianPoly_bilinear (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (u : ℕ → E₁) (v : ℕ → E₂) (n : ℕ) :
    adomianPoly (fun x : E₁ × E₂ ↦ B x.1 x.2) (fun k ↦ (u k, v k)) n =
      ∑ j ∈ Finset.range (n + 1), B (u j) (v (n - j)) := by
  rw [adomianPoly_eq_inv_factorial_smul]
  have hfst (p : ℝ) : (homotopyPartialSum (fun k ↦ (u k, v k)) n p).1 =
      homotopyPartialSum u n p := by
    simp [homotopyPartialSum_def, Prod.fst_sum]
  have hsnd (p : ℝ) : (homotopyPartialSum (fun k ↦ (u k, v k)) n p).2 =
      homotopyPartialSum v n p := by
    simp [homotopyPartialSum_def, Prod.snd_sum]
  have hexpand : (fun p : ℝ ↦ B (homotopyPartialSum (fun k ↦ (u k, v k)) n p).1
        (homotopyPartialSum (fun k ↦ (u k, v k)) n p).2) =
      fun p : ℝ ↦ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        p ^ (j + k) • B (u j) (v k) := by
    ext p
    rw [hfst, hsnd, homotopyPartialSum_def, homotopyPartialSum_def, map_sum B,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum (B (p ^ j • u j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul B, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, pow_add]
  rw [hexpand, iteratedDeriv_sum_zero _ _ n (fun j _ ↦ by fun_prop), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [iteratedDeriv_sum_zero _ _ n (fun k _ ↦ by fun_prop), Finset.smul_sum]
  simp_rw [inv_factorial_smul_iteratedDeriv_pow_smul_zero]
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.sum_eq_single (n - j)]
  · exact ite_eq_left (Nat.add_sub_of_le hjn)
  · intro k _ hkj
    exact ite_eq_right (by omega)
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Zeroth Adomian / He polynomial of a continuous bilinear map: $B(u_0, v_0)$. -/
theorem adomianPoly_bilinear_zero (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (u : ℕ → E₁) (v : ℕ → E₂) :
    adomianPoly (fun x : E₁ × E₂ ↦ B x.1 x.2) (fun k ↦ (u k, v k)) 0 = B (u 0) (v 0) := by
  simp

/-- First Adomian / He polynomial of a continuous bilinear map:
$B(u_0, v_1) + B(u_1, v_0)$. -/
theorem adomianPoly_bilinear_one (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (u : ℕ → E₁) (v : ℕ → E₂) :
    adomianPoly (fun x : E₁ × E₂ ↦ B x.1 x.2) (fun k ↦ (u k, v k)) 1 =
      B (u 0) (v 1) + B (u 1) (v 0) := by
  rw [adomianPoly_bilinear, Finset.sum_range_succ, Finset.sum_range_one]

/-- Second Adomian / He polynomial of a continuous bilinear map:
$B(u_0, v_2) + B(u_1, v_1) + B(u_2, v_0)$. -/
theorem adomianPoly_bilinear_two (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (u : ℕ → E₁) (v : ℕ → E₂) :
    adomianPoly (fun x : E₁ × E₂ ↦ B x.1 x.2) (fun k ↦ (u k, v k)) 2 =
      B (u 0) (v 2) + B (u 1) (v 1) + B (u 2) (v 0) := by
  rw [adomianPoly_bilinear, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

end Bilinear

/-! ### Commutative normed algebras: quadratic, cubic, and Fisher nonlinearities -/

section CommNormedAlgebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- Adomian / He polynomial of binary multiplication $(x, y) \mapsto x y$ in a commutative normed
`ℝ`-algebra. -/
theorem adomianPoly_mul (u v : ℕ → A) (n : ℕ) :
    adomianPoly (fun x : A × A ↦ x.1 * x.2) (fun k ↦ (u k, v k)) n =
      ∑ j ∈ Finset.range (n + 1), u j * v (n - j) :=
  adomianPoly_bilinear (ContinuousLinearMap.mul ℝ A) u v n

/-- Zeroth Adomian / He polynomial of $(x, y) \mapsto x y$: $u_0 v_0$. -/
theorem adomianPoly_mul_zero (u v : ℕ → A) :
    adomianPoly (fun x : A × A ↦ x.1 * x.2) (fun k ↦ (u k, v k)) 0 = u 0 * v 0 :=
  adomianPoly_bilinear_zero (ContinuousLinearMap.mul ℝ A) u v

/-- First Adomian / He polynomial of $(x, y) \mapsto x y$: $u_0 v_1 + u_1 v_0$. -/
theorem adomianPoly_mul_one (u v : ℕ → A) :
    adomianPoly (fun x : A × A ↦ x.1 * x.2) (fun k ↦ (u k, v k)) 1 =
      u 0 * v 1 + u 1 * v 0 :=
  adomianPoly_bilinear_one (ContinuousLinearMap.mul ℝ A) u v

/-- Second Adomian / He polynomial of $(x, y) \mapsto x y$:
$u_0 v_2 + u_1 v_1 + u_2 v_0$. -/
theorem adomianPoly_mul_two (u v : ℕ → A) :
    adomianPoly (fun x : A × A ↦ x.1 * x.2) (fun k ↦ (u k, v k)) 2 =
      u 0 * v 2 + u 1 * v 1 + u 2 * v 0 :=
  adomianPoly_bilinear_two (ContinuousLinearMap.mul ℝ A) u v

/-- For the quadratic nonlinearity $x \mapsto x^2$ on a commutative normed `ℝ`-algebra, the $n$-th
Adomian / He polynomial is $\sum_{j=0}^n u_j u_{n-j}$. -/
theorem adomianPoly_sq (u : ℕ → A) (n : ℕ) :
    adomianPoly (fun x : A ↦ x ^ 2) u n = ∑ j ∈ Finset.range (n + 1), u j * u (n - j) := by
  have hdiag : adomianPoly (fun x : A ↦ x ^ 2) u n =
      adomianPoly (fun x : A × A ↦ x.1 * x.2) (fun k ↦ (u k, u k)) n := by
    rw [adomianPoly_def, adomianPoly_def]
    congr 2
    ext p
    simp [homotopyPartialSum_def, sq, Prod.fst_sum, Prod.snd_sum]
  rw [hdiag, adomianPoly_mul]

/-- Zeroth Adomian / He polynomial of $x \mapsto x^2$: $u_0^2$. -/
theorem adomianPoly_sq_zero (u : ℕ → A) :
    adomianPoly (fun x : A ↦ x ^ 2) u 0 = u 0 ^ 2 := by
  simp

/-- First Adomian / He polynomial of $x \mapsto x^2$: $2 u_0 u_1$. -/
theorem adomianPoly_sq_one (u : ℕ → A) :
    adomianPoly (fun x : A ↦ x ^ 2) u 1 = (2 : ℝ) • (u 0 * u 1) := by
  rw [adomianPoly_sq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, tsub_self, mul_comm (u 1) (u 0),
    show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]

/-- Second Adomian / He polynomial of $x \mapsto x^2$: $2 u_0 u_2 + u_1^2$. -/
theorem adomianPoly_sq_two (u : ℕ → A) :
    adomianPoly (fun x : A ↦ x ^ 2) u 2 = (2 : ℝ) • (u 0 * u 2) + u 1 ^ 2 := by
  rw [adomianPoly_sq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, tsub_self, sq,
    show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [mul_comm (u 2) (u 0)]
  abel

/-- For the cubic nonlinearity $x \mapsto x^3$ on a commutative normed `ℝ`-algebra, the $n$-th
Adomian / He polynomial is the triple convolution
$\sum_{i=0}^n \sum_{j=0}^{n-i} u_i u_j u_{n-i-j}$. -/
theorem adomianPoly_cube (u : ℕ → A) (n : ℕ) :
    adomianPoly (fun x : A ↦ x ^ 3) u n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        u i * u j * u (n - i - j) := by
  rw [adomianPoly_eq_inv_factorial_smul]
  have hexpand : (fun p : ℝ ↦ homotopyPartialSum u n p ^ 3) =
      fun p : ℝ ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1), p ^ (i + j + k) • (u i * u j * u k) := by
    ext p
    rw [pow_three, homotopyPartialSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add]
  rw [hexpand, iteratedDeriv_sum_zero _ _ n (fun i _ ↦ by fun_prop), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_sum_zero _ _ n (fun j _ ↦ by fun_prop), Finset.smul_sum]
  have hinner (j : ℕ) :
      (n.factorial : ℝ)⁻¹ •
          iteratedDeriv n (fun p : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
            p ^ (i + j + k) • (u i * u j * u k)) 0 =
        if j ≤ n - i then u i * u j * u (n - i - j) else 0 := by
    rw [iteratedDeriv_sum_zero _ _ n (fun k _ ↦ by fun_prop), Finset.smul_sum]
    simp_rw [inv_factorial_smul_iteratedDeriv_pow_smul_zero]
    by_cases hji : j ≤ n - i
    · rw [ite_eq_left hji, Finset.sum_eq_single (n - i - j)]
      · exact ite_eq_left (by omega)
      · intro k _ hk
        exact ite_eq_right (by omega)
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [ite_eq_right hji]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
  simp_rw [hinner]
  have hsub : Finset.range (n - i + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro j _ hj
    have hnot : ¬ j ≤ n - i := fun hle ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    exact ite_eq_right hnot

/-- Zeroth Adomian / He polynomial of $x \mapsto x^3$: $u_0^3$. -/
theorem adomianPoly_cube_zero (u : ℕ → A) :
    adomianPoly (fun x : A ↦ x ^ 3) u 0 = u 0 ^ 3 := by
  simp

/-- First Adomian / He polynomial of $x \mapsto x^3$: $3 u_0^2 u_1$. -/
theorem adomianPoly_cube_one (u : ℕ → A) :
    adomianPoly (fun x : A ↦ x ^ 3) u 1 = (3 : ℝ) • (u 0 ^ 2 * u 1) := by
  rw [adomianPoly_cube, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, tsub_self, zero_add, Finset.sum_range_succ,
    show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  ring

/-- Second Adomian / He polynomial of $x \mapsto x^3$: $3(u_0^2 u_2 + u_0 u_1^2)$. -/
theorem adomianPoly_cube_two (u : ℕ → A) :
    adomianPoly (fun x : A ↦ x ^ 3) u 2 = (3 : ℝ) • (u 0 ^ 2 * u 2 + u 0 * u 1 ^ 2) := by
  rw [adomianPoly_cube, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, tsub_self, zero_add, Finset.sum_range_succ,
    show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  ring

/-- For the Fisher logistic nonlinearity $x \mapsto 6 x (1 - x)$ on a commutative normed
`ℝ`-algebra, the $n$-th Adomian / He polynomial is
$6 \left(u_n - \sum_{j=0}^n u_j u_{n-j}\right)$. -/
theorem adomianPoly_fisher (u : ℕ → A) (n : ℕ) :
    adomianPoly (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) u n =
      (6 : ℝ) • (u n - ∑ j ∈ Finset.range (n + 1), u j * u (n - j)) := by
  have hfun : (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) = fun x : A ↦ (6 : ℝ) • (x - x ^ 2) := by
    ext x
    rw [mul_sub, mul_one, sq]
  have hid : ContDiffAt ℝ n (fun x : A ↦ x) (u 0) := contDiffAt_id
  have hsq : ContDiffAt ℝ n (fun x : A ↦ x ^ 2) (u 0) := by fun_prop
  rw [hfun, adomianPoly_smul, adomianPoly_sub hid hsq, adomianPoly_id, adomianPoly_sq]

/-- Zeroth Adomian / He polynomial of $x \mapsto 6 x (1 - x)$: $6 u_0 (1 - u_0)$. -/
theorem adomianPoly_fisher_zero (u : ℕ → A) :
    adomianPoly (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) u 0 =
      (6 : ℝ) • (u 0 * (1 - u 0)) := by
  simp [adomianPoly_zero]

/-- First Adomian / He polynomial of $x \mapsto 6 x (1 - x)$: $6 (u_1 - 2 u_0 u_1)$. -/
theorem adomianPoly_fisher_one (u : ℕ → A) :
    adomianPoly (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) u 1 =
      (6 : ℝ) • (u 1 - (2 : ℝ) • (u 0 * u 1)) := by
  rw [adomianPoly_fisher, ← adomianPoly_sq, adomianPoly_sq_one]

/-- Second Adomian / He polynomial of $x \mapsto 6 x (1 - x)$:
$6 (u_2 - 2 u_0 u_2 - u_1^2)$. -/
theorem adomianPoly_fisher_two (u : ℕ → A) :
    adomianPoly (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) u 2 =
      (6 : ℝ) • (u 2 - (2 : ℝ) • (u 0 * u 2) - u 1 ^ 2) := by
  rw [adomianPoly_fisher, ← adomianPoly_sq, adomianPoly_sq_two, sub_add_eq_sub_sub]

end CommNormedAlgebra

/-! ### Exact infinite-series summation in complete commutative normed algebras -/

section InfiniteSeriesSummation

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- In a complete commutative normed `ℝ`-algebra, if $\sum_{k=0}^\infty \|u_k\|$ converges, then
the Adomian / He polynomials of $x \mapsto x^2$ sum to $\left(\sum_{k=0}^\infty u_k\right)^2$. -/
theorem hasSum_adomianPoly_sq {u : ℕ → A} (hu : Summable (fun k : ℕ ↦ ‖u k‖)) :
    HasSum (adomianPoly (fun x : A ↦ x ^ 2) u) ((∑' k : ℕ, u k) ^ 2) := by
  have hfun : adomianPoly (fun x : A ↦ x ^ 2) u =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), u j * u (n - j) :=
    funext (adomianPoly_sq u)
  rw [hfun, sq]
  exact hasSum_sum_range_mul_of_summable_norm hu hu

/-- In a complete commutative normed `ℝ`-algebra, if $\sum_{k=0}^\infty \|u_k\|$ converges, then
the Adomian / He polynomials of $x \mapsto x^3$ sum to $\left(\sum_{k=0}^\infty u_k\right)^3$. -/
theorem hasSum_adomianPoly_cube {u : ℕ → A} (hu : Summable (fun k : ℕ ↦ ‖u k‖)) :
    HasSum (adomianPoly (fun x : A ↦ x ^ 3) u) ((∑' k : ℕ, u k) ^ 3) := by
  let w : ℕ → A := fun m ↦ ∑ j ∈ Finset.range (m + 1), u j * u (m - j)
  have hw_norm : Summable (fun m : ℕ ↦ ‖w m‖) :=
    summable_norm_sum_mul_range_of_summable_norm hu hu
  have hw_tsum : (∑' m : ℕ, w m) = (∑' k : ℕ, u k) * ∑' k : ℕ, u k :=
    (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu hu).symm
  have hcube_eq : adomianPoly (fun x : A ↦ x ^ 3) u =
      fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), u i * w (n - i) := by
    ext n
    rw [adomianPoly_cube]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [w, Finset.mul_sum, mul_assoc]
  rw [hcube_eq, pow_three]
  simpa [hw_tsum] using hasSum_sum_range_mul_of_summable_norm hu hw_norm

/-- In a complete commutative normed `ℝ`-algebra, if $\sum_{k=0}^\infty \|u_k\|$ converges, then
the Adomian / He polynomials of the Fisher nonlinearity $x \mapsto 6 x (1 - x)$ sum to
$6 \left(\sum_{k=0}^\infty u_k\right)\!\left(1 - \sum_{k=0}^\infty u_k\right)$. -/
theorem hasSum_adomianPoly_fisher {u : ℕ → A} (hu : Summable (fun k : ℕ ↦ ‖u k‖)) :
    HasSum (adomianPoly (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) u)
      ((6 : ℝ) • ((∑' k : ℕ, u k) * (1 - ∑' k : ℕ, u k))) := by
  have hfun : adomianPoly (fun x : A ↦ (6 : ℝ) • (x * (1 - x))) u =
      fun n : ℕ ↦ (6 : ℝ) • (u n - adomianPoly (fun x : A ↦ x ^ 2) u n) := by
    ext n
    rw [adomianPoly_fisher, adomianPoly_sq]
  rw [hfun, mul_sub, mul_one, ← sq]
  exact (hu.of_norm.hasSum.sub (hasSum_adomianPoly_sq hu)).const_smul (6 : ℝ)

/-- In a complete commutative normed `ℝ`-algebra, if $\sum_{k=0}^\infty \|u_k\|$ converges, then
for every cubic polynomial operator $N(x) = c_1 x + c_2 x^2 + c_3 x^3$ (`c₁ c₂ c₃ : ℝ`), the
Adomian / He series $\sum_{n=0}^\infty A_n(N, u)$ converges to $N\!\left(\sum_{k=0}^\infty
u_k\right)$. -/
theorem hasSum_adomianPoly_cubic (c₁ c₂ c₃ : ℝ) {u : ℕ → A}
    (hu : Summable (fun k : ℕ ↦ ‖u k‖)) :
    HasSum (adomianPoly (fun x : A ↦ c₁ • x + c₂ • x ^ 2 + c₃ • x ^ 3) u)
      (c₁ • (∑' k : ℕ, u k) + c₂ • (∑' k : ℕ, u k) ^ 2 + c₃ • (∑' k : ℕ, u k) ^ 3) := by
  have hfun : adomianPoly (fun x : A ↦ c₁ • x + c₂ • x ^ 2 + c₃ • x ^ 3) u =
      fun n : ℕ ↦ c₁ • u n + c₂ • adomianPoly (fun x : A ↦ x ^ 2) u n +
        c₃ • adomianPoly (fun x : A ↦ x ^ 3) u n := by
    ext n
    have h₁ : ContDiffAt ℝ n (fun x : A ↦ c₁ • x) (u 0) := by fun_prop
    have h₂ : ContDiffAt ℝ n (fun x : A ↦ c₂ • x ^ 2) (u 0) := by fun_prop
    have h₃ : ContDiffAt ℝ n (fun x : A ↦ c₃ • x ^ 3) (u 0) := by fun_prop
    rw [adomianPoly_add (h₁.add h₂) h₃, adomianPoly_add h₁ h₂,
      adomianPoly_smul, adomianPoly_smul, adomianPoly_smul, adomianPoly_id]
  rw [hfun]
  exact ((hu.of_norm.hasSum.const_smul c₁).add
    ((hasSum_adomianPoly_sq hu).const_smul c₂)).add
    ((hasSum_adomianPoly_cube hu).const_smul c₃)

end InfiniteSeriesSummation

/-! ### Concrete non-degenerate witness on `C(Set.Icc (0 : ℝ) 1, ℝ)` -/

section ConcreteContinuousMapWitness

/-- Non-degenerate geometric sequence $u_k(t) = (t / 2)^k$ in the Banach algebra
`C(Set.Icc (0 : ℝ) 1, ℝ)` of continuous functions on $[0, 1]$. -/
noncomputable def geometricUnitIntervalSeq (k : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ ((t : ℝ) / 2) ^ k, by fun_prop⟩

theorem geometricUnitIntervalSeq_def (k : ℕ) :
    geometricUnitIntervalSeq k = ⟨fun t ↦ ((t : ℝ) / 2) ^ k, by fun_prop⟩ := by
  rfl

@[simp, grind =]
theorem geometricUnitIntervalSeq_apply (k : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    geometricUnitIntervalSeq k t = ((t : ℝ) / 2) ^ k := by
  rfl

/-- Every term of `geometricUnitIntervalSeq` is nonzero in `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem geometricUnitIntervalSeq_ne_zero (k : ℕ) :
    geometricUnitIntervalSeq k ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, by simp⟩) h
  simp only [geometricUnitIntervalSeq_apply, ContinuousMap.zero_apply] at h1
  exact pow_ne_zero k (by norm_num) h1

/-- Uniform norm bound $\|u_k\| \le (1 / 2)^k$ on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem norm_geometricUnitIntervalSeq_le (k : ℕ) :
    ‖geometricUnitIntervalSeq k‖ ≤ (1 / 2 : ℝ) ^ k := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have ht0 : 0 ≤ (t : ℝ) / 2 := div_nonneg t.2.1 (by norm_num)
  have ht1 : (t : ℝ) / 2 ≤ 1 / 2 := div_le_div_of_nonneg_right t.2.2 (by norm_num)
  rw [geometricUnitIntervalSeq_apply, Real.norm_of_nonneg (pow_nonneg ht0 k)]
  exact pow_le_pow_left₀ ht0 ht1 k

/-- Weighted absolute summability $\sum_{k=0}^\infty (3/2)^k \|u_k\| < \infty$ on
`C(Set.Icc (0 : ℝ) 1, ℝ)`, witnessing convergence radius strictly greater than $1$. -/
theorem summable_three_halves_pow_mul_norm_geometricUnitIntervalSeq :
    Summable (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * ‖geometricUnitIntervalSeq k‖) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))
  calc (3 / 2 : ℝ) ^ k * ‖geometricUnitIntervalSeq k‖
    _ ≤ (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (norm_geometricUnitIntervalSeq_le k) (by positivity)
    _ = (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num

/-- Absolute summability $\sum_{k=0}^\infty \|u_k\| < \infty$ on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem summable_norm_geometricUnitIntervalSeq :
    Summable (fun k : ℕ ↦ ‖geometricUnitIntervalSeq k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) norm_geometricUnitIntervalSeq_le
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Closed-form sum $\left(\sum_{k=0}^\infty u_k\right)(t) = (1 - t / 2)^{-1}$ in the Banach
algebra `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem tsum_geometricUnitIntervalSeq_apply (t : Set.Icc (0 : ℝ) 1) :
    (∑' k : ℕ, geometricUnitIntervalSeq k) t = (1 - (t : ℝ) / 2)⁻¹ := by
  have hsum : Summable geometricUnitIntervalSeq := summable_norm_geometricUnitIntervalSeq.of_norm
  have hlt : (t : ℝ) / 2 < 1 := by linarith [t.2.2]
  have hnonneg : 0 ≤ (t : ℝ) / 2 := div_nonneg t.2.1 (by norm_num)
  rw [← ContinuousMap.tsum_apply hsum]
  simpa only [geometricUnitIntervalSeq_apply] using tsum_geometric_of_lt_one hnonneg hlt

/-- Concrete witness on `C(Set.Icc (0 : ℝ) 1, ℝ)`: the infinite-series and finite-truncation
Fisher Adomian / He polynomials of `geometricUnitIntervalSeq` agree at every order $n$, and their
infinite series converges in uniform norm to $t \mapsto 6 (1 - t/2)^{-1} (1 - (1 - t/2)^{-1})$. -/
theorem hasSum_adomianPoly_fisher_geometricUnitIntervalSeq :
    (∀ n : ℕ,
      seriesHomotopyPoly (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (6 : ℝ) • (f * (1 - f)))
        geometricUnitIntervalSeq n =
      adomianPoly (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (6 : ℝ) • (f * (1 - f)))
        geometricUnitIntervalSeq n) ∧
    HasSum
      (adomianPoly (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (6 : ℝ) • (f * (1 - f)))
        geometricUnitIntervalSeq)
      ((6 : ℝ) • ((∑' k : ℕ, geometricUnitIntervalSeq k) *
        (1 - ∑' k : ℕ, geometricUnitIntervalSeq k))) := by
  refine ⟨fun n ↦ ?_, hasSum_adomianPoly_fisher summable_norm_geometricUnitIntervalSeq⟩
  have hN : ContDiffAt ℝ n
      (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (6 : ℝ) • (f * (1 - f)))
      (geometricUnitIntervalSeq 0) := by
    have hfun : (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (6 : ℝ) • (f * (1 - f))) =
        fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ (6 : ℝ) • (f - f ^ 2) := by
      ext f t
      simp [mul_sub, sq]
    rw [hfun]
    fun_prop
  exact seriesHomotopyPoly_eq_adomianPoly hN (by positivity)
    summable_three_halves_pow_mul_norm_geometricUnitIntervalSeq

end ConcreteContinuousMapWitness

end Papers.arxiv_2506_20457
