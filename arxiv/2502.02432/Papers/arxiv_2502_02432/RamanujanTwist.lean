module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02432.Defs
public import Papers.arxiv_2502_02432.ModularDefs
public import Papers.arxiv_2502_02432.EisensteinBridge
public import Papers.arxiv_2502_02432.QuasimodularGenera

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2502_02432.CycleIndex
import Papers.arxiv_2502_02432.SigmaProduct
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Ramanujan's $U_{2k}(q)$ Series and Partition Twists of the $\widehat{A}$-Genus

This module proves Theorem 1.5(1) and the sharp repaired forms of Theorem 1.5(2) of
*Some topological genera and Jacobi forms* (`arXiv:2502.02432`):

1. **Taylor series of analytic exponential compositions**: relates iterated derivatives at $0$ of
   $\exp(g(z))$ to formal power series substitution `(PowerSeries.exp ℂ).subst (formalTaylor g)`
   via uniqueness of solutions to $Y' = Y \cdot (T g)'$ in $\mathbb{C}\llbracket X \rrbracket$.
2. **Jacobi odd-theta sine series and Theorem 1.5(1) (`thm_1_5_ramanujanU_eq`)**: expands
   `UpperHalfPlane.jacobiOddTheta` as $-2 q^{1/8} \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}
   \sin((2n+1)\pi z)$, compares its $(2k+1)$-th Taylor coefficient with the Eisenstein exponential
   expansion of $\sigma(z; \tau)$ via Pólya's cycle index formula, and proves verbatim on the
   canonical normalized Eisenstein series $E_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty
   \sigma_{2j-1}(n) q^n$ that
   $$U_{2k}(q) = 4^k (2k+1)!\,\mathrm{Tr}_k^{(E)}(\phi_U; \tau)$$
   for every $k \ge 1$.
3. **Repaired Theorem 1.5(2) identities**: proves for every $k \ge 1$ and $\tau \in \mathbb{H}$:
   - `thm_1_5_aHat_eq_partitionTraceE`:
     $\widehat{\mathcal{A}}_k(\tau) = \mathrm{Tr}_k^{(E)}(\phi_U; \tau)$;
   - `thm_1_5_aHat_eq_div_ramanujanU`:
     $\widehat{\mathcal{A}}_k(\tau) = U_{2k}(q) / (4^k (2k+1)!)$;
   - `thm_1_5_aHat_eq_signed_abs_phiU`:
     $\widehat{\mathcal{A}}_k(\tau) = (-1)^k \mathrm{Tr}_k^{(E)}((-1)^{\ell(\cdot)} |\phi_U|;
     \tau)$;
   - `thm_1_5_aHat_eq_twist_phiU_negE`:
     $\widehat{\mathcal{A}}_k(\tau) = (-1)^k \sum_{\lambda \vdash k} |\phi_U(\lambda)|
     \prod_{j=1}^k (-E_{2j}(\tau))^{m_j}$.

## Main declarations

* `Papers.arxiv_2502_02432.thm_1_5_ramanujanU_eq`: Theorem 1.5(1) verbatim on canonical
  `partitionTraceE`.
* `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_partitionTraceE`: direct identification of
  $\widehat{\mathcal{A}}_k(\tau)$ with $\mathrm{Tr}_k^{(E)}(\phi_U; \tau)$.
* `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_div_ramanujanU`: direct evaluation of
  $\widehat{\mathcal{A}}_k(\tau)$ as $U_{2k}(q) / (4^k (2k+1)!)$.
* `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_signed_abs_phiU`: sharp repaired signed
  $|\phi_U|$-trace identity incorporating $(-1)^{\ell(\lambda)}$.
* `Papers.arxiv_2502_02432.thm_1_5_aHat_eq_twist_phiU_negE`: sharp repaired $|\phi_U|$-twist
  identity evaluated at $-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$.

## Source correspondence

Corresponds to Section 1 (equations `(1.19)`–`(1.22)` and Theorem 1.5) and Section 3.3
(Proof of Theorem 1.5) of `GenusJacobi_Revision.tex`.

## Formalization notes

In `GenusJacobi_Revision.tex` (Section 1, equation `(1.20)`, line 468), $E_{2j}(\tau)$ is written
as $\frac{2j}{B_{2j}} G_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty \sigma_{2j-1}(n) q^n$,
whose middle and right-hand expressions differ by a minus sign under `(1.10)`. With the canonical
normalized Eisenstein series `eisensteinE` ($1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty
\sigma_{2j-1}(n) q^n = -\frac{2j}{B_{2j}} G_{2j}(\tau)$), Theorem 1.5(1) holds verbatim
(`thm_1_5_ramanujanU_eq`), whereas the literal Theorem 1.5(2) formula
$\widehat{\mathcal{A}}_k(\tau) = (-1)^k \mathrm{Tr}_k^{(E)}(|\phi_U|; \tau)$ fails due to the
sign discrepancy in `(1.20)` (see `Papers.arxiv_2502_02432.Errata` for the disproofs of both
`(1.20)` and literal Theorem 1.5(2)). The four theorems `thm_1_5_aHat_eq_partitionTraceE`,
`thm_1_5_aHat_eq_div_ramanujanU`, `thm_1_5_aHat_eq_signed_abs_phiU`, and
`thm_1_5_aHat_eq_twist_phiU_negE` establish the sharp repaired identities for
$\widehat{\mathcal{A}}_k(\tau)$. In particular, regarding Two Remarks (1)–(2)
(`GenusJacobi_Revision.tex`, lines 504–508): the uniform sign $(-1)^k$ across all monomials
(Remark (1)) and the sign flips on odd-length partitions relative to $U_{2k}(q)$ (Remark (2)) hold
when $\widehat{\mathcal{A}}_k(\tau)$ is expressed in terms of
$-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$ (`thm_1_5_aHat_eq_twist_phiU_negE`, equivalently
`thm_1_5_aHat_eq_signed_abs_phiU`), whereas in canonical $E_{2j}(\tau)$ coordinates the signs of
$\widehat{\mathcal{A}}_k(\tau)$ match those of $U_{2k}(q)$ (`thm_1_5_aHat_eq_partitionTraceE`).
-/

public section

namespace Papers.arxiv_2502_02432

open Complex Filter Finset Set Topology
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Nat PowerSeries Real UpperHalfPlane

/-! ### 1. Formal Taylor Series of Analytic Compositions -/

noncomputable section AnalyticTaylorBridge

private def formalTaylor (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0

private lemma coeff_formalTaylor (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (formalTaylor f) = ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0 :=
  PowerSeries.coeff_mk n _

private lemma constantCoeff_formalTaylor (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (formalTaylor f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalTaylor]
  simp

private lemma formalTaylor_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    formalTaylor f = formalTaylor g := by
  ext n
  rw [coeff_formalTaylor, coeff_formalTaylor, h.iteratedDeriv_eq n]

private lemma derivative_formalTaylor (f : ℂ → ℂ) :
    d⁄dX (formalTaylor f) = formalTaylor (deriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_formalTaylor, coeff_formalTaylor,
    iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0, hfac0]
  push_cast
  ring

private lemma formalTaylor_const_mul (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    formalTaylor (fun z ↦ c * f z) = PowerSeries.C c * formalTaylor f := by
  ext n
  rw [coeff_formalTaylor, PowerSeries.coeff_C_mul, coeff_formalTaylor,
    iteratedDeriv_const_mul c (hf.contDiffAt (n := n))]
  ring

private lemma formalTaylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    formalTaylor (f * g) = formalTaylor f * formalTaylor g := by
  ext n
  rw [coeff_formalTaylor, PowerSeries.coeff_mul,
    iteratedDeriv_mul (hf.contDiffAt (n := n)) (hg.contDiffAt (n := n)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [coeff_formalTaylor, coeff_formalTaylor]
  have hchoose : (n.factorial : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkle).symm
  have hchoose_ne : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkle).ne'
  have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_nk : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [hchoose]
  field_simp [hchoose_ne, hfac_k, hfac_nk]

private lemma formalTaylor_id : formalTaylor (id : ℂ → ℂ) = PowerSeries.X := by
  ext n
  rw [coeff_formalTaylor, PowerSeries.coeff_X]
  rcases n with _ | _ | m
  · simp
  · simp
  · simp [iteratedDeriv_succ',
      show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) by ext; simp,
      show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (0 : ℂ) by ext; simp]

private lemma formalTaylor_mul_X {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    formalTaylor (fun z ↦ z * f z) = PowerSeries.X * formalTaylor f :=
  (formalTaylor_mul analyticAt_id hf).trans (by rw [formalTaylor_id])

private lemma powerSeries_eq_of_derivative_eq_mul {A B H : ℂ⟦X⟧}
    (h0 : PowerSeries.constantCoeff A = PowerSeries.constantCoeff B)
    (hA : d⁄dX A = A * H) (hB : d⁄dX B = B * H) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      have hcoeffA := congrArg (PowerSeries.coeff m) hA
      have hcoeffB := congrArg (PowerSeries.coeff m) hB
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeffA hcoeffB
      have hsum : ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k A * PowerSeries.coeff (m - k) H =
          ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff k B * PowerSeries.coeff (m - k) H := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        rw [ih k hkm]
      have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      apply mul_right_cancel₀ hm0
      push_cast
      exact hcoeffA.trans (hsum.trans hcoeffB.symm)

private lemma formalTaylor_cexp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    formalTaylor (fun z ↦ cexp (g z)) = (PowerSeries.exp ℂ).subst (formalTaylor g) := by
  have hg_const : PowerSeries.constantCoeff (formalTaylor g) = 0 := by
    rw [constantCoeff_formalTaylor, hg0]
  have hsub : PowerSeries.HasSubst (formalTaylor g) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg_const
  refine powerSeries_eq_of_derivative_eq_mul (H := d⁄dX (formalTaylor g)) ?_ ?_ ?_
  · rw [constantCoeff_formalTaylor, hg0, Complex.exp_zero]
    symm
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg_const (PowerSeries.exp ℂ)).trans
      PowerSeries.constantCoeff_exp
  · have hexp_an : AnalyticAt ℂ (fun z ↦ cexp (g z)) 0 := hg.cexp
    have hderiv_eq : deriv (fun z ↦ cexp (g z)) =ᶠ[𝓝 0] (fun z ↦ cexp (g z)) * deriv g := by
      filter_upwards [hg.eventually_analyticAt] with z hz
      have hd := ((Complex.hasDerivAt_exp (g z)).comp z hz.differentiableAt.hasDerivAt).deriv
      dsimp only [Function.comp_def] at hd
      simpa only [Pi.mul_apply, mul_comm] using hd
    rw [derivative_formalTaylor, formalTaylor_congr hderiv_eq, formalTaylor_mul hexp_an hg.deriv,
      ← derivative_formalTaylor]
  · rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]

private lemma tsum_pow_eq_zero_imp {a : ℕ → ℂ} {r : ℝ} (hr0 : 0 < r)
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable fun n : ℕ ↦ ‖a n‖ * ρ ^ n)
    (heq : ∀ z : ℂ, ‖z‖ < r → ∑' n : ℕ, a n * z ^ n = 0) (n : ℕ) : a n = 0 := by
  induction n generalizing a with
  | zero =>
    have h0 := heq 0 (by simpa using hr0)
    have hterm : (∑' m : ℕ, a m * (0 : ℂ) ^ m) = a 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm
        simp [zero_pow hm]
    rwa [hterm] at h0
  | succ k ih =>
    have ha0 : a 0 = 0 := by
      have h0 := heq 0 (by simpa using hr0)
      have hterm : (∑' m : ℕ, a m * (0 : ℂ) ^ m) = a 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro m hm
          simp [zero_pow hm]
      rwa [hterm] at h0
    have hsum_shift : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable fun m : ℕ ↦ ‖a (m + 1)‖ * ρ ^ m := by
      intro ρ hρ0 hρr
      set ρ' : ℝ := (ρ + r) / 2
      have hρ'0 : 0 < ρ' := by dsimp [ρ']; linarith
      have hρ'r : ρ' < r := by dsimp [ρ']; linarith
      have hle : ρ ≤ ρ' := by dsimp [ρ']; linarith
      have hs := (summable_nat_add_iff 1).mpr (hsum ρ' hρ'0.le hρ'r)
      refine (hs.mul_right ρ'⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hcancel : ‖a (m + 1)‖ * ρ' ^ (m + 1) * ρ'⁻¹ = ‖a (m + 1)‖ * ρ' ^ m := by
        rw [pow_succ, ← mul_assoc, mul_assoc (‖a (m + 1)‖ * ρ' ^ m),
          mul_inv_cancel₀ hρ'0.ne', mul_one]
      rw [hcancel]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hle m) (norm_nonneg _)
    have heq_shift_ne : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ∑' m : ℕ, a (m + 1) * z ^ m = 0 := by
      intro z hz0 hzr
      have hz := heq z hzr
      have hsumm : Summable fun m : ℕ ↦ a m * z ^ m := by
        refine (hsum ‖z‖ (norm_nonneg z) hzr).of_norm_bounded fun m ↦ ?_
        rw [norm_mul, norm_pow]
      rw [hsumm.tsum_eq_zero_add, ha0, zero_mul, zero_add] at hz
      have hfac : (∑' m : ℕ, a (m + 1) * z ^ (m + 1)) = z * ∑' m : ℕ, a (m + 1) * z ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [pow_succ']
        ring
      rw [hfac] at hz
      exact (mul_eq_zero.mp hz).resolve_left hz0
    have hcont : ContinuousOn (fun z : ℂ ↦ ∑' m : ℕ, a (m + 1) * z ^ m) (Metric.ball 0 r) := by
      refine continuousOn_of_forall_continuousAt fun z hz ↦ ?_
      have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
      set ρ : ℝ := (‖z‖ + r) / 2
      have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
      have hρr : ρ < r := by dsimp [ρ]; linarith
      have hzρ : z ∈ Metric.closedBall (0 : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [ρ]; linarith
      have hunif : TendstoUniformlyOn
          (fun N : ℕ ↦ fun w : ℂ ↦ ∑ m ∈ Finset.range N, a (m + 1) * w ^ m)
          (fun w : ℂ ↦ ∑' m : ℕ, a (m + 1) * w ^ m) atTop (Metric.closedBall 0 ρ) := by
        refine tendstoUniformlyOn_tsum_nat (hsum_shift ρ hρ0.le hρr) fun m w hw ↦ ?_
        have hwρ : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hw
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwρ m) (norm_nonneg _)
      have hcont_poly :
          ∀ N : ℕ, Continuous fun w : ℂ ↦ ∑ m ∈ Finset.range N, a (m + 1) * w ^ m := by
        intro N
        induction N with
        | zero => simpa using continuous_const
        | succ N ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (continuous_const.mul (continuous_pow N))
      have hcont_on := hunif.continuousOn
        (Eventually.of_forall fun N ↦ (hcont_poly N).continuousOn).frequently
      have hball_mem : Metric.closedBall (0 : ℂ) ρ ∈ 𝓝 z :=
        Metric.closedBall_mem_nhds_of_mem
          (by rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith)
      exact (hcont_on z hzρ).continuousAt hball_mem
    have heq0 : ∑' m : ℕ, a (m + 1) * (0 : ℂ) ^ m = 0 := by
      have hlim1 : Tendsto (fun z : ℂ ↦ ∑' m : ℕ, a (m + 1) * z ^ m) (𝓝[≠] 0)
          (𝓝 (∑' m : ℕ, a (m + 1) * (0 : ℂ) ^ m)) :=
        (hcont 0 (Metric.mem_ball_self hr0)).tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr0)))
      have hlim2 : Tendsto (fun z : ℂ ↦ ∑' m : ℕ, a (m + 1) * z ^ m) (𝓝[≠] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr0))] with z hz
        exact (heq_shift_ne z hz.1 (mem_ball_zero_iff.mp hz.2)).symm
      exact tendsto_nhds_unique hlim1 hlim2
    refine ih hsum_shift fun z hzr ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0; exact heq0
    · exact heq_shift_ne z hz0 hzr

private lemma formalTaylor_eq_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ} (hr0 : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable fun n : ℕ ↦ ‖c n‖ * ρ ^ n)
    (heq : ∀ z : ℂ, ‖z‖ < r → f z = ∑' n : ℕ, c n * z ^ n) :
    formalTaylor f = PowerSeries.mk c := by
  ext n
  rw [coeff_formalTaylor, PowerSeries.coeff_mk]
  have htaylor_sum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r →
      Summable fun m : ℕ ↦ ‖((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0‖ * ρ ^ m := by
    intro ρ hρ0 hρr
    have ht := (Complex.hasSum_taylorSeries_on_ball hf
      (mem_ball_zero_iff.mpr
        (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρr))).summable.norm
    refine ht.congr fun m ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, sub_zero,
      Complex.norm_real, Real.norm_of_nonneg hρ0, norm_mul]
    ring
  have hdiff_sum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r →
      Summable fun m : ℕ ↦ ‖((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0 - c m‖ * ρ ^ m := by
    intro ρ hρ0 hρr
    refine ((htaylor_sum ρ hρ0 hρr).add (hsum ρ hρ0 hρr)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hρ0 m)
  have hdiff_eq : ∀ z : ℂ, ‖z‖ < r →
      ∑' m : ℕ, (((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0 - c m) * z ^ m = 0 := by
    intro z hzr
    have ht1 : Summable fun m : ℕ ↦ ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0 * z ^ m :=
      (htaylor_sum ‖z‖ (norm_nonneg z) hzr).of_norm_bounded fun m ↦ by
        rw [norm_mul, norm_pow]
    have ht2 : Summable fun m : ℕ ↦ c m * z ^ m :=
      (hsum ‖z‖ (norm_nonneg z) hzr).of_norm_bounded fun m ↦ by
        rw [norm_mul, norm_pow]
    have hts := Complex.taylorSeries_eq_on_ball' (mem_ball_zero_iff.mpr hzr) hf
    simp only [sub_zero] at hts
    simp_rw [sub_mul]
    rw [ht1.tsum_sub ht2, hts, heq z hzr, sub_self]
  exact sub_eq_zero.mp (tsum_pow_eq_zero_imp hr0 hdiff_sum hdiff_eq n)

end AnalyticTaylorBridge

/-! ### 2. Odd-Theta Sine Series and Theorem 1.5(1) -/

noncomputable section Theorem1_5_Part1

private def intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun m := match m with
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun x := match x with
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n : ℤ) + 1)
  left_inv m := by
    cases m with
    | ofNat n => rfl
    | negSucc n => rfl
  right_inv x := by
    cases x with
    | inl n => rfl
    | inr n => rfl

private lemma jacobiOddTheta_pair_term (τ : ℍ) (z : ℂ) (n : ℕ) :
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) +
      cexp (π * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) * (z + 1 / 2)) =
      -2 * cexp (π * Complex.I * (τ : ℂ) / 4) *
        ((-1 : ℂ) ^ n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2) *
          Complex.sin ((2 * (n : ℂ) + 1) * π * z)) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  have htri : (2 : ℂ) * ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hqpow : q ^ (n * (n + 1) / 2) =
      cexp (π * Complex.I * (n : ℂ) * ((n : ℂ) + 1) * (τ : ℂ)) := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    linear_combination π * Complex.I * (τ : ℂ) * htri
  have hsign : (-1 : ℂ) ^ n = cexp ((n : ℂ) * (π * Complex.I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hI : Complex.I = cexp (π * Complex.I / 2) := by
    rw [show π * Complex.I / 2 = π / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I.symm
  have hpos :
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) =
        Complex.I * (-1 : ℂ) ^ n * cexp (π * Complex.I * (τ : ℂ) / 4) *
          q ^ (n * (n + 1) / 2) * cexp ((2 * (n : ℂ) + 1) * π * z * Complex.I) := by
    rw [show Complex.I * (-1 : ℂ) ^ n = cexp (π * Complex.I / 2) * (-1 : ℂ) ^ n by rw [← hI],
      hsign, hqpow]
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 1
    ring
  have hneg :
      cexp (π * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) * (z + 1 / 2)) =
        -Complex.I * (-1 : ℂ) ^ n * cexp (π * Complex.I * (τ : ℂ) / 4) *
          q ^ (n * (n + 1) / 2) * cexp (-((2 * (n : ℂ) + 1) * π * z * Complex.I)) := by
    have hnegI : -Complex.I = cexp (-(π * Complex.I / 2)) := by
      rw [Complex.exp_neg, ← hI]
      field_simp [Complex.I_ne_zero]
      linear_combination -Complex.I_sq
    have hsign_neg : (-1 : ℂ) ^ n = cexp (-((n : ℂ) * (π * Complex.I))) := by
      have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      rw [Complex.exp_neg, ← hsign]
      exact eq_inv_of_mul_eq_one_left h1
    rw [hnegI, hsign_neg, hqpow]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, ← mul_assoc,
      ← Complex.exp_add]
    congr 1
    ring
  rw [hpos, hneg, Complex.sin]
  ring_nf

private lemma jacobiOddTheta_eq_tsum_sin (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z =
      -2 * cexp (π * Complex.I * (τ : ℂ) / 4) *
        ∑' n : ℕ,
          (-1 : ℂ) ^ n * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2) *
            Complex.sin ((2 * (n : ℂ) + 1) * π * z) := by
  let fl : ℕ → ℂ := fun n ↦
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))
  let fr : ℕ → ℂ := fun n ↦
    cexp (π * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) * (z + 1 / 2))
  have hsumZ := τ.hasSum_jacobiOddTheta z
  have hsumSum : HasSum (Sum.elim fl fr) (τ.jacobiOddTheta z) := by
    have h1 := intEquivNatSumNat.symm.hasSum_iff.mpr hsumZ
    refine h1.congr_fun fun x ↦ ?_
    cases x <;> rfl
  have hinl : Summable fl := hsumSum.summable.comp_injective Sum.inl_injective
  have hinr : Summable fr := hsumSum.summable.comp_injective Sum.inr_injective
  rw [← hsumSum.tsum_eq, hinl.tsum_sum hinr]
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  rw [← hinl.tsum_add hinr, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  exact jacobiOddTheta_pair_term τ z n

private lemma complex_sin_eq_tsum_odd (w : ℂ) :
    Complex.sin w =
      ∑' m : ℕ, if Odd m then (-1 : ℂ) ^ (m / 2) * w ^ m / (m.factorial : ℂ) else 0 := by
  have hexp_tsum : ∀ z : ℂ, cexp z = ∑' m : ℕ, z ^ m / (m.factorial : ℂ) := fun z ↦ by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsumm : ∀ z : ℂ, Summable fun m : ℕ ↦ z ^ m / (m.factorial : ℂ) := fun z ↦
    (Real.summable_pow_div_factorial ‖z‖).of_norm_bounded fun m ↦ by
      rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [Complex.sin, hexp_tsum (-w * Complex.I), hexp_tsum (w * Complex.I),
    ← (hsumm (-w * Complex.I)).tsum_sub (hsumm (w * Complex.I)), ← tsum_mul_right, ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
  · split_ifs
    · exfalso
      rename_i hcond
      exact absurd hcond (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
    · have hneg_pow : (-w * Complex.I) ^ (k + k) = (w * Complex.I) ^ (k + k) := by
        rw [show -w * Complex.I = (-1 : ℂ) * (w * Complex.I) by ring, mul_pow,
          ← two_mul, pow_mul]
        norm_num
      rw [hneg_pow]
      ring
  · split_ifs
    obtain ⟨k, rfl⟩ := hodd
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hneg_pow : (-w * Complex.I) ^ (2 * k + 1) = -((w * Complex.I) ^ (2 * k + 1)) := by
      rw [show -w * Complex.I = (-1 : ℂ) * (w * Complex.I) by ring, mul_pow,
        pow_add, pow_mul]
      norm_num
    have hI_pow : Complex.I ^ (2 * k + 1) * Complex.I = (-1 : ℂ) ^ (k + 1) := by
      rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, Complex.I_sq]
    rw [hdiv, hneg_pow, mul_pow]
    calc (-((w ^ (2 * k + 1) * Complex.I ^ (2 * k + 1))) / ↑(2 * k + 1)! -
            w ^ (2 * k + 1) * Complex.I ^ (2 * k + 1) / ↑(2 * k + 1)!) * Complex.I / 2
        = -(w ^ (2 * k + 1) * (Complex.I ^ (2 * k + 1) * Complex.I)) / ↑(2 * k + 1)! := by ring
      _ = -(w ^ (2 * k + 1) * (-1 : ℂ) ^ (k + 1)) / ↑(2 * k + 1)! := by rw [hI_pow]
      _ = (-1 : ℂ) ^ k * w ^ (2 * k + 1) / ↑(2 * k + 1)! := by
          rw [pow_succ, pow_succ]
          ring

private lemma summable_norm_q_tri_mul (q : ℂ) (hq : ‖q‖ < 1) (A : ℝ) (_hA : 0 ≤ A) :
    Summable fun n : ℕ ↦ ‖q‖ ^ (n * (n + 1) / 2) * Real.exp (A * (n : ℝ)) := by
  by_cases hq0 : ‖q‖ = 0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    have htri : 1 ≤ n * (n + 1) / 2 := by
      rcases n with _ | m
      · exact absurd rfl hn0
      · have h2 : 2 ≤ (m + 1) * (m + 2) := by nlinarith
        exact Nat.div_pos h2 zero_lt_two
    rw [hq0, zero_pow (by omega), zero_mul]
  · have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg hq_pos hq
    obtain ⟨N, hN⟩ := exists_nat_gt ((A + Real.log 2) / (-Real.log ‖q‖) + 1)
    have hle_half : ∀ n : ℕ, 2 * N ≤ n →
        ‖q‖ ^ (n * (n + 1) / 2) * Real.exp (A * (n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := fun n hn ↦ by
      have htri_ge : N * n ≤ n * (n + 1) / 2 := by
        have h2 : 2 * N * n ≤ n * (n + 1) := by
          have : 2 * N ≤ n + 1 := by omega
          nlinarith
        exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)
      have hpow_le : ‖q‖ ^ (n * (n + 1) / 2) ≤ (‖q‖ ^ N) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hq_pos.le hq.le htri_ge
      have hbase_le : ‖q‖ ^ N * Real.exp A ≤ 1 / 2 := by
        rw [← Real.exp_log hq_pos, ← Real.exp_nat_mul, ← Real.exp_add,
          show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num,
          Real.exp_le_exp]
        have hN_real : (A + Real.log 2) / (-Real.log ‖q‖) + 1 < (N : ℝ) := hN
        have hneg_pos : 0 < -Real.log ‖q‖ := neg_pos.mpr hlog_neg
        have hmul :=
          (div_lt_iff₀ hneg_pos).mp (by linarith : (A + Real.log 2) / (-Real.log ‖q‖) < N)
        nlinarith
      calc ‖q‖ ^ (n * (n + 1) / 2) * Real.exp (A * (n : ℝ))
          ≤ (‖q‖ ^ N) ^ n * (Real.exp A) ^ n := by
            rw [← Real.exp_nat_mul, mul_comm (n : ℝ) A]
            exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
        _ = (‖q‖ ^ N * Real.exp A) ^ n := (mul_pow _ _ n).symm
        _ ≤ (1 / 2 : ℝ) ^ n :=
            pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq_pos.le N) (Real.exp_nonneg A)) hbase_le n
    refine (summable_nat_add_iff (2 * N)).mp
      ((summable_geometric_two.comp_injective (add_left_injective (2 * N))).of_nonneg_of_le
        (fun _ ↦ by positivity) fun m ↦ hle_half (m + 2 * N) (Nat.le_add_left (2 * N) m))

private def oddThetaSeriesCoeff (τ : ℍ) (m : ℕ) : ℂ :=
  if Odd m then
    -2 * cexp (π * Complex.I * (τ : ℂ) / 4) * (-1 : ℂ) ^ (m / 2) * (π : ℂ) ^ m /
      (m.factorial : ℂ) *
      ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m *
        cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2)
  else 0

private lemma real_exp_eq_tsum_div (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma summable_norm_oddTheta_double (τ : ℍ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Summable fun nm : ℕ × ℕ ↦
      ‖cexp (2 * π * Complex.I * (τ : ℂ))‖ ^ (nm.1 * (nm.1 + 1) / 2) *
        (((2 * (nm.1 : ℝ) + 1) * π * ρ) ^ nm.2 / (nm.2.factorial : ℝ)) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq_tri : Summable fun n : ℕ ↦
      ‖q‖ ^ (n * (n + 1) / 2) * Real.exp ((2 * π * ρ) * (n : ℝ)) :=
    summable_norm_q_tri_mul q hq (2 * π * ρ) (by positivity)
  have hbase : Summable fun n : ℕ ↦
      ‖q‖ ^ (n * (n + 1) / 2) * Real.exp ((2 * (n : ℝ) + 1) * π * ρ) := by
    refine (hq_tri.mul_left (Real.exp (π * ρ))).congr fun n ↦ ?_
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine (summable_prod_of_nonneg fun nm ↦ by positivity).mpr ⟨fun n ↦ ?_, ?_⟩
  · exact (Real.summable_pow_div_factorial ((2 * (n : ℝ) + 1) * π * ρ)).mul_left
      (‖q‖ ^ (n * (n + 1) / 2))
  · refine hbase.congr fun n ↦ ?_
    dsimp only
    rw [tsum_mul_left, ← real_exp_eq_tsum_div]

private lemma summable_norm_oddTheta_inner (τ : ℍ) (m : ℕ) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m *
        cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2)‖ := by
  have hswap : Summable fun mn : ℕ × ℕ ↦
      ‖cexp (2 * π * Complex.I * (τ : ℂ))‖ ^ (mn.2 * (mn.2 + 1) / 2) *
        (((2 * (mn.2 : ℝ) + 1) * π * 1) ^ mn.1 / (mn.1.factorial : ℝ)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp (summable_norm_oddTheta_double τ 1 zero_le_one)
  have hslice := ((summable_prod_of_nonneg fun mn ↦ by positivity).mp hswap).1 m
  have hpi : (π : ℝ) ^ m ≠ 0 := pow_ne_zero m Real.pi_ne_zero
  refine (hslice.mul_right ((m.factorial : ℝ) / (π : ℝ) ^ m)).congr fun n ↦ ?_
  have hnonneg : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by positivity
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
    show ‖(2 * (n : ℂ) + 1)‖ = 2 * (n : ℝ) + 1 by
      exact_mod_cast Complex.norm_of_nonneg hnonneg]
  field_simp [hpi, Nat.factorial_ne_zero m]
  rw [mul_pow]
  ring

private lemma summable_norm_oddThetaSeriesCoeff_mul_pow (τ : ℍ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Summable fun m : ℕ ↦ ‖oddThetaSeriesCoeff τ m‖ * ρ ^ m := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  have hswap : Summable fun mn : ℕ × ℕ ↦
      ‖q‖ ^ (mn.2 * (mn.2 + 1) / 2) *
        (((2 * (mn.2 : ℝ) + 1) * π * ρ) ^ mn.1 / (mn.1.factorial : ℝ)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp (summable_norm_oddTheta_double τ ρ hρ)
  have hparts := (summable_prod_of_nonneg fun mn ↦ by positivity).mp hswap
  refine (hparts.2.mul_left (2 * ‖cexp (π * Complex.I * (τ : ℂ) / 4)‖)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ ?_
  dsimp only [oddThetaSeriesCoeff]
  split_ifs with hodd
  · have hpi : (0 : ℝ) ≤ (π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ) := by positivity
    have hnorm_pref :
        ‖-2 * cexp (π * Complex.I * (τ : ℂ) / 4) * (-1 : ℂ) ^ (m / 2) * (π : ℂ) ^ m /
          (m.factorial : ℂ)‖ * ρ ^ m =
        2 * ‖cexp (π * Complex.I * (τ : ℂ) / 4)‖ *
          ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ)) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
        norm_neg, norm_one, one_pow, mul_one, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
      ring
    rw [norm_mul, mul_right_comm, hnorm_pref]
    have hsum_le :
        ‖∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2)‖ *
          ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ)) ≤
        ∑' n : ℕ, ‖q‖ ^ (n * (n + 1) / 2) *
          (((2 * (n : ℝ) + 1) * π * ρ) ^ m / (m.factorial : ℝ)) := by
      calc ‖∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2)‖ *
            ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ))
          ≤ (∑' n : ℕ, ‖(-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2)‖) *
              ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (norm_tsum_le_tsum_norm (summable_norm_oddTheta_inner τ m)) hpi
        _ = ∑' n : ℕ, ‖(-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2)‖ *
              ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ)) := tsum_mul_right.symm
        _ = ∑' n : ℕ, ‖q‖ ^ (n * (n + 1) / 2) *
              (((2 * (n : ℝ) + 1) * π * ρ) ^ m / (m.factorial : ℝ)) := by
            refine tsum_congr fun n ↦ ?_
            have hnonneg : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by positivity
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
              norm_pow, show ‖(2 * (n : ℂ) + 1)‖ = 2 * (n : ℝ) + 1 by
                exact_mod_cast Complex.norm_of_nonneg hnonneg, mul_pow, mul_pow]
            ring
    calc 2 * ‖cexp (π * Complex.I * (τ : ℂ) / 4)‖ *
          ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ)) *
          ‖∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2)‖
        = 2 * ‖cexp (π * Complex.I * (τ : ℂ) / 4)‖ *
            (‖∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2)‖ *
              ((π : ℝ) ^ m * ρ ^ m / (m.factorial : ℝ))) := by ring
      _ ≤ 2 * ‖cexp (π * Complex.I * (τ : ℂ) / 4)‖ *
            ∑' n : ℕ, ‖q‖ ^ (n * (n + 1) / 2) *
              (((2 * (n : ℝ) + 1) * π * ρ) ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  · simp only [norm_zero, zero_mul]
    have hnonneg_sum : 0 ≤ ∑' n : ℕ,
        ‖q‖ ^ (n * (n + 1) / 2) * (((2 * (n : ℝ) + 1) * π * ρ) ^ m / (m.factorial : ℝ)) :=
      tsum_nonneg fun n ↦ by positivity
    positivity

private lemma jacobiOddTheta_eq_tsum_oddThetaSeriesCoeff (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z = ∑' m : ℕ, oddThetaSeriesCoeff τ m * z ^ m := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  let F : ℕ × ℕ → ℂ := fun nm ↦
    (-1 : ℂ) ^ nm.1 * q ^ (nm.1 * (nm.1 + 1) / 2) *
      (if Odd nm.2 then
        (-1 : ℂ) ^ (nm.2 / 2) * ((2 * (nm.1 : ℂ) + 1) * π * z) ^ nm.2 / (nm.2.factorial : ℂ)
      else 0)
  have hF_norm : Summable fun nm : ℕ × ℕ ↦ ‖F nm‖ := by
    refine (summable_norm_oddTheta_double τ ‖z‖ (norm_nonneg z)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun nm ↦ ?_
    dsimp only [F]
    split_ifs with hodd
    · have hnonneg : (0 : ℝ) ≤ 2 * (nm.1 : ℝ) + 1 := by positivity
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_mul, norm_mul,
        show ‖(2 * (nm.1 : ℂ) + 1)‖ = 2 * (nm.1 : ℝ) + 1 by
          exact_mod_cast Complex.norm_of_nonneg hnonneg,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast,
        mul_pow, mul_pow, div_eq_mul_inv]
    · simp only [norm_zero, mul_zero]
      positivity
  have hF_sum : Summable F := hF_norm.of_norm
  have hF_rows : ∀ n : ℕ, Summable fun m : ℕ ↦ F (n, m) := fun n ↦
    (((summable_prod_of_nonneg fun nm ↦ norm_nonneg (F nm)).mp hF_norm).1 n).of_norm
  have hF_cols : ∀ m : ℕ, Summable fun n : ℕ ↦ F (n, m) := fun m ↦
    (((summable_prod_of_nonneg fun mn ↦ norm_nonneg (F (Equiv.prodComm ℕ ℕ mn))).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mp hF_norm)).1 m).of_norm
  have hswap_sum : (∑' n : ℕ, ∑' m : ℕ, F (n, m)) = ∑' m : ℕ, ∑' n : ℕ, F (n, m) := by
    rw [← hF_sum.tsum_prod' hF_rows, ← (Equiv.prodComm ℕ ℕ).tsum_eq F]
    trans (∑' p : ℕ × ℕ, (F ∘ Equiv.prodComm ℕ ℕ) p)
    · exact tsum_congr fun _ ↦ Function.comp_apply.symm
    · exact (((Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_sum).tsum_prod' hF_cols)
  rw [jacobiOddTheta_eq_tsum_sin]
  have hinner_sin :
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) *
        Complex.sin ((2 * (n : ℂ) + 1) * π * z)) =
      ∑' n : ℕ, ∑' m : ℕ, F (n, m) := by
    refine tsum_congr fun n ↦ ?_
    rw [complex_sin_eq_tsum_odd, ← tsum_mul_left]
  rw [hinner_sin, hswap_sum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [oddThetaSeriesCoeff]
  split_ifs with hodd
  · have hterm : (∑' n : ℕ, F (n, m)) =
        ((-1 : ℂ) ^ (m / 2) * (π : ℂ) ^ m / (m.factorial : ℂ) * z ^ m) *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ m * q ^ (n * (n + 1) / 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [F, hodd, ↓reduceIte, mul_pow]
      ring
    rw [hterm]
    ring
  · simp [F, hodd]

private lemma formalTaylor_jacobiOddTheta (τ : ℍ) :
    formalTaylor τ.jacobiOddTheta = PowerSeries.mk (oddThetaSeriesCoeff τ) :=
  formalTaylor_eq_of_hasSum_ball zero_lt_one
    (τ.differentiable_jacobiOddTheta.differentiableOn)
    (fun ρ hρ _ ↦ summable_norm_oddThetaSeriesCoeff_mul_pow τ ρ hρ)
    (fun z _ ↦ jacobiOddTheta_eq_tsum_oddThetaSeriesCoeff τ z)

private lemma oddThetaSeriesCoeff_one_eq_deriv (τ : ℍ) :
    oddThetaSeriesCoeff τ 1 = deriv τ.jacobiOddTheta 0 := by
  have h1 := congrArg (PowerSeries.coeff 1) (formalTaylor_jacobiOddTheta τ)
  rw [coeff_formalTaylor, PowerSeries.coeff_mk, iteratedDeriv_one] at h1
  simpa using h1.symm

private lemma oddThetaSeriesCoeff_two_mul_add_one_div_one (τ : ℍ) (k : ℕ) :
    oddThetaSeriesCoeff τ (2 * k + 1) / oddThetaSeriesCoeff τ 1 =
      (-1 : ℂ) ^ k * (π : ℂ) ^ (2 * k) / ((2 * k + 1).factorial : ℂ) *
        ramanujanU k (cexp (2 * π * Complex.I * (τ : ℂ))) := by
  set q : ℂ := cexp (2 * π * Complex.I * (τ : ℂ))
  have h1_ne : oddThetaSeriesCoeff τ 1 ≠ 0 := by
    rw [oddThetaSeriesCoeff_one_eq_deriv]
    exact τ.deriv_jacobiOddTheta_zero_ne_zero
  have h1_def : oddThetaSeriesCoeff τ 1 =
      -2 * cexp (π * Complex.I * (τ : ℂ) / 4) * (π : ℂ) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2) := by
    simp [oddThetaSeriesCoeff, q]
  have hden_ne : (∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2)) ≠ 0 := by
    intro h0
    apply h1_ne
    rw [h1_def, h0, mul_zero]
  have hpref_ne : -2 * cexp (π * Complex.I * (τ : ℂ) / 4) * (π : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) ?_
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_def : oddThetaSeriesCoeff τ (2 * k + 1) =
      -2 * cexp (π * Complex.I * (τ : ℂ) / 4) * (-1 : ℂ) ^ k * (π : ℂ) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℂ) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (2 * k + 1) * q ^ (n * (n + 1) / 2) := by
    simp [oddThetaSeriesCoeff, show Odd (2 * k + 1) from ⟨k, rfl⟩,
      show (2 * k + 1) / 2 = k by omega, q]
  rw [hk_def, h1_def, ramanujanU_def]
  rw [pow_succ']
  field_simp [hpref_ne, hden_ne, hfac_ne]

private lemma periodPair_quasiPeriod_one_eq (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ =
      (2 * π * Complex.I) ^ 2 * eisensteinG 1 τ :=
  (quasiPeriod_one_eq_G2 τ).trans (eisensteinG_one_eq τ).symm

private def eisensteinExpCoeff (τ : ℍ) (m : ℕ) : ℂ :=
  if Even m ∧ 2 ≤ m then
    -eisensteinG (m / 2) τ * (2 * π * Complex.I) ^ m / (m.factorial : ℂ)
  else 0

private lemma min_one_im_le_lattice (τ : ℍ) (l : τ.periodPair.lattice) (hl : (l : ℂ) ≠ 0) :
    min 1 τ.im ≤ ‖(l : ℂ)‖ := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l.2
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  by_cases hm : m = 0
  · subst hm
    have hn0 : n ≠ 0 := fun hn ↦ hl (by simp [← hmn, hn])
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hnorm : ‖(l : ℂ)‖ = |(n : ℝ)| := by
      rw [← hmn, Int.cast_zero, zero_mul, zero_add, Complex.norm_intCast]
    exact (min_le_left 1 τ.im).trans (hnorm ▸ hn1)
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have him : |(l : ℂ).im| = |(m : ℝ)| * τ.im := by
      rw [← hmn]
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
        zero_mul, add_zero, UpperHalfPlane.coe_im]
      rw [abs_mul, abs_of_pos τ.im_pos]
    calc min 1 τ.im ≤ τ.im := min_le_right 1 τ.im
      _ = 1 * τ.im := (one_mul _).symm
      _ ≤ |(m : ℝ)| * τ.im := mul_le_mul_of_nonneg_right hm1 τ.im_pos.le
      _ = |(l : ℂ).im| := him.symm
      _ ≤ ‖(l : ℂ)‖ := Complex.abs_im_le_norm (l : ℂ)

private lemma summable_norm_eisensteinExpCoeff_mul_pow (τ : ℍ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < min 1 τ.im) :
    Summable fun m : ℕ ↦ ‖eisensteinExpCoeff τ m‖ * ρ ^ m := by
  have hr0 : 0 < min 1 τ.im := lt_min zero_lt_one τ.im_pos
  have hG := summable_norm_G_div_mul_pow τ.periodPair hr0 (min_one_im_le_lattice τ)
    (z := (ρ : ℂ)) (by simpa [Complex.norm_real, Real.norm_of_nonneg hρ0] using hρ)
  have hcomp : Summable fun n : ℕ ↦
      ‖eisensteinExpCoeff τ (2 * n + 4)‖ * ρ ^ (2 * n + 4) := by
    refine hG.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
    have hev : Even (2 * n + 4) := ⟨n + 2, by ring⟩
    have hge2 : 2 ≤ 2 * n + 4 := by omega
    have hdiv : (2 * n + 4) / 2 = n + 2 := by omega
    have h2j : 2 * (n + 2) = 2 * n + 4 := by ring
    have h2j1 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
    have hG_eq := eisensteinG_eq_periodPair_G (by omega : 2 ≤ n + 2) τ
    dsimp only [eisensteinExpCoeff]
    split_ifs with hcond
    · rw [hdiv, ← h2j, ← hG_eq, h2j1, h2j]
      have hfac : ((2 * n + 4).factorial : ℂ) =
          ((2 * n + 4 : ℕ) : ℂ) * ((2 * n + 3).factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ (2 * n + 3)
      have hfac_ne : ((2 * n + 3).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2pi_ne : (2 * π * Complex.I) ^ (2 * n + 4) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      rw [hfac, show (2 * (n : ℂ) + 4) = ((2 * n + 4 : ℕ) : ℂ) by push_cast; ring]
      have hsimp : -eisensteinG (n + 2) τ * (2 * π * Complex.I) ^ (2 * n + 4) /
            (((2 * n + 4 : ℕ) : ℂ) * ((2 * n + 3).factorial : ℂ)) =
          -(eisensteinG (n + 2) τ * (2 * π * Complex.I) ^ (2 * n + 4) /
            ((2 * n + 3).factorial : ℂ) / ((2 * n + 4 : ℕ) : ℂ)) := by
        field_simp [hfac_ne, h2pi_ne]
      rw [hsimp, norm_neg, norm_div, Complex.norm_natCast]
    · exact absurd ⟨hev, hge2⟩ hcond
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) :=
    fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hcomp' :
      Summable ((fun n ↦ ‖eisensteinExpCoeff τ (n + 4)‖ * ρ ^ (n + 4)) ∘ fun n ↦ 2 * n) := hcomp
  refine (summable_nat_add_iff 4).mp ((hinj.summable_iff fun m hm ↦ ?_).mp hcomp')
  rcases Nat.even_or_odd m with hev | hodd
  · exfalso
    obtain ⟨k, rfl⟩ := hev
    exact hm ⟨k, show (fun n ↦ 2 * n) k = k + k by dsimp only; omega⟩
  · have hnot_even : ¬ Even (m + 4) := by
      rw [Nat.even_add]
      simp only [Nat.not_even_iff_odd.mpr hodd, false_iff]
      decide
    dsimp only [eisensteinExpCoeff]
    split_ifs with hcond
    · exact absurd hcond.1 hnot_even
    · simp

private lemma jacobiOddTheta_eq_mul_cexp_tsum (τ : ℍ) {z : ℂ} (hz : ‖z‖ < min 1 τ.im) :
    τ.jacobiOddTheta z =
      oddThetaSeriesCoeff τ 1 *
        (z * cexp (∑' m : ℕ, eisensteinExpCoeff τ m * z ^ m)) := by
  have hr0 : 0 < min 1 τ.im := lt_min zero_lt_one τ.im_pos
  have hpos : 0 < τ.periodPair.orientedArea := by
    simp [PeriodPair.orientedArea_def, τ.im_pos]
  have hσ_theta := τ.periodPair.weierstrassSigma_eq_of_orientedArea_pos hpos z
  have hτ_eq : (⟨τ.periodPair.ω₁ / τ.periodPair.ω₂,
      (τ.periodPair.orientedArea_pos_iff).mp hpos⟩ : ℍ) = τ := by
    ext
    simp
  rw [hτ_eq] at hσ_theta
  simp only [UpperHalfPlane.periodPair_ω₂, div_one, mul_one] at hσ_theta
  have hσ_exp := weierstrassSigma_eq_mul_exp_neg_tsum τ.periodPair hr0
    (min_one_im_le_lattice τ) hz
  have hsum_G : Summable fun n : ℕ ↦
      τ.periodPair.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4) :=
    summable_G_div_mul_pow τ.periodPair hr0 (min_one_im_le_lattice τ) hz
  have hsum_E : Summable fun m : ℕ ↦ eisensteinExpCoeff τ m * z ^ m :=
    ((summable_norm_eisensteinExpCoeff_mul_pow τ (norm_nonneg z) hz).of_norm_bounded fun m ↦ by
      rw [norm_mul, norm_pow])
  have hexp_split :
      (∑' m : ℕ, eisensteinExpCoeff τ m * z ^ m) =
        -(τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ / 2 * z ^ 2) +
          -∑' n : ℕ, τ.periodPair.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4) := by
    rw [hsum_E.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum_E).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hsum_E).tsum_eq_zero_add]
    have hc0 : eisensteinExpCoeff τ 0 * z ^ 0 = 0 := by simp [eisensteinExpCoeff]
    have hc1 : eisensteinExpCoeff τ 1 * z ^ 1 = 0 := by simp [eisensteinExpCoeff]
    have hc2 : eisensteinExpCoeff τ 2 * z ^ 2 =
        -(τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ / 2 * z ^ 2) := by
      rw [periodPair_quasiPeriod_one_eq]
      simp only [eisensteinExpCoeff, show Even 2 from ⟨1, rfl⟩, le_refl, and_self, ↓reduceIte,
        Nat.div_self zero_lt_two, Nat.factorial_two, Nat.cast_ofNat]
      ring
    rw [hc0, hc1, hc2, zero_add, zero_add]
    congr 1
    rw [← tsum_neg]
    have htail :
        (∑' n : ℕ, eisensteinExpCoeff τ (n + 3) * z ^ (n + 3)) =
          ∑' n : ℕ, eisensteinExpCoeff τ (n + 4) * z ^ (n + 4) := by
      rw [((summable_nat_add_iff 3).mpr hsum_E).tsum_eq_zero_add]
      have hc3 : eisensteinExpCoeff τ 3 * z ^ 3 = 0 := by
        simp [eisensteinExpCoeff, show ¬ Even 3 by decide]
      rw [hc3, zero_add]
    rw [htail]
    have heven_split :
        (∑' n : ℕ, eisensteinExpCoeff τ (n + 4) * z ^ (n + 4)) =
          ∑' k : ℕ, eisensteinExpCoeff τ (2 * k + 4) * z ^ (2 * k + 4) := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
        fun a b (h : 2 * a = 2 * b) ↦ by omega
      have h1 := hinj.tsum_eq (f := fun m : ℕ ↦ eisensteinExpCoeff τ (m + 4) * z ^ (m + 4))
        fun m hm ↦ by
          by_contra hnot_range
          have hodd_m : Odd m := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦
            hnot_range ⟨k, show (fun k ↦ 2 * k) k = m by dsimp only; omega⟩
          have hnot_even : ¬ Even (m + 4) := by
            rw [Nat.even_add]
            simp only [Nat.not_even_iff_odd.mpr hodd_m, false_iff]
            decide
          apply hm
          simp [eisensteinExpCoeff, hnot_even]
      rw [← h1]
    rw [heven_split]
    refine tsum_congr fun k ↦ ?_
    have hev : Even (2 * k + 4) := ⟨k + 2, by ring⟩
    have hge2 : 2 ≤ 2 * k + 4 := by omega
    have hdiv : (2 * k + 4) / 2 = k + 2 := by omega
    have h2j : 2 * (k + 2) = 2 * k + 4 := by ring
    have h2j1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    have hG_eq := eisensteinG_eq_periodPair_G (by omega : 2 ≤ k + 2) τ
    dsimp only [eisensteinExpCoeff]
    split_ifs with hcond
    · rw [hdiv, ← h2j, ← hG_eq, h2j1, h2j]
      have hfac : ((2 * k + 4).factorial : ℂ) =
          ((2 * k + 4 : ℕ) : ℂ) * ((2 * k + 3).factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ (2 * k + 3)
      have hfac_ne : ((2 * k + 3).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2pi_ne : (2 * π * Complex.I) ^ (2 * k + 4) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      rw [hfac, show (2 * (k : ℂ) + 4) = ((2 * k + 4 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hfac_ne, h2pi_ne]
    · exact absurd ⟨hev, hge2⟩ hcond
  rw [oddThetaSeriesCoeff_one_eq_deriv, hexp_split, Complex.exp_add, mul_left_comm z,
    ← hσ_exp, hσ_theta]
  have hd_ne : deriv τ.jacobiOddTheta 0 ≠ 0 := τ.deriv_jacobiOddTheta_zero_ne_zero
  have hexp_ne :
      cexp (τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ / 2 * z ^ 2) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [Complex.exp_neg]
  field_simp [hd_ne, hexp_ne]

private lemma formalTaylor_jacobiOddTheta_eq_X_mul_subst_exp (τ : ℍ) :
    formalTaylor τ.jacobiOddTheta =
      PowerSeries.C (oddThetaSeriesCoeff τ 1) *
        (PowerSeries.X *
          (PowerSeries.exp ℂ).subst (PowerSeries.mk (eisensteinExpCoeff τ))) := by
  let r : ℝ := min 1 τ.im
  have hr0 : 0 < r := lt_min zero_lt_one τ.im_pos
  let g : ℂ → ℂ := fun z ↦ ∑' m : ℕ, eisensteinExpCoeff τ m * z ^ m
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro z hz
    have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
    set ρ : ℝ := (‖z‖ + r) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
    have hρr : ρ < r := by dsimp [ρ]; linarith
    have hball_diff : DifferentiableOn ℂ g (Metric.ball 0 ρ) :=
      Complex.differentiableOn_tsum_of_summable_norm
        (summable_norm_eisensteinExpCoeff_mul_pow τ hρ0.le hρr)
        (fun m ↦ ((differentiable_const _).mul (differentiable_pow m)).differentiableOn)
        Metric.isOpen_ball
        fun m w hw ↦ by
          have hwρ : ‖w‖ ≤ ρ := (mem_ball_zero_iff.mp hw).le
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwρ m) (norm_nonneg _)
    have hz_mem : z ∈ Metric.ball (0 : ℂ) ρ :=
      mem_ball_zero_iff.mpr (by dsimp [ρ]; linarith)
    exact (hball_diff z hz_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)
      |>.differentiableWithinAt
  have hg_an : AnalyticAt ℂ g 0 := hg_diff.analyticAt (Metric.ball_mem_nhds 0 hr0)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [tsum_eq_single 0]
    · simp [eisensteinExpCoeff]
    · intro m hm
      simp [zero_pow hm]
  have hg_taylor : formalTaylor g = PowerSeries.mk (eisensteinExpCoeff τ) :=
    formalTaylor_eq_of_hasSum_ball hr0 hg_diff
      (fun ρ hρ0 hρr ↦ summable_norm_eisensteinExpCoeff_mul_pow τ hρ0 hρr)
      (fun z _ ↦ rfl)
  have hcongr : τ.jacobiOddTheta =ᶠ[𝓝 0]
      fun z : ℂ ↦ oddThetaSeriesCoeff τ 1 * (z * cexp (g z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with z hz
    exact jacobiOddTheta_eq_mul_cexp_tsum τ (mem_ball_zero_iff.mp hz)
  have hcexp_an : AnalyticAt ℂ (fun z ↦ cexp (g z)) 0 := hg_an.cexp
  calc formalTaylor τ.jacobiOddTheta
      = formalTaylor (fun z : ℂ ↦ oddThetaSeriesCoeff τ 1 * (z * cexp (g z))) :=
          formalTaylor_congr hcongr
    _ = PowerSeries.C (oddThetaSeriesCoeff τ 1) *
          formalTaylor (fun z : ℂ ↦ z * cexp (g z)) :=
          formalTaylor_const_mul _ (analyticAt_id.mul hcexp_an)
    _ = PowerSeries.C (oddThetaSeriesCoeff τ 1) *
          (PowerSeries.X * formalTaylor (fun z : ℂ ↦ cexp (g z))) := by
          rw [formalTaylor_mul_X hcexp_an]
    _ = PowerSeries.C (oddThetaSeriesCoeff τ 1) *
          (PowerSeries.X * (PowerSeries.exp ℂ).subst (PowerSeries.mk (eisensteinExpCoeff τ))) := by
          rw [formalTaylor_cexp hg_an hg0, hg_taylor]

private lemma sum_partMultiplicity_eq_card {k : ℕ} (μ : k.Partition) :
    ∑ j ∈ Finset.Icc 1 k, TauCeti.partMultiplicity μ j = μ.parts.card := by
  simp only [TauCeti.partMultiplicity_eq_count]
  rw [← Multiset.toFinset_sum_count_eq μ.parts]
  refine (Finset.sum_subset (fun j hj ↦ ?_) fun j _ hj_notMem ↦ ?_).symm
  · have hj' : j ∈ μ.parts := Multiset.mem_toFinset.mp hj
    exact Finset.mem_Icc.mpr ⟨μ.parts_pos hj', Nat.Partition.le_of_mem_parts hj'⟩
  · exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj_notMem)

private lemma sum_mul_partMultiplicity_eq {k : ℕ} (μ : k.Partition) :
    ∑ j ∈ Finset.Icc 1 k, j * TauCeti.partMultiplicity μ j = k := by
  simp only [TauCeti.partMultiplicity_eq_count]
  have hsub := Finset.sum_multiset_count_of_subset μ.parts (Finset.Icc 1 k) fun j hj ↦ by
    have hj' : j ∈ μ.parts := Multiset.mem_toFinset.mp hj
    exact Finset.mem_Icc.mpr ⟨μ.parts_pos hj', Nat.Partition.le_of_mem_parts hj'⟩
  rw [μ.parts_sum] at hsub
  conv_rhs => rw [hsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private def scaleTwoPartition {k : ℕ} (μ : k.Partition) : (2 * k).Partition where
  parts := μ.parts.map (2 * ·)
  parts_pos {p} hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    have := μ.parts_pos hq
    omega
  parts_sum := by
    rw [Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum]

private lemma scaleTwoPartition_injective (k : ℕ) :
    Function.Injective (@scaleTwoPartition k) := by
  intro μ₁ μ₂ h
  ext1
  have hp : μ₁.parts.map (2 * ·) = μ₂.parts.map (2 * ·) := congrArg Nat.Partition.parts h
  exact Multiset.map_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega) hp

private lemma exists_scaleTwoPartition_of_forall_even {k : ℕ} (ν : (2 * k).Partition)
    (h : ∀ i ∈ ν.parts, Even i) : ∃ μ : k.Partition, scaleTwoPartition μ = ν := by
  have hmap_eq : (ν.parts.map (· / 2)).map (2 * ·) = ν.parts := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' ν.parts]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    obtain ⟨m, rfl⟩ := h p hp
    dsimp only [Function.comp_apply]
    omega
  refine ⟨⟨ν.parts.map (· / 2), ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
    have hp_pos := ν.parts_pos hp
    obtain ⟨m, rfl⟩ := h p hp
    omega
  · have h2 := congrArg Multiset.sum hmap_eq
    rw [Multiset.sum_map_mul_left, Multiset.map_id', ν.parts_sum] at h2
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2
  · ext1
    exact hmap_eq

private lemma partMultiplicity_scaleTwoPartition_two_mul {k : ℕ} (μ : k.Partition) (j : ℕ) :
    TauCeti.partMultiplicity (scaleTwoPartition μ) (2 * j) = TauCeti.partMultiplicity μ j := by
  simp only [TauCeti.partMultiplicity_eq_count, scaleTwoPartition]
  exact Multiset.count_map_eq_count' (2 * ·) μ.parts
    (fun a b (hab : 2 * a = 2 * b) ↦ by omega) j

private lemma partMultiplicity_scaleTwoPartition_of_odd {k : ℕ} (μ : k.Partition) {i : ℕ}
    (hi : Odd i) : TauCeti.partMultiplicity (scaleTwoPartition μ) i = 0 := by
  simp only [TauCeti.partMultiplicity_eq_count, scaleTwoPartition]
  refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hmem
  exact (Nat.not_odd_iff_even.mpr ⟨p, by omega⟩) hi

/-- **Theorem 1.5(1)**: for every $k \ge 1$ and $\tau \in \mathbb{H}$,
$$U_{2k}(q) = 4^k (2k+1)!\,\mathrm{Tr}_k^{(E)}(\phi_U; \tau)
= 4^k (2k+1)! \sum_{\lambda \vdash k} \phi_U(\lambda)\,E_\lambda(\tau),$$
where $E_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n=1}^\infty \sigma_{2j-1}(n) q^n$ is the
canonical normalized weight-$2j$ Eisenstein series (`eisensteinE`). -/
theorem thm_1_5_ramanujanU_eq (k : ℕ) (hk : 1 ≤ k) (τ : ℍ) :
    ramanujanU k (cexp (2 * π * Complex.I * (τ : ℂ))) =
      (4 : ℂ) ^ k * ((2 * k + 1).factorial : ℂ) *
        partitionTraceE (fun μ ↦ (phiU μ : ℂ)) k τ := by
  rw [partitionTraceE_of_pos _ hk]
  simp_rw [partitionEisensteinE_def]
  have hcoeff := congrArg (PowerSeries.coeff (2 * k + 1))
    (formalTaylor_jacobiOddTheta_eq_X_mul_subst_exp τ)
  rw [formalTaylor_jacobiOddTheta, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul] at hcoeff
  have h1_ne : oddThetaSeriesCoeff τ 1 ≠ 0 := by
    rw [oddThetaSeriesCoeff_one_eq_deriv]
    exact τ.deriv_jacobiOddTheta_zero_ne_zero
  have hmk_ite : (PowerSeries.mk (eisensteinExpCoeff τ) : ℂ⟦X⟧) =
      PowerSeries.mk fun j ↦ if j = 0 then 0 else eisensteinExpCoeff τ j := by
    ext j
    cases j <;> simp [eisensteinExpCoeff]
  have hdiv : oddThetaSeriesCoeff τ (2 * k + 1) / oddThetaSeriesCoeff τ 1 =
      PowerSeries.coeff (2 * k)
        ((PowerSeries.exp ℂ).subst (PowerSeries.mk (eisensteinExpCoeff τ))) :=
    (div_eq_iff h1_ne).mpr (hcoeff.trans (mul_comm _ _))
  rw [oddThetaSeriesCoeff_two_mul_add_one_div_one, hmk_ite,
    coeff_subst_exp_mk_eq_sum_partition (2 * k) (eisensteinExpCoeff τ)] at hdiv
  simp only [Rat.cast_inv, Rat.cast_natCast, eq_ratCast] at hdiv
  have hpart_sum :
      (∑ ν : (2 * k).Partition,
        ∏ i ∈ Finset.Icc 1 (2 * k),
          ((TauCeti.partMultiplicity ν i).factorial : ℂ)⁻¹ *
            (eisensteinExpCoeff τ i) ^ TauCeti.partMultiplicity ν i) =
      ∑ μ : k.Partition,
        ∏ j ∈ Finset.Icc 1 k,
          ((TauCeti.partMultiplicity μ j).factorial : ℂ)⁻¹ *
            (eisensteinExpCoeff τ (2 * j)) ^ TauCeti.partMultiplicity μ j := by
    refine (Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (@scaleTwoPartition k))) ?_).symm.trans ?_
    · intro ν _ hnotMem
      have hnotEven : ¬ ∀ i ∈ ν.parts, Even i := by
        intro hall
        apply hnotMem
        rw [Finset.mem_image]
        obtain ⟨μ, rfl⟩ := exists_scaleTwoPartition_of_forall_even ν hall
        exact ⟨μ, Finset.mem_univ _, rfl⟩
      push Not at hnotEven
      obtain ⟨i, hi_mem, hi_notEven⟩ := hnotEven
      have hi_pos : 1 ≤ i := ν.parts_pos hi_mem
      have hi_le : i ≤ 2 * k := Nat.Partition.le_of_mem_parts hi_mem
      refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩) ?_
      have hm_pos : 1 ≤ TauCeti.partMultiplicity ν i := by
        rw [TauCeti.partMultiplicity_eq_count]
        exact Multiset.count_pos.mpr hi_mem
      have hci0 : eisensteinExpCoeff τ i = 0 := by
        simp [eisensteinExpCoeff, hi_notEven]
      rw [hci0, zero_pow (by omega), mul_zero]
    · rw [Finset.sum_image (fun a _ b _ h ↦ scaleTwoPartition_injective k h)]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hsub_Icc : (Finset.Icc 1 k).image (2 * ·) ⊆ Finset.Icc 1 (2 * k) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hprod_split :
          (∏ i ∈ Finset.Icc 1 (2 * k),
            ((TauCeti.partMultiplicity (scaleTwoPartition μ) i).factorial : ℂ)⁻¹ *
              (eisensteinExpCoeff τ i) ^
                TauCeti.partMultiplicity (scaleTwoPartition μ) i) =
          ∏ j ∈ Finset.Icc 1 k,
            ((TauCeti.partMultiplicity (scaleTwoPartition μ) (2 * j)).factorial : ℂ)⁻¹ *
              (eisensteinExpCoeff τ (2 * j)) ^
                TauCeti.partMultiplicity (scaleTwoPartition μ) (2 * j) := by
        refine (Finset.prod_subset hsub_Icc fun i hi hnotMem ↦ ?_).symm.trans
          (Finset.prod_image fun a _ b _ (h : 2 * a = 2 * b) ↦ by omega)
        have hi_odd : Odd i := Nat.not_even_iff_odd.mp fun hev ↦ by
          obtain ⟨j, rfl⟩ := hev
          have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
          exact hnotMem
            (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        rw [partMultiplicity_scaleTwoPartition_of_odd μ hi_odd]
        simp
      rw [hprod_split]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [partMultiplicity_scaleTwoPartition_two_mul]
  rw [hpart_sum] at hdiv
  have hsum_rewrite :
      (∑ μ : k.Partition,
        ∏ j ∈ Finset.Icc 1 k,
          ((TauCeti.partMultiplicity μ j).factorial : ℂ)⁻¹ *
            (eisensteinExpCoeff τ (2 * j)) ^ TauCeti.partMultiplicity μ j) =
      (2 * π * Complex.I) ^ (2 * k) *
        ∑ μ : k.Partition,
          (phiU μ : ℂ) *
            ∏ j ∈ Finset.Icc 1 k,
              (eisensteinE j τ) ^ TauCeti.partMultiplicity μ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hweight : ∑ j ∈ Finset.Icc 1 k, j * TauCeti.partMultiplicity μ j = k :=
      sum_mul_partMultiplicity_eq μ
    have hpow_2pi : (2 * π * Complex.I) ^ (2 * k) =
        ∏ j ∈ Finset.Icc 1 k, (2 * π * Complex.I) ^ (2 * j * TauCeti.partMultiplicity μ j) := by
      have h2k : 2 * k = ∑ j ∈ Finset.Icc 1 k, 2 * j * TauCeti.partMultiplicity μ j := by
        calc 2 * k = 2 * ∑ j ∈ Finset.Icc 1 k, j * TauCeti.partMultiplicity μ j := by rw [hweight]
          _ = ∑ j ∈ Finset.Icc 1 k, 2 * (j * TauCeti.partMultiplicity μ j) := Finset.mul_sum ..
          _ = ∑ j ∈ Finset.Icc 1 k, 2 * j * TauCeti.partMultiplicity μ j :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h2k, Finset.prod_pow_eq_pow_sum]
    rw [phiU_def, Rat.cast_prod, hpow_2pi]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hev : Even (2 * j) := ⟨j, by ring⟩
    have hge2 : 2 ≤ 2 * j := by omega
    have hdiv2 : (2 * j) / 2 = j := by omega
    have hcj : eisensteinExpCoeff τ (2 * j) =
        (2 * π * Complex.I) ^ (2 * j) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j : ℂ) * ((2 * j).factorial : ℂ))) *
          eisensteinE j τ := by
      dsimp only [eisensteinExpCoeff]
      split_ifs with hcond
      · rw [hdiv2, eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE hj1]
        ring
      · exact absurd ⟨hev, hge2⟩ hcond
    have hrat_eq :
        ((((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹ *
            (bernoulli (2 * j) / ((2 * j : ℚ) * ((2 * j).factorial : ℚ))) ^
              TauCeti.partMultiplicity μ j : ℚ) : ℂ) =
        ((TauCeti.partMultiplicity μ j).factorial : ℂ)⁻¹ *
          ((bernoulli (2 * j) : ℂ) / ((2 * (j : ℂ)) * ((2 * j).factorial : ℂ))) ^
            TauCeti.partMultiplicity μ j := by
      push_cast
      ring
    rw [hcj, mul_pow, mul_pow, ← pow_mul, hrat_eq]
    ring
  rw [hsum_rewrite] at hdiv
  have hpi_ne : (π : ℂ) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfac_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hI_pow : (2 * π * Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k * (4 : ℂ) ^ k * (π : ℂ) ^ (2 * k) := by
    rw [mul_pow, mul_pow, pow_mul (2 : ℂ) 2 k, pow_mul Complex.I 2 k, Complex.I_sq]
    norm_num
    ring
  rw [hI_pow] at hdiv
  have hcancel : (-1 : ℂ) ^ k * (π : ℂ) ^ (2 * k) / ((2 * k + 1).factorial : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hpi_ne) hfac_ne
  apply mul_left_cancel₀ hcancel
  rw [hdiv]
  field_simp [hfac_ne]

end Theorem1_5_Part1

/-! ### 3. Theorem 1.5(2): Repaired Identities for $\widehat{\mathcal{A}}_k(\tau)$ -/

noncomputable section Theorem1_5_Part2

private lemma abs_bernoulli_two_mul {j : ℕ} (hj : 1 ≤ j) :
    |bernoulli (2 * j)| = (-1 : ℚ) ^ (j - 1) * bernoulli (2 * j) := by
  have hj0 : j ≠ 0 := by omega
  have hpos : 0 < (-1 : ℝ) ^ (j - 1) * (bernoulli (2 * j) : ℝ) := by
    have hs := hasSum_zeta_nat hj0
    have hsum_pos : 0 < ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * j) := by
      have hterm1 : (1 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * j) := by
        simpa using hs.summable.le_tsum 1 fun _ _ ↦ by positivity
      linarith
    have hsign_eq : (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (j - 1) := by
      rw [show j + 1 = (j - 1) + 2 by omega, pow_add]
      norm_num
    have hzeta := hs.tsum_eq
    rw [hsign_eq] at hzeta
    have hpos_prod : 0 < ((-1 : ℝ) ^ (j - 1) * (bernoulli (2 * j) : ℝ)) *
        ((2 : ℝ) ^ (2 * j - 1) * π ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
      linarith [show ((-1 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (2 * j - 1) * π ^ (2 * j) *
          (bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) =
        ((-1 : ℝ) ^ (j - 1) * (bernoulli (2 * j) : ℝ)) *
          ((2 : ℝ) ^ (2 * j - 1) * π ^ (2 * j) / ((2 * j).factorial : ℝ)) by ring]
    exact pos_of_mul_pos_left hpos_prod (by positivity)
  have hpos_q : (0 : ℚ) < (-1 : ℚ) ^ (j - 1) * bernoulli (2 * j) := by exact_mod_cast hpos
  rw [← abs_of_pos hpos_q, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma phiU_eq_signed_abs {k : ℕ} (μ : k.Partition) :
    (phiU μ : ℂ) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ μ.parts.card * ((|phiU μ| : ℚ) : ℂ) := by
  have hpow_k : (-1 : ℂ) ^ k =
      ∏ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (j * TauCeti.partMultiplicity μ j) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_mul_partMultiplicity_eq μ]
  have hpow_len : (-1 : ℂ) ^ μ.parts.card =
      ∏ j ∈ Finset.Icc 1 k, (-1 : ℂ) ^ TauCeti.partMultiplicity μ j := by
    rw [Finset.prod_pow_eq_pow_sum, sum_partMultiplicity_eq_card μ]
  have habs_prod :
      ((|phiU μ| : ℚ) : ℂ) =
      ∏ j ∈ Finset.Icc 1 k,
        ((TauCeti.partMultiplicity μ j).factorial : ℂ)⁻¹ *
          (((|bernoulli (2 * j)| : ℚ) : ℂ) / ((2 * j : ℂ) * ((2 * j).factorial : ℂ))) ^
            TauCeti.partMultiplicity μ j := by
    rw [phiU_def, Finset.abs_prod, Rat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_div,
      abs_of_pos (by positivity : (0 : ℚ) < 2 * (j : ℚ) * ((2 * j).factorial : ℚ))]
    push_cast; rfl
  rw [habs_prod, phiU_def, Rat.cast_prod, hpow_k, hpow_len, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [abs_bernoulli_two_mul hj1]
  have hsign :
      (-1 : ℂ) ^ (j * TauCeti.partMultiplicity μ j) * (-1 : ℂ) ^ TauCeti.partMultiplicity μ j *
        ((-1 : ℂ) ^ (j - 1)) ^ TauCeti.partMultiplicity μ j = 1 := by
    rw [← pow_mul, ← pow_add, ← pow_add, show j * TauCeti.partMultiplicity μ j +
        TauCeti.partMultiplicity μ j + (j - 1) * TauCeti.partMultiplicity μ j =
      2 * (j * TauCeti.partMultiplicity μ j) by
        cases j with
        | zero => omega
        | succ n => simp only [Nat.add_sub_cancel]; ring,
      pow_mul]
    norm_num
  push_cast
  rw [mul_div_assoc, mul_pow]
  linear_combination
    -(((TauCeti.partMultiplicity μ j).factorial : ℂ)⁻¹ *
      ((bernoulli (2 * j) : ℂ) / (2 * (j : ℂ) * ((2 * j).factorial : ℂ))) ^
        TauCeti.partMultiplicity μ j) * hsign

/-- **Repaired Theorem 1.5(2) (direct canonical trace form)**: for every $k \ge 1$ and
$\tau \in \mathbb{H}$,
$$\widehat{\mathcal{A}}_k(\tau) = \mathrm{Tr}_k^{(E)}(\phi_U; \tau).$$ -/
theorem thm_1_5_aHat_eq_partitionTraceE (k : ℕ) (hk : 1 ≤ k) (τ : ℍ) :
    aHatQuasimodular k τ = partitionTraceE (fun μ ↦ (phiU μ : ℂ)) k τ := by
  rw [(thm_1_4_quasimodular_genera hk τ).1, partitionTrace_of_pos _ hk, partitionTraceE_of_pos _ hk]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [partitionEisensteinG_def, partitionEisensteinE_def, phiAHat_def, phiU_def,
    Rat.cast_prod, Rat.cast_prod]
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE hj1]
  have hb0 : (2 * (j : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hfac0 : ((2 * j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [mul_pow, ← mul_assoc, mul_assoc (((TauCeti.partMultiplicity μ j).factorial : ℂ)⁻¹),
    ← mul_pow]
  congr 2
  field_simp [hb0, hfac0]

/-- **Repaired Theorem 1.5(2) (Ramanujan $U_{2k}$ form)**: for every $k \ge 1$ and
$\tau \in \mathbb{H}$,
$$\widehat{\mathcal{A}}_k(\tau) = \frac{U_{2k}(q)}{4^k (2k+1)!}.$$ -/
theorem thm_1_5_aHat_eq_div_ramanujanU (k : ℕ) (hk : 1 ≤ k) (τ : ℍ) :
    aHatQuasimodular k τ =
      ramanujanU k (cexp (2 * π * Complex.I * (τ : ℂ))) /
        ((4 : ℂ) ^ k * ((2 * k + 1).factorial : ℂ)) := by
  rw [thm_1_5_aHat_eq_partitionTraceE k hk τ, thm_1_5_ramanujanU_eq k hk τ]
  have hne : (4 : ℂ) ^ k * ((2 * k + 1).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (mul_div_cancel_left₀ _ hne).symm

/-- **Repaired Theorem 1.5(2) (signed $|\phi_U|$ trace form)**: for every $k \ge 1$ and
$\tau \in \mathbb{H}$,
$$\widehat{\mathcal{A}}_k(\tau) = (-1)^k \mathrm{Tr}_k^{(E)}((-1)^{\ell(\cdot)} |\phi_U|;
\tau).$$
In canonical $E_{2j}(\tau)$ coordinates the factor $(-1)^{\ell(\lambda)}$ cancels the sign flip on
odd-length partitions so that the signs of $\widehat{\mathcal{A}}_k(\tau)$ match those of
$U_{2k}(q)$ (`thm_1_5_aHat_eq_partitionTraceE`), whereas absorbing $(-1)^{\ell(\lambda)}$ into
$-E_{2j}(\tau)$ yields Two Remarks (1)–(2) (`GenusJacobi_Revision.tex:504–508`): uniform sign
$(-1)^k$ and odd-length sign flips relative to $U_{2k}(q)$
(`thm_1_5_aHat_eq_twist_phiU_negE`). -/
theorem thm_1_5_aHat_eq_signed_abs_phiU (k : ℕ) (hk : 1 ≤ k) (τ : ℍ) :
    aHatQuasimodular k τ =
      (-1 : ℂ) ^ k *
        partitionTraceE (fun μ ↦ (-1 : ℂ) ^ μ.parts.card * ((|phiU μ| : ℚ) : ℂ)) k τ := by
  rw [thm_1_5_aHat_eq_partitionTraceE k hk τ, partitionTraceE_of_pos _ hk,
    partitionTraceE_of_pos _ hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [phiU_eq_signed_abs μ]
  ring

/-- **Repaired Theorem 1.5(2) (negated-Eisenstein twist form)**: for every $k \ge 1$ and
$\tau \in \mathbb{H}$,
$$\widehat{\mathcal{A}}_k(\tau) = (-1)^k \sum_{\lambda \vdash k} |\phi_U(\lambda)|
\prod_{j=1}^k (-E_{2j}(\tau))^{m_j}.$$
This realizes Two Remarks (1)–(2) (`GenusJacobi_Revision.tex:504–508`) in terms of
$-E_{2j}(\tau) = \frac{2j}{B_{2j}} G_{2j}(\tau)$: every monomial carries the uniform sign $(-1)^k$
(Remark (1)), and its sign differs from the corresponding $U_{2k}(q)$ monomial precisely on
partitions of odd length (Remark (2)), whereas in canonical $E_{2j}(\tau)$ coordinates the signs
of $\widehat{\mathcal{A}}_k(\tau)$ match those of $U_{2k}(q)$
(`thm_1_5_aHat_eq_partitionTraceE`). -/
theorem thm_1_5_aHat_eq_twist_phiU_negE (k : ℕ) (hk : 1 ≤ k) (τ : ℍ) :
    aHatQuasimodular k τ =
      (-1 : ℂ) ^ k *
        ∑ μ : k.Partition,
          ((|phiU μ| : ℚ) : ℂ) *
            ∏ j ∈ Finset.Icc 1 k, (-eisensteinE j τ) ^ TauCeti.partMultiplicity μ j := by
  rw [thm_1_5_aHat_eq_signed_abs_phiU k hk τ, partitionTraceE_of_pos _ hk]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [partitionEisensteinE_def]
  have hprod :
      (∏ j ∈ Finset.Icc 1 k, (-eisensteinE j τ) ^ TauCeti.partMultiplicity μ j) =
        (-1 : ℂ) ^ μ.parts.card *
          ∏ j ∈ Finset.Icc 1 k, (eisensteinE j τ) ^ TauCeti.partMultiplicity μ j := by
    rw [← sum_partMultiplicity_eq_card μ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hprod]
  ring

end Theorem1_5_Part2

end Papers.arxiv_2502_02432

end
