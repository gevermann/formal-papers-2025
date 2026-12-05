module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2512_06137.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Real-Analyticity and Gradient of the DLN Boltzmann Entropy

Real-analyticity of the finite-depth DLN Boltzmann entropy `S_N` and the renormalized
infinite-depth entropy `S_∞` across repeated singular values on `(0, ∞)^d` and `svChamber d`,
smooth representations and diagonal limits of the pairwise gradient kernels `r_N(a, b)` and
`r_∞(a, b)`, and Fréchet and coordinate derivatives of `S_N` and `S_∞` (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.arxiv_2512_06137.analyticAt_dlnEntropyChamber`,
  `Papers.arxiv_2512_06137.analyticOn_dlnEntropyChamber`,
  `Papers.arxiv_2512_06137.analyticOn_dlnEntropyChamber_svChamber`,
  `Papers.arxiv_2512_06137.contDiffOn_dlnEntropyChamber`: real-analyticity and `C^∞` smoothness
  of `S_N` across repeated singular values.
* `Papers.arxiv_2512_06137.dPhiN1`, `Papers.arxiv_2512_06137.rN`,
  `Papers.arxiv_2512_06137.rN_eq_dPhiN1`, `Papers.arxiv_2512_06137.continuousOn_rN`,
  `Papers.arxiv_2512_06137.tendsto_rN_diag`: pairwise entropy gradient kernel and its finite
  diagonal limit `(2 σ_⋆)⁻¹ (1 - 1 / N)`.
* `Papers.arxiv_2512_06137.hasFDerivAt_dlnEntropyChamber`,
  `Papers.arxiv_2512_06137.partial_dlnEntropyChamber_eq`,
  `Papers.arxiv_2512_06137.partial_dlnEntropyChamber_vecDiag`: Fréchet and coordinate gradient
  formulas for `S_N`.
* `Papers.arxiv_2512_06137.KInf`, `Papers.arxiv_2512_06137.analyticOn_dlnEntropyInfChamber`,
  `Papers.arxiv_2512_06137.analyticOn_dlnEntropyInfChamber_svChamber`,
  `Papers.arxiv_2512_06137.rInf`, `Papers.arxiv_2512_06137.continuousOn_rInf`,
  `Papers.arxiv_2512_06137.tendsto_rInf_diag`,
  `Papers.arxiv_2512_06137.hasFDerivAt_dlnEntropyInfChamber`,
  `Papers.arxiv_2512_06137.partial_dlnEntropyInfChamber_eq`: real-analyticity of `S_∞`,
  infinite-depth gradient kernel, diagonal limit `(2 σ_i)⁻¹`, and unrestricted gradient.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`):
  - Theorem 1.8 (`\label{thm:analyticity}`): `analyticOn_dlnEntropyChamber_svChamber`,
    `analyticOn_dlnEntropyChamber`, `analyticOn_dlnEntropyInfChamber_svChamber`.
  - Remark 1.4 (`\label{eq:renormalized_entropy}`): `tendsto_renormalized_dlnEntropyChamber`.
* Section 3 (`\label{sec:analyticity}`):
  - Eqs. `\label{eq:SN-lambda-Phi}`, `\label{eq:logPhi-analytic}`: `analyticAt_dlnEntropyChamber`.
  - Lemma 3.1 (`\label{lem:grad-SN-sigma}`, `\label{eq:gradSN-sigma}`,
    `\label{eq:gradSN-sigma-limit}`): `rN`, `hasFDerivAt_dlnEntropyChamber`,
    `partial_dlnEntropyChamber_eq`, `tendsto_rN_diag`.
  - Eq. `\label{eq:gradSinf-sigma}`: `KInf`, `rInf`, `continuousOn_rInf`, `tendsto_rInf_diag`,
    `hasFDerivAt_dlnEntropyInfChamber`, `partial_dlnEntropyInfChamber_eq`.
-/

public section

namespace Papers.arxiv_2512_06137

open Filter Topology
open scoped BigOperators ContDiff

/-! ### 1. Real-Analyticity of `S_N` Across Repeated Singular Values -/

/-- Coordinate `N`-th root `σ ↦ σ_i^{1/N}` is real-analytic at any `σ` with `0 < σ_i`. -/
theorem analyticAt_coord_rpow_inv {N d : ℕ} {σ : Fin d → ℝ}
    (i : Fin d) (hi : 0 < σ i) :
    AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ τ i ^ ((1 : ℝ) / N)) σ := by
  have hproj : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ τ i) σ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).analyticAt σ
  have hlog : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ Real.log (τ i)) σ :=
    AnalyticAt.comp_of_eq (analyticAt_log hi) hproj rfl
  have hmul : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ Real.log (τ i) * ((1 : ℝ) / N)) σ :=
    hlog.mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ Real.exp (Real.log (τ i) * ((1 : ℝ) / N))) σ :=
    analyticAt_rexp.comp hmul
  have hnhd : {τ : Fin d → ℝ | 0 < τ i} ∈ 𝓝 σ :=
    (isOpen_lt continuous_const (continuous_apply i)).mem_nhds hi
  refine hexp.congr (Filter.eventually_of_mem hnhd fun τ hτ ↦ ?_)
  exact (Real.rpow_def_of_pos hτ ((1 : ℝ) / N)).symm

/-- For `1 ≤ N`, `dlnEntropyChamber N d` is real-analytic at every `σ : Fin d → ℝ` with
strictly positive coordinates (including points with repeated singular values). -/
theorem analyticAt_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    AnalyticAt ℝ (dlnEntropyChamber N d) σ := by
  have hpair : ∀ i j : Fin d,
      AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
        Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N)))) σ := by
    intro i j
    have hphi : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
        phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) σ := by
      simp only [phiN_def]
      exact Finset.analyticAt_fun_sum _ fun m _ ↦
        ((analyticAt_coord_rpow_inv i (hpos i)).pow _).mul
          ((analyticAt_coord_rpow_inv j (hpos j)).pow _)
    have hphipos : 0 < phiN N (σ i ^ ((1 : ℝ) / N)) (σ j ^ ((1 : ℝ) / N)) :=
      phiN_pos hN (Real.rpow_pos_of_pos (hpos i) _) (Real.rpow_pos_of_pos (hpos j) _)
    exact AnalyticAt.comp_of_eq (analyticAt_log hphipos) hphi rfl
  have hsum : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N)))) σ :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ hpair i j
  have hfn : dlnEntropyChamber N d = fun τ : Fin d → ℝ ↦
      ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) :=
    funext fun τ ↦ dlnEntropyChamber_def N d τ
  rw [hfn]
  exact analyticAt_const.add (analyticAt_const.mul hsum)

/-- For `1 ≤ N`, `dlnEntropyChamber N d` is real-analytic on the open positive orthant
`{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem analyticOnNhd_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) :
    AnalyticOnNhd ℝ (dlnEntropyChamber N d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} :=
  fun _ hσ ↦ analyticAt_dlnEntropyChamber hN hσ

/-- For `1 ≤ N`, `dlnEntropyChamber N d` is real-analytic on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem analyticOn_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) :
    AnalyticOn ℝ (dlnEntropyChamber N d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} :=
  (analyticOnNhd_dlnEntropyChamber hN).analyticOn

/-- Real-analyticity of `dlnEntropyChamber N d` on the closed singular-value chamber
`svChamber d` (`1 ≤ N`), extending analytically across repeated singular values. -/
theorem analyticOn_dlnEntropyChamber_svChamber {N d : ℕ} (hN : 1 ≤ N) :
    AnalyticOn ℝ (dlnEntropyChamber N d) (svChamber d) :=
  (analyticOn_dlnEntropyChamber hN).mono fun _ h ↦ (mem_svChamber_iff.mp h).2

/-- Smoothness (`C^∞`) of `dlnEntropyChamber N d` on the open positive orthant (`1 ≤ N`). -/
theorem contDiffOn_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) {k : ℕ∞ω} :
    ContDiffOn ℝ k (dlnEntropyChamber N d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
  have hopen : IsOpen {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
    have heq : {σ : Fin d → ℝ | ∀ i, 0 < σ i} = ⋂ i : Fin d, {σ : Fin d → ℝ | 0 < σ i} := by
      ext σ
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  exact (analyticOnNhd_dlnEntropyChamber hN).contDiffOn hopen.uniqueDiffOn

/-! ### 2. Pairwise Gradient Kernel `r_N` and Gradient of `S_N` -/

/-- First partial derivative `∂_x Φ_N(x, y)` of the polynomial kernel `phiN`. -/
def dPhiN1 (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, ((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * (N - 1 - m) - 1) * y ^ (2 * m)

/-- Definitional expansion of `dPhiN1`. -/
theorem dPhiN1_def (N : ℕ) (x y : ℝ) :
    dPhiN1 N x y =
      ∑ m ∈ Finset.range N,
        ((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * (N - 1 - m) - 1) * y ^ (2 * m) := by rfl

/-- Exact derivative `∂_x Φ_N(x, y) = dPhiN1 N x y`. -/
theorem hasDerivAt_phiN_left (N : ℕ) (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ phiN N u y) (dPhiN1 N x y) x := by
  have hterm : ∀ m ∈ Finset.range N,
      HasDerivAt (fun u : ℝ ↦ u ^ (2 * (N - 1 - m)) * y ^ (2 * m))
        (((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * (N - 1 - m) - 1) * y ^ (2 * m)) x := by
    intro m _
    simpa [mul_assoc] using (hasDerivAt_pow (2 * (N - 1 - m)) x).mul_const (y ^ (2 * m))
  have hsum := HasDerivAt.sum hterm
  rw [← dPhiN1_def] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [phiN_def])

/-- Polynomial identity `(x^2 - y^2) ∂_x Φ_N(x, y) + 2 x Φ_N(x, y) = 2 N x^{2N - 1}`. -/
theorem sub_sq_mul_dPhiN1_add (N : ℕ) (x y : ℝ) :
    (x ^ 2 - y ^ 2) * dPhiN1 N x y + 2 * x * phiN N x y =
      (2 * (N : ℝ)) * x ^ (2 * N - 1) := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - y ^ 2) * phiN N u y)
      ((2 * x) * phiN N x y + (x ^ 2 - y ^ 2) * dPhiN1 N x y) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (y ^ 2)
    exact h1.mul (hasDerivAt_phiN_left N x y)
  have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ (2 * N) - y ^ (2 * N))
      ((2 * (N : ℝ)) * x ^ (2 * N - 1)) x := by
    simpa [Nat.cast_mul] using (hasDerivAt_pow (2 * N) x).sub_const (y ^ (2 * N))
  have heqfn : (fun u : ℝ ↦ (u ^ 2 - y ^ 2) * phiN N u y) =
      (fun u : ℝ ↦ u ^ (2 * N) - y ^ (2 * N)) :=
    funext fun u ↦ phiN_mul_sub_sq N u y
  rw [heqfn] at hd1
  linarith [hd1.unique hd2]

/-- Diagonal evaluation `dPhiN1 N x x = N (N - 1) x^{2N - 3}` for `1 ≤ N`. -/
theorem dPhiN1_self {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    dPhiN1 N x x = ((N : ℝ) * ((N : ℝ) - 1)) * x ^ (2 * N - 3) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp [dPhiN1_def]
  · by_cases hx : x = 0
    · subst hx
      have hpow : (0 : ℝ) ^ (2 * N - 3) = 0 := zero_pow (by omega)
      rw [hpow, mul_zero, dPhiN1_def]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hlt : m < N := Finset.mem_range.mp hm
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : 2 * (N - 1 - 0) - 1 ≠ 0 := by omega
        rw [zero_pow h1, mul_zero, zero_mul]
      · have h2 : 2 * m ≠ 0 := by omega
        rw [zero_pow h2, mul_zero]
    · have hmul : x * dPhiN1 N x x = ((N : ℝ) * ((N : ℝ) - 1)) * x ^ (2 * N - 2) := by
        rw [dPhiN1_def, Finset.mul_sum]
        have hterm : ∀ m ∈ Finset.range N,
            x * (((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * (N - 1 - m) - 1) * x ^ (2 * m)) =
              (2 * ((N - 1 : ℕ) : ℝ) - 2 * (m : ℝ)) * x ^ (2 * N - 2) := by
          intro m hm
          have hlt : m < N := Finset.mem_range.mp hm
          by_cases hmN : m = N - 1
          · subst hmN
            simp
          · have hexp1 : 2 * (N - 1 - m) - 1 + 1 = 2 * (N - 1 - m) := by omega
            have hexp2 : 2 * (N - 1 - m) + 2 * m = 2 * N - 2 := by omega
            have hcast : ((2 * (N - 1 - m) : ℕ) : ℝ) =
                2 * ((N - 1 : ℕ) : ℝ) - 2 * (m : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega)]
              push_cast
              ring
            calc
              x * (((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * (N - 1 - m) - 1) * x ^ (2 * m))
                  = ((2 * (N - 1 - m) : ℕ) : ℝ) *
                      ((x ^ (2 * (N - 1 - m) - 1) * x) * x ^ (2 * m)) := by ring
              _ = ((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * N - 2) := by
                    rw [← pow_succ, hexp1, ← pow_add, hexp2]
              _ = (2 * ((N - 1 : ℕ) : ℝ) - 2 * (m : ℝ)) * x ^ (2 * N - 2) := by rw [hcast]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        have hnat : 2 * ∑ m ∈ Finset.range N, m = N * (N - 1) := by
          clear * -
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, Nat.mul_add, ih, Nat.add_sub_cancel]
            cases k with
            | zero => simp
            | succ m =>
              simp only [Nat.add_sub_cancel]
              ring
        have hgauss : (2 : ℝ) * ∑ m ∈ Finset.range N, (m : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
          have hcast : ((2 * ∑ m ∈ Finset.range N, m : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) :=
            congrArg Nat.cast hnat
          have hN1 : 1 ≤ N := by omega
          push_cast [Nat.cast_sub hN1] at hcast
          exact hcast
        rw [hgauss, Nat.cast_sub (by omega : 1 ≤ N)]
        push_cast
        ring
      apply mul_left_cancel₀ hx
      rw [hmul]
      have hexp : 2 * N - 3 + 1 = 2 * N - 2 := by omega
      calc
        ((N : ℝ) * ((N : ℝ) - 1)) * x ^ (2 * N - 2)
            = ((N : ℝ) * ((N : ℝ) - 1)) * (x ^ (2 * N - 3) * x) := by
              rw [← pow_succ, hexp]
        _ = x * (((N : ℝ) * ((N : ℝ) - 1)) * x ^ (2 * N - 3)) := by ring

/-- Pairwise entropy gradient kernel
`r_N(a, b) = a / (a^2 - b^2) - a^{2/N - 1} / (N (a^{2/N} - b^{2/N}))` for `a ≠ b`,
extended continuously by `(2 a)⁻¹ (1 - 1 / N)` on `a = b`. -/
noncomputable def rN (N : ℕ) (a b : ℝ) : ℝ :=
  if a = b then (2 * a)⁻¹ * (1 - ((N : ℝ))⁻¹)
  else a / (a ^ 2 - b ^ 2) -
    a ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)))

/-- Definitional expansion of `rN`. -/
theorem rN_def (N : ℕ) (a b : ℝ) :
    rN N a b =
      if a = b then (2 * a)⁻¹ * (1 - ((N : ℝ))⁻¹)
      else a / (a ^ 2 - b ^ 2) -
        a ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) := by rfl

/-- Off-diagonal formula for `rN`. -/
theorem rN_of_ne (N : ℕ) {a b : ℝ} (hab : a ≠ b) :
    rN N a b =
      a / (a ^ 2 - b ^ 2) -
        a ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) := by
  simp [rN_def, hab]

@[simp]
theorem rN_self (N : ℕ) (a : ℝ) :
    rN N a a = (2 * a)⁻¹ * (1 - ((N : ℝ))⁻¹) := by
  simp [rN_def]

/-- Smooth rational representation of `r_N(a, b)` on `(0, ∞) × (0, ∞)` via `phiN` and `dPhiN1`:
`r_N(a, b) = (1 / (2 N)) a^{1/N - 1} (∂_1 Φ_N(a^{1/N}, b^{1/N}) / Φ_N(a^{1/N}, b^{1/N}))`. -/
theorem rN_eq_dPhiN1 {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rN N a b =
      (1 / (2 * (N : ℝ))) * a ^ ((1 : ℝ) / N - 1) *
        (dPhiN1 N (a ^ ((1 : ℝ) / N)) (b ^ ((1 : ℝ) / N)) /
          phiN N (a ^ ((1 : ℝ) / N)) (b ^ ((1 : ℝ) / N))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set x := a ^ ((1 : ℝ) / N)
  set y := b ^ ((1 : ℝ) / N)
  by_cases hab : a = b
  · subst hab
    rw [rN_self]
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp [dPhiN1_def]
    · rw [dPhiN1_self hN, phiN_diag hN]
      have hxpow : a ^ ((1 : ℝ) / N - 1) * (x ^ (2 * N - 3) / x ^ (2 * N - 2)) = a⁻¹ := by
        have hx2N3 : x ^ (2 * N - 3) = a ^ (((2 * N - 3 : ℕ) : ℝ) / N) := by
          dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
        have hx2N2 : x ^ (2 * N - 2) = a ^ (((2 * N - 2 : ℕ) : ℝ) / N) := by
          dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
        rw [hx2N3, hx2N2, ← Real.rpow_sub ha, ← Real.rpow_add ha, ← Real.rpow_neg_one]
        congr 1
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * N), Nat.cast_sub (by omega : 2 ≤ 2 * N)]
        push_cast
        field_simp [hN0]
        ring
      have hdiv : ((N : ℝ) * ((N : ℝ) - 1)) * x ^ (2 * N - 3) / ((N : ℝ) * x ^ (2 * N - 2)) =
          ((N : ℝ) - 1) * (x ^ (2 * N - 3) / x ^ (2 * N - 2)) := by
        field_simp [hN0]
      rw [hdiv, ← mul_assoc, mul_comm ((1 / (2 * (N : ℝ))) * a ^ ((1 : ℝ) / N - 1)) ((N : ℝ) - 1),
        mul_assoc, mul_assoc, hxpow]
      field_simp [hN0, ha.ne']
  · rw [rN_of_ne N hab]
    have hx2 : x ^ 2 = a ^ ((2 : ℝ) / N) := by
      dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
    have hy2 : y ^ 2 = b ^ ((2 : ℝ) / N) := by
      dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; congr 1; ring
    have hx2N : x ^ (2 * N) = a ^ 2 := by
      dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
        push_cast; field_simp [hN0]
      rw [hexp, Real.rpow_natCast]
    have hy2N : y ^ (2 * N) = b ^ 2 := by
      dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
        push_cast; field_simp [hN0]
      rw [hexp, Real.rpow_natCast]
    have hxy2 : x ^ 2 ≠ y ^ 2 := by
      rw [hx2, hy2]
      intro heq
      exact hab ((Real.rpow_left_inj ha.le hb.le (div_ne_zero two_ne_zero hN0)).mp heq)
    have hab2 : a ^ 2 ≠ b ^ 2 := fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    have hdiff_id := sub_sq_mul_dPhiN1_add N x y
    have hphi_div : phiN N x y = (a ^ 2 - b ^ 2) / (x ^ 2 - y ^ 2) := by
      rw [phiN_eq_div N hxy2, hx2N, hy2N]
    have hdphi_div : dPhiN1 N x y / phiN N x y =
        (2 * (N : ℝ)) * x ^ (2 * N - 1) / (a ^ 2 - b ^ 2) - 2 * x / (x ^ 2 - y ^ 2) := by
      have hphi_pos : phiN N x y ≠ 0 :=
        (phiN_pos hN (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)).ne'
      have hsub_xy : x ^ 2 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hxy2
      have hsub_ab : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab2
      rw [div_eq_iff hphi_pos]
      have hmul_ab : (a ^ 2 - b ^ 2) = (x ^ 2 - y ^ 2) * phiN N x y := by
        rw [phiN_mul_sub_sq, hx2N, hy2N]
      have h1 : (2 * (N : ℝ)) * x ^ (2 * N - 1) / (a ^ 2 - b ^ 2) * phiN N x y =
          (2 * (N : ℝ)) * x ^ (2 * N - 1) / (x ^ 2 - y ^ 2) := by
        rw [hmul_ab]
        field_simp [hsub_xy, hphi_pos]
      rw [sub_mul, h1]
      field_simp [hsub_xy]
      linarith [hdiff_id]
    rw [hdphi_div, hx2, hy2]
    have hxpow1 : a ^ ((1 : ℝ) / N - 1) * x ^ (2 * N - 1) = a := by
      have hx2N1 : x ^ (2 * N - 1) = a ^ (((2 * N - 1 : ℕ) : ℝ) / N) := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
      rw [hx2N1, ← Real.rpow_add ha]
      have hexp : (1 : ℝ) / (N : ℝ) - 1 + ((2 * N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
        push_cast
        field_simp [hN0]
        ring
      rw [hexp, Real.rpow_one]
    have hxpow2 : a ^ ((1 : ℝ) / N - 1) * x = a ^ ((2 : ℝ) / N - 1) := by
      dsimp only [x]
      rw [← Real.rpow_add ha]
      congr 1
      ring
    calc
      a / (a ^ 2 - b ^ 2) -
          a ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N)))
          = (1 / (2 * (N : ℝ))) *
              ((2 * (N : ℝ)) * a / (a ^ 2 - b ^ 2) -
                2 * a ^ ((2 : ℝ) / N - 1) / (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) := by
            field_simp [hN0]
      _ = (1 / (2 * (N : ℝ))) *
            ((2 * (N : ℝ)) * (a ^ ((1 : ℝ) / N - 1) * x ^ (2 * N - 1)) / (a ^ 2 - b ^ 2) -
              2 * (a ^ ((1 : ℝ) / N - 1) * x) / (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) := by
            rw [hxpow1, hxpow2]
      _ = (1 / (2 * (N : ℝ))) * a ^ ((1 : ℝ) / N - 1) *
            ((2 * (N : ℝ)) * x ^ (2 * N - 1) / (a ^ 2 - b ^ 2) -
              2 * x / (a ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))) := by
            ring

private lemma continuousOn_sum_finset {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} {U : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) U) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `rN N` on `(0, ∞) × (0, ∞)` (`1 ≤ N`). -/
theorem continuousOn_rN {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rN N p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hcont_pow1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ ((1 : ℝ) / N))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    ContinuousOn.rpow continuous_fst.continuousOn continuousOn_const fun p hp ↦ Or.inl hp.1.ne'
  have hcont_pow2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ ((1 : ℝ) / N))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    ContinuousOn.rpow continuous_snd.continuousOn continuousOn_const fun p hp ↦ Or.inl hp.2.ne'
  have hcont_pref : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / (2 * (N : ℝ))) * p.1 ^ ((1 : ℝ) / N - 1))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    continuousOn_const.mul (ContinuousOn.rpow continuous_fst.continuousOn continuousOn_const
      fun p hp ↦ Or.inl hp.1.ne')
  have hcont_dphi : ContinuousOn (fun p : ℝ × ℝ ↦
      dPhiN1 N (p.1 ^ ((1 : ℝ) / N)) (p.2 ^ ((1 : ℝ) / N))) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    simp only [dPhiN1_def]
    exact continuousOn_sum_finset _ fun m _ ↦
      (continuousOn_const.mul (hcont_pow1.pow _)).mul (hcont_pow2.pow _)
  have hcont_phi : ContinuousOn (fun p : ℝ × ℝ ↦
      phiN N (p.1 ^ ((1 : ℝ) / N)) (p.2 ^ ((1 : ℝ) / N))) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    simp only [phiN_def]
    exact continuousOn_sum_finset _ fun m _ ↦ (hcont_pow1.pow _).mul (hcont_pow2.pow _)
  refine (hcont_pref.mul (hcont_dphi.div hcont_phi fun p hp ↦ ?_)).congr fun p hp ↦
    rN_eq_dPhiN1 hN hp.1 hp.2
  exact (phiN_pos hN (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos hp.2 _)).ne'

/-- Diagonal limit `r_N(s, b) → (2 s)⁻¹ (1 - 1 / N)` as `b → s > 0` (`1 ≤ N`). -/
theorem tendsto_rN_diag {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b : ℝ ↦ rN N s b) (𝓝 s) (𝓝 ((2 * s)⁻¹ * (1 - ((N : ℝ))⁻¹))) := by
  have hmem : ((s, s) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hs, hs⟩
  have hcont := (continuousOn_rN hN).continuousAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)
  have hpair : Tendsto (fun b : ℝ ↦ (s, b)) (𝓝 s) (𝓝 (s, s)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  simpa [Function.comp_def, rN_self] using hcont.tendsto.comp hpair

/-- Off-diagonal punctured limit of the explicit Vandermonde summand as `b → s > 0` (`1 ≤ N`). -/
theorem tendsto_rN_offDiag {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b : ℝ ↦
      s / (s ^ 2 - b ^ 2) -
        s ^ ((2 : ℝ) / N - 1) / ((N : ℝ) * (s ^ ((2 : ℝ) / N) - b ^ ((2 : ℝ) / N))))
      (𝓝[≠] s) (𝓝 ((2 * s)⁻¹ * (1 - ((N : ℝ))⁻¹))) := by
  have ht : Tendsto (fun b : ℝ ↦ rN N s b) (𝓝[≠] s) (𝓝 ((2 * s)⁻¹ * (1 - ((N : ℝ))⁻¹))) :=
    (tendsto_rN_diag hN hs).mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hbs : s ≠ b := fun h ↦ hb h.symm
  exact rN_of_ne N hbs

private lemma hasFDerivAt_sum_finset {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset α) {f : α → E → F}
    {f' : α → E →L[ℝ] F} {x : E} (hf : ∀ a ∈ s, HasFDerivAt (f a) (f' a) x) :
    HasFDerivAt (fun y ↦ ∑ a ∈ s, f a y) (∑ a ∈ s, f' a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasFDerivAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_Ioi_pair_eq_sum_erase {d : ℕ} (K : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, (K i j * v i + K j i * v j) =
      ∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, K i k) * v i := by
  simp_rw [Finset.sum_add_distrib]
  have hswap : ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, K j i * v j =
      ∑ j : Fin d, ∑ i ∈ Finset.Iio j, K j i * v j := by
    have h1 : ∀ i : Fin d, ∑ j ∈ Finset.Ioi i, K j i * v j =
        ∑ j : Fin d, if i < j then K j i * v j else 0 := fun i ↦ by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    have h2 : ∀ j : Fin d, ∑ i ∈ Finset.Iio j, K j i * v j =
        ∑ i : Fin d, if i < j then K j i * v j else 0 := fun j ↦ by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      lt_asymm (Finset.mem_Ioi.mp hk1) (Finset.mem_Iio.mp hk2)
  rw [← hunion, Finset.sum_union hdisj, add_mul, Finset.sum_mul, Finset.sum_mul]

/-- Fréchet derivative of `dlnEntropyChamber N d` at any `σ` with `∀ i, 0 < σ i` (`1 ≤ N`). -/
theorem hasFDerivAt_dlnEntropyChamber {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    HasFDerivAt (dlnEntropyChamber N d)
      (∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
  have hroot : ∀ i : Fin d,
      HasFDerivAt (fun τ : Fin d → ℝ ↦ τ i ^ ((1 : ℝ) / N))
        (((1 : ℝ) / N * σ i ^ ((1 : ℝ) / N - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
    intro i
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / N))
        ((1 : ℝ) / N * σ i ^ ((1 : ℝ) / N - 1)) (σ i) :=
      Real.hasDerivAt_rpow_const (Or.inl (hpos i).ne')
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt (x := σ)
    simpa [Function.comp_def] using hd1.comp_hasFDerivAt σ hp
  have hphi_pair : ∀ i j : Fin d,
      HasFDerivAt (fun τ : Fin d → ℝ ↦
        Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))))
        ((2 * rN N (σ i) (σ j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i +
         (2 * rN N (σ j) (σ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
        σ := by
    intro i j
    set x := σ i ^ ((1 : ℝ) / N)
    set y := σ j ^ ((1 : ℝ) / N)
    have hphi_deriv : HasFDerivAt (fun τ : Fin d → ℝ ↦
        phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N)))
        (dPhiN1 N x y • (((1 : ℝ) / N * σ i ^ ((1 : ℝ) / N - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) +
         dPhiN1 N y x • (((1 : ℝ) / N * σ j ^ ((1 : ℝ) / N - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
      have hterm : ∀ m ∈ Finset.range N,
          HasFDerivAt (fun τ : Fin d → ℝ ↦
            (τ i ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - m)) * (τ j ^ ((1 : ℝ) / N)) ^ (2 * m))
            ((((2 * (N - 1 - m) : ℕ) : ℝ) * x ^ (2 * (N - 1 - m) - 1) * y ^ (2 * m)) •
              (((1 : ℝ) / N * σ i ^ ((1 : ℝ) / N - 1)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) +
             (((2 * m : ℕ) : ℝ) * y ^ (2 * m - 1) * x ^ (2 * (N - 1 - m))) •
              (((1 : ℝ) / N * σ j ^ ((1 : ℝ) / N - 1)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)) σ := by
        intro m _
        have hi := (hasDerivAt_pow (2 * (N - 1 - m)) x).comp_hasFDerivAt σ (hroot i)
        have hj := (hasDerivAt_pow (2 * m) y).comp_hasFDerivAt σ (hroot j)
        have hmul : HasFDerivAt (fun τ : Fin d → ℝ ↦
            (τ i ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - m)) * (τ j ^ ((1 : ℝ) / N)) ^ (2 * m)) _ σ :=
          (hi.mul hj).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        convert hmul using 1
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
          smul_eq_mul]
        dsimp only [x, y]
        ring
      have hsum_m := hasFDerivAt_sum_finset (Finset.range N) hterm
      have hsum_phi : (fun τ : Fin d → ℝ ↦
          ∑ m ∈ Finset.range N,
            (τ i ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - m)) * (τ j ^ ((1 : ℝ) / N)) ^ (2 * m)) =
          (fun τ : Fin d → ℝ ↦ phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))) :=
        funext fun τ ↦ (phiN_def N _ _).symm
      rw [hsum_phi] at hsum_m
      convert hsum_m using 1
      ext v
      simp only [dPhiN1_def, sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      symm
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : m < N := Finset.mem_range.mp hm
      have heq : N - 1 - (N - 1 - m) = m := by omega
      rw [heq]
    have hphipos : 0 < phiN N x y :=
      phiN_pos hN (Real.rpow_pos_of_pos (hpos i) _) (Real.rpow_pos_of_pos (hpos j) _)
    have hlog : HasFDerivAt (fun τ : Fin d → ℝ ↦
        Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N)))) _ σ :=
      ((Real.hasDerivAt_log hphipos.ne').comp_hasFDerivAt σ
        hphi_deriv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert hlog using 1
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [rN_eq_dPhiN1 hN (hpos i) (hpos j), rN_eq_dPhiN1 hN (hpos j) (hpos i), phiN_symm N y x]
    dsimp only [x, y]
    ring
  have hsum_deriv : HasFDerivAt
      (fun τ : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        Real.log (phiN N (τ i ^ ((1 : ℝ) / N)) (τ j ^ ((1 : ℝ) / N))))
      (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        ((2 * rN N (σ i) (σ j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i +
         (2 * rN N (σ j) (σ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))
      σ :=
    hasFDerivAt_sum_finset Finset.univ fun i _ ↦
      hasFDerivAt_sum_finset (Finset.Ioi i) fun j _ ↦ hphi_pair i j
  have hfull := ((hasFDerivAt_const (((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d) σ).add
    (hsum_deriv.const_smul (1 / 2 : ℝ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (dlnEntropyChamber_def N d τ))
  convert hfull using 1
  ext v
  simp only [add_apply, zero_add, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [sum_Ioi_pair_eq_sum_erase (fun a b ↦ 2 * rN N (σ a) (σ b)) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- Partial derivative formula `∂_{σ_i} S_N(σ) = ∑_{k ≠ i} r_N(σ_i, σ_k)` (`1 ≤ N`). -/
theorem partial_dlnEntropyChamber_eq {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (i : Fin d) :
    fderiv ℝ (dlnEntropyChamber N d) σ (Pi.single i 1) =
      ∑ k ∈ Finset.univ.erase i, rN N (σ i) (σ k) := by
  rw [(hasFDerivAt_dlnEntropyChamber hN hpos).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Isotropic gradient formula `∂_{σ_i} S_N(vecDiag d s) = ((d - 1) / (2 s)) (1 - 1 / N)`
for `1 ≤ N`, `1 ≤ d`, and `0 < s`. -/
theorem partial_dlnEntropyChamber_vecDiag {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) (i : Fin d) :
    fderiv ℝ (dlnEntropyChamber N d) (vecDiag d s) (Pi.single i 1) =
      (((d : ℝ) - 1) / (2 * s)) * (1 - ((N : ℝ))⁻¹) := by
  rw [partial_dlnEntropyChamber_eq hN (fun _ ↦ by simpa using hs) i]
  simp only [vecDiag_apply, rN_self, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  ring

/-! ### 3. Infinite-Depth Renormalized Limit and Gradient -/

private lemma tendsto_sum_finset {α β : Type*} (s : Finset α) {f : α → β → ℝ} {l : Filter β}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Renormalized finite-depth entropy converges pointwise on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}` to
`dlnEntropyInfChamber d σ` as `N → ∞`:
`S_N(σ) - (N - 1) c_d - (d (d - 1) / 4) log N → S_∞(σ)`. -/
theorem tendsto_renormalized_dlnEntropyChamber {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    Tendsto (fun N : ℕ ↦
      dlnEntropyChamber N d σ - ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ _j ∈ Finset.Ioi i, Real.log (N : ℝ))
      atTop (𝓝 (dlnEntropyInfChamber d σ)) := by
  have hpair : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
      Tendsto (fun N : ℕ ↦
        Real.log (phiN N (σ i ^ ((1 : ℝ) / N)) (σ j ^ ((1 : ℝ) / N))) - Real.log (N : ℝ))
        atTop (𝓝 (Real.log (if σ i = σ j then σ i ^ 2
          else (σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2))))) := by
    intro i j _
    by_cases hij : σ i = σ j
    · simp only [hij, ↓reduceIte]
      have hev : ∀ᶠ N : ℕ in atTop,
          Real.log (phiN N (σ j ^ ((1 : ℝ) / N)) (σ j ^ ((1 : ℝ) / N))) - Real.log (N : ℝ) =
            (2 - (2 : ℝ) / N) * Real.log (σ j) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_pos : 0 < (σ j ^ ((1 : ℝ) / N)) ^ (2 * N - 2) :=
          pow_pos (Real.rpow_pos_of_pos (hpos j) _) _
        rw [phiN_diag hN, Real.log_mul hNpos.ne' hpow_pos.ne', add_sub_cancel_left,
          ← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le, Real.log_rpow (hpos j)]
        congr 1
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]
        push_cast
        field_simp [hN0]
      rw [tendsto_congr' hev]
      have ht : Tendsto (fun N : ℕ ↦ (2 - (2 : ℝ) / N) * Real.log (σ j))
          atTop (𝓝 ((2 - 0) * Real.log (σ j))) :=
        ((tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul tendsto_const_nhds)
      have hlogsq : (2 - 0) * Real.log (σ j) = Real.log (σ j ^ 2) := by
        rw [sub_zero, Real.log_pow, Nat.cast_two]
      rwa [hlogsq] at ht
    · simp only [hij, ↓reduceIte]
      have hsqne : σ i ^ 2 ≠ σ j ^ 2 := fun h ↦ hij ((sq_eq_sq₀ (hpos i).le (hpos j).le).mp h)
      have hlogne : Real.log (σ i ^ 2) ≠ Real.log (σ j ^ 2) := fun h ↦
        hsqne ((Real.log_injOn_pos (sq_pos_of_pos (hpos i)) (sq_pos_of_pos (hpos j))) h)
      have hlim_denom : Tendsto (fun N : ℕ ↦
          (N : ℝ) * ((σ i ^ 2) ^ ((1 : ℝ) / N) - (σ j ^ 2) ^ ((1 : ℝ) / N)))
          atTop (𝓝 (Real.log (σ i ^ 2) - Real.log (σ j ^ 2))) := by
        have hderiv : ∀ a : ℝ, 0 < a →
            Tendsto (fun N : ℕ ↦ (N : ℝ) * (a ^ ((1 : ℝ) / N) - 1)) atTop (𝓝 (Real.log a)) := by
          intro a ha
          have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Real.log a)) (Real.log a) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log a)).exp
          have hslope := hd.tendsto_slope_zero_right
          have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
              (Filter.eventually_of_mem (Filter.eventually_ge_atTop 1) fun N hN ↦
                inv_pos.mpr (Nat.cast_pos.mpr hN))
          refine (hslope.comp hinv).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with N _
          simp only [Function.comp_apply, Real.rpow_def_of_pos ha, smul_eq_mul, inv_inv,
            zero_add, zero_mul, Real.exp_zero, one_div]
          rw [mul_comm ((N : ℝ)⁻¹) (Real.log a)]
        have hi := hderiv (σ i ^ 2) (sq_pos_of_pos (hpos i))
        have hj := hderiv (σ j ^ 2) (sq_pos_of_pos (hpos j))
        convert hi.sub hj using 1
        ext N
        ring
      have hquot : Tendsto (fun N : ℕ ↦
          (σ i ^ 2 - σ j ^ 2) /
            ((N : ℝ) * ((σ i ^ 2) ^ ((1 : ℝ) / N) - (σ j ^ 2) ^ ((1 : ℝ) / N))))
          atTop (𝓝 ((σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2)))) :=
        tendsto_const_nhds.div hlim_denom (sub_ne_zero.mpr hlogne)
      have hpos_lim : 0 < (σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2)) := by
        rcases lt_or_gt_of_ne hsqne with hlt | hgt
        · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt)
            (sub_neg.mpr (Real.log_lt_log (sq_pos_of_pos (hpos i)) hlt))
        · exact div_pos (sub_pos.mpr hgt)
            (sub_pos.mpr (Real.log_lt_log (sq_pos_of_pos (hpos j)) hgt))
      have hlog_lim := (Real.continuousAt_log hpos_lim.ne').tendsto.comp hquot
      refine hlog_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      set a := σ i ^ ((1 : ℝ) / N)
      set b := σ j ^ ((1 : ℝ) / N)
      have ha2 : a ^ 2 = (σ i ^ 2) ^ ((1 : ℝ) / N) := by
        dsimp only [a]
        rw [← Real.rpow_natCast (σ i) 2, ← Real.rpow_mul (hpos i).le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hpos i).le]
        congr 1; ring
      have hb2 : b ^ 2 = (σ j ^ 2) ^ ((1 : ℝ) / N) := by
        dsimp only [b]
        rw [← Real.rpow_natCast (σ j) 2, ← Real.rpow_mul (hpos j).le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hpos j).le]
        congr 1; ring
      have ha2N : a ^ (2 * N) = σ i ^ 2 := by
        dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le]
        have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
          push_cast; field_simp [hN0]
        rw [hexp, Real.rpow_natCast]
      have hb2N : b ^ (2 * N) = σ j ^ 2 := by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le]
        have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
          push_cast; field_simp [hN0]
        rw [hexp, Real.rpow_natCast]
      have hab2 : a ^ 2 ≠ b ^ 2 := by
        rw [ha2, hb2]
        intro heq
        exact hsqne ((Real.rpow_left_inj (sq_pos_of_pos (hpos i)).le
          (sq_pos_of_pos (hpos j)).le (one_div_ne_zero hN0)).mp heq)
      have hphi_pos : 0 < phiN N a b :=
        phiN_pos hN (Real.rpow_pos_of_pos (hpos i) _) (Real.rpow_pos_of_pos (hpos j) _)
      dsimp [Function.comp]
      rw [← Real.log_div hphi_pos.ne' hNpos.ne', phiN_eq_div N hab2, ha2, hb2, ha2N, hb2N,
        div_div, mul_comm _ (N : ℝ)]
  have hsum := tendsto_sum_finset Finset.univ fun i _ ↦
    tendsto_sum_finset (Finset.Ioi i) fun j hj ↦ hpair i j hj
  have hmul := tendsto_const_nhds.mul hsum (a := (1 / 2 : ℝ))
  rw [← dlnEntropyInfChamber_def] at hmul
  refine hmul.congr fun N ↦ ?_
  rw [dlnEntropyChamber_def, add_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _

/-- Infinite-depth pairwise gradient kernel
`r_∞(a, b) = a / (a^2 - b^2) - a⁻¹ / (log(a^2) - log(b^2))` (`a ≠ b`), extended by `(2 a)⁻¹`
on `a = b`. -/
noncomputable def rInf (a b : ℝ) : ℝ :=
  if a = b then (2 * a)⁻¹
  else a / (a ^ 2 - b ^ 2) - a⁻¹ / (Real.log (a ^ 2) - Real.log (b ^ 2))

/-- Definitional expansion of `rInf`. -/
theorem rInf_def (a b : ℝ) :
    rInf a b =
      if a = b then (2 * a)⁻¹
      else a / (a ^ 2 - b ^ 2) - a⁻¹ / (Real.log (a ^ 2) - Real.log (b ^ 2)) := by rfl

/-- Off-diagonal formula for `rInf`. -/
theorem rInf_of_ne {a b : ℝ} (hab : a ≠ b) :
    rInf a b = a / (a ^ 2 - b ^ 2) - a⁻¹ / (Real.log (a ^ 2) - Real.log (b ^ 2)) := by
  simp [rInf_def, hab]

@[simp]
theorem rInf_self (a : ℝ) : rInf a a = (2 * a)⁻¹ := by
  simp [rInf_def]

private noncomputable def numExpKernel (u : ℝ) : ℝ :=
  if u = 0 then (1 / 2 : ℝ) else (Real.exp u - 1 - u) / u ^ 2

private noncomputable def denExpKernel (u : ℝ) : ℝ :=
  if u = 0 then 1 else (Real.exp u - 1) / u

private lemma continuousAt_numExpKernel_zero : ContinuousAt numExpKernel 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu
  rw [Real.dist_eq]
  by_cases hu0 : u = 0
  · subst hu0
    simpa [numExpKernel] using hε
  · have hu1 : |u| ≤ 1 := le_of_lt (lt_of_lt_of_le hu (min_le_left _ _))
    have hbd := Real.exp_bound hu1 (by decide : 0 < 3)
    have hsum : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hbd
    have hcoeff : |u| ^ 3 * ((3 + 1 : ℕ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) ≤ |u| ^ 3 := by
      have hfac : ((3 + 1 : ℕ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) ≤ 1 := by
        norm_num [Nat.factorial]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg u) 3) hfac
    have hbd' : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := hbd.trans hcoeff
    have h0 : numExpKernel 0 = 1 / 2 := by simp [numExpKernel]
    have hrew : numExpKernel u - 1 / 2 = (Real.exp u - (1 + u + u ^ 2 / 2)) / u ^ 2 := by
      simp only [numExpKernel, hu0, ↓reduceIte]
      field_simp [hu0]
      ring
    rw [h0, hrew, abs_div, abs_sq]
    have hdiv : |Real.exp u - (1 + u + u ^ 2 / 2)| / u ^ 2 ≤ |u| := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hu0)]
      calc
        |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := hbd'
        _ = |u| * u ^ 2 := by rw [pow_succ', sq_abs]
    exact lt_of_le_of_lt hdiv (lt_of_lt_of_le hu (min_le_right _ _))

private lemma continuousAt_denExpKernel_zero : ContinuousAt denExpKernel 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu
  rw [Real.dist_eq]
  by_cases hu0 : u = 0
  · subst hu0
    simpa [denExpKernel] using hε
  · have hu1 : |u| ≤ 1 := le_of_lt (lt_of_lt_of_le hu (min_le_left _ _))
    have hbd := Real.abs_exp_sub_one_sub_id_le hu1
    have h0 : denExpKernel 0 = 1 := by simp [denExpKernel]
    have hrew : denExpKernel u - 1 = (Real.exp u - 1 - u) / u := by
      simp only [denExpKernel, hu0, ↓reduceIte]
      field_simp [hu0]
    have hu_pos : 0 < |u| := abs_pos.mpr hu0
    rw [h0, hrew, abs_div]
    have hdiv : |Real.exp u - 1 - u| / |u| ≤ |u| := by
      rw [div_le_iff₀ hu_pos]
      simpa [sq, sq_abs] using hbd
    exact lt_of_le_of_lt hdiv (lt_of_lt_of_le hu (min_le_right _ _))

/-- Diagonal limit `r_∞(s, b) → (2 s)⁻¹` as `b → s > 0`. -/
theorem tendsto_rInf_diag {s : ℝ} (hs : 0 < s) :
    Tendsto (fun b : ℝ ↦ rInf s b) (𝓝 s) (𝓝 ((2 * s)⁻¹)) := by
  set u : ℝ → ℝ := fun b ↦ Real.log (b ^ 2) - Real.log (s ^ 2)
  have hu_tendsto : Tendsto u (𝓝 s) (𝓝 0) := by
    have hsq : Tendsto (fun b : ℝ ↦ b ^ 2) (𝓝 s) (𝓝 (s ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto
    have hlog : Tendsto (fun b : ℝ ↦ Real.log (b ^ 2)) (𝓝 s) (𝓝 (Real.log (s ^ 2))) :=
      (Real.continuousAt_log (sq_pos_of_pos hs).ne').tendsto.comp hsq
    have hsub := hlog.sub (tendsto_const_nhds (x := Real.log (s ^ 2)))
    simpa only [u, Function.comp_def, sub_self] using hsub
  have hker_cont : ContinuousAt (fun t : ℝ ↦ s⁻¹ * (numExpKernel t / denExpKernel t)) 0 :=
    continuousAt_const.mul
      (continuousAt_numExpKernel_zero.div continuousAt_denExpKernel_zero
        (by simp [denExpKernel]))
  have hcomp : Tendsto (fun b : ℝ ↦ s⁻¹ * (numExpKernel (u b) / denExpKernel (u b)))
      (𝓝 s) (𝓝 ((2 * s)⁻¹)) := by
    have ht := hker_cont.tendsto.comp hu_tendsto
    have hval : s⁻¹ * (numExpKernel 0 / denExpKernel 0) = (2 * s)⁻¹ := by
      simp only [numExpKernel, denExpKernel, ↓reduceIte]
      field_simp [hs.ne']
    rwa [hval] at ht
  refine hcomp.congr' ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with b hb
  by_cases hbs : b = s
  · subst hbs
    simp only [u, sub_self, numExpKernel, denExpKernel, ↓reduceIte, rInf_self]
    field_simp [hs.ne']
  · have hsb : s ≠ b := Ne.symm hbs
    have hsqne : b ^ 2 ≠ s ^ 2 := fun h ↦ hbs ((sq_eq_sq₀ hb.le hs.le).mp h)
    have hub_ne : u b ≠ 0 := by
      dsimp only [u]
      exact sub_ne_zero.mpr fun h ↦
        hsqne ((Real.log_injOn_pos (sq_pos_of_pos hb) (sq_pos_of_pos hs)) h)
    have hexp_u : Real.exp (u b) = b ^ 2 / s ^ 2 := by
      dsimp only [u]
      rw [Real.exp_sub, Real.exp_log (sq_pos_of_pos hb), Real.exp_log (sq_pos_of_pos hs)]
    have hsub_sq : s ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hsqne.symm
    have hlog_sub : Real.log (s ^ 2) - Real.log (b ^ 2) = -u b := by
      dsimp only [u]
      ring
    simp only [numExpKernel, denExpKernel, hub_ne, ↓reduceIte]
    rw [rInf_of_ne hsb, hlog_sub, hexp_u]
    have hs_ne : s ≠ 0 := hs.ne'
    have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    field_simp [hs_ne, hs2_ne, hub_ne, hsub_sq]
    ring

/-- Fréchet derivative of `dlnEntropyInfChamber d` at any `σ` with distinct strictly positive
coordinates (`∀ i, 0 < σ i` and `∀ i ≠ j, σ i ≠ σ j`). -/
theorem hasFDerivAt_dlnEntropyInfChamber_of_distinct {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → σ i ≠ σ j) :
    HasFDerivAt (dlnEntropyInfChamber d)
      (∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
  have hsq : ∀ i : Fin d,
      HasFDerivAt (fun τ : Fin d → ℝ ↦ τ i ^ 2)
        ((2 * σ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
    intro i
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * σ i) (σ i) := by
      simpa using hasDerivAt_pow 2 (σ i)
    simpa [Function.comp_def] using
      hd.comp_hasFDerivAt σ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
  have hlogsq : ∀ i : Fin d,
      HasFDerivAt (fun τ : Fin d → ℝ ↦ Real.log (τ i ^ 2))
        ((2 / σ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
    intro i
    have h1 : HasFDerivAt (fun τ : Fin d → ℝ ↦ Real.log (τ i ^ 2)) _ σ :=
      ((Real.hasDerivAt_log (sq_pos_of_pos (hpos i)).ne').comp_hasFDerivAt σ
        (hsq i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert h1 using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hi : σ i ≠ 0 := (hpos i).ne'
    field_simp [hi]
  have hpair : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
      HasFDerivAt (fun τ : Fin d → ℝ ↦
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2))))
        ((2 * rInf (σ i) (σ j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i +
         (2 * rInf (σ j) (σ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
        σ := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    have hne : σ i ≠ σ j := hdist i j hij
    have hsqne : σ i ^ 2 ≠ σ j ^ 2 := fun h ↦ hne ((sq_eq_sq₀ (hpos i).le (hpos j).le).mp h)
    have hA_ne : σ i ^ 2 - σ j ^ 2 ≠ 0 := sub_ne_zero.mpr hsqne
    have hB_ne : Real.log (σ i ^ 2) - Real.log (σ j ^ 2) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hsqne ((Real.log_injOn_pos (sq_pos_of_pos (hpos i)) (sq_pos_of_pos (hpos j))) h)
    have hquot_pos : 0 < (σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2)) := by
      rcases lt_or_gt_of_ne hsqne with hlt | hgt
      · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt)
          (sub_neg.mpr (Real.log_lt_log (sq_pos_of_pos (hpos i)) hlt))
      · exact div_pos (sub_pos.mpr hgt)
          (sub_pos.mpr (Real.log_lt_log (sq_pos_of_pos (hpos j)) hgt))
    have hdA := (hsq i).sub (hsq j)
    have hdB := (hlogsq i).sub (hlogsq j)
    have hdB_inv := (hasDerivAt_inv hB_ne).comp_hasFDerivAt σ hdB
    have hdQ : HasFDerivAt (fun τ : Fin d → ℝ ↦
        (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2))) _ σ :=
      (hdA.mul hdB_inv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
    have hdlog := (Real.hasDerivAt_log hquot_pos.ne').comp_hasFDerivAt σ hdQ
    have hnhd : {τ : Fin d → ℝ | τ i ≠ τ j} ∈ 𝓝 σ :=
      (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds hne
    have hdlog_ite : HasFDerivAt (fun τ : Fin d → ℝ ↦
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2)))) _ σ :=
      hdlog.congr_of_eventuallyEq (Filter.eventually_of_mem hnhd fun τ hτ ↦ by
        have hτ' : τ i ≠ τ j := hτ
        simp only [Function.comp_apply, hτ', ↓reduceIte])
    convert hdlog_ite using 1
    ext v
    simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
    rw [rInf_of_ne hne, rInf_of_ne hne.symm]
    have hi : σ i ≠ 0 := (hpos i).ne'
    have hj0 : σ j ≠ 0 := (hpos j).ne'
    have hA_ne' : σ j ^ 2 - σ i ^ 2 ≠ 0 := sub_ne_zero.mpr hsqne.symm
    have hB_ne' : Real.log (σ j ^ 2) - Real.log (σ i ^ 2) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hsqne.symm ((Real.log_injOn_pos (sq_pos_of_pos (hpos j)) (sq_pos_of_pos (hpos i))) h)
    field_simp [hi, hj0, hA_ne, hB_ne, hA_ne', hB_ne']
    ring
  have hsum := hasFDerivAt_sum_finset Finset.univ fun i _ ↦
    hasFDerivAt_sum_finset (Finset.Ioi i) fun j hj ↦ hpair i j hj
  have hfull := (hsum.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (dlnEntropyInfChamber_def d τ))
  convert hfull using 1
  ext v
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [sum_Ioi_pair_eq_sum_erase (fun a b ↦ 2 * rInf (σ a) (σ b)) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- Partial derivative formula `∂_{σ_i} S_∞(σ) = ∑_{k ≠ i} r_∞(σ_i, σ_k)` on distinct positive
singular values. -/
theorem partial_dlnEntropyInfChamber_of_distinct {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → σ i ≠ σ j) (i : Fin d) :
    fderiv ℝ (dlnEntropyInfChamber d) σ (Pi.single i 1) =
      ∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k) := by
  rw [(hasFDerivAt_dlnEntropyInfChamber_of_distinct hpos hdist).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Real-analytic infinite-depth pair kernel `K_∞(t) = sinh(t) / t` (`K_∞(0) = 1`), defined via
`dslope Real.sinh 0`. -/
noncomputable def KInf (t : ℝ) : ℝ :=
  dslope Real.sinh 0 t

/-- Definitional expansion of `KInf`. -/
theorem KInf_def (t : ℝ) : KInf t = dslope Real.sinh 0 t := by rfl

/-- Diagonal value `K_∞(0) = 1`. -/
@[simp]
theorem KInf_zero : KInf 0 = 1 := by
  rw [KInf_def, dslope_same, Real.deriv_sinh, Real.cosh_zero]

/-- Off-diagonal formula `K_∞(t) = sinh(t) / t` (`t ≠ 0`). -/
theorem KInf_of_ne {t : ℝ} (ht : t ≠ 0) : KInf t = Real.sinh t / t := by
  rw [KInf_def, dslope_of_ne _ ht, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]

/-- Evenness `K_∞(-t) = K_∞(t)`. -/
theorem KInf_neg (t : ℝ) : KInf (-t) = KInf t := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [KInf_of_ne (neg_ne_zero.mpr ht), KInf_of_ne ht, Real.sinh_neg]; ring

/-- Strict positivity `0 < K_∞(t)` for all `t : ℝ`. -/
theorem KInf_pos (t : ℝ) : 0 < KInf t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [← KInf_neg t, KInf_of_ne (neg_pos.mpr ht).ne']
    have hsinh : 0 < Real.sinh (-t) := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-(-t)) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact div_pos hsinh (neg_pos.mpr ht)
  · simp
  · rw [KInf_of_ne ht.ne']
    have hsinh : 0 < Real.sinh t := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact div_pos hsinh ht

/-- Real-analyticity of `KInf` on all of `ℝ`. -/
theorem analyticOnNhd_KInf : AnalyticOnNhd ℝ KInf Set.univ :=
  (Real.analyticOnNhd_sinh).dslope 0

/-- Real-analyticity of `KInf` at every point `t : ℝ`. -/
theorem analyticAt_KInf (t : ℝ) : AnalyticAt ℝ KInf t :=
  analyticOnNhd_KInf t (Set.mem_univ t)

/-- Derivative symmetry `deriv KInf (-t) = -deriv KInf t`. -/
theorem deriv_KInf_neg (t : ℝ) : deriv KInf (-t) = -deriv KInf t := by
  have hd : HasDerivAt (fun u : ℝ ↦ KInf (-u)) (-deriv KInf (-t)) t := by
    have h := (analyticAt_KInf (-t)).differentiableAt.hasDerivAt.comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h
  have heq : (fun u : ℝ ↦ KInf (-u)) = KInf := funext KInf_neg
  rw [heq] at hd
  linarith [hd.unique (analyticAt_KInf t).differentiableAt.hasDerivAt]

/-- Vanishing diagonal derivative `deriv KInf 0 = 0`. -/
@[simp]
theorem deriv_KInf_zero : deriv KInf 0 = 0 := by
  have h := deriv_KInf_neg 0
  rw [neg_zero] at h
  linarith

/-- Smooth multiplicative representation of the infinite-depth entropy pair argument
`(a^2 - b^2) / (log(a^2) - log(b^2)) = a * b * KInf (log (a / b))` for all `a, b > 0`. -/
theorem mul_mul_KInf_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * KInf (Real.log (a / b)) =
      if a = b then a ^ 2 else (a ^ 2 - b ^ 2) / (Real.log (a ^ 2) - Real.log (b ^ 2)) := by
  by_cases hab : a = b
  · subst hab
    simp [div_self ha.ne', Real.log_one, KInf_zero, sq]
  · simp only [hab, ↓reduceIte]
    set t := Real.log (a / b) with ht_def
    have ht : t ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos ha hb)
      rw [← ht_def, h0, Real.exp_zero] at heq
      exact hab ((div_eq_one_iff_eq hb.ne').mp heq.symm)
    have hexp_t : Real.exp t = a / b := Real.exp_log (div_pos ha hb)
    have hexp_neg : Real.exp (-t) = b / a := by rw [Real.exp_neg, hexp_t, inv_div]
    have hlog_sq : Real.log (a ^ 2) - Real.log (b ^ 2) = 2 * t := by
      rw [Real.log_pow, Real.log_pow, ht_def, Real.log_div ha.ne' hb.ne']; push_cast; ring
    rw [KInf_of_ne ht, Real.sinh_eq, hexp_t, hexp_neg, hlog_sq]
    field_simp [ha.ne', hb.ne', ht]

/-- Real-analyticity of `dlnEntropyInfChamber d` at every strictly positive `σ : Fin d → ℝ`
(extending across repeated singular values). -/
theorem analyticAt_dlnEntropyInfChamber {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    AnalyticAt ℝ (dlnEntropyInfChamber d) σ := by
  have hpair : ∀ i j : Fin d,
      AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2)))) σ := by
    intro i j
    have hpi : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ τ i) σ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).analyticAt σ
    have hpj : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ τ j) σ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).analyticAt σ
    have hdiv : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ τ i / τ j) σ := hpi.div hpj (hpos j).ne'
    have hlog_div : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ Real.log (τ i / τ j)) σ :=
      AnalyticAt.comp_of_eq (analyticAt_log (div_pos (hpos i) (hpos j))) hdiv rfl
    have hK : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦ KInf (Real.log (τ i / τ j))) σ :=
      AnalyticAt.comp_of_eq (analyticAt_KInf _) hlog_div rfl
    have harg : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
        τ i * τ j * KInf (Real.log (τ i / τ j))) σ :=
      (hpi.mul hpj).mul hK
    have harg_pos : 0 < σ i * σ j * KInf (Real.log (σ i / σ j)) :=
      mul_pos (mul_pos (hpos i) (hpos j)) (KInf_pos _)
    have hlog_arg : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
        Real.log (τ i * τ j * KInf (Real.log (τ i / τ j)))) σ :=
      AnalyticAt.comp_of_eq (analyticAt_log harg_pos) harg rfl
    have hi_open : IsOpen {τ : Fin d → ℝ | 0 < τ i} :=
      isOpen_lt continuous_const (continuous_apply i)
    have hj_open : IsOpen {τ : Fin d → ℝ | 0 < τ j} :=
      isOpen_lt continuous_const (continuous_apply j)
    have hnhd : {τ : Fin d → ℝ | 0 < τ i ∧ 0 < τ j} ∈ 𝓝 σ :=
      (hi_open.inter hj_open).mem_nhds ⟨hpos i, hpos j⟩
    exact hlog_arg.congr (Filter.eventually_of_mem hnhd fun τ hτ ↦ by
      dsimp only; rw [mul_mul_KInf_log_div hτ.1 hτ.2])
  have hsum : AnalyticAt ℝ (fun τ : Fin d → ℝ ↦
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2)))) σ :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ hpair i j
  have hfn : dlnEntropyInfChamber d = fun τ : Fin d → ℝ ↦
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2))) :=
    funext fun τ ↦ dlnEntropyInfChamber_def d τ
  rw [hfn]
  exact analyticAt_const.mul hsum

/-- `dlnEntropyInfChamber d` is real-analytic on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}` in the open
neighborhood sense (`AnalyticOnNhd`). -/
theorem analyticOnNhd_dlnEntropyInfChamber (d : ℕ) :
    AnalyticOnNhd ℝ (dlnEntropyInfChamber d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} :=
  fun _ hσ ↦ analyticAt_dlnEntropyInfChamber hσ

/-- Real-analyticity of `dlnEntropyInfChamber d` on the open positive orthant
`{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem analyticOn_dlnEntropyInfChamber (d : ℕ) :
    AnalyticOn ℝ (dlnEntropyInfChamber d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} :=
  (analyticOnNhd_dlnEntropyInfChamber d).analyticOn

/-- Real-analyticity of `dlnEntropyInfChamber d` on the closed singular-value chamber
`svChamber d`, extending analytically across repeated singular values. -/
theorem analyticOn_dlnEntropyInfChamber_svChamber (d : ℕ) :
    AnalyticOn ℝ (dlnEntropyInfChamber d) (svChamber d) :=
  (analyticOn_dlnEntropyInfChamber d).mono fun _ h ↦ (mem_svChamber_iff.mp h).2

/-- Smoothness (`C^∞`) of `dlnEntropyInfChamber d` on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem contDiffOn_dlnEntropyInfChamber (d : ℕ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (dlnEntropyInfChamber d) {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
  have hopen : IsOpen {σ : Fin d → ℝ | ∀ i, 0 < σ i} := by
    have heq : {σ : Fin d → ℝ | ∀ i, 0 < σ i} = ⋂ i : Fin d, {σ : Fin d → ℝ | 0 < σ i} := by
      ext σ; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  exact (analyticOnNhd_dlnEntropyInfChamber d).contDiffOn hopen.uniqueDiffOn

/-- Smooth representation of `rInf` on `(0, ∞) × (0, ∞)` via the real-analytic kernel `KInf`. -/
theorem rInf_eq_KInf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rInf a b = (2 * a)⁻¹ * (1 + deriv KInf (Real.log (a / b)) / KInf (Real.log (a / b))) := by
  by_cases hab : a = b
  · subst hab
    simp [rInf_self, div_self ha.ne', Real.log_one, deriv_KInf_zero, KInf_zero]
  · set t := Real.log (a / b) with ht_def
    have ht : t ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos ha hb)
      rw [← ht_def, h0, Real.exp_zero] at heq
      exact hab ((div_eq_one_iff_eq hb.ne').mp heq.symm)
    have hderiv_quo : HasDerivAt (fun u : ℝ ↦ Real.sinh u / u)
        ((t * Real.cosh t - Real.sinh t) / t ^ 2) t := by
      have hd := (Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id t) ht
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
    have hev : KInf =ᶠ[𝓝 t] fun u : ℝ ↦ Real.sinh u / u :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun _ hu ↦ KInf_of_ne hu
    have hderiv_K : deriv KInf t = (t * Real.cosh t - Real.sinh t) / t ^ 2 := by
      rw [hev.deriv_eq, hderiv_quo.deriv]
    have hexp_t : Real.exp t = a / b := Real.exp_log (div_pos ha hb)
    have hexp_neg : Real.exp (-t) = b / a := by rw [Real.exp_neg, hexp_t, inv_div]
    have hsinh : Real.sinh t = (a / b - b / a) / 2 := by rw [Real.sinh_eq, hexp_t, hexp_neg]
    have hcosh : Real.cosh t = (a / b + b / a) / 2 := by rw [Real.cosh_eq, hexp_t, hexp_neg]
    have hlog_sq : Real.log (a ^ 2) - Real.log (b ^ 2) = 2 * t := by
      rw [Real.log_pow, Real.log_pow, ht_def, Real.log_div ha.ne' hb.ne']; push_cast; ring
    have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
      hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    rw [rInf_of_ne hab, KInf_of_ne ht, hderiv_K, hlog_sq, hcosh, hsinh]
    have h2ab : a / b - b / a ≠ 0 := by
      have heq : a / b - b / a = (a ^ 2 - b ^ 2) / (a * b) := by
        field_simp [ha.ne', hb.ne']
      rw [heq]
      exact div_ne_zero ha2b2 (mul_pos ha hb).ne'
    field_simp [ha.ne', hb.ne', ht, ha2b2, h2ab]
    ring

/-- Real-analyticity of `(a, b) ↦ rInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem analyticOnNhd_rInf :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ rInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  intro ⟨a, b⟩ ⟨ha, hb⟩
  have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) (a, b) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (a, b)
  have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) (a, b) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (a, b)
  have hdiv : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1 / p.2) (a, b) := h1.div h2 hb.ne'
  have hlog : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.log (p.1 / p.2)) (a, b) :=
    AnalyticAt.comp_of_eq (analyticAt_log (div_pos ha hb)) hdiv rfl
  have hK : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ KInf (Real.log (p.1 / p.2))) (a, b) :=
    AnalyticAt.comp_of_eq (analyticAt_KInf _) hlog rfl
  have hdK : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ deriv KInf (Real.log (p.1 / p.2))) (a, b) :=
    AnalyticAt.comp_of_eq (analyticOnNhd_KInf.deriv _ (Set.mem_univ _)) hlog rfl
  have hden : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ 2 * p.1) (a, b) := analyticAt_const.mul h1
  have hexpr : AnalyticAt ℝ (fun p : ℝ × ℝ ↦
      (2 * p.1)⁻¹ * (1 + deriv KInf (Real.log (p.1 / p.2)) / KInf (Real.log (p.1 / p.2))))
      (a, b) :=
    (hden.inv (mul_ne_zero two_ne_zero ha.ne')).mul
      (analyticAt_const.add (hdK.div hK (KInf_pos _).ne'))
  have hnhd : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 (a, b) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha, hb⟩
  exact hexpr.congr (Filter.eventually_of_mem hnhd fun p hp ↦ (rInf_eq_KInf hp.1 hp.2).symm)

/-- Smoothness (`C^∞`) of `(a, b) ↦ rInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_rInf {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ rInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  analyticOnNhd_rInf.contDiffOn (isOpen_Ioi.prod isOpen_Ioi).uniqueDiffOn

/-- Continuity of `(a, b) ↦ rInf a b` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_rInf :
    ContinuousOn (fun p : ℝ × ℝ ↦ rInf p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  (contDiffOn_rInf (k := 0)).continuousOn

/-- Unrestricted Fréchet derivative of `dlnEntropyInfChamber d` at any `σ` with `∀ i, 0 < σ i`
(valid across both distinct and repeated singular values). -/
theorem hasFDerivAt_dlnEntropyInfChamber {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    HasFDerivAt (dlnEntropyInfChamber d)
      (∑ i : Fin d, (∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
  have hpair : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
      HasFDerivAt (fun τ : Fin d → ℝ ↦
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2))))
        ((2 * rInf (σ i) (σ j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i +
         (2 * rInf (σ j) (σ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
        σ := by
    intro i j _
    let pi := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
    have hpi : HasFDerivAt (fun τ : Fin d → ℝ ↦ τ i) pi σ := pi.hasFDerivAt
    have hpj : HasFDerivAt (fun τ : Fin d → ℝ ↦ τ j) pj σ := pj.hasFDerivAt
    have hd_div : HasFDerivAt (fun τ : Fin d → ℝ ↦ τ i / τ j)
        ((σ j)⁻¹ • pi - (σ i / σ j ^ 2) • pj) σ := by
      have hd := (hpi.mul ((hasDerivAt_inv (hpos j).ne').comp_hasFDerivAt σ hpj))
      have hd' : HasFDerivAt (fun τ : Fin d → ℝ ↦ τ i / τ j) _ σ :=
        hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
      refine hd'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
      field_simp [(hpos j).ne']
      ring
    have hd_log : HasFDerivAt (fun τ : Fin d → ℝ ↦ Real.log (τ i / τ j))
        ((σ i)⁻¹ • pi - (σ j)⁻¹ • pj) σ := by
      have hd :=
        ((Real.hasDerivAt_log (div_pos (hpos i) (hpos j)).ne').comp_hasFDerivAt σ
          hd_div).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [sub_apply, smul_apply, smul_eq_mul]
      field_simp [(hpos i).ne', (hpos j).ne']
    set t := Real.log (σ i / σ j) with ht_def
    have hd_K : HasFDerivAt (fun τ : Fin d → ℝ ↦ KInf (Real.log (τ i / τ j)))
        (deriv KInf t • ((σ i)⁻¹ • pi - (σ j)⁻¹ • pj)) σ :=
      ((analyticAt_KInf t).differentiableAt.hasDerivAt.comp_hasFDerivAt σ
        hd_log).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd_prod : HasFDerivAt (fun τ : Fin d → ℝ ↦ τ i * τ j * KInf (Real.log (τ i / τ j)))
        ((σ j * KInf t + σ j * deriv KInf t) • pi +
         (σ i * KInf t - σ i * deriv KInf t) • pj) σ := by
      have hd := ((hpi.mul hpj).mul hd_K).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.mul_apply, ← ht_def]
      field_simp [(hpos i).ne', (hpos j).ne']
      ring
    have harg_pos : 0 < σ i * σ j * KInf t := mul_pos (mul_pos (hpos i) (hpos j)) (KInf_pos t)
    have hd_log_arg :
        HasFDerivAt (fun τ : Fin d → ℝ ↦ Real.log (τ i * τ j * KInf (Real.log (τ i / τ j))))
          _ σ :=
      ((Real.hasDerivAt_log harg_pos.ne').comp_hasFDerivAt σ hd_prod).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hi_open : IsOpen {τ : Fin d → ℝ | 0 < τ i} :=
      isOpen_lt continuous_const (continuous_apply i)
    have hj_open : IsOpen {τ : Fin d → ℝ | 0 < τ j} :=
      isOpen_lt continuous_const (continuous_apply j)
    have hnhd : {τ : Fin d → ℝ | 0 < τ i ∧ 0 < τ j} ∈ 𝓝 σ :=
      (hi_open.inter hj_open).mem_nhds ⟨hpos i, hpos j⟩
    have hd_ite : HasFDerivAt (fun τ : Fin d → ℝ ↦
        Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2)))) _ σ :=
      hd_log_arg.congr_of_eventuallyEq (Filter.eventually_of_mem hnhd fun τ hτ ↦
        congrArg Real.log (mul_mul_KInf_log_div hτ.1 hτ.2).symm)
    refine hd_ite.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have ht_neg : Real.log (σ j / σ i) = -t := by rw [ht_def, ← Real.log_inv, inv_div]
    rw [rInf_eq_KInf (hpos i) (hpos j), rInf_eq_KInf (hpos j) (hpos i), ht_neg, deriv_KInf_neg,
      KInf_neg, ← ht_def]
    simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [(hpos i).ne', (hpos j).ne', (KInf_pos t).ne']
    ring
  have hsum := hasFDerivAt_sum_finset Finset.univ fun i _ ↦
    hasFDerivAt_sum_finset (Finset.Ioi i) fun j hj ↦ hpair i j hj
  have hfull := (hsum.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (dlnEntropyInfChamber_def d τ))
  convert hfull using 1
  ext v
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [sum_Ioi_pair_eq_sum_erase (fun a b ↦ 2 * rInf (σ a) (σ b)) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; ring

/-- Unrestricted partial derivative formula `∂_{σ_i} S_∞(σ) = ∑_{k ≠ i} r_∞(σ_i, σ_k)` for any
`σ` with strictly positive entries. -/
theorem partial_dlnEntropyInfChamber_eq {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    (i : Fin d) :
    fderiv ℝ (dlnEntropyInfChamber d) σ (Pi.single i 1) =
      ∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k) := by
  rw [(hasFDerivAt_dlnEntropyInfChamber hpos).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Isotropic gradient formula `∂_{σ_i} S_∞(vecDiag d s) = (d - 1) / (2 s)` for `1 ≤ d` and
`0 < s`. -/
theorem partial_dlnEntropyInfChamber_vecDiag {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (i : Fin d) :
    fderiv ℝ (dlnEntropyInfChamber d) (vecDiag d s) (Pi.single i 1) =
      ((d : ℝ) - 1) / (2 * s) := by
  rw [partial_dlnEntropyInfChamber_eq (fun _ ↦ by simpa using hs) i]
  simp only [vecDiag_apply, rInf_self, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  ring

end Papers.arxiv_2512_06137
