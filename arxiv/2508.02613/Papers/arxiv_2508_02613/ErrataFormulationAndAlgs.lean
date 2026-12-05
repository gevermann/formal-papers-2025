module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02613.JacobiAndGreenJacobi
public import Papers.arxiv_2508_02613.OneDFEMSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for 1D Quadrature, Algorithms 1–2, and Topology Optimization Errata

Formal verification of mathematical discrepancies and typographical errors #1–#5 in Ladecký et al.,
`arXiv:2508.02613` (`Ladecky_et_al_arxiv.tex`), proved on canonical carriers under standard Lean
axioms (spectral counterexamples #6–#7 live in `ErrataSpectralCounterexamples.lean`):

1. **1D diagonal quadrature typo** (`L1441-1452`): literal expression evaluates to
   `-2 * c(x_{i-1}^q) < 0` instead of `c(x_{i-1}^q) + c(x_i^q) > 0`.
2. **1D `(K_J)_{i-1,i}` denominator typo** (`L1501-1502`): literal expression repeats
   `c(x_{i-1}^q)` in both factors, differing from `oneDKJ` whenever `c(x_{i-1}^q) ≠ c(x_i^q)`.
3. **Taylor `T` sign reversal** (`L1511-1513` vs `\label{Tcc}` `L1535-1543`): literal `h^2`
   coefficient has opposite sign `-repairedT`, incurring `Ω(h^2)` error rather than `O(h^3)` on
   both linear and `1`-periodic smooth coefficients.
4. **Algorithm 1 & Jacobi extraction typos** (`L539-550` `\label{alg:green}`, `L594`): Step 2
   transforms zero-initialized `K̂_ref` (yielding singular `0` for all `d ≥ 1`), loop
   `{0,...,d}^d` has `(d+1)^d ≠ d^2`, and `L594` claims `N_N / (d 2^d)` entries per matvec
   instead of `N_N / 2^d`.
5. **Topology-optimization transpose & dimension typos** (`L987, L993`): `B W^T C B` and `-B W^T
C E_γ` are dimensionally mismatched
   (`mandelDim d * N_Q ≠ d * N_N`) for `d ≥ 2`, and even when square (`d = 1, N_Q = N_N = 2`)
   `B W^T C B` fails symmetry.
-/

public section

namespace Papers.arxiv_2508_02613

open Matrix
open scoped BigOperators MatrixOrder

/-! ### 1. 1D Quadrature, Off-Diagonal, and Taylor Sign Errata -/

section OneDErrata

/-- Literal intermediate quadrature formula for `K_{i, i}` printed at
`Ladecky_et_al_arxiv.tex:1441-1452`. -/
noncomputable def literalOneDMidpointDiag (c : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  let prv : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  (meshStep N) ^ 2 * c (quadPoint N prv.1) * hatDeriv N i prv * hatDeriv N prv prv +
    (meshStep N) ^ 2 * c (quadPoint N prv.1) * hatDeriv N i prv * hatDeriv N prv prv

/-- Definitional unfolding of `literalOneDMidpointDiag`. -/
theorem literalOneDMidpointDiag_def (c : ℝ → ℝ) (N : ℕ) (i : Fin N) :
    literalOneDMidpointDiag c N i =
      let prv : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
      (meshStep N) ^ 2 * c (quadPoint N prv.1) * hatDeriv N i prv * hatDeriv N prv prv +
        (meshStep N) ^ 2 * c (quadPoint N prv.1) * hatDeriv N i prv * hatDeriv N prv prv := by
  unfold literalOneDMidpointDiag; rfl

/-- The literal expression at `L1441-1452` evaluates to `-2 * c(x_{i-1}^q)`, strictly negative
and distinct from `oneDMidpointStiffness c N i i > 0` whenever `2 ≤ N` and `c > 0`. -/
theorem literalOneDMidpointDiag_ne_oneDMidpointStiffness {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) (i : Fin N) :
    literalOneDMidpointDiag c N i = -2 * c (quadPoint N ((i.1 + N - 1) % N)) ∧
    literalOneDMidpointDiag c N i < 0 ∧
    0 < oneDMidpointStiffness c N i i ∧
    literalOneDMidpointDiag c N i ≠ oneDMidpointStiffness c N i i := by
  let prv : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprv_succ : (prv.1 + 1) % N = i.1 := by
    dsimp [prv]
    rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hne : i ≠ prv := fun h ↦ by
    have h1 := hprv_succ
    rw [← h] at h1
    by_cases hlt : i.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [show i.1 + 1 = N by omega, Nat.mod_self] at h1; omega
  have hhat_ip : hatDeriv N i prv = (N : ℝ) := by
    simp [hatDeriv_apply, hne, hprv_succ]
  have hhat_pp : hatDeriv N prv prv = -(N : ℝ) := by simp [hatDeriv_apply]
  have hhN : (meshStep N) ^ 2 * (N : ℝ) * -(N : ℝ) = -1 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [meshStep_apply]; field_simp
  have heval : literalOneDMidpointDiag c N i = -2 * c (quadPoint N prv.1) := by
    rw [literalOneDMidpointDiag_def]
    dsimp only [prv]
    rw [hhat_ip, hhat_pp]
    calc (meshStep N) ^ 2 * c (quadPoint N ((i.1 + N - 1) % N)) * (N : ℝ) * -(N : ℝ) +
          (meshStep N) ^ 2 * c (quadPoint N ((i.1 + N - 1) % N)) * (N : ℝ) * -(N : ℝ)
        = 2 * c (quadPoint N ((i.1 + N - 1) % N)) *
            ((meshStep N) ^ 2 * (N : ℝ) * -(N : ℝ)) := by ring
      _ = -2 * c (quadPoint N ((i.1 + N - 1) % N)) := by rw [hhN]; ring
  have hstiff : oneDMidpointStiffness c N i i = c (quadPoint N prv.1) + c (quadPoint N i.1) := by
    rw [oneDMidpointStiffness_eq_periodicSymTridiag c hN, Matrix.periodicSymTridiag_apply_self]
  have hcp : 0 < c (quadPoint N prv.1) := hc prv
  have hci : 0 < c (quadPoint N i.1) := hc i
  refine ⟨heval, by linarith, by linarith, by linarith⟩

/-- Literal off-diagonal formula for `(K_J)_{i-1, i}` printed at
`Ladecky_et_al_arxiv.tex:1501-1502`, repeating `c(x_{i-1}^q)` in the second factor. -/
noncomputable def literalOneDKJOffDiag (c : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  let im2 := quadPoint N ((i.1 + N - 2) % N)
  let im1 := quadPoint N ((i.1 + N - 1) % N)
  (-2 * c im1) / Real.sqrt ((c im2 + c im1) * (c im1 + c im1))

/-- Definitional unfolding of `literalOneDKJOffDiag`. -/
theorem literalOneDKJOffDiag_def (c : ℝ → ℝ) (N : ℕ) (i : Fin N) :
    literalOneDKJOffDiag c N i =
      let im2 := quadPoint N ((i.1 + N - 2) % N)
      let im1 := quadPoint N ((i.1 + N - 1) % N)
      (-2 * c im1) / Real.sqrt ((c im2 + c im1) * (c im1 + c im1)) := by
  unfold literalOneDKJOffDiag; rfl

/-- For `N ≥ 3` and `c > 0`, the literal formula at `L1501-1502` differs from `oneDKJ` at
`((i - 1) mod N, i)` whenever `c(x_{i-1}^q) ≠ c(x_i^q)`. -/
theorem literalOneDKJOffDiag_ne_oneDKJ {c : ℝ → ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) {i : Fin N}
    (hne : c (quadPoint N ((i.1 + N - 1) % N)) ≠ c (quadPoint N i.1)) :
    literalOneDKJOffDiag c N i ≠
      oneDKJ c N ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ i := by
  let im1 : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have him1_succ : (im1.1 + 1) % N = i.1 := by
    dsimp [im1]
    rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have him1_pred : (im1.1 + N - 1) % N = (i.1 + N - 2) % N := by
    dsimp [im1]
    rw [show (i.1 + N - 1) % N + N - 1 = (i.1 + N - 1) % N + (N - 1) by omega, Nat.mod_add_mod,
      show i.1 + N - 1 + (N - 1) = (i.1 + N - 2) + N by omega, Nat.add_mod_right]
  have hkj : oneDKJ c N im1 i = oneDKJOffDiag c N im1 := by
    rw [oneDKJ_eq_periodicSymTridiag (by omega) hc]
    have hi : i = ⟨(im1.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext him1_succ.symm
    conv_lhs => rw [hi]
    exact Matrix.periodicSymTridiag_apply_succ_mod hN _ _ im1
  rw [hkj, literalOneDKJOffDiag_def, oneDKJOffDiag_apply, him1_pred, him1_succ]
  intro heq
  have hc1 : 0 < c (quadPoint N im1.1) := hc im1
  have hc2 : 0 < c (quadPoint N ((i.1 + N - 2) % N)) :=
    hc ⟨(i.1 + N - 2) % N, Nat.mod_lt _ (by omega)⟩
  have hci : 0 < c (quadPoint N i.1) := hc i
  let A := c (quadPoint N ((i.1 + N - 2) % N)) + c (quadPoint N im1.1)
  have hA : 0 < A := by dsimp [A]; linarith
  have hs1 : 0 < Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N im1.1))) :=
    Real.sqrt_pos.2 (by dsimp [A]; positivity)
  have hs2 : 0 < Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N i.1))) :=
    Real.sqrt_pos.2 (by dsimp [A]; positivity)
  have hnum : -(2 * c (quadPoint N im1.1)) ≠ 0 := by linarith
  have hsq_eq : Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N im1.1))) =
      Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N i.1))) := by
    have hinv := congrArg (· / -(2 * c (quadPoint N im1.1))) heq
    have h1 : (-2 * c (quadPoint N im1.1) /
        Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N im1.1)))) /
        -(2 * c (quadPoint N im1.1)) =
        (Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N im1.1))))⁻¹ := by
      field_simp [hnum, hs1.ne']
    have h2 : (-(2 * c (quadPoint N im1.1)) /
        Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N i.1)))) /
        -(2 * c (quadPoint N im1.1)) =
        (Real.sqrt (A * (c (quadPoint N im1.1) + c (quadPoint N i.1))))⁻¹ := by
      field_simp [hnum, hs2.ne']
    rw [h1, h2] at hinv
    exact inv_inj.mp hinv
  have hprod := congrArg (· ^ 2) hsq_eq
  rw [Real.sq_sqrt (by dsimp [A]; positivity), Real.sq_sqrt (by dsimp [A]; positivity)] at hprod
  have hc_eq := mul_left_cancel₀ hA.ne' hprod
  exact hne (by dsimp [im1] at hc_eq; linarith)

/-- Concrete counterexample for `L1501-1502` on `c(x) = 1 + x`, `N = 3`, `i = 1`. -/
theorem literalOneDKJOffDiag_witness :
    literalOneDKJOffDiag (fun x ↦ 1 + x) 3 ⟨1, by omega⟩ ≠
      oneDKJ (fun x ↦ 1 + x) 3 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hc : ∀ q : Fin 3, 0 < (1 + quadPoint 3 q.1) := fun q ↦ by
    have := (quadPoint_mem_Ioo (by omega : 1 ≤ 3) q.2).1; linarith
  have hne : (1 + quadPoint 3 ((1 + 3 - 1) % 3)) ≠ 1 + quadPoint 3 1 := by
    rw [quadPoint_apply, quadPoint_apply]; norm_num
  exact @literalOneDKJOffDiag_ne_oneDKJ (fun x ↦ 1 + x) 3 (by omega : 3 ≤ 3) hc ⟨1, by omega⟩ hne

/-- Literal `h^2`-order coefficient printed at `Ladecky_et_al_arxiv.tex:1511-1513`, which has the
opposite sign from `repairedT`. -/
noncomputable def paperLiteralT (c : ℝ → ℝ) (N i : ℕ) (ξ ζ : ℝ) : ℝ :=
  ((deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 -
    iteratedDeriv 2 c ξ / c (quadPoint N i) -
    iteratedDeriv 2 c ζ / c (quadPoint N i)) / 8

/-- Definitional unfolding of `paperLiteralT`. -/
theorem paperLiteralT_def (c : ℝ → ℝ) (N i : ℕ) (ξ ζ : ℝ) :
    paperLiteralT c N i ξ ζ =
      ((deriv c (quadPoint N i) / c (quadPoint N i)) ^ 2 -
        iteratedDeriv 2 c ξ / c (quadPoint N i) -
        iteratedDeriv 2 c ζ / c (quadPoint N i)) / 8 := by
  unfold paperLiteralT; rfl

/-- The literal expression `paperLiteralT` is the exact negation of `repairedT`. -/
theorem paperLiteralT_eq_neg_repairedT (c : ℝ → ℝ) (N i : ℕ) (ξ ζ : ℝ) :
    paperLiteralT c N i ξ ζ = -repairedT c N i ξ ζ := by
  rw [paperLiteralT_def, repairedT_apply]; ring

/-- Sign-error refutation (`L1511-1513`) on `c(x) = 1 + x`: `paperLiteralT` misses the `O(h^3)`
Taylor bound by `Ω(h^2)` for any `C ≥ 0`. -/
theorem paperLiteralT_fails_cubic_error_linear (C : ℝ) :
    let c : ℝ → ℝ := fun x ↦ 1 + x
    ∃ N : ℕ, ∃ hN : 3 ≤ N, ∀ ξ ∈ Set.Ioo (quadPoint N 0) (quadPoint N 1),
      ∀ ζ ∈ Set.Ioo (quadPoint N 1) (quadPoint N 2),
        C * (meshStep N) ^ 3 <
          |oneDKJOffDiag c N ⟨1, by omega⟩ -
            (-1 + (meshStep N) ^ 2 * paperLiteralT c N 1 ξ ζ)| := by
  intro c
  have hcd : ContDiff ℝ 2 c := contDiff_const.add contDiff_id
  have hd : ∀ x : ℝ, deriv c x = 1 := fun x ↦ by
    have h : HasDerivAt c (0 + 1) x := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    linarith [h.deriv]
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 c x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 1 c = fun _ ↦ (1 : ℝ) from funext fun y ↦ by
      rw [iteratedDeriv_one, hd y]]
    simp
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ c x ∧ |deriv c x| ≤ 1 ∧ |iteratedDeriv 2 c x| ≤ 0 :=
    fun x hx ↦ ⟨by dsimp [c]; linarith [hx.1], by rw [hd x]; norm_num, by rw [hd2 x]; norm_num⟩
  let K : ℝ := offDiagCubicConst 1 1 0
  have hK : 0 ≤ K := offDiagCubicConst_nonneg zero_lt_one zero_le_one le_rfl
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (32 * (|C| + K) + 3)
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) < N := by have := abs_nonneg C; linarith
    exact_mod_cast this.le
  refine ⟨N, hN3, fun ξ hξ ζ hζ ↦ ?_⟩
  let i1 : Fin N := ⟨1, by omega⟩
  obtain ⟨ξ₀, _, ζ₀, _, _, hexp⟩ :=
    exists_repaired_taylor_expansion_oneDKJOffDiag zero_lt_one hcd.contDiffOn hb
      (le_rfl : 1 ≤ 1) (by omega : 1 + 1 < N)
  have hx1_Icc : quadPoint N 1 ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo (by omega) (by omega : 1 < N))
  have hc1_le : c (quadPoint N 1) ≤ 2 := by dsimp [c]; linarith [hx1_Icc.2]
  have hc1_ge : 1 ≤ c (quadPoint N 1) := by dsimp [c]; linarith [hx1_Icc.1]
  have hT_eq : repairedT c N 1 ξ ζ = repairedT c N 1 ξ₀ ζ₀ := by
    simp only [repairedT_apply, hd2, zero_div, add_zero]
  have hT_lb : 1 / 32 ≤ |repairedT c N 1 ξ₀ ζ₀| := by
    rw [repairedT_apply]
    simp only [hd2, zero_div, add_zero, hd]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hsq : 1 / 4 ≤ (1 / c (quadPoint N 1)) ^ 2 := by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    linarith
  have hhh : 0 < meshStep N := meshStep_pos (by omega)
  have h2T : (meshStep N) ^ 2 / 16 ≤ |2 * (meshStep N) ^ 2 * repairedT c N 1 ξ₀ ζ₀| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hhh)]
    nlinarith
  have htri : (meshStep N) ^ 2 / 16 - K * (meshStep N) ^ 3 ≤
      |oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * paperLiteralT c N 1 ξ ζ)| := by
    rw [paperLiteralT_eq_neg_repairedT, hT_eq]
    have hid : 2 * (meshStep N) ^ 2 * repairedT c N 1 ξ₀ ζ₀ =
        (oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * (-repairedT c N 1 ξ₀ ζ₀))) -
        (oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * repairedT c N 1 ξ₀ ζ₀)) := by
      ring
    have hle := abs_sub
      (oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * (-repairedT c N 1 ξ₀ ζ₀)))
      (oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * repairedT c N 1 ξ₀ ζ₀))
    rw [← hid] at hle
    change |oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * repairedT c N 1 ξ₀ ζ₀)| ≤
      K * (meshStep N) ^ 3 at hexp
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hstep_gt : (|C| + K) * (meshStep N) ^ 3 < (meshStep N) ^ 2 / 16 := by
    rw [meshStep_apply]
    have hmul : |C| + K < (N : ℝ) / 32 := by linarith
    have h1 : (|C| + K) * (1 / (N : ℝ)) < (N : ℝ) / 32 * (1 / (N : ℝ)) := by
      gcongr
    have h2 : (N : ℝ) / 32 * (1 / (N : ℝ)) = 1 / 32 := by field_simp
    rw [h2] at h1
    calc (|C| + K) * (1 / (N : ℝ)) ^ 3
        = ((|C| + K) * (1 / (N : ℝ))) * (1 / (N : ℝ)) ^ 2 := by ring
      _ < (1 / 32) * (1 / (N : ℝ)) ^ 2 := by gcongr
      _ < (1 / 16) * (1 / (N : ℝ)) ^ 2 := by nlinarith [pow_pos (one_div_pos.2 hN_pos) 2]
      _ = (1 / (N : ℝ)) ^ 2 / 16 := by ring
  have hC_le : C * (meshStep N) ^ 3 ≤ |C| * (meshStep N) ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hhh.le 3)
  change C * (meshStep N) ^ 3 <
    |oneDKJOffDiag c N i1 - (-1 + (meshStep N) ^ 2 * paperLiteralT c N 1 ξ ζ)|
  linarith

/-- Sign-error refutation (`L1511-1513`) on the `1`-periodic smooth coefficient
`c(x) = 2 + cos(2π x)`: `repairedT < 0 < paperLiteralT` and `paperLiteralT` incurs
`Ω(h^2)` error. -/
theorem paperLiteralT_fails_cubic_error_periodic (C : ℝ) :
    let c : ℝ → ℝ := fun x ↦ 2 + Real.cos (2 * Real.pi * x)
    ∃ N : ℕ, ∃ hN : 3 ≤ N,
    ∃ ξ ∈ Set.Ioo (quadPoint N 0 - meshStep N) (quadPoint N 0),
    ∃ ζ ∈ Set.Ioo (quadPoint N 0) (quadPoint N 0 + meshStep N),
      repairedT c N 0 ξ ζ < 0 ∧ 0 < paperLiteralT c N 0 ξ ζ ∧
      C * (meshStep N) ^ 3 <
        |oneDKJOffDiag c N ⟨0, by omega⟩ -
          (-1 + (meshStep N) ^ 2 * paperLiteralT c N 0 ξ ζ)| := by
  intro c
  have hcd : ContDiff ℝ 2 c :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).cos)
  have hper : Function.Periodic c 1 := fun x ↦ by
    dsimp [c]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hd : ∀ x : ℝ, deriv c x = -(2 * Real.pi) * Real.sin (2 * Real.pi * x) := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h2 : HasDerivAt c (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := by
      simpa [c] using (hasDerivAt_const x (2 : ℝ)).fun_add (h1.cos)
    linarith [h2.deriv]
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 c x = -(4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * x) :=
    fun x ↦ by
      rw [iteratedDeriv_succ, show iteratedDeriv 1 c = fun y ↦ -(2 * Real.pi) *
        Real.sin (2 * Real.pi * y) from funext fun y ↦ by rw [iteratedDeriv_one, hd y]]
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have h2 : HasDerivAt (fun y ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * y))
          (-(2 * Real.pi) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi))) x :=
        (h1.sin).const_mul (-(2 * Real.pi))
      linarith [h2.deriv]
  have hb : ∀ x : ℝ, 1 ≤ c x ∧ |deriv c x| ≤ 2 * Real.pi ∧
      |iteratedDeriv 2 c x| ≤ 4 * Real.pi ^ 2 := fun x ↦ by
    refine ⟨by dsimp [c]; linarith [Real.neg_one_le_cos (2 * Real.pi * x)], ?_, ?_⟩
    · rw [hd x, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · rw [hd2 x, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  let K : ℝ := offDiagCubicConst 1 (2 * Real.pi) (4 * Real.pi ^ 2)
  have hK : 0 ≤ K := offDiagCubicConst_nonneg zero_lt_one (by positivity) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((|C| + K) + 10)
  have hN10 : 10 ≤ N := by
    have : (10 : ℝ) < N := by have := abs_nonneg C; linarith
    exact_mod_cast this.le
  let i0 : Fin N := ⟨0, by omega⟩
  obtain ⟨ξ, hξ_mem, ζ, hζ_mem, _, hexp⟩ :=
    exists_repaired_taylor_expansion_oneDKJOffDiag_of_periodic zero_lt_one hcd hper hb
      (by omega : 1 ≤ N) i0
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hstep_le : meshStep N ≤ 1 / 10 := by
    rw [meshStep_apply]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN10)
  have hxq0 : quadPoint N 0 = meshStep N / 2 := by simp [quadPoint_apply, meshStep_apply]; ring
  have hcos_ge : ∀ x : ℝ, |2 * Real.pi * x| ≤ Real.pi / 3 →
      1 / 2 ≤ Real.cos (2 * Real.pi * x) := fun x hx ↦ by
    rw [← Real.cos_abs (2 * Real.pi * x), ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hx.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hx
  have hξ_ang : |2 * Real.pi * ξ| ≤ Real.pi / 3 := by
    have h1 : |ξ| ≤ meshStep N := abs_le.mpr
      ⟨by linarith [hξ_mem.1, hxq0, meshStep_pos (by omega : 1 ≤ N)],
       by linarith [hξ_mem.2, hxq0, meshStep_pos (by omega : 1 ≤ N)]⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hζ_ang : |2 * Real.pi * ζ| ≤ Real.pi / 3 := by
    have h1 : 0 ≤ ζ := by linarith [hζ_mem.1, hxq0, meshStep_pos (by omega : 1 ≤ N)]
    have h2 : ζ ≤ 3 / 2 * meshStep N := by linarith [hζ_mem.2, hxq0]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg h1]
    nlinarith [Real.pi_pos]
  have hd2_ξ : 2 * Real.pi ^ 2 ≤ -iteratedDeriv 2 c ξ := by
    rw [hd2 ξ]; nlinarith [hcos_ge ξ hξ_ang, Real.pi_pos]
  have hd2_ζ : 2 * Real.pi ^ 2 ≤ -iteratedDeriv 2 c ζ := by
    rw [hd2 ζ]; nlinarith [hcos_ge ζ hζ_ang, Real.pi_pos]
  have hc0_le : c (quadPoint N 0) ≤ 3 := by
    dsimp [c]; linarith [Real.cos_le_one (2 * Real.pi * quadPoint N 0)]
  have hc0_pos : 0 < c (quadPoint N 0) := lt_of_lt_of_le zero_lt_one (hb _).1
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hT_le : repairedT c N 0 ξ ζ ≤ -1 := by
    rw [repairedT_apply]
    have h1n : (2 * Real.pi ^ 2) / 3 ≤ (-iteratedDeriv 2 c ξ) / c (quadPoint N 0) :=
      ((div_le_div_iff_of_pos_left (by positivity) (by norm_num) hc0_pos).mpr hc0_le).trans
        (div_le_div_of_nonneg_right hd2_ξ hc0_pos.le)
    have h2n : (2 * Real.pi ^ 2) / 3 ≤ (-iteratedDeriv 2 c ζ) / c (quadPoint N 0) :=
      ((div_le_div_iff_of_pos_left (by positivity) (by norm_num) hc0_pos).mpr hc0_le).trans
        (div_le_div_of_nonneg_right hd2_ζ hc0_pos.le)
    have h1 : iteratedDeriv 2 c ξ / c (quadPoint N 0) ≤ -(2 * Real.pi ^ 2) / 3 := by
      rw [neg_div] at h1n ⊢; linarith
    have h2 : iteratedDeriv 2 c ζ / c (quadPoint N 0) ≤ -(2 * Real.pi ^ 2) / 3 := by
      rw [neg_div] at h2n ⊢; linarith
    have hsq_nn : 0 ≤ (deriv c (quadPoint N 0) / c (quadPoint N 0)) ^ 2 := sq_nonneg _
    linarith
  have hlit_pos : 1 ≤ paperLiteralT c N 0 ξ ζ := by
    rw [paperLiteralT_eq_neg_repairedT]; linarith
  have h2T : 2 * (meshStep N) ^ 2 ≤ |2 * (meshStep N) ^ 2 * repairedT c N 0 ξ ζ| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (meshStep N) ^ 2),
      abs_of_neg (by linarith)]
    nlinarith [sq_nonneg (meshStep N)]
  have hid : 2 * (meshStep N) ^ 2 * repairedT c N 0 ξ ζ =
      (oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * (-repairedT c N 0 ξ ζ))) -
      (oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * repairedT c N 0 ξ ζ)) := by
    ring
  have htri : 2 * (meshStep N) ^ 2 - K * (meshStep N) ^ 3 ≤
      |oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * paperLiteralT c N 0 ξ ζ)| := by
    rw [paperLiteralT_eq_neg_repairedT]
    have hle := abs_sub
      (oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * (-repairedT c N 0 ξ ζ)))
      (oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * repairedT c N 0 ξ ζ))
    rw [← hid] at hle
    change |oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * repairedT c N 0 ξ ζ)| ≤
      K * (meshStep N) ^ 3 at hexp
    linarith
  have hhh : 0 < meshStep N := meshStep_pos (by omega)
  have hstep_gt : (|C| + K) * (meshStep N) ^ 3 < 2 * (meshStep N) ^ 2 := by
    rw [meshStep_apply]
    have h1 : (|C| + K) * (1 / (N : ℝ)) < 2 := by
      rw [mul_one_div, div_lt_iff₀ hN_pos]; linarith
    calc (|C| + K) * (1 / (N : ℝ)) ^ 3
        = ((|C| + K) * (1 / (N : ℝ))) * (1 / (N : ℝ)) ^ 2 := by ring
      _ < 2 * (1 / (N : ℝ)) ^ 2 := by gcongr
  have hC_le : C * (meshStep N) ^ 3 ≤ |C| * (meshStep N) ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hhh.le 3)
  exact ⟨N, by omega, ξ, hξ_mem, ζ, hζ_mem, by linarith, by linarith, by
    change C * (meshStep N) ^ 3 <
      |oneDKJOffDiag c N i0 - (-1 + (meshStep N) ^ 2 * paperLiteralT c N 0 ξ ζ)|
    linarith⟩

end OneDErrata

/-! ### 2. Algorithm 1/2 and Topology-Optimization Matrix Errata -/

section AlgorithmAndTopOptErrata

/-- Literal Step-2 DFT update in Algorithm 1 (`Ladecky_et_al_arxiv.tex:539-542`), which
erroneously transforms the zero-initialized buffer `K̂_ref` instead of `K_ref`. -/
noncomputable def alg1LiteralBuggyKhat {d : ℕ} {N : Fin d → ℕ} [∀ α, NeZero (N α)]
    (_Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun _ _ ↦ AddChar.dft (fun _ : TorusGrid N ↦ (0 : ℂ)) χ

/-- Definitional unfolding of `alg1LiteralBuggyKhat`. -/
theorem alg1LiteralBuggyKhat_def {d : ℕ} {N : Fin d → ℕ} [∀ α, NeZero (N α)]
    (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) :
    alg1LiteralBuggyKhat Kref χ =
      Matrix.of fun _ _ ↦ AddChar.dft (fun _ : TorusGrid N ↦ (0 : ℂ)) χ := by
  unfold alg1LiteralBuggyKhat; rfl

/-- Step 2 of `alg:green` produces `K̂_ref = 0`, which is non-invertible for every `1 ≤ d` (even
when the true Fourier block `alg1FourierBlock Kref χ` is invertible), and its loop range
`{0, ..., d}^d` has `(d + 1)^d > d^2` elements. -/
theorem alg1_buggy_step2_singular_and_loop_mismatch {d : ℕ} (hd : 1 ≤ d) {N : Fin d → ℕ}
    [∀ α, NeZero (N α)] (Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (χ : AddChar (TorusGrid N) ℂ) :
    alg1LiteralBuggyKhat Kref χ = 0 ∧
    ¬ IsUnit (alg1LiteralBuggyKhat Kref χ) ∧
    d ^ 2 < Fintype.card (Fin d → Fin (d + 1)) := by
  have hzero : alg1LiteralBuggyKhat Kref χ = 0 := by
    ext α β
    rw [alg1LiteralBuggyKhat_def, Matrix.of_apply, AddChar.dft_apply]
    simp
  have hns : ¬ IsUnit (alg1LiteralBuggyKhat Kref χ) := by
    rw [hzero]
    intro h
    have hd_det : IsUnit ((0 : Matrix (Fin d) (Fin d) ℂ).det) :=
      (Matrix.isUnit_iff_isUnit_det _).1 h
    have h0det : (0 : Matrix (Fin d) (Fin d) ℂ).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun _ ↦ rfl)
    rw [h0det] at hd_det
    exact not_isUnit_zero hd_det
  have hcard : d ^ 2 < Fintype.card (Fin d → Fin (d + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rcases Nat.lt_trichotomy d 2 with h1 | rfl | h3
    · have : d = 1 := by omega
      subst this; norm_num
    · norm_num
    · have hpow3 : d ^ 2 < d ^ d := by
        have hlt : d ^ 2 < d ^ 3 := by nlinarith
        have hle : d ^ 3 ≤ d ^ d := Nat.pow_le_pow_right (by omega) h3
        exact lt_of_lt_of_le hlt hle
      have hinc : d ^ d < (d + 1) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
      exact lt_trans hpow3 hinc
  exact ⟨hzero, hns, hcard⟩

/-- Support of the strided impulse comb `impulseComb M α off` on an even torus grid. -/
def combSupport {d : ℕ} (M : Fin d → ℕ) [∀ γ, NeZero (2 * M γ)]
    (α : Fin d) (off : Fin d → ZMod 2) :
    Finset (Fin d × TorusGrid (fun γ ↦ 2 * M γ)) :=
  Finset.univ.filter fun p ↦ p.1 = α ∧ ∀ γ, (p.2 γ).val % 2 = (off γ).val

/-- Definitional unfolding of `combSupport`. -/
theorem combSupport_def {d : ℕ} (M : Fin d → ℕ) [∀ γ, NeZero (2 * M γ)]
    (α : Fin d) (off : Fin d → ZMod 2) :
    combSupport M α off =
      Finset.univ.filter fun p ↦ p.1 = α ∧ ∀ γ, (p.2 γ).val % 2 = (off γ).val := by
  unfold combSupport; rfl

/-- Membership characterization for `combSupport`. -/
@[simp] theorem mem_combSupport_iff {d : ℕ} (M : Fin d → ℕ) [∀ γ, NeZero (2 * M γ)]
    (α : Fin d) (off : Fin d → ZMod 2)
    (p : Fin d × TorusGrid (fun γ ↦ 2 * M γ)) :
    p ∈ combSupport M α off ↔ p.1 = α ∧ ∀ γ, (p.2 γ).val % 2 = (off γ).val := by
  rw [combSupport_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

/-- Each strided impulse comb in `alg:jacobi` extracts `N_N / 2^d` diagonal terms (not
`N_N / (d * 2^d)` as claimed at `Ladecky_et_al_arxiv.tex:594`), so `d * 2^d` products cover
all `d * N_N` DOFs. -/
theorem alg2_comb_support_card_and_mismatch {d : ℕ} (hd : 2 ≤ d) (M : Fin d → ℕ)
    [∀ γ, NeZero (2 * M γ)] (α : Fin d) (off : Fin d → ZMod 2) :
    let NN := Fintype.card (TorusGrid (fun γ ↦ 2 * M γ))
    NN = 2 ^ d * ∏ γ : Fin d, M γ ∧
    (combSupport M α off).card = NN / 2 ^ d ∧
    NN / (d * 2 ^ d) < (combSupport M α off).card ∧
    (d * 2 ^ d) * (NN / (d * 2 ^ d)) < d * NN ∧
    (d * 2 ^ d) * (combSupport M α off).card = d * NN := by
  intro NN
  have hM : ∀ γ : Fin d, 0 < M γ := fun γ ↦ by
    have := NeZero.pos (2 * M γ); omega
  have hNN : NN = 2 ^ d * ∏ γ : Fin d, M γ := by
    change Fintype.card ((γ : Fin d) → ZMod (2 * M γ)) = _
    rw [Fintype.card_pi]
    simp_rw [ZMod.card, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have e : (∀ γ : Fin d, Fin (M γ)) ≃ ↥(combSupport M α off) :=
    { toFun := fun k ↦
        ⟨(α, fun γ ↦ ((2 * (k γ).1 + (off γ).val : ℕ) : ZMod (2 * M γ))), by
          rw [mem_combSupport_iff]
          refine ⟨rfl, fun γ ↦ ?_⟩
          have hoff : (off γ).val < 2 := ZMod.val_lt _
          have hlt : 2 * (k γ).1 + (off γ).val < 2 * M γ := by
            have hk := (k γ).2
            omega
          rw [ZMod.val_natCast_of_lt hlt]
          omega⟩
      invFun := fun p γ ↦ ⟨(p.1.2 γ).val / 2, by
        have hlt : (p.1.2 γ).val < 2 * M γ := ZMod.val_lt _
        omega⟩
      left_inv := fun k ↦ funext fun γ ↦ Fin.ext <| by
        have hoff : (off γ).val < 2 := ZMod.val_lt _
        have hlt : 2 * (k γ).1 + (off γ).val < 2 * M γ := by
          have hk := (k γ).2
          omega
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt]
        omega
      right_inv := fun p ↦ Subtype.ext <| Prod.ext
        (((mem_combSupport_iff M α off p.1).1 p.2).1.symm) <| funext fun γ ↦ by
          have hp := ((mem_combSupport_iff M α off p.1).1 p.2).2 γ
          dsimp only
          rw [← hp, Nat.div_add_mod, ZMod.natCast_zmod_val] }
  have hcomb : (combSupport M α off).card = ∏ γ : Fin d, M γ := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_pi]
    simp [Fintype.card_fin]
  have hP_pos : 0 < ∏ γ : Fin d, M γ := Finset.prod_pos fun γ _ ↦ hM γ
  have h2_pos : 0 < 2 ^ d := Nat.pow_pos two_pos
  have hcomb_div : (combSupport M α off).card = NN / 2 ^ d := by
    rw [hcomb, hNN, Nat.mul_div_cancel_left _ h2_pos]
  have hlt_comb : NN / (d * 2 ^ d) < (combSupport M α off).card := by
    rw [hcomb]
    have hdiv : NN / (d * 2 ^ d) = (∏ γ : Fin d, M γ) / d := by
      calc NN / (d * 2 ^ d) = (2 ^ d * ∏ γ : Fin d, M γ) / (2 ^ d * d) := by
            rw [hNN, mul_comm d (2 ^ d)]
        _ = (∏ γ : Fin d, M γ) / d := Nat.mul_div_mul_left _ _ h2_pos
    rw [hdiv]
    exact Nat.div_lt_self hP_pos (by omega)
  have hlt_tot : (d * 2 ^ d) * (NN / (d * 2 ^ d)) < d * NN := by
    have h1 : (d * 2 ^ d) * (NN / (d * 2 ^ d)) ≤ NN := Nat.mul_div_le NN (d * 2 ^ d)
    have hNN_pos : 0 < NN := by rw [hNN]; exact Nat.mul_pos h2_pos hP_pos
    have h2 : NN < d * NN := lt_mul_of_one_lt_left hNN_pos (by omega)
    exact lt_of_le_of_lt h1 h2
  have heq_tot : (d * 2 ^ d) * (combSupport M α off).card = d * NN := by
    rw [hcomb, hNN]; ring
  exact ⟨hNN, hcomb_div, hlt_comb, hlt_tot, heq_tot⟩

/-- Topology-optimization equation `\label{eq:lin_system_topopt}` (`L987, L993`): placing the
transpose on `W` instead of `B` yields incompatible dimensions `mandelDim d * N_Q ≠ d * N_N` for
`d = 2, 3`, and produces a non-symmetric matrix `B W^T C B` even when square
(`d = 1, N_Q = N_N = 2`). -/
theorem topOpt_transpose_dim_mismatch_and_nonsymm :
    (∀ NQ : ℕ, 1 ≤ NQ → mandelDim 2 * NQ ≠ 2 * NQ ∧ mandelDim 3 * NQ ≠ 3 * NQ) ∧
    (∃ (BComp : Fin 1 → Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ)
      (C : Fin 2 → Matrix (TauCeti.upperTriangle 1) (TauCeti.upperTriangle 1) ℝ),
      (∀ β q, ∑ I : Fin 2, BComp β q I = 0) ∧ (∀ q, 0 < w q) ∧ (∀ q, (C q).PosDef) ∧
      (stiffnessMat BComp w C).IsSymm ∧
      ∀ e : TauCeti.upperTriangle 1 ≃ Fin 1,
        let reidx := Equiv.prodCongr e (Equiv.refl (Fin 2))
        let Bsq : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
          (gradMat BComp).reindex reidx (Equiv.refl _)
        let Wsq : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
          (quadWeightMat 1 w).reindex reidx reidx
        let Csq : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
          (tangentBlockMat C).reindex reidx reidx
        ¬ (Bsq * Wsqᵀ * Csq * Bsq).IsSymm) := by
  refine ⟨fun NQ hNQ ↦ ?_, ?_⟩
  · rw [mandelDim_eq_div_two, mandelDim_eq_div_two]
    norm_num; omega
  · let BComp : Fin 1 → Fin 2 → Fin 2 → ℝ
      | 0, 0 => ![-1, 1]
      | 0, 1 => ![2, -2]
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let C : Fin 2 → Matrix (TauCeti.upperTriangle 1) (TauCeti.upperTriangle 1) ℝ := fun _ ↦ 1
    have hB : ∀ β q, ∑ I : Fin 2, BComp β q I = 0 := fun β q ↦ by
      fin_cases β; fin_cases q <;> simp [BComp, Fin.sum_univ_two]
    have hw : ∀ q, 0 < w q := fun _ ↦ zero_lt_one
    have hCpos : ∀ q, (C q).PosDef := fun _ ↦ Matrix.PosDef.one
    have hKsym : (stiffnessMat BComp w C).IsSymm :=
      isSymm_stiffnessMat BComp w fun q ↦ Matrix.isHermitian_iff_isSymm.1 (hCpos q).isHermitian
    refine ⟨BComp, w, C, hB, hw, hCpos, hKsym, fun e ↦ ?_⟩
    have he0 : e.symm 0 = ⟨(0, 0), le_rfl⟩ :=
      Subtype.ext (Prod.ext (Fin.eq_zero _) (Fin.eq_zero _))
    dsimp only
    intro hsym
    have h10 := hsym.apply (0, 0) (0, 1)
    change _ = _ at h10
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.coe_refl, id_eq, he0, Prod.mk.injEq, and_true, true_and,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, gradMat_apply,
      quadWeightMat_apply, tangentBlockMat_apply, Matrix.one_apply, BComp, w, C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h10
    norm_num at h10

end AlgorithmAndTopOptErrata

end Papers.arxiv_2508_02613
