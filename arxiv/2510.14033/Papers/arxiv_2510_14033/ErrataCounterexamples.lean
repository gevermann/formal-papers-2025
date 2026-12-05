module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.MinimaxEstimation

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2510.14033`)

This module provides compiling Lean 4 counterexamples on genuine carriers satisfying all standing
and local hypotheses of Dubovets'ka and Moklyachuk (`arXiv:2510.14033`), supporting the items
documented in `README.md#formalization-notes`:

1. **Line 220 vs line 258 (`errata_line220_DN_upper_limit`)**: the upper summation limit in
   $D_N(p, q)$ on line 220 is written as $\min(N - p, N - q)$ instead of $\min(p, q)$, which
   requires out-of-range coefficients $\vec{a}_{N+1}, \dots, \vec{a}_{2N}$ and contradicts
   $D_N(N - p, N - q) = Q_N(p, q)$ on line 258 (counterexample at $N = 1, p = q = 1$).
2. **Lines 119–121 (`errata_line119_basis_swap`)**: the coordinate expansion
   $A\zeta = \sum_{j=0}^\infty \sum_{k=1}^\infty a_{kj}\zeta_{kj}$ with $a_{kj} = \langle a_j,
   \tilde{e}_k \rangle$ omits the $(2m \leftrightarrow 2m+1)$ conjugation permutation `paperSwap`
   (counterexample at $T = 1$, $a_0 = \tilde{e}_3$, $\zeta(t) = e^{2\pi i t} X$).
3. **Line 102 vs lines 124, 149, 180, 253 (`errata_line102_pointwise_vs_L2_bound`)**: defining
   $\mathbf{Y}$ by the pointwise variance bound $E|\zeta(t)|^2 \le P/T$ (line 102) rather than
   the period-averaged $L_2([0, T); H)$ bound $\|\zeta_j\|_H^2 \le P$ (lines 124, 149, 180, 253)
   yields a strictly smaller supremum than $P \nu_N^2$ whenever $|a_0|$ is non-constant
   (counterexample at $T = 1, P = 1, N = 0, a_0 = \mathbf{1}_{[0, 1/2)}$).

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), lines 102, 119–121, 220, and 258.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Real Interval
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_14033

section Erratum1_Line220

/-- Matrix entry $Q_{kn}^N(p, q) = \sum_{s=0}^{\min(N-p, N-q)} a_{k, s+p}\overline{a_{n, s+q}}$
(equation `(7)`, line 195). -/
def paperQNEntry (N : ℕ) (a : ℕ → SeqL2) (p q : Fin (N + 1)) (k n : ℕ) : ℂ :=
  ∑ s ∈ Finset.range (min (N - p.1) (N - q.1) + 1), a (p.1 + s) k * star (a (q.1 + s) n)

/-- Unrepaired matrix entry $D_{kn}^N(p, q)$ as written on line 220 with upper limit
$\min(N - p, N - q)$. -/
def paperDNEntry (N : ℕ) (a : ℕ → SeqL2) (p q : Fin (N + 1)) (k n : ℕ) : ℂ :=
  ∑ s ∈ Finset.range (min (N - p.1) (N - q.1) + 1),
    a (N - p.1 + s) k * star (a (N - q.1 + s) n)

/-- Repaired matrix entry $D_{kn}^{N,\mathrm{corr}}(p, q)$ with upper limit $\min(p, q)$. -/
def correctedDNEntry (N : ℕ) (a : ℕ → SeqL2) (p q : Fin (N + 1)) (k n : ℕ) : ℂ :=
  ∑ s ∈ Finset.range (min p.1 q.1 + 1),
    a (N - p.1 + s) k * star (a (N - q.1 + s) n)

/-- The repaired $D_N^{\mathrm{corr}}$ satisfies $D_N^{\mathrm{corr}}(N - p, N - q) = Q_N(p, q)$
identically (line 258). -/
theorem correctedDNEntry_rev_eq_paperQNEntry (N : ℕ) (a : ℕ → SeqL2)
    (p q : Fin (N + 1)) (k n : ℕ) :
    correctedDNEntry N a (Fin.rev p) (Fin.rev q) k n = paperQNEntry N a p q k n := by
  simp only [correctedDNEntry, paperQNEntry, Fin.val_rev, Nat.add_sub_add_right,
    Nat.sub_sub_self (Nat.le_of_lt_succ p.2), Nat.sub_sub_self (Nat.le_of_lt_succ q.2)]

/-- Counterexample to line 220 + line 258: for $N = 1$, $\vec{a}_0 = 0$,
$\vec{a}_1 = \vec{a}_2 = e_1$, the literal formula on line 220 gives
$D_1(0, 0)_{0,0} = 2 \ne 1 = Q_1(1, 1)_{0,0}$. -/
theorem errata_line220_DN_upper_limit :
    let a : ℕ → SeqL2 := fun j ↦ if j = 1 ∨ j = 2 then stdSeqBasis 0 else 0
    paperDNEntry 1 a (Fin.rev 1) (Fin.rev 1) 0 0 = 2 ∧
      paperQNEntry 1 a 1 1 0 0 = 1 ∧
      paperDNEntry 1 a (Fin.rev 1) (Fin.rev 1) 0 0 ≠ paperQNEntry 1 a 1 1 0 0 := by
  dsimp only
  simp only [paperDNEntry, paperQNEntry, Fin.val_rev, Fin.val_one, Nat.sub_self, min_self,
    Nat.sub_zero, zero_add]
  norm_num [Finset.sum_range_succ, stdSeqBasis_apply]

end Erratum1_Line220

section Erratum2_Line119

/-- Counterexample to line 119 without the $(2m \leftrightarrow 2m+1)$ conjugation permutation:
with $T = 1$, $a_0(u) = \tilde{e}_3(u) = e^{-2\pi i u}$, and the $1$-periodically correlated
centered process $\zeta(t) = e^{2\pi i t} X$ ($X = \mathrm{whiteNoiseVar}\,0$, $\|X\| = 1$),
the integral $\int_0^1 a_0(u) \zeta(u)\,du$ equals $X \ne 0$, whereas the unpermuted sum
$\sum_{n=0}^\infty a_{n,0}\zeta_{n,0}$ vanishes identically. -/
theorem errata_line119_basis_swap :
    let X : ProbL2 whiteNoiseMeasure := whiteNoiseVar 0
    let a₀ : ℝ → ℂ := fun u ↦ fourier (-1 : ℤ) (u : AddCircle (1 : ℝ))
    let ζ : ℝ → ProbL2 whiteNoiseMeasure := fun t ↦ fourier (1 : ℤ) (t : AddCircle (1 : ℝ)) • X
    IsPeriodicallyCorrelated whiteNoiseMeasure 1 ζ ∧
      (∫ u in (0 : ℝ)..1, a₀ u • periodSlice whiteNoiseMeasure 1 ζ 0 u) = X ∧
      (∀ n : ℕ,
        scalarComponentFun 1 a₀ n •
          pcComponentFun whiteNoiseMeasure 1 (periodSlice whiteNoiseMeasure 1 ζ 0) n = 0) ∧
      (∑' n : ℕ,
        scalarComponentFun 1 a₀ (paperSwap n) •
          pcComponentFun whiteNoiseMeasure 1 (periodSlice whiteNoiseMeasure 1 ζ 0) n) = X := by
  intro X a₀ ζ
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hζ_cont : Continuous ζ :=
    ((fourier (1 : ℤ)).continuous.comp (AddCircle.continuous_mk' 1)).smul continuous_const
  have hζ_pc : IsPeriodicallyCorrelated whiteNoiseMeasure 1 ζ := by
    refine ⟨hζ_cont, fun t ↦ ?_, fun t u ↦ ?_⟩
    · dsimp only [ζ]
      rw [integral_congr_ae (Lp.coeFn_smul _ _)]
      simp only [X, Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_whiteNoiseVar,
        mul_zero]
    · dsimp only [ζ]
      have h1 : ((u + 1 : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      have h2 : ((t + u + 1 : ℝ) : AddCircle (1 : ℝ)) = ((t + u : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [h1, h2]
  have hint_eq : (∫ u in (0 : ℝ)..1, a₀ u • periodSlice whiteNoiseMeasure 1 ζ 0 u) = X := by
    have hfun : (fun u : ℝ ↦ a₀ u • periodSlice whiteNoiseMeasure 1 ζ 0 u) = fun _ ↦ X := by
      funext u
      simp only [a₀, periodSlice_def, ζ, Int.cast_zero, zero_mul, add_zero, smul_smul,
        ← fourier_add, neg_add_cancel, fourier_zero, one_smul]
    rw [hfun, intervalIntegral.integral_const, sub_zero, one_smul]
  have hint_fourier_zero (k : ℤ) (hk : k ≠ 0) :
      (∫ x in (0 : ℝ)..1, fourier k (x : AddCircle (1 : ℝ))) = 0 := by
    have : Fact ((0 : ℝ) < 1) := ⟨hT⟩
    have hcoeff :=
      fourierCoeff_eq_intervalIntegral (fourier (0 : ℤ) : AddCircle (1 : ℝ) → ℂ) (-k) 0
    rw [zero_add, one_div_one, one_smul, fourierCoeff_fourier] at hcoeff
    have hintegrand :
        (∫ x in (0 : ℝ)..1,
          @fourier (1 : ℝ) (- -k) x • @fourier (1 : ℝ) 0 x) =
        ∫ x in (0 : ℝ)..1, fourier k (x : AddCircle (1 : ℝ)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [neg_neg]
    rw [hintegrand, Pi.single_apply] at hcoeff
    split_ifs at hcoeff with h0k
    · omega
    · exact hcoeff.symm
  have ha_coeff (n : ℕ) : scalarComponentFun 1 a₀ n = if n = 2 then 1 else 0 := by
    rw [scalarComponentFun_eq_fourierCoeffOn hT a₀ n, fourierCoeffOn_eq_integral]
    simp only [Real.one_rpow, Complex.ofReal_one, one_mul]
    rw [sub_zero, div_one, one_smul]
    have hprod (x : ℝ) :
        fourier (-paperFreq n) (x : AddCircle (1 : ℝ)) • a₀ x =
        fourier (-paperFreq n + -1) (x : AddCircle (1 : ℝ)) := by
      simp only [a₀, smul_eq_mul, ← fourier_add]
    have hint_eq' := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
      fun x _ ↦ hprod x
    refine hint_eq'.trans ?_
    by_cases hn : n = 2
    · subst hn
      have hf2 : paperFreq 2 = -1 := rfl
      rw [hf2, neg_neg, add_neg_cancel]
      simp
    · simp only [hn, ↓reduceIte]
      have hne : -paperFreq n + -1 ≠ 0 := by
        intro heq
        have hpf : paperFreq n = -1 := by omega
        exact hn (paperFreq.injective (hpf.trans (rfl : (-1 : ℤ) = paperFreq 2)))
      exact hint_fourier_zero (-paperFreq n + -1) hne
  have hζ_coeff (n : ℕ) :
      pcComponentFun whiteNoiseMeasure 1 (periodSlice whiteNoiseMeasure 1 ζ 0) n =
        if n = 1 then X else 0 := by
    rw [pcComponentFun_eq_fourierCoeffOn whiteNoiseMeasure hT, fourierCoeffOn_eq_integral]
    simp only [Real.one_rpow, Complex.ofReal_one, one_smul]
    rw [sub_zero, div_one]
    erw [one_smul]
    have hprod (x : ℝ) :
        fourier (-paperFreq n) (x : AddCircle (1 : ℝ)) •
          periodSlice whiteNoiseMeasure 1 ζ 0 x =
        fourier (-paperFreq n + 1) (x : AddCircle (1 : ℝ)) • X := by
      simp only [periodSlice_def, ζ, Int.cast_zero, zero_mul, add_zero, smul_smul, ← fourier_add]
    have hint_eq' := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
      fun x _ ↦ hprod x
    refine hint_eq'.trans ?_
    rw [intervalIntegral.integral_smul_const]
    by_cases hn : n = 1
    · subst hn
      have hf1 : paperFreq 1 = 1 := rfl
      rw [hf1, neg_add_cancel]
      simp
    · simp only [hn, ↓reduceIte]
      have hne : -paperFreq n + 1 ≠ 0 := by
        intro heq
        have hpf : paperFreq n = 1 := by omega
        exact hn (paperFreq.injective (hpf.trans (rfl : (1 : ℤ) = paperFreq 1)))
      rw [hint_fourier_zero (-paperFreq n + 1) hne, zero_smul]
  refine ⟨hζ_pc, hint_eq, fun n ↦ ?_, ?_⟩
  · rw [ha_coeff, hζ_coeff]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp
  · rw [tsum_eq_single 1]
    · have hswap1 : paperSwap 1 = 2 := rfl
      rw [hswap1, ha_coeff 2, hζ_coeff 1]
      simp
    · intro n hn
      simp only [hζ_coeff n, hn, ↓reduceIte, smul_zero]

end Erratum2_Line119

section Erratum3_Line102

/-- Counterexample to line 102 (`E|\zeta(t)|^2 \le P/T` pointwise) vs lines 124/180/253:
for $T = 1$, $P = 1$, $N = 0$, and $a_0(u) = \mathbf{1}_{[0, 1/2)}(u)$, we have
$P \cdot \nu_0^2 = \|a_0\|_{L_2([0, 1))}^2 = 1/2$, whereas for every mean-square continuous
PC process $\zeta \in \mathbf{Y}_{\mathrm{cont}}$ (`admissiblePCSet ℙ 1 1`), the functional
$A_0 \zeta = \int_0^{1/2} \zeta(u)\,du$ satisfies $E|A_0 \zeta|^2 \le 1/4 < 1/2$. -/
theorem errata_line102_pointwise_vs_L2_bound
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {ζ : ℝ → ProbL2 ℙ} (hζ : ζ ∈ admissiblePCSet ℙ 1 1) :
    ‖∫ u in (0 : ℝ)..(1 / 2 : ℝ), ζ u‖ ^ 2 ≤ 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  have hcont_norm : Continuous (fun u : ℝ ↦ ‖ζ u‖) := hζ.1.1.norm
  have hnorm_le :
      ‖∫ u in (0 : ℝ)..(1 / 2 : ℝ), ζ u‖ ≤ ∫ u in (0 : ℝ)..(1 / 2 : ℝ), ‖ζ u‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have hint_le : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), ‖ζ u‖) ≤ 1 / 2 := by
    calc
      (∫ u in (0 : ℝ)..(1 / 2 : ℝ), ‖ζ u‖)
        ≤ ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hcont_norm.intervalIntegrable _ _) intervalIntegrable_const fun u _ ↦ ?_
            have hsq : ‖ζ u‖ ^ 2 ≤ 1 ^ 2 := by
              have h1 := hζ.2 u
              norm_num at h1 ⊢
              exact h1
            exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      _ = 1 / 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  calc
    ‖∫ u in (0 : ℝ)..(1 / 2 : ℝ), ζ u‖ ^ 2
      ≤ (∫ u in (0 : ℝ)..(1 / 2 : ℝ), ‖ζ u‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _)]
          exact hnorm_le)
    _ ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg
              (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _),
            abs_of_nonneg (by norm_num)]
          exact hint_le)
    _ = 1 / 4 := by norm_num

end Erratum3_Line102

end Papers.arxiv_2510_14033
