module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashee Sinha, Priya B. Jain, Antonio Mihara,
   Rene O. Medrano-T, Ján Mináč, Lyle E. Muller, Roberto C. Budzinski, "Geometric perspective of
   linear stability in finite networks of nonlinear oscillators", arXiv:2504.06377,
   https://arxiv.org/abs/2504.06377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/


public import Papers.arxiv_2504_06377.KRingStability

/-!
# Linear Stability in Networks with Heterogeneous Time Delays

Formalizes the distance-dependent transmission delay and conduction-speed spectral analysis from
Sinha et al., *Geometric perspective of linear stability in finite networks of nonlinear
oscillators* (`arXiv:2504.06377v1`):

1. **Distance-dependent delay operator and real eigenspectrum**: `distDelayGen`,
   `distDelayMatrix`, `delayAggMatrix`, `delayAggGen`, `delayAggMatrix_rowCirculant`,
   `circulantEigval_delayAggGen_eq`, `delayModeRealEigval`, `delayModeRealEigval_eq_sum_cos`,
   `delayModeRealEigval_eq_sum_cos_of_symm`, `delayStabilityEigenvalue`, and
   `IsDelayQStateLinearlyStable`.
2. **High-conduction-speed synchronization theorem**:
   `exists_conductionSpeed_sync_unique_max_and_stable` (proving that for every $N \ge 3$,
   $k \ge 1$, $\omega \in \mathbb{R}$, and $\varepsilon > 0$, there exists a threshold
   conduction speed $\nu_0 > 0$ above which $q = 0$ is linearly stable and strictly maximizes
   $\gamma_r(\nu)$ among all $r \not\equiv 0 \pmod N$).
3. **Conduction-speed wave selection**: `delay_wave_selection_by_speed` (proving on a complete
   $5$-node network with $\omega = 1, \varepsilon = 1$ that fast conduction $\nu = 10$
   stabilizes $q = 0$ and destabilizes $q = 1$, whereas slower conduction $\nu = 1 / 2$
   stabilizes the traveling wave $q = 1$ and destabilizes $q = 0$).

## Main declarations

* `Papers.«arxiv-2504.06377».distDelayGen`, `Papers.«arxiv-2504.06377».distDelayMatrix`,
  `Papers.«arxiv-2504.06377».delayAggMatrix`, `Papers.«arxiv-2504.06377».delayAggGen`,
  `Papers.«arxiv-2504.06377».delayModeRealEigval`,
  `Papers.«arxiv-2504.06377».delayStabilityEigenvalue`,
  `Papers.«arxiv-2504.06377».IsDelayQStateLinearlyStable`,
  `Papers.«arxiv-2504.06377».exists_conductionSpeed_sync_unique_max_and_stable`,
  `Papers.«arxiv-2504.06377».delay_wave_selection_by_speed`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2504.06377v1`):
- Section 6 ("Linear stability in networks with heterogeneous delay", `\label{sec:delays}`,
  lines 202–227, Fig. `fig:waves_speed`) and Appendix `\label{sec:stability_delays_appendix}`
  (lines 333–360).

## Formalization notes

* In `arXiv:2504.06377v1` line 214, the upper summation limit in $\gamma_j$ is written $k = N$
  (whereas Appendix B Eq. (26) at line 350 writes $k = N - 1$), and Appendix lines 335 and 350 omit
  the coupling prefactor $\epsilon$ present in line 211 ($K_{jk} = \epsilon e^{-\mathrm{i}\omega
  \tau_{jk}} A_{jk}$); formalized over $k \in \{0, \dots, N - 1\}$ with explicit $\epsilon$ in
  `delayAggGen` and `delayModeRealEigval`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

open scoped BigOperators Matrix


/-- Distance-dependent transmission delay generator $\tau_{0r} = d_{0r} / \nu$ on `Fin N` with
conduction speed $\nu \in \mathbb{R}$. -/
noncomputable def distDelayGen (N : ℕ) [NeZero N] (ν : ℝ) (r : Fin N) : ℝ :=
  (ringDist N 0 r : ℝ) / ν

theorem distDelayGen_def (N : ℕ) [NeZero N] (ν : ℝ) (r : Fin N) :
    distDelayGen N ν r = (ringDist N 0 r : ℝ) / ν := rfl

@[simp, grind =] theorem distDelayGen_zero (N : ℕ) [NeZero N] (ν : ℝ) :
    distDelayGen N ν 0 = 0 := by
  simp [distDelayGen_def]

/-- Cyclic even symmetry $\tau_{0,-r} = \tau_{0r}$ of `distDelayGen`. -/
theorem distDelayGen_symm (N : ℕ) [NeZero N] (ν : ℝ) (r : Fin N) :
    distDelayGen N ν (-r) = distDelayGen N ν r := by
  simp only [distDelayGen_def, ringDist_zero_neg]

/-- Row-circulant distance-dependent delay matrix $\tau_{jk} = d_{jk} / \nu$. -/
noncomputable def distDelayMatrix (N : ℕ) [NeZero N] (ν : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (distDelayGen N ν)

theorem distDelayMatrix_def (N : ℕ) [NeZero N] (ν : ℝ) :
    distDelayMatrix N ν = Matrix.rowCirculant (distDelayGen N ν) := rfl

/-- Complex aggregated operator matrix
$K_{jk} = \varepsilon \exp(-\mathrm{i}\omega\tau_{jk}) A_{jk}$ for natural frequency $\omega$,
coupling $\varepsilon$, and conduction speed $\nu$. -/
noncomputable def delayAggMatrix (N : ℕ) [NeZero N] (ω ε ν : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  kuramotoAggMatrix N ε A (ω • distDelayMatrix N ν)

theorem delayAggMatrix_def (N : ℕ) [NeZero N] (ω ε ν : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    delayAggMatrix N ω ε ν A = kuramotoAggMatrix N ε A (ω • distDelayMatrix N ν) := rfl

/-- Generating vector $h_r = \varepsilon \exp(-\mathrm{i}\omega \tau_{0r}) a_r$ of the row-circulant
delay-aggregated matrix `delayAggMatrix`. -/
noncomputable def delayAggGen (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) : Fin N → ℂ :=
  kuramotoAggGen N ε a (ω • distDelayGen N ν)

theorem delayAggGen_def (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) :
    delayAggGen N ω ε ν a = kuramotoAggGen N ε a (ω • distDelayGen N ν) := rfl

/-- For a row-circulant adjacency matrix $A = \mathrm{rowCirculant}(a)$, `delayAggMatrix` is
row-circulant with generator `delayAggGen N ω ε ν a`. -/
theorem delayAggMatrix_rowCirculant (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) :
    delayAggMatrix N ω ε ν (Matrix.rowCirculant a) =
      Matrix.rowCirculant (delayAggGen N ω ε ν a) := by
  have hsmul : ω • distDelayMatrix N ν = Matrix.rowCirculant (ω • distDelayGen N ν) := by
    ext j k
    simp only [distDelayMatrix_def, Matrix.smul_apply, Matrix.rowCirculant_apply, Pi.smul_apply]
  rw [delayAggMatrix_def, hsmul, kuramotoAggMatrix_rowCirculant, delayAggGen_def]

/-- Exact complex DFT eigenvalue $\varphi_j = \sum_{k=0}^{N-1} \varepsilon a_k
\exp(-\mathrm{i}(2\pi j k / N + \omega \tau_{0k}))$ of the delay-aggregated operator. -/
theorem circulantEigval_delayAggGen_eq {N : ℕ} [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) (j : Fin N) :
    Matrix.CirculantFourier.circulantEigval (delayAggGen N ω ε ν a) j =
      ∑ k : Fin N, (ε : ℂ) * (a k : ℂ) *
        Complex.exp (-Complex.I *
          ((2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) + ω * distDelayGen N ν k : ℝ) : ℂ)) := by
  rw [Matrix.CirculantFourier.circulantEigval_apply, delayAggGen_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kuramotoAggGen_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (ε : ℂ) * Complex.exp (-Complex.I * ((ω * distDelayGen N ν k : ℝ) : ℂ)) * (a k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ))
      = (ε : ℂ) * (a k : ℂ) *
          (Complex.exp (-Complex.I * ((ω * distDelayGen N ν k : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ))) := by ring
    _ = (ε : ℂ) * (a k : ℂ) *
          Complex.exp (-Complex.I *
            ((2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) + ω * distDelayGen N ν k : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; congr 2; ring

/-- Real part $\gamma_z$ of the $z$-th eigenvalue of the delay-aggregated matrix $\bm{K}$. -/
noncomputable def delayModeRealEigval (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ)
    (z : ℤ) : ℝ :=
  cdtModeRealEigval N ε a (ω • distDelayGen N ν) z

theorem delayModeRealEigval_def (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) (z : ℤ) :
    delayModeRealEigval N ω ε ν a z = cdtModeRealEigval N ε a (ω • distDelayGen N ν) z := rfl

/-- Explicit cosine formula $\gamma_z = \sum_{k=0}^{N-1} \varepsilon a_k
\cos(-2\pi z k / N - \omega \tau_{0k})$ for the real eigenvalues under distance-dependent delays. -/
theorem delayModeRealEigval_eq_sum_cos {N : ℕ} [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) (z : ℤ) :
    delayModeRealEigval N ω ε ν a z =
      ∑ k : Fin N, ε * a k *
        Real.cos (-2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ) - ω * distDelayGen N ν k) := by
  rw [delayModeRealEigval_def, cdtModeRealEigval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have hang : -2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ) - ω * distDelayGen N ν k =
      -(2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ) + ω * distDelayGen N ν k) := by ring
  rw [hang, Real.cos_neg]

/-- Under cyclic symmetry $a_{-k} = a_k$, the delayed real eigenvalue factors into
$\gamma_z = \varepsilon \sum_{k=0}^{N-1} a_k \cos(2\pi z k / N) \cos(\omega \tau_{0k})$. -/
theorem delayModeRealEigval_eq_sum_cos_of_symm {N : ℕ} [NeZero N] (ω ε ν : ℝ) {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) (z : ℤ) :
    delayModeRealEigval N ω ε ν a z =
      ε * ∑ k : Fin N, a k * Real.cos (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
        Real.cos (ω * distDelayGen N ν k) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [delayModeRealEigval_def, cdtModeRealEigval_def]
  congr 1
  have hsplit : (∑ k : Fin N, a k *
        Real.cos (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ) + (ω • distDelayGen N ν) k)) =
      (∑ k : Fin N, a k *
          Real.cos (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
          Real.cos (ω * distDelayGen N ν k)) -
        ∑ k : Fin N, a k *
          Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
          Real.sin (ω * distDelayGen N ν k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.cos_add]
    ring
  have hsin_odd : (∑ k : Fin N, a k *
        Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
        Real.sin (ω * distDelayGen N ν k)) = 0 := by
    have hneg_sum : (∑ k : Fin N, a k *
          Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
          Real.sin (ω * distDelayGen N ν k)) =
        -(∑ k : Fin N, a k *
          Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
          Real.sin (ω * distDelayGen N ν k)) := by
      calc
        ∑ k : Fin N, a k *
            Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
            Real.sin (ω * distDelayGen N ν k)
          = ∑ k : Fin N, a (-k) *
              Real.sin (2 * Real.pi * (z : ℝ) * ((-k : Fin N) : ℝ) / (N : ℝ)) *
              Real.sin (ω * distDelayGen N ν (-k)) :=
            (Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun _ ↦ rfl).symm
        _ = ∑ k : Fin N, -(a k *
              Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
              Real.sin (ω * distDelayGen N ν k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hsymm k, distDelayGen_symm]
            have hsin_neg :
                Real.sin (2 * Real.pi * (z : ℝ) * ((-k : Fin N) : ℝ) / (N : ℝ)) =
                  -Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) := by
              by_cases hk : k = 0
              · subst hk; simp
              · have hk0 : (k : ℕ) ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
                have hcast : (((-k : Fin N) : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
                  rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega), Nat.cast_sub k.isLt.le]
                have hang : 2 * Real.pi * (z : ℝ) * ((-k : Fin N) : ℝ) / (N : ℝ) =
                    -(2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) +
                      (z : ℝ) * (2 * Real.pi) := by
                  rw [hcast]; field_simp [hNne]; ring
                rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]
            rw [hsin_neg]
            ring
        _ = -(∑ k : Fin N, a k *
              Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) *
              Real.sin (ω * distDelayGen N ν k)) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  rw [hsplit, hsin_odd, sub_zero]

/-- Delayed linear stability eigenvalue $\lambda_{m,q} = (\gamma_{q+m} + \gamma_{q-m})/2 - \gamma_q$
under distance-dependent delays. -/
noncomputable def delayStabilityEigenvalue (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ)
    (m q : ℤ) : ℝ :=
  cdtStabilityEigenvalue N ε a (ω • distDelayGen N ν) m q

theorem delayStabilityEigenvalue_def (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ)
    (m q : ℤ) :
    delayStabilityEigenvalue N ω ε ν a m q =
      cdtStabilityEigenvalue N ε a (ω • distDelayGen N ν) m q := rfl

/-- Linear stability predicate for $q$-states in a delayed Kuramoto network with conduction
speed $\nu$. -/
def IsDelayQStateLinearlyStable (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ) (q : ℤ) : Prop :=
  IsCdtQStateLinearlyStable N ε a (ω • distDelayGen N ν) q

theorem isDelayQStateLinearlyStable_def (N : ℕ) [NeZero N] (ω ε ν : ℝ) (a : Fin N → ℝ)
    (q : ℤ) :
    IsDelayQStateLinearlyStable N ω ε ν a q =
      IsCdtQStateLinearlyStable N ε a (ω • distDelayGen N ν) q := rfl

/-- **High-conduction-speed synchronization theorem**: for every $N \ge 3$, $k \ge 1$, natural
frequency $\omega \in \mathbb{R}$, and coupling strength $\varepsilon > 0$, there exists a
threshold conduction speed $\nu_0 > 0$ such that for all $\nu \ge \nu_0$, the zero-frequency mode
$q = 0$ strictly maximizes $\gamma_r(\nu)$ among all $r \not\equiv 0 \pmod N$ and is linearly
stable. -/
theorem exists_conductionSpeed_sync_unique_max_and_stable {N k : ℕ} [NeZero N] (hN : 3 ≤ N)
    (hk : 1 ≤ k) (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν →
      (∀ r : ℤ, ¬ ((N : ℤ) ∣ r) →
        delayModeRealEigval N ω ε ν (kRingVec N k) r <
          delayModeRealEigval N ω ε ν (kRingVec N k) 0) ∧
      IsDelayQStateLinearlyStable N ω ε ν (kRingVec N k) 0 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos1_lt : Real.cos (2 * Real.pi / (N : ℝ)) < 1 := by
    set θ : ℝ := 2 * Real.pi / (N : ℝ)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ hNR]
      have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      nlinarith [Real.pi_pos]
    rcases lt_trichotomy θ Real.pi with hlt | heq | hgt
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt
      have hsq := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_pos_of_pos hsin_pos]
    · rw [heq, Real.cos_pi]; norm_num
    · have hsin_neg : Real.sin θ < 0 := by
        have h1 : Real.sin (θ - 2 * Real.pi) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        rwa [Real.sin_sub_two_pi] at h1
      have hsq := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_pos_of_neg hsin_neg]
  set δ : ℝ := 1 - Real.cos (2 * Real.pi / (N : ℝ))
  have hδ : 0 < δ := sub_pos.mpr hcos1_lt
  set B : ℝ := (|ω| + 1) * (N : ℝ) * (2 * (N : ℝ) + 1) / δ
  refine ⟨B, by positivity, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have hcos_delay_ge : ∀ r : Fin N,
      1 - δ / (2 * (N : ℝ) + 1) ≤ Real.cos (ω * distDelayGen N ν r) := by
    intro r
    have hdiff_cos : |Real.cos (ω * distDelayGen N ν r) - Real.cos 0| ≤
        |ω * distDelayGen N ν r - 0| := Real.abs_cos_sub_cos_le _ _
    rw [Real.cos_zero, sub_zero, abs_le] at hdiff_cos
    have hd_le : (ringDist N 0 r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by
      have := two_mul_ringDist_le N 0 r; omega)
    have harg_le : |ω * distDelayGen N ν r| ≤ δ / (2 * (N : ℝ) + 1) := by
      rw [distDelayGen_def, abs_mul, abs_div, abs_of_pos hν_pos]
      have habs_nat : |(ringDist N 0 r : ℝ)| = (ringDist N 0 r : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs_nat]
      have hnum_le : |ω| * (ringDist N 0 r : ℝ) ≤ (|ω| + 1) * (N : ℝ) := by
        nlinarith [abs_nonneg ω, Nat.cast_nonneg (α := ℝ) (ringDist N 0 r)]
      rw [← mul_div_assoc, div_le_div_iff₀ hν_pos (by positivity)]
      have hB_mul : (|ω| + 1) * (N : ℝ) * (2 * (N : ℝ) + 1) = B * δ := by
        dsimp [B]; field_simp [hδ.ne']
      nlinarith
    linarith [hdiff_cos.1]
  have hmax_all : ∀ r : ℤ, ¬ ((N : ℤ) ∣ r) →
      delayModeRealEigval N ω ε ν (kRingVec N k) r <
        delayModeRealEigval N ω ε ν (kRingVec N k) 0 := by
    intro r hr_ndvd
    rw [delayModeRealEigval_eq_sum_cos_of_symm ω ε ν (kRingVec_symm N k),
      delayModeRealEigval_eq_sum_cos_of_symm ω ε ν (kRingVec_symm N k)]
    suffices hsum_lt :
        (∑ s : Fin N, kRingVec N k s *
          Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (N : ℝ)) *
          Real.cos (ω * distDelayGen N ν s)) <
        ∑ s : Fin N, kRingVec N k s *
          Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (s : ℝ) / (N : ℝ)) *
          Real.cos (ω * distDelayGen N ν s) from
      mul_lt_mul_of_pos_left hsum_lt hε
    have hcos_r1_le : Real.cos (2 * Real.pi * (r : ℝ) * (((1 : ℕ) : ℝ)) / (N : ℝ)) ≤
        Real.cos (2 * Real.pi / (N : ℝ)) := by
      have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (by omega)
      have hnn : 0 ≤ r % (N : ℤ) := Int.emod_nonneg r hNpos.ne'
      have hmod_lt : r % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos r hNpos
      have hmod_ne : r % (N : ℤ) ≠ 0 := fun h0 ↦ hr_ndvd (Int.dvd_of_emod_eq_zero h0)
      set m : ℕ := (r % (N : ℤ)).toNat
      have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < N := by omega
      have hshift : Real.cos (2 * Real.pi * (r : ℝ) * (((1 : ℕ) : ℝ)) / (N : ℝ)) =
          Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
        set q : ℤ := r / (N : ℤ)
        have hdiv : r % (N : ℤ) + (N : ℤ) * q = r := Int.emod_add_mul_ediv r (N : ℤ)
        have hval : (m : ℝ) = (r : ℝ) - (N : ℝ) * (q : ℝ) := by
          have hmZ : (m : ℤ) = r - (N : ℤ) * q := by omega
          exact_mod_cast hmZ
        have hang : 2 * Real.pi * (m : ℝ) / (N : ℝ) =
            2 * Real.pi * (r : ℝ) * (((1 : ℕ) : ℝ)) / (N : ℝ) +
              ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hval]; push_cast; field_simp [hNR.ne']; ring
        rw [hang, Real.cos_add_int_mul_two_pi]
      rw [hshift]
      by_cases hm_half : 2 * m ≤ N
      · refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
        · rw [div_le_iff₀ hNR]
          have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_half
          nlinarith [Real.pi_pos]
        · rw [div_le_div_iff₀ hNR hNR]
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hpiN : 0 < 2 * Real.pi * (N : ℝ) := by positivity
          nlinarith
      · have hflip : Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
            Real.cos (2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ)) := by
          rw [Nat.cast_sub hm_lt.le]
          have hang : 2 * Real.pi * ((N : ℝ) - (m : ℝ)) / (N : ℝ) =
              -(2 * Real.pi * (m : ℝ) / (N : ℝ)) + (1 : ℤ) * (2 * Real.pi) := by
            field_simp [hNR.ne']; ring
          rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
        rw [hflip]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
        · rw [div_le_iff₀ hNR]
          have : 2 * ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by
            rw [Nat.cast_sub hm_lt.le]
            have : (N : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : N < 2 * m)
            linarith
          nlinarith [Real.pi_pos]
        · rw [div_le_div_iff₀ hNR hNR]
          have : (1 : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - m by omega)
          have hpiN : 0 < 2 * Real.pi * (N : ℝ) := by positivity
          nlinarith
    have hcos_d_pos : 0 < Real.cos (ω * distDelayGen N ν ⟨1, by omega⟩) := by
      have hd := hcos_delay_ge ⟨1, by omega⟩
      have hδ_le : δ ≤ 2 := by
        dsimp [δ]; linarith [Real.neg_one_le_cos (2 * Real.pi / (N : ℝ))]
      have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      have hfrac_lt : δ / (2 * (N : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    have h1_drop :
        kRingVec N k ⟨1, by omega⟩ *
            Real.cos (2 * Real.pi * (r : ℝ) * (((1 : ℕ) : ℝ)) / (N : ℝ)) *
            Real.cos (ω * distDelayGen N ν ⟨1, by omega⟩) + δ * (1 - δ / (2 * (N : ℝ) + 1)) ≤
          kRingVec N k ⟨1, by omega⟩ *
            Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (((1 : ℕ) : ℝ)) / (N : ℝ)) *
            Real.cos (ω * distDelayGen N ν ⟨1, by omega⟩) := by
      have hdist1 : ringDist N 0 ⟨1, by omega⟩ = 1 := by
        rw [ringDist_eq_min_abs]
        simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg]
        omega
      simp only [kRingVec_apply, hdist1, le_refl, true_and, hk, ↓reduceIte, one_mul,
        Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
      have hd1 := hcos_delay_ge ⟨1, by omega⟩
      nlinarith
    have hother_err : ∀ s : Fin N,
        kRingVec N k s *
            Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (N : ℝ)) *
            Real.cos (ω * distDelayGen N ν s) ≤
          kRingVec N k s *
            Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (s : ℝ) / (N : ℝ)) *
            Real.cos (ω * distDelayGen N ν s) + 2 * (δ / (2 * (N : ℝ) + 1)) := by
      intro s
      simp only [kRingVec_apply, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
        ite_mul, one_mul, zero_mul]
      split_ifs with hs
      · have hds := hcos_delay_ge s
        have hc1 : Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (N : ℝ)) ≤ 1 := Real.cos_le_one _
        have hc2 : -1 ≤ Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (N : ℝ)) :=
          Real.neg_one_le_cos _
        have hds_le : Real.cos (ω * distDelayGen N ν s) ≤ 1 := Real.cos_le_one _
        nlinarith
      · positivity
    have hsum_all := Finset.sum_le_sum (s := Finset.univ.erase (⟨1, by omega⟩ : Fin N))
      (fun s _ ↦ hother_err s)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
    have hsplit_lhs := Finset.add_sum_erase Finset.univ
      (fun s : Fin N ↦ kRingVec N k s *
        Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (N : ℝ)) *
        Real.cos (ω * distDelayGen N ν s)) (Finset.mem_univ (⟨1, by omega⟩ : Fin N))
    have hsplit_rhs := Finset.add_sum_erase Finset.univ
      (fun s : Fin N ↦ kRingVec N k s *
        Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (s : ℝ) / (N : ℝ)) *
        Real.cos (ω * distDelayGen N ν s)) (Finset.mem_univ (⟨1, by omega⟩ : Fin N))
    have hslack : ((N - 1 : ℕ) : ℝ) * (2 * (δ / (2 * (N : ℝ) + 1))) <
        δ * (1 - δ / (2 * (N : ℝ) + 1)) := by
      have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
      have hident : δ * (1 - δ / (2 * (N : ℝ) + 1)) -
          ((N : ℝ) - 1) * (2 * (δ / (2 * (N : ℝ) + 1))) =
          δ * (3 - δ) / (2 * (N : ℝ) + 1) := by
        field_simp [(by positivity : (2 * (N : ℝ) + 1) ≠ 0)]; ring
      have hδ_le2 : δ ≤ 2 := by
        dsimp [δ]; linarith [Real.neg_one_le_cos (2 * Real.pi / (N : ℝ))]
      have hpos_diff : 0 < δ * (3 - δ) / (2 * (N : ℝ) + 1) := by
        have : 0 < 3 - δ := by linarith
        positivity
      rw [hN_cast]
      linarith
    linarith
  exact ⟨hmax_all, isCdtQStateLinearlyStable_of_strictMax ε (kRingVec N k)
    (ω • distDelayGen N ν) fun r hr ↦ hmax_all r (by simpa only [sub_zero] using hr)⟩

/-- **Conduction-speed wave selection on a complete $5$-node network**: with $\omega = 1$,
$\varepsilon = 1$, and $k = 2$ (all-to-all coupling on `Fin 5`), at high conduction speed
$\nu = 10$ the synchronized state $q = 0$ is linearly stable while $q = 1$ is unstable, whereas
at slower conduction speed $\nu = 1 / 2$ the traveling wave $q = 1$ becomes linearly stable while
$q = 0$ becomes linearly unstable. -/
theorem delay_wave_selection_by_speed :
    (IsDelayQStateLinearlyStable 5 1 1 10 (kRingVec 5 2) 0 ∧
      ¬ IsDelayQStateLinearlyStable 5 1 1 10 (kRingVec 5 2) 1) ∧
    (IsDelayQStateLinearlyStable 5 1 1 (1 / 2) (kRingVec 5 2) 1 ∧
      ¬ IsDelayQStateLinearlyStable 5 1 1 (1 / 2) (kRingVec 5 2) 0) := by
  have h5_formula : ∀ (ν : ℝ) (z : ℤ),
      delayModeRealEigval 5 1 1 ν (kRingVec 5 2) z =
        2 * Real.cos (2 * Real.pi * (z : ℝ) / 5) * Real.cos (1 / ν) +
          2 * Real.cos (4 * Real.pi * (z : ℝ) / 5) * Real.cos (2 / ν) := by
    intro ν z
    rw [delayModeRealEigval_eq_sum_cos_of_symm 1 1 ν (kRingVec_symm 5 2),
      Fin.sum_univ_five]
    have hd1 : ringDist 5 0 1 = 1 := by decide
    have hd2 : ringDist 5 0 2 = 2 := by decide
    have hd3 : ringDist 5 0 3 = 2 := by decide
    have hd4 : ringDist 5 0 4 = 1 := by decide
    have hk0 : kRingVec 5 2 0 = 0 := by simp [kRingVec_apply]
    have hk1 : kRingVec 5 2 1 = 1 := by simp [kRingVec_apply, hd1]
    have hk2 : kRingVec 5 2 2 = 1 := by simp [kRingVec_apply, hd2]
    have hk3 : kRingVec 5 2 3 = 1 := by simp [kRingVec_apply, hd3]
    have hk4 : kRingVec 5 2 4 = 1 := by simp [kRingVec_apply, hd4]
    simp only [hk0, hk1, hk2, hk3, hk4, distDelayGen_def, hd1, hd2, hd3, hd4,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, zero_add, one_mul, mul_one]
    have hv3 : (((3 : Fin 5) : ℕ) : ℝ) = 3 := rfl
    have hv4 : (((4 : Fin 5) : ℕ) : ℝ) = 4 := rfl
    rw [hv3, hv4]
    have hcos3 : Real.cos (2 * Real.pi * (z : ℝ) * 3 / 5) =
        Real.cos (4 * Real.pi * (z : ℝ) / 5) := by
      have hang : 2 * Real.pi * (z : ℝ) * 3 / 5 =
          -(4 * Real.pi * (z : ℝ) / 5) + (z : ℝ) * (2 * Real.pi) := by ring
      rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hcos4 : Real.cos (2 * Real.pi * (z : ℝ) * 4 / 5) =
        Real.cos (2 * Real.pi * (z : ℝ) / 5) := by
      have hang : 2 * Real.pi * (z : ℝ) * 4 / 5 =
          -(2 * Real.pi * (z : ℝ) / 5) + (z : ℝ) * (2 * Real.pi) := by ring
      rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [hcos3, hcos4]
    have hcos2 : Real.cos (2 * Real.pi * (z : ℝ) * 2 / 5) =
        Real.cos (4 * Real.pi * (z : ℝ) / 5) :=
      congrArg Real.cos (by ring)
    rw [hcos2]
    ring
  have hcos_2pi5 : (299 : ℝ) / 1000 ≤ Real.cos (2 * Real.pi / 5) ∧
      Real.cos (2 * Real.pi / 5) ≤ (320 : ℝ) / 1000 := by
    have hb := abs_cos_two_pi_div_sub_approx_le (N := 5) (by decide) 1
    have hv : cosTwoPiApprox 5 1 = 309017 := by decide
    rw [hv, abs_le] at hb
    norm_num at hb ⊢
    ring_nf at hb ⊢
    constructor <;> linarith
  have hcos_4pi5 : -(820 : ℝ) / 1000 ≤ Real.cos (4 * Real.pi / 5) ∧
      Real.cos (4 * Real.pi / 5) ≤ -(799 : ℝ) / 1000 := by
    have hb := abs_cos_two_pi_div_sub_approx_le (N := 5) (by decide) 2
    have hv : cosTwoPiApprox 5 2 = -809016 := by decide
    rw [hv, abs_le] at hb
    norm_num at hb ⊢
    ring_nf at hb ⊢
    constructor <;> linarith
  have hcos_6pi5 : Real.cos (6 * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
    have hang : 6 * Real.pi / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hcos_8pi5 : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    have hang : 8 * Real.pi / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hcos_12pi5 : Real.cos (12 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    have hang : 12 * Real.pi / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hcos_01 : (99 : ℝ) / 100 ≤ Real.cos (1 / 10) ∧ Real.cos (1 / 10) ≤ 1 := by
    refine ⟨?_, Real.cos_le_one _⟩
    have ht := cos_ge_taylor6 (x := 1 / 10) (by norm_num)
    norm_num at ht
    linarith
  have hcos_02 : (97 : ℝ) / 100 ≤ Real.cos (2 / 10) ∧ Real.cos (2 / 10) ≤ 1 := by
    refine ⟨?_, Real.cos_le_one _⟩
    have ht := cos_ge_taylor6 (x := 2 / 10) (by norm_num)
    norm_num at ht
    linarith
  have hcos_2 : -(43 : ℝ) / 100 ≤ Real.cos 2 ∧ Real.cos 2 ≤ -(41 : ℝ) / 100 := by
    have h6 := cos_ge_taylor6 (x := 2) (by norm_num)
    have h8 := cos_le_taylor8 (x := 2) (by norm_num)
    norm_num at h6 h8
    constructor <;> linarith
  have hcos_4 : -(67 : ℝ) / 100 ≤ Real.cos 4 ∧ Real.cos 4 ≤ -(63 : ℝ) / 100 := by
    have hdbl : Real.cos 4 = 2 * (Real.cos 2) ^ 2 - 1 := by
      simpa [show (2 : ℝ) * 2 = 4 by norm_num] using Real.cos_two_mul 2
    rw [hdbl]
    constructor <;> nlinarith [hcos_2.1, hcos_2.2]
  have hfast_0 : IsDelayQStateLinearlyStable 5 1 1 10 (kRingVec 5 2) 0 := by
    intro m hm
    rw [cdtStabilityEigenvalue_def,
      ← delayModeRealEigval_def, ← delayModeRealEigval_def, ← delayModeRealEigval_def,
      h5_formula, h5_formula, h5_formula]
    fin_cases m
    · exact absurd rfl hm
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_01 hcos_02 ⊢
      simp only [neg_div, Real.cos_neg]
      nlinarith
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_01 hcos_02 ⊢
      simp only [neg_div, Real.cos_neg]
      rw [show (2 : ℝ) * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 2 / 5 = 8 * Real.pi / 5 by ring, hcos_8pi5]
      nlinarith
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_01 hcos_02 ⊢
      simp only [neg_div, Real.cos_neg]
      rw [show (2 : ℝ) * Real.pi * 3 / 5 = 6 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 3 / 5 = 12 * Real.pi / 5 by ring, hcos_6pi5, hcos_12pi5]
      nlinarith
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_01 hcos_02 ⊢
      simp only [neg_div, Real.cos_neg]
      rw [show (2 : ℝ) * Real.pi * 4 / 5 = 8 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 4 / 5 = 16 * Real.pi / 5 by ring,
        show 16 * Real.pi / 5 = 6 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, hcos_6pi5, hcos_8pi5]
      nlinarith
  have hfast_1 : ¬ IsDelayQStateLinearlyStable 5 1 1 10 (kRingVec 5 2) 1 := by
    intro hstab
    have hlt := hstab ⟨1, by decide⟩ (by decide)
    rw [cdtStabilityEigenvalue_def, ← delayModeRealEigval_def, ← delayModeRealEigval_def,
      ← delayModeRealEigval_def, h5_formula, h5_formula, h5_formula] at hlt
    norm_num at hlt hcos_2pi5 hcos_4pi5 hcos_01 hcos_02
    rw [show (2 : ℝ) * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
      show (4 : ℝ) * Real.pi * 2 / 5 = 8 * Real.pi / 5 by ring, hcos_8pi5] at hlt
    nlinarith
  have hslow_1 : IsDelayQStateLinearlyStable 5 1 1 (1 / 2) (kRingVec 5 2) 1 := by
    intro m hm
    rw [cdtStabilityEigenvalue_def,
      ← delayModeRealEigval_def, ← delayModeRealEigval_def, ← delayModeRealEigval_def,
      h5_formula, h5_formula, h5_formula]
    have hdiv1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    have hdiv2 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
    rw [hdiv1, hdiv2]
    fin_cases m
    · exact absurd rfl hm
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_2 hcos_4 ⊢
      rw [show (2 : ℝ) * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 2 / 5 = 8 * Real.pi / 5 by ring, hcos_8pi5]
      nlinarith
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_2 hcos_4 ⊢
      simp only [neg_div, Real.cos_neg]
      rw [show (2 : ℝ) * Real.pi * 3 / 5 = 6 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 3 / 5 = 12 * Real.pi / 5 by ring, hcos_6pi5, hcos_12pi5]
      nlinarith
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_2 hcos_4 ⊢
      simp only [neg_div, Real.cos_neg]
      rw [show (2 : ℝ) * Real.pi * 4 / 5 = 8 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 4 / 5 = 16 * Real.pi / 5 by ring,
        show 16 * Real.pi / 5 = 6 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi,
        show (2 : ℝ) * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 2 / 5 = 8 * Real.pi / 5 by ring, hcos_6pi5, hcos_8pi5]
      nlinarith
    · norm_num at hcos_2pi5 hcos_4pi5 hcos_2 hcos_4 ⊢
      simp only [neg_div, Real.cos_neg]
      have hcos_4pi : Real.cos (4 * Real.pi) = 1 := by
        rw [show (4 : ℝ) * Real.pi = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      rw [hcos_4pi,
        show (2 : ℝ) * Real.pi * 3 / 5 = 6 * Real.pi / 5 by ring,
        show (4 : ℝ) * Real.pi * 3 / 5 = 12 * Real.pi / 5 by ring, hcos_6pi5, hcos_12pi5]
      nlinarith
  have hslow_0 : ¬ IsDelayQStateLinearlyStable 5 1 1 (1 / 2) (kRingVec 5 2) 0 := by
    intro hstab
    have hlt := hstab ⟨1, by decide⟩ (by decide)
    rw [cdtStabilityEigenvalue_def, ← delayModeRealEigval_def, ← delayModeRealEigval_def,
      ← delayModeRealEigval_def, h5_formula, h5_formula, h5_formula] at hlt
    have hdiv1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    have hdiv2 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
    simp only [zero_add, zero_sub, Int.cast_zero, Int.cast_neg,
      mul_zero, zero_div, Real.cos_zero, mul_one, mul_neg] at hlt
    rw [hdiv1, hdiv2, neg_div, Real.cos_neg, neg_div, Real.cos_neg] at hlt
    norm_num at hlt hcos_2pi5 hcos_4pi5 hcos_2 hcos_4
    nlinarith
  exact ⟨⟨hfast_0, hfast_1⟩, ⟨hslow_1, hslow_0⟩⟩

end Papers.arxiv_2504_06377
