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

public import Papers.arxiv_2504_06377.CosBounds
public import Papers.arxiv_2504_06377.LinearStability

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Linear Stability of $q$-States in Finite $k$-Ring Graphs and Continuum Limit Contrast

Formalizes the $k$-ring spectral analysis, unique phase-synchronization criterion, and finite vs.
continuum limit stability comparison from Sinha et al., *Geometric perspective of linear stability
in finite networks of nonlinear oscillators* (`arXiv:2504.06377v1`):

1. **Closed-form $k$-ring DFT symbols**: `kRingHat`, `kRingHat_eq_two_sum_cos` (sparse/intermediate
   regime $2k < N$), and `kRingHat_complete` (complete-graph regime $k \ge \lfloor N/2 \rfloor$).
2. **Global synchronization and sparse twisted-state stability**:
   `isQStateLinearlyStable_kRingVec_zero` ($q = 0$ is linearly stable for all $N \ge 2$, $k \ge 1$,
   $\varepsilon > 0$) and `isQStateLinearlyStable_kRingVec_one` ($1$-ring twisted states with
   $4|q| < N$).
3. **Uniqueness of phase synchronization in dense $k$-ring networks**: `IsOnlySyncLinearlyStable`,
   `isOnlySyncLinearlyStable_kRingVec_of_half_le` (complete graph $k \ge \lfloor N/2 \rfloor$), and
   the discrete critical-connectivity witness on $N = 10$ (`kring_10_critical_connectivity`).
4. **Finite vs. continuum limit stability contrast ($N = 21, k = 2$)**: `continuumKernelHat`,
   `continuumStabilityEigenvalue`, `IsContinuumQStateLinearlyStable`, and
   `kring_21_2_finite_vs_continuum` (proving that $q \in \{0, \pm 1, \pm 2\}$ are linearly stable
   and $q = 3$ is linearly unstable in the finite network, whereas the continuum limit falsely
   predicts $q = 3$ to be linearly stable).

## Main declarations

* `Papers.«arxiv-2504.06377».kRingHat`, `Papers.«arxiv-2504.06377».kRingHat_eq_two_sum_cos`,
  `Papers.«arxiv-2504.06377».kRingHat_complete`.
* `Papers.«arxiv-2504.06377».isQStateLinearlyStable_kRingVec_zero`,
  `Papers.«arxiv-2504.06377».isQStateLinearlyStable_kRingVec_one`.
* `Papers.«arxiv-2504.06377».IsOnlySyncLinearlyStable`,
  `Papers.«arxiv-2504.06377».isOnlySyncLinearlyStable_kRingVec_of_half_le`,
  `Papers.«arxiv-2504.06377».kring_10_critical_connectivity`.
* `Papers.«arxiv-2504.06377».continuumKernelHat`,
  `Papers.«arxiv-2504.06377».continuumStabilityEigenvalue`,
  `Papers.«arxiv-2504.06377».IsContinuumQStateLinearlyStable`,
  `Papers.«arxiv-2504.06377».kring_21_2_finite_vs_continuum`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2504.06377v1`):
- Section 1 (`N = 21, k = 2` finite vs. continuum limit comparison, line 109,
  Fig. `fig:stability_finite_continuum`).
- Section 3 ("Linear stability in k-ring graphs", lines 147–164,
  Fig. `fig:stability_eigenvalues_cdt`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

open scoped BigOperators

/-! ### Section 1: Closed-Form DFT Eigenvalues of $k$-Ring Graphs -/

/-- Discrete Fourier cosine symbol
$\hat{H}_k(z) = \sum_{r=0}^{N-1} a^{(k)}_r \cos(2\pi z r / N)$ of the $k$-ring graph on `Fin N`. -/
noncomputable def kRingHat (N k : ℕ) [NeZero N] (z : ℤ) : ℝ :=
  ∑ r : Fin N, kRingVec N k r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ))

theorem kRingHat_def (N k : ℕ) [NeZero N] (z : ℤ) :
    kRingHat N k z =
      ∑ r : Fin N, kRingVec N k r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) := rfl

/-- Expression of `stabilityEigenvalue` on `kRingVec N k` in terms of `kRingHat N k`. -/
theorem stabilityEigenvalue_kRingVec_eq (N k : ℕ) [NeZero N] (ε : ℝ) (m q : ℤ) :
    stabilityEigenvalue N ε (kRingVec N k) m q =
      ε * ((kRingHat N k (q + m) + kRingHat N k (q - m)) / 2 - kRingHat N k q) := rfl

private lemma ringDist_zero_le_iff {N k : ℕ} [NeZero N] (hk : 2 * k < N) (r : Fin N) :
    (1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k) ↔
      (1 ≤ r.1 ∧ r.1 ≤ k) ∨ (N - k ≤ r.1 ∧ r.1 < N) := by
  have hr := r.isLt
  have hdist : ringDist N 0 r = min r.1 (N - r.1) := by
    rw [ringDist_eq_min_abs]
    simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hdist]
  omega

private lemma cos_two_pi_mul_sub_eq {N : ℕ} (hN : N ≠ 0) (z : ℤ) (s : ℕ) (hs : s ≤ N) :
    Real.cos (2 * Real.pi * (z : ℝ) * (((N - s : ℕ) : ℝ)) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (z : ℝ) * (s : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Nat.cast_sub hs]
  have hang : 2 * Real.pi * (z : ℝ) * ((N : ℝ) - (s : ℝ)) / (N : ℝ) =
      -(2 * Real.pi * (z : ℝ) * (s : ℝ) / (N : ℝ)) + (z : ℝ) * (2 * Real.pi) := by
    field_simp [hNne]; ring
  rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Closed-form cosine sum for `kRingHat N k z` in the non-overlapping regime $2k < N$:
$\hat{H}_k(z) = 2 \sum_{r=1}^{k} \cos(2\pi z r / N)$. -/
theorem kRingHat_eq_two_sum_cos {N k : ℕ} [NeZero N] (hk : 2 * k < N) (z : ℤ) :
    kRingHat N k z =
      2 * ∑ j : Fin k, Real.cos (2 * Real.pi * (z : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hN : N ≠ 0 := NeZero.ne N
  rw [kRingHat_def]
  simp only [kRingVec_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hsplit : (Finset.univ.filter fun r : Fin N ↦ 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k) =
      (Finset.univ.filter fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k) ∪
        (Finset.univ.filter fun r : Fin N ↦ N - k ≤ r.1 ∧ r.1 < N) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ringDist_zero_le_iff hk r
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k)
      (Finset.univ.filter fun r : Fin N ↦ N - k ≤ r.1 ∧ r.1 < N) := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum1 : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k),
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ))) =
      ∑ j : Fin k, Real.cos (2 * Real.pi * (z : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    refine Finset.sum_bij (fun (r : Fin N) hr ↦
        (⟨r.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hv : r₁.1 - 1 = r₂.1 - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.1 + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; simp
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      congr 3
      exact congrArg (Nat.cast : ℕ → ℝ) (by dsimp; omega)
  have hsum2 : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ N - k ≤ r.1 ∧ r.1 < N),
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ))) =
      ∑ j : Fin k, Real.cos (2 * Real.pi * (z : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    refine Finset.sum_bij (fun (r : Fin N) hr ↦
        (⟨N - r.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hv : N - r₁.1 - 1 = N - r₂.1 - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨N - (j.1 + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr_eq : r.1 = N - (N - r.1 - 1 + 1) := by omega
      conv_lhs => rw [hr_eq]
      exact cos_two_pi_mul_sub_eq hN z (N - r.1 - 1 + 1) (by omega)
  rw [hsum1, hsum2, ← two_mul]

/-- In the complete-graph regime $k \ge \lfloor N / 2 \rfloor$, `kRingHat N k z` equals $N - 1$
when $N \mid z$ and $-1$ otherwise. -/
theorem kRingHat_complete {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k) (z : ℤ) :
    kRingHat N k z = if (N : ℤ) ∣ z then (N : ℝ) - 1 else -1 := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hvec : ∀ r : Fin N, kRingVec N k r = if r = 0 then 0 else 1 := by
    intro r
    rw [kRingVec_apply]
    have hdiam := two_mul_ringDist_le N 0 r
    by_cases hr : r = 0
    · subst hr; simp
    · have h1 : 1 ≤ ringDist N 0 r := one_le_ringDist_iff.mpr (Ne.symm hr)
      simp only [hr, ↓reduceIte, h1, true_and, ite_eq_left_iff, not_le]
      intro hlt; omega
  have hsum_all : (∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ))) =
      (∑ r : Fin N, Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ))) - 1 := by
    have hterm : ∀ r : Fin N,
        kRingVec N k r * Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) =
          Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) - if r = 0 then 1 else 0 := by
      intro r
      rw [hvec r]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [kRingHat_def, hsum_all]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hcos : ∀ r : Fin N,
        Real.cos (2 * Real.pi * ((N : ℤ) * q : ℤ) * (r : ℝ) / (N : ℝ)) = 1 := by
      intro r
      have hang : 2 * Real.pi * (((N : ℤ) * q : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) =
          0 + ((q * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hNne]; ring
      rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp only [hcos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have hNposZ : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hNpos
    have hnnZ : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z hNposZ.ne'
    have hltZ : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z hNposZ
    let zf : Fin N := ⟨(z % (N : ℤ)).toNat, by omega⟩
    have hzf_val : (zf.1 : ℤ) = z % (N : ℤ) := by dsimp [zf]; omega
    have hre := Matrix.CirculantFourier.circulantEigval_real_re_eq_sum_cos
      (fun _ : Fin N ↦ (1 : ℝ)) zf
    have hsum0 : (∑ r : Fin N, Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ))) = 0 := by
      have hz_ne : zf ≠ 0 := by
        intro h0
        apply hdvd
        have hval : zf.1 = 0 := congrArg Fin.val h0
        exact Int.dvd_of_emod_eq_zero (by omega)
      have heig : Matrix.CirculantFourier.circulantEigval (fun _ : Fin N ↦ (1 : ℂ)) zf = 0 := by
        rw [Matrix.CirculantFourier.circulantEigval_apply]
        simp only [one_mul]
        have hneg : ∑ k : Fin N,
              Complex.exp (-2 * Real.pi * Complex.I * (zf.1 : ℂ) * (k : ℂ) / (N : ℂ)) =
            ∑ k : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * ((-zf).1 : ℂ) * (k : ℂ) / (N : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : ((-zf).1 : ℂ) = (N : ℂ) - (zf.1 : ℂ) := by
            have hzpos : 0 < zf.1 := Nat.pos_of_ne_zero (fun h ↦ hz_ne (Fin.ext h))
            rw [Fin.val_neg' zf, Nat.mod_eq_of_lt (by omega), Nat.cast_sub zf.isLt.le]
          have hang : -2 * Real.pi * Complex.I * (zf.1 : ℂ) * (k : ℂ) / (N : ℂ) =
              2 * Real.pi * Complex.I * ((N : ℂ) - (zf.1 : ℂ)) * (k : ℂ) / (N : ℂ) -
                (k : ℂ) * (2 * Real.pi * Complex.I) := by
            field_simp [hNne]; ring_nf
          rw [h1, hang, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]
        rw [hneg]
        set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((-zf).1 : ℂ) / (N : ℂ))
        have hw_ne : w ≠ 1 := by
          intro hw1
          obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp hw1
          have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero
          have hdiv : ((-zf).1 : ℂ) / (N : ℂ) = (t : ℂ) :=
            mul_left_cancel₀ h2piI <| by linear_combination ht
          have heqC : ((-zf).1 : ℂ) = (N : ℂ) * (t : ℂ) := by
            rw [← hdiv, mul_div_cancel₀ _ hNneC]
          have heqZ : ((-zf).1 : ℤ) = (N : ℤ) * t := by
            exact_mod_cast heqC
          have hlt : ((-zf).1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (-zf).isLt
          have hnn : (0 : ℤ) ≤ ((-zf).1 : ℤ) := Nat.cast_nonneg _
          have ht0 : t = 0 := by nlinarith
          subst ht0
          apply hz_ne
          have hneg0 : -zf = 0 := by ext; simp only [Fin.val_zero]; omega
          exact neg_eq_zero.mp hneg0
        have hwN : w ^ N = 1 := by
          rw [← Complex.exp_nat_mul,
            show (N : ℂ) * (2 * Real.pi * Complex.I * ((-zf).1 : ℂ) / (N : ℂ)) =
              ((-zf).1 : ℂ) * (2 * Real.pi * Complex.I) by
                rw [← mul_div_assoc, mul_comm (N : ℂ), mul_div_cancel_right₀ _ hNneC, mul_comm]]
          exact Complex.exp_nat_mul_two_pi_mul_I _
        have hgeom : ∑ k : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * ((-zf).1 : ℂ) * (k : ℂ) / (N : ℂ)) =
            ∑ s ∈ Finset.range N, w ^ s := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.exp_nat_mul]; congr 1; ring
        rw [hgeom, geom_sum_eq hw_ne, hwN, sub_self, zero_div]
      have hre0 :
          (Matrix.CirculantFourier.circulantEigval (fun _ : Fin N ↦ (1 : ℂ)) zf).re = 0 := by
        rw [heig, Complex.zero_re]
      have hre' : (Matrix.CirculantFourier.circulantEigval (fun _ : Fin N ↦ (1 : ℂ)) zf).re =
          ∑ k : Fin N, 1 * Real.cos (2 * Real.pi * (zf.1 : ℝ) * (k : ℝ) / (N : ℝ)) := hre
      rw [hre'] at hre0
      have hshift : ∀ r : Fin N,
          Real.cos (2 * Real.pi * (zf.1 : ℝ) * (r : ℝ) / (N : ℝ)) =
            Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) := by
        intro r
        let q : ℤ := z / (N : ℤ)
        have hmod : z % (N : ℤ) = z - (N : ℤ) * q := by linarith [Int.emod_add_mul_ediv z (N : ℤ)]
        have hval : (zf.1 : ℝ) = (z : ℝ) - (N : ℝ) * (q : ℝ) := by
          have : (zf.1 : ℝ) = ((z % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hzf_val
          rw [this, hmod]
          push_cast; ring
        have hang : 2 * Real.pi * (zf.1 : ℝ) * (r : ℝ) / (N : ℝ) =
            2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ) +
              ((-q * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hval]; push_cast; field_simp [hNne]; ring
        rw [hang, Real.cos_add_int_mul_two_pi]
      simpa only [one_mul, hshift] using hre0
    rw [hsum0, zero_sub]

/-! ### Section 2: Global Synchronization Stability and Sparse Twisted States -/

private lemma cos_two_pi_div_lt_one {N : ℕ} (hN : 2 ≤ N) {m : Fin N} (hm : m.1 ≠ 0) :
    Real.cos (2 * Real.pi * (m.1 : ℝ) / (N : ℝ)) < 1 := by
  have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm
  have hm_lt : m.1 < N := m.isLt
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (m.1 : ℝ) / (N : ℝ)
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr hm_pos
    dsimp [θ]; positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hNR]
    have : (m.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm_lt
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

/-- **Global linear stability of phase synchronization ($q = 0$)** on every $k$-ring graph:
for every $N \ge 2$, $k \ge 1$, and $\varepsilon > 0$, `IsQStateLinearlyStable N ε (kRingVec N k) 0`
holds. -/
theorem isQStateLinearlyStable_kRingVec_zero {N k : ℕ} [NeZero N] (hN : 2 ≤ N) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    IsQStateLinearlyStable N ε (kRingVec N k) 0 := by
  intro m hm
  rw [stabilityEigenvalue_def]
  have hsum_lt : (∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ))) <
      ∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro r _
      simp only [kRingVec_apply, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
      split_ifs with hr
      · simpa only [one_mul] using Real.cos_le_one _
      · simp
    · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hdist1 : ringDist N 0 ⟨1, by omega⟩ = 1 := by
        rw [ringDist_eq_min_abs]
        simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg]
        omega
      simp only [kRingVec_apply, hdist1, le_refl, true_and, hk, ↓reduceIte, one_mul,
        Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
      have hang : 2 * Real.pi * (((0 + (m : ℤ) : ℤ) : ℝ)) * (((1 : ℕ) : ℝ)) / (N : ℝ) =
          2 * Real.pi * (m.1 : ℝ) / (N : ℝ) := by
        simp only [zero_add, Int.cast_natCast, Nat.cast_one, mul_one]
      rw [hang]
      exact cos_two_pi_div_lt_one hN (fun h ↦ hm (Fin.ext h))
  have hsum_neg : (∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * ((0 - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ))) =
      ∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hang : 2 * Real.pi * ((0 - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) =
        -(2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by
      push_cast; ring
    rw [hang, Real.cos_neg]
  rw [hsum_neg]
  nlinarith

/-- **Sparse $1$-ring twisted-state linear stability**: on a nearest-neighbor ring ($k = 1$,
$N \ge 5$, $\varepsilon > 0$), every twisted $q$-state with $4 |q| < N$
(i.e. $|2\pi q / N| < \pi / 2$) is linearly stable. -/
theorem isQStateLinearlyStable_kRingVec_one {N : ℕ} [NeZero N] (hN : 5 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {q : ℤ} (hq : 4 * |q| < (N : ℤ)) :
    IsQStateLinearlyStable N ε (kRingVec N 1) q := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR : 4 * |(q : ℝ)| < (N : ℝ) := by exact_mod_cast hq
  have hq_abs : |2 * Real.pi * (q : ℝ) / (N : ℝ)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos, abs_of_pos hNR,
      div_lt_iff₀ hNR]
    nlinarith [Real.pi_pos]
  have hcos_q_pos : 0 < Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ)) := by
    rw [abs_lt] at hq_abs
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  intro m hm
  rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by omega),
    kRingHat_eq_two_sum_cos (by omega), kRingHat_eq_two_sum_cos (by omega)]
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.cast_one, mul_one]
  have htrig :
      (2 * Real.cos (2 * Real.pi * ((q + (m : ℤ) : ℤ) : ℝ) / (N : ℝ)) +
        2 * Real.cos (2 * Real.pi * ((q - (m : ℤ) : ℤ) : ℝ) / (N : ℝ))) / 2 -
          2 * Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ)) =
      2 * Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ)) *
        (Real.cos (2 * Real.pi * (m.1 : ℝ) / (N : ℝ)) - 1) := by
    have hadd : 2 * Real.pi * ((q + (m : ℤ) : ℤ) : ℝ) / (N : ℝ) =
        2 * Real.pi * (q : ℝ) / (N : ℝ) + 2 * Real.pi * (m.1 : ℝ) / (N : ℝ) := by
      push_cast; ring
    have hsub : 2 * Real.pi * ((q - (m : ℤ) : ℤ) : ℝ) / (N : ℝ) =
        2 * Real.pi * (q : ℝ) / (N : ℝ) - 2 * Real.pi * (m.1 : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub]
    ring
  rw [htrig]
  have hcosm := cos_two_pi_div_lt_one (by omega) (fun h ↦ hm (Fin.ext h))
  exact mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-! ### Section 3: Uniqueness of Phase Synchronization in Dense $k$-Ring Networks -/

/-- Predicate expressing that phase synchronization ($q \equiv 0 \pmod N$) is the unique linearly
stable $q$-state among all integer winding numbers $q \in \mathbb{Z}$. -/
def IsOnlySyncLinearlyStable (N : ℕ) [NeZero N] (ε : ℝ) (a : Fin N → ℝ) : Prop :=
  ∀ q : ℤ, IsQStateLinearlyStable N ε a q ↔ (N : ℤ) ∣ q

theorem isOnlySyncLinearlyStable_def (N : ℕ) [NeZero N] (ε : ℝ) (a : Fin N → ℝ) :
    IsOnlySyncLinearlyStable N ε a =
      (∀ q : ℤ, IsQStateLinearlyStable N ε a q ↔ (N : ℤ) ∣ q) := rfl

/-- In the complete-graph regime $k \ge \lfloor N / 2 \rfloor$ ($N \ge 3$, $\varepsilon > 0$),
every non-synchronized $q$-state ($N \nmid q$) is linearly unstable. -/
theorem not_isQStateLinearlyStable_kRingVec_of_half_le {N k : ℕ} [NeZero N] (hN : 3 ≤ N)
    (hk : N / 2 ≤ k) {ε : ℝ} (hε : 0 < ε) {q : ℤ} (hq : ¬ (N : ℤ) ∣ q) :
    ¬ IsQStateLinearlyStable N ε (kRingVec N k) q := by
  intro hstab
  have hNposZ : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hnnZ : 0 ≤ q % (N : ℤ) := Int.emod_nonneg q hNposZ.ne'
  have hltZ : q % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos q hNposZ
  let qf : Fin N := ⟨(q % (N : ℤ)).toNat, by omega⟩
  have hqf_val : (qf.1 : ℤ) = q % (N : ℤ) := by dsimp [qf]; omega
  have hm0 : qf ≠ 0 := by
    intro h0
    apply hq
    have hv : qf.1 = 0 := congrArg Fin.val h0
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hlt := hstab qf hm0
  rw [stabilityEigenvalue_kRingVec_eq, kRingHat_complete hk, kRingHat_complete hk,
    kRingHat_complete hk] at hlt
  have hdvd_sub : (N : ℤ) ∣ (q - (qf.1 : ℤ)) :=
    ⟨q / (N : ℤ), by have := Int.emod_add_mul_ediv q (N : ℤ); omega⟩
  simp only [hq, hdvd_sub, ↓reduceIte] at hlt
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  split_ifs at hlt <;> nlinarith

/-- **Uniqueness of phase synchronization on complete $k$-ring networks**: for every $N \ge 3$,
$k \ge \lfloor N / 2 \rfloor$, and $\varepsilon > 0$, `IsOnlySyncLinearlyStable N ε (kRingVec N k)`
holds. -/
theorem isOnlySyncLinearlyStable_kRingVec_of_half_le {N k : ℕ} [NeZero N] (hN : 3 ≤ N)
    (hk : N / 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    IsOnlySyncLinearlyStable N ε (kRingVec N k) := by
  intro q
  constructor
  · intro hstab
    by_contra hq
    exact not_isQStateLinearlyStable_kRingVec_of_half_le hN hk hε hq hstab
  · rintro ⟨c, rfl⟩
    intro m hm
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_complete hk, kRingHat_complete hk,
      kRingHat_complete hk]
    have hm_ndvd : ¬ (N : ℤ) ∣ (m : ℤ) := by
      rintro ⟨t, ht⟩
      apply hm
      ext
      simp only [Fin.val_zero]
      have hlt : (m : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m.isLt
      have hnn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg _
      have ht0 : t = 0 := by nlinarith [(Nat.cast_pos (α := ℤ)).mpr (NeZero.pos N)]
      subst ht0; omega
    have h1 : ¬ (N : ℤ) ∣ ((N : ℤ) * c + (m : ℤ)) := fun ⟨t, ht⟩ ↦
      hm_ndvd ⟨t - c, by linarith⟩
    have h2 : ¬ (N : ℤ) ∣ ((N : ℤ) * c - (m : ℤ)) := fun ⟨t, ht⟩ ↦
      hm_ndvd ⟨c - t, by linarith⟩
    have h0 : (N : ℤ) ∣ ((N : ℤ) * c) := ⟨c, rfl⟩
    simp only [h1, h2, h0]
    norm_num at *
    have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    nlinarith

/-- **Discrete critical connectivity witness on $N = 10$**: at $k = 2$ the $1$-twisted state
$q = 1$ is linearly stable, whereas at $k = 3 < 10 / 2$ the $q = 1$ state is already linearly
unstable and phase synchronization ($q = 0$) is the unique linearly stable $q$-state modulo $10$. -/
theorem kring_10_critical_connectivity {ε : ℝ} (hε : 0 < ε) :
    IsQStateLinearlyStable 10 ε (kRingVec 10 2) 1 ∧
      ¬ IsQStateLinearlyStable 10 ε (kRingVec 10 3) 1 ∧
      IsOnlySyncLinearlyStable 10 ε (kRingVec 10 3) := by
  have hcos_lt : ∀ {q : ℤ} {m : Fin 10},
      (∑ j : Fin 2,
        (cosTwoPiIntApprox 10 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 10 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 10 (q * ((j.1 : ℤ) + 1))) + 40 < 0) →
      stabilityEigenvalue 10 ε (kRingVec 10 2) m q < 0 := by
    intro q m hcert
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by decide),
      kRingHat_eq_two_sum_cos (by decide), kRingHat_eq_two_sum_cos (by decide)]
    have hcomb :
        (2 * ∑ j : Fin 2,
            Real.cos (2 * Real.pi * ((q + (m.1 : ℤ) : ℤ) : ℝ) *
              ((j.1 + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) +
          2 * ∑ j : Fin 2,
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ) : ℤ) : ℝ) *
              ((j.1 + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) / 2 -
            2 * ∑ j : Fin 2,
              Real.cos (2 * Real.pi * (q : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) =
        ∑ j : Fin 2,
          (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) -
            2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring_nf
    rw [hcomb]
    suffices hsum : ∑ j : Fin 2,
        (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ))) < 0 from
      mul_neg_of_pos_of_neg hε hsum
    have hsum1 := sum_int_mul_neg_of_approx Finset.univ
      (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun j : Fin 2 ↦
        cosTwoPiIntApprox 10 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 10 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 10 (q * ((j.1 : ℤ) + 1)))
      (fun j : Fin 2 ↦
        Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)))
      (by positivity : (0 : ℝ) < 10 ^ 6) (E := 20)
      (by
        intro j _
        have h1 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 10) (by decide)
          ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
        have h2 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 10) (by decide)
          ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
        have h3 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 10) (by decide)
          (q * ((j.1 : ℤ) + 1))
        rw [Nat.cast_ofNat, abs_le] at h1 h2 h3
        rw [abs_le]
        push_cast at h1 h2 h3 ⊢
        constructor <;> linarith)
      (by
        have hE : 20 * ∑ _ : Fin 2, |(1 : ℤ)| = 40 := by decide
        simp only [one_mul]
        omega)
    simpa only [Int.cast_one, one_mul] using hsum1
  have hcert_2_1 : ∀ m : Fin 10, m ≠ 0 →
      ∑ j : Fin 2,
        (cosTwoPiIntApprox 10 ((1 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 10 ((1 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 10 (1 * ((j.1 : ℤ) + 1))) + 40 < 0 := by decide
  have hstab_2_1 : IsQStateLinearlyStable 10 ε (kRingVec 10 2) 1 :=
    fun m hm ↦ hcos_lt (hcert_2_1 m hm)
  have hcos_gt : ∀ {q : ℤ} {m : Fin 10},
      60 < ∑ j : Fin 3,
        (cosTwoPiIntApprox 10 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 10 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 10 (q * ((j.1 : ℤ) + 1))) →
      0 < stabilityEigenvalue 10 ε (kRingVec 10 3) m q := by
    intro q m hcert
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by decide),
      kRingHat_eq_two_sum_cos (by decide), kRingHat_eq_two_sum_cos (by decide)]
    have hcomb :
        (2 * ∑ j : Fin 3,
            Real.cos (2 * Real.pi * ((q + (m.1 : ℤ) : ℤ) : ℝ) *
              ((j.1 + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) +
          2 * ∑ j : Fin 3,
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ) : ℤ) : ℝ) *
              ((j.1 + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) / 2 -
            2 * ∑ j : Fin 3,
              Real.cos (2 * Real.pi * (q : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) =
        ∑ j : Fin 3,
          (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) -
            2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring_nf
    rw [hcomb]
    suffices hpos : 0 < ∑ j : Fin 3,
        (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ))) from
      mul_pos hε hpos
    have hpos1 := sum_int_mul_pos_of_approx Finset.univ
      (fun _ : Fin 3 ↦ (1 : ℤ))
      (fun j : Fin 3 ↦
        cosTwoPiIntApprox 10 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 10 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 10 (q * ((j.1 : ℤ) + 1)))
      (fun j : Fin 3 ↦
        Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((10 : ℕ) : ℝ)))
      (by positivity : (0 : ℝ) < 10 ^ 6) (E := 20)
      (by
        intro j _
        have h1 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 10) (by decide)
          ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
        have h2 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 10) (by decide)
          ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
        have h3 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 10) (by decide)
          (q * ((j.1 : ℤ) + 1))
        rw [Nat.cast_ofNat, abs_le] at h1 h2 h3
        rw [abs_le]
        push_cast at h1 h2 h3 ⊢
        constructor <;> linarith)
      (by
        have hE : 20 * ∑ _ : Fin 3, |(1 : ℤ)| = 60 := by decide
        simp only [one_mul]
        omega)
    simpa only [Int.cast_one, one_mul] using hpos1
  have hinstab_3_1 : ¬ IsQStateLinearlyStable 10 ε (kRingVec 10 3) 1 := by
    intro hstab
    have hlt := hstab ⟨1, by decide⟩ (by decide)
    have hgt := hcos_gt (q := 1) (m := ⟨1, by decide⟩) (by decide)
    linarith
  have honly : IsOnlySyncLinearlyStable 10 ε (kRingVec 10 3) := by
    intro q
    constructor
    · intro hstab
      by_contra hq
      obtain ⟨r, hr_lt, hr_mod⟩ : ∃ r : Fin 10, r ≠ 0 ∧
          (q % 10 = (r.1 : ℤ)) := by
        have hnn : 0 ≤ q % 10 := Int.emod_nonneg q (by decide)
        have hlt10 : q % 10 < 10 := Int.emod_lt_of_pos q (by decide)
        refine ⟨⟨(q % 10).toNat, by omega⟩, ?_, ?_⟩
        · intro h0
          apply hq
          have hv : (q % 10).toNat = 0 := congrArg Fin.val h0
          exact Int.dvd_of_emod_eq_zero (by omega)
        · dsimp; omega
      have hper : ∀ m : Fin 10,
          stabilityEigenvalue 10 ε (kRingVec 10 3) m q =
            stabilityEigenvalue 10 ε (kRingVec 10 3) m (r.1 : ℤ) := by
        intro m
        have hcos_mod : ∀ z : ℤ,
            kRingHat 10 3 z = kRingHat 10 3 (z % 10) := by
          intro z
          simp only [kRingHat_def]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1
          let t : ℤ := z / 10
          have hmod : z % 10 = z - 10 * t := by linarith [Int.emod_add_mul_ediv z 10]
          have hmodR : ((z % 10 : ℤ) : ℝ) = (z : ℝ) - 10 * (t : ℝ) := by exact_mod_cast hmod
          have hang : 2 * Real.pi * ((z % 10 : ℤ) : ℝ) * (s : ℝ) / ((10 : ℕ) : ℝ) =
              2 * Real.pi * (z : ℝ) * (s : ℝ) / ((10 : ℕ) : ℝ) +
                ((-t * (s : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hmodR]; push_cast; field_simp; ring
          rw [hang, Real.cos_add_int_mul_two_pi]
        rw [stabilityEigenvalue_kRingVec_eq, stabilityEigenvalue_kRingVec_eq,
          hcos_mod (q + (m : ℤ)), hcos_mod (q - (m : ℤ)), hcos_mod q,
          hcos_mod ((r.1 : ℤ) + (m : ℤ)), hcos_mod ((r.1 : ℤ) - (m : ℤ)), hcos_mod (r.1 : ℤ)]
        have h1 : (q + (m : ℤ)) % 10 = ((r.1 : ℤ) + (m : ℤ)) % 10 := by omega
        have h2 : (q - (m : ℤ)) % 10 = ((r.1 : ℤ) - (m : ℤ)) % 10 := by omega
        have h0 : q % 10 = (r.1 : ℤ) % 10 := by omega
        rw [h1, h2, h0]
      have hstab_r : IsQStateLinearlyStable 10 ε (kRingVec 10 3) (r.1 : ℤ) := by
        intro m hm
        rw [← hper m]
        exact hstab m hm
      have hstab_neg_r : IsQStateLinearlyStable 10 ε (kRingVec 10 3) (-(r.1 : ℤ)) :=
        (isQStateLinearlyStable_neg 10 ε (kRingVec 10 3) (r.1 : ℤ)).mpr hstab_r
      have hnot2 : ¬ IsQStateLinearlyStable 10 ε (kRingVec 10 3) 2 := by
        intro h2
        have hlt2 := h2 ⟨1, by decide⟩ (by decide)
        have hgt2 := hcos_gt (q := 2) (m := ⟨1, by decide⟩) (by decide)
        linarith
      have hnot3 : ¬ IsQStateLinearlyStable 10 ε (kRingVec 10 3) 3 := by
        intro h3
        have hlt3 := h3 ⟨2, by decide⟩ (by decide)
        have hgt3 := hcos_gt (q := 3) (m := ⟨2, by decide⟩) (by decide)
        linarith
      have hnot4 : ¬ IsQStateLinearlyStable 10 ε (kRingVec 10 3) 4 := by
        intro h4
        have hlt4 := h4 ⟨4, by decide⟩ (by decide)
        have hgt4 := hcos_gt (q := 4) (m := ⟨4, by decide⟩) (by decide)
        linarith
      have hnot5 : ¬ IsQStateLinearlyStable 10 ε (kRingVec 10 3) 5 := by
        intro h5
        have hlt5 := h5 ⟨2, by decide⟩ (by decide)
        have hgt5 := hcos_gt (q := 5) (m := ⟨2, by decide⟩) (by decide)
        linarith
      have hstab_mod : ∀ (a b : ℤ), a % 10 = b % 10 →
          IsQStateLinearlyStable 10 ε (kRingVec 10 3) a →
          IsQStateLinearlyStable 10 ε (kRingVec 10 3) b := by
        intro a b hab hst m hm
        have hcos_mod : ∀ z : ℤ, kRingHat 10 3 z = kRingHat 10 3 (z % 10) := by
          intro z
          simp only [kRingHat_def]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1
          let t : ℤ := z / 10
          have hmod : z % 10 = z - 10 * t := by linarith [Int.emod_add_mul_ediv z 10]
          have hmodR : ((z % 10 : ℤ) : ℝ) = (z : ℝ) - 10 * (t : ℝ) := by exact_mod_cast hmod
          have hang : 2 * Real.pi * ((z % 10 : ℤ) : ℝ) * (s : ℝ) / ((10 : ℕ) : ℝ) =
              2 * Real.pi * (z : ℝ) * (s : ℝ) / ((10 : ℕ) : ℝ) +
                ((-t * (s : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hmodR]; push_cast; field_simp; ring
          rw [hang, Real.cos_add_int_mul_two_pi]
        have hper : stabilityEigenvalue 10 ε (kRingVec 10 3) m a =
            stabilityEigenvalue 10 ε (kRingVec 10 3) m b := by
          rw [stabilityEigenvalue_kRingVec_eq, stabilityEigenvalue_kRingVec_eq,
            hcos_mod (a + (m : ℤ)), hcos_mod (a - (m : ℤ)), hcos_mod a,
            hcos_mod (b + (m : ℤ)), hcos_mod (b - (m : ℤ)), hcos_mod b, hab]
          have h1 : (a + (m : ℤ)) % 10 = (b + (m : ℤ)) % 10 := by omega
          have h2 : (a - (m : ℤ)) % 10 = (b - (m : ℤ)) % 10 := by omega
          rw [h1, h2]
        rw [← hper]
        exact hst m hm
      fin_cases r
      · exact absurd rfl hr_lt
      · exact hinstab_3_1 hstab_r
      · exact hnot2 hstab_r
      · exact hnot3 hstab_r
      · exact hnot4 hstab_r
      · exact hnot5 hstab_r
      · exact hnot4 (hstab_mod (-6) 4 (by decide) hstab_neg_r)
      · exact hnot3 (hstab_mod (-7) 3 (by decide) hstab_neg_r)
      · exact hnot2 (hstab_mod (-8) 2 (by decide) hstab_neg_r)
      · exact hinstab_3_1 (hstab_mod (-9) 1 (by decide) hstab_neg_r)
    · rintro ⟨c, rfl⟩
      have hstab_mod0 : ∀ (a b : ℤ), a % 10 = b % 10 →
          IsQStateLinearlyStable 10 ε (kRingVec 10 3) a →
          IsQStateLinearlyStable 10 ε (kRingVec 10 3) b := by
        intro a b hab hst m hm
        have hcos_mod : ∀ z : ℤ, kRingHat 10 3 z = kRingHat 10 3 (z % 10) := by
          intro z
          simp only [kRingHat_def]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1
          let t : ℤ := z / 10
          have hmod : z % 10 = z - 10 * t := by linarith [Int.emod_add_mul_ediv z 10]
          have hmodR : ((z % 10 : ℤ) : ℝ) = (z : ℝ) - 10 * (t : ℝ) := by exact_mod_cast hmod
          have hang : 2 * Real.pi * ((z % 10 : ℤ) : ℝ) * (s : ℝ) / ((10 : ℕ) : ℝ) =
              2 * Real.pi * (z : ℝ) * (s : ℝ) / ((10 : ℕ) : ℝ) +
                ((-t * (s : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hmodR]; push_cast; field_simp; ring
          rw [hang, Real.cos_add_int_mul_two_pi]
        have hper : stabilityEigenvalue 10 ε (kRingVec 10 3) m a =
            stabilityEigenvalue 10 ε (kRingVec 10 3) m b := by
          rw [stabilityEigenvalue_kRingVec_eq, stabilityEigenvalue_kRingVec_eq,
            hcos_mod (a + (m : ℤ)), hcos_mod (a - (m : ℤ)), hcos_mod a,
            hcos_mod (b + (m : ℤ)), hcos_mod (b - (m : ℤ)), hcos_mod b, hab]
          have h1 : (a + (m : ℤ)) % 10 = (b + (m : ℤ)) % 10 := by omega
          have h2 : (a - (m : ℤ)) % 10 = (b - (m : ℤ)) % 10 := by omega
          rw [h1, h2]
        rw [← hper]
        exact hst m hm
      exact hstab_mod0 0 (10 * c) (by omega)
        (isQStateLinearlyStable_kRingVec_zero (N := 10) (k := 3) (by decide) (by decide) hε)
  exact ⟨hstab_2_1, hinstab_3_1, honly⟩

/-! ### Section 4: Finite vs. Continuum Limit Stability Contrast ($N = 21, k = 2$) -/

/-- Continuum-limit kernel Fourier transform
$\hat{H}_{\mathrm{cont}}(z) = \frac{\sin(2\pi z k / N)}{2\pi z k / N}$ (with value $1$ at
$z = 0$). -/
noncomputable def continuumKernelHat (N k : ℕ) (z : ℤ) : ℝ :=
  if z = 0 then 1
  else Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) /
    (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ))

theorem continuumKernelHat_def (N k : ℕ) (z : ℤ) :
    continuumKernelHat N k z =
      if z = 0 then 1
      else Real.sin (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) /
        (2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) := rfl

@[simp, grind =] theorem continuumKernelHat_zero (N k : ℕ) :
    continuumKernelHat N k 0 = 1 := rfl

@[simp, grind =] theorem continuumKernelHat_neg (N k : ℕ) (z : ℤ) :
    continuumKernelHat N k (-z) = continuumKernelHat N k z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hneg : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [continuumKernelHat_def, hz, hneg, ↓reduceIte, Int.cast_neg]
    have hang : 2 * Real.pi * (-(z : ℝ)) * (k : ℝ) / (N : ℝ) =
        -(2 * Real.pi * (z : ℝ) * (k : ℝ) / (N : ℝ)) := by ring
    rw [hang, Real.sin_neg, neg_div_neg_eq]

/-- Continuum-limit linear stability eigenvalue
$\lambda_{m,q}^{\mathrm{cont}} = \varepsilon (\frac{\hat{H}_{\mathrm{cont}}(q+m) +
\hat{H}_{\mathrm{cont}}(q-m)}{2} - \hat{H}_{\mathrm{cont}}(q))$. -/
noncomputable def continuumStabilityEigenvalue (N k : ℕ) (ε : ℝ) (m q : ℤ) : ℝ :=
  ε * ((continuumKernelHat N k (q + m) + continuumKernelHat N k (q - m)) / 2 -
    continuumKernelHat N k q)

theorem continuumStabilityEigenvalue_def (N k : ℕ) (ε : ℝ) (m q : ℤ) :
    continuumStabilityEigenvalue N k ε m q =
      ε * ((continuumKernelHat N k (q + m) + continuumKernelHat N k (q - m)) / 2 -
        continuumKernelHat N k q) := rfl

/-- Continuum-limit linear stability predicate for $q$-states on a $k$-ring network. -/
def IsContinuumQStateLinearlyStable (N k : ℕ) [NeZero N] (ε : ℝ) (q : ℤ) : Prop :=
  ∀ m : Fin N, m ≠ 0 → continuumStabilityEigenvalue N k ε m q < 0

theorem isContinuumQStateLinearlyStable_def (N k : ℕ) [NeZero N] (ε : ℝ) (q : ℤ) :
    IsContinuumQStateLinearlyStable N k ε q =
      (∀ m : Fin N, m ≠ 0 → continuumStabilityEigenvalue N k ε m q < 0) := rfl

private lemma continuumKernelHat_21_2_bounds (z : ℤ) (hz : z ≠ 0) :
    let s : ℤ := sinPiRatApprox (4 * |z|) 21
    let d_lo : ℝ := 4 * ((|z| : ℤ) : ℝ) * 31415926 / (21 * 10 ^ 7)
    let d_hi : ℝ := 4 * ((|z| : ℤ) : ℝ) * 31415927 / (21 * 10 ^ 7)
    let d_up : ℝ := if 0 ≤ s + 10 then d_lo else d_hi
    (0 ≤ s - 10 → ((s : ℝ) / 10 ^ 6 - 1 / 10 ^ 5) / d_hi ≤ continuumKernelHat 21 2 z) ∧
      continuumKernelHat 21 2 z ≤ ((s : ℝ) / 10 ^ 6 + 1 / 10 ^ 5) / d_up := by
  have heq : continuumKernelHat 21 2 z = continuumKernelHat 21 2 |z| := by
    rcases le_total 0 z with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_nonpos hneg, continuumKernelHat_neg]
  have habs_ne : |z| ≠ 0 := abs_ne_zero.mpr hz
  have habs_pos : (0 : ℝ) < ((|z| : ℤ) : ℝ) := Int.cast_pos.mpr (abs_pos.mpr hz)
  rw [heq]
  simp only [continuumKernelHat_def, habs_ne, ↓reduceIte]
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  have hsin := abs_sin_pi_mul_int_div_sub_approx_le (den := 21) (by decide) (4 * |z|)
  have hang : 2 * Real.pi * ((|z| : ℤ) : ℝ) * ((2 : ℕ) : ℝ) / ((21 : ℕ) : ℝ) =
      Real.pi * (((4 * |z| : ℤ) : ℝ)) / ((21 : ℕ) : ℝ) := by push_cast; ring
  rw [hang]
  rw [abs_le] at hsin
  set num : ℝ := Real.sin (Real.pi * (((4 * |z| : ℤ) : ℝ)) / ((21 : ℕ) : ℝ))
  set den : ℝ := Real.pi * (((4 * |z| : ℤ) : ℝ)) / ((21 : ℕ) : ℝ)
  set sZ : ℤ := sinPiRatApprox (4 * |z|) 21
  set s : ℝ := (sZ : ℝ) / 10 ^ 6
  set d_lo : ℝ := 4 * ((|z| : ℤ) : ℝ) * 31415926 / (21 * 10 ^ 7)
  set d_hi : ℝ := 4 * ((|z| : ℤ) : ℝ) * 31415927 / (21 * 10 ^ 7)
  have hd_lo_pos : 0 < d_lo := by dsimp [d_lo]; positivity
  have hd_lo_le : d_lo ≤ den := by
    dsimp [d_lo, den]; push_cast at habs_pos ⊢
    have : (31415926 : ℝ) / 10 ^ 7 < Real.pi := by linarith
    nlinarith
  have hd_le_hi : den ≤ d_hi := by
    dsimp [d_hi, den]; push_cast at habs_pos ⊢
    have : Real.pi < (31415927 : ℝ) / 10 ^ 7 := by linarith
    nlinarith
  have hden_pos : 0 < den := lt_of_lt_of_le hd_lo_pos hd_lo_le
  constructor
  · intro hs_ge
    have hs_ge' : 10 ≤ sZ := by omega
    have hs_geR : (10 : ℝ) ≤ (sZ : ℝ) := by exact_mod_cast hs_ge'
    have hp : 0 ≤ s - 1 / 10 ^ 5 := by dsimp [s]; linarith
    have h1 : (s - 1 / 10 ^ 5) / d_hi ≤ (s - 1 / 10 ^ 5) / den :=
      div_le_div_of_nonneg_left hp hden_pos hd_le_hi
    have h2 : (s - 1 / 10 ^ 5) / den ≤ num / den :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    exact h1.trans h2
  · have h1 : num / den ≤ (s + 1 / 10 ^ 5) / den :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h2 : (s + 1 / 10 ^ 5) / den ≤ (s + 1 / 10 ^ 5) / (if 0 ≤ sZ + 10 then d_lo else d_hi) := by
      split_ifs with hsign
      · have hsignR : (0 : ℝ) ≤ (sZ : ℝ) + 10 := by exact_mod_cast hsign
        have hp : 0 ≤ s + 1 / 10 ^ 5 := by dsimp [s]; linarith
        exact div_le_div_of_nonneg_left hp hd_lo_pos hd_lo_le
      · have hsign' : sZ + 10 < 0 := not_le.mp hsign
        have hsignR : (sZ : ℝ) + 10 < 0 := by exact_mod_cast hsign'
        have hn : s + 1 / 10 ^ 5 ≤ 0 := by dsimp [s]; linarith
        rw [div_le_div_iff₀ hden_pos (lt_of_lt_of_le hden_pos hd_le_hi)]
        exact mul_le_mul_of_nonpos_left hd_le_hi hn
    exact h1.trans h2

/-- **Finite vs. continuum limit stability contrast ($N = 21, k = 2$)**: for every coupling
strength $\varepsilon > 0$ on the $N = 21, k = 2$ ring graph, the finite discrete criterion predicts
that $q \in \{0, \pm 1, \pm 2\}$ are linearly stable while $q = 3$ is linearly unstable, whereas
the continuum limit predicts $q = 3$ to be linearly stable. -/
theorem kring_21_2_finite_vs_continuum {ε : ℝ} (hε : 0 < ε) :
    (∀ q ∈ ({0, 1, 2, -1, -2} : Finset ℤ), IsQStateLinearlyStable 21 ε (kRingVec 21 2) q) ∧
      ¬ IsQStateLinearlyStable 21 ε (kRingVec 21 2) 3 ∧
      IsContinuumQStateLinearlyStable 21 2 ε 3 := by
  have hfin_q : ∀ q : ℤ, q ∈ ({1, 2} : Finset ℤ) →
      IsQStateLinearlyStable 21 ε (kRingVec 21 2) q := by
    intro q hq m hm
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by decide),
      kRingHat_eq_two_sum_cos (by decide), kRingHat_eq_two_sum_cos (by decide)]
    have hcomb :
        (2 * ∑ j : Fin 2,
            Real.cos (2 * Real.pi * ((q + (m.1 : ℤ) : ℤ) : ℝ) *
              ((j.1 + 1 : ℕ) : ℝ) / ((21 : ℕ) : ℝ)) +
          2 * ∑ j : Fin 2,
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ) : ℤ) : ℝ) *
              ((j.1 + 1 : ℕ) : ℝ) / ((21 : ℕ) : ℝ))) / 2 -
            2 * ∑ j : Fin 2,
              Real.cos (2 * Real.pi * (q : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / ((21 : ℕ) : ℝ)) =
        ∑ j : Fin 2,
          (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)) -
            2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring_nf
    rw [hcomb]
    suffices hsum : ∑ j : Fin 2,
        (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ))) < 0 from
      mul_neg_of_pos_of_neg hε hsum
    have hsum1 := sum_int_mul_neg_of_approx Finset.univ
      (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun j : Fin 2 ↦
        cosTwoPiIntApprox 21 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 21 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 21 (q * ((j.1 : ℤ) + 1)))
      (fun j : Fin 2 ↦
        Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / ((21 : ℕ) : ℝ)))
      (by positivity : (0 : ℝ) < 10 ^ 6) (E := 20)
      (by
        intro j _
        have h1 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 21) (by decide)
          ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
        have h2 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 21) (by decide)
          ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
        have h3 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 21) (by decide)
          (q * ((j.1 : ℤ) + 1))
        rw [Nat.cast_ofNat, abs_le] at h1 h2 h3
        rw [abs_le]
        push_cast at h1 h2 h3 ⊢
        constructor <;> linarith)
      (by
        have hcert1 : ∀ m : Fin 21, m ≠ 0 →
            ∑ j : Fin 2, (1 : ℤ) *
              (cosTwoPiIntApprox 21 ((1 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
                cosTwoPiIntApprox 21 ((1 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
                2 * cosTwoPiIntApprox 21 (1 * ((j.1 : ℤ) + 1))) +
              20 * ∑ _ : Fin 2, |(1 : ℤ)| < 0 := by decide
        have hcert2 : ∀ m : Fin 21, m ≠ 0 →
            ∑ j : Fin 2, (1 : ℤ) *
              (cosTwoPiIntApprox 21 ((2 + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
                cosTwoPiIntApprox 101 0 - cosTwoPiIntApprox 101 0 +
                cosTwoPiIntApprox 21 ((2 - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
                2 * cosTwoPiIntApprox 21 (2 * ((j.1 : ℤ) + 1))) +
              20 * ∑ _ : Fin 2, |(1 : ℤ)| < 0 := by decide
        fin_cases hq
        · exact hcert1 m hm
        · simpa only [add_sub_cancel_right] using hcert2 m hm)
    simpa only [Int.cast_one, one_mul] using hsum1
  have hfin_all : ∀ q ∈ ({0, 1, 2, -1, -2} : Finset ℤ),
      IsQStateLinearlyStable 21 ε (kRingVec 21 2) q := by
    intro q hq
    fin_cases hq
    · exact isQStateLinearlyStable_kRingVec_zero (N := 21) (k := 2) (by decide) (by decide) hε
    · exact hfin_q 1 (by decide)
    · exact hfin_q 2 (by decide)
    · exact (isQStateLinearlyStable_neg 21 ε (kRingVec 21 2) 1).mpr (hfin_q 1 (by decide))
    · exact (isQStateLinearlyStable_neg 21 ε (kRingVec 21 2) 2).mpr (hfin_q 2 (by decide))
  have hinstab3 : ¬ IsQStateLinearlyStable 21 ε (kRingVec 21 2) 3 := by
    intro hstab
    have hlt := hstab ⟨1, by decide⟩ (by decide)
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by decide),
      kRingHat_eq_two_sum_cos (by decide), kRingHat_eq_two_sum_cos (by decide)] at hlt
    have hpos := kring_21_2_mode_3_1_instability_sum_pos
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hlt
    norm_num at hlt
    rw [show 2 * Real.pi * 4 * 2 / 21 = 2 * Real.pi * 8 / 21 by ring,
      show 2 * Real.pi * 2 * 2 / 21 = 2 * Real.pi * 4 / 21 by ring,
      show 2 * Real.pi * 3 * 2 / 21 = 2 * Real.pi * 6 / 21 by ring] at hlt
    nlinarith
  have hcont3 : IsContinuumQStateLinearlyStable 21 2 ε 3 := by
    intro m hm
    rw [continuumStabilityEigenvalue_def]
    suffices hdiff :
        (continuumKernelHat 21 2 (3 + (m.1 : ℤ)) + continuumKernelHat 21 2 (3 - (m.1 : ℤ))) / 2 -
          continuumKernelHat 21 2 3 < 0 from
      mul_neg_of_pos_of_neg hε hdiff
    have h3_bounds := (continuumKernelHat_21_2_bounds 3 (by decide)).1 (by decide)
    have h3_lo : (54300 : ℝ) / 10 ^ 5 ≤ continuumKernelHat 21 2 3 := by
      have hv3 : (974920 : ℤ) ≤ sinPiRatApprox (4 * |3|) 21 := by decide
      have hv3R : (974920 : ℝ) ≤ (sinPiRatApprox (4 * |3|) 21 : ℝ) := by exact_mod_cast hv3
      norm_num at h3_bounds hv3R ⊢
      linarith
    by_cases hm3 : m.1 = 3
    · rw [hm3, Nat.cast_ofNat]
      have h6_bounds := (continuumKernelHat_21_2_bounds 6 (by decide)).2
      have h6_hi : continuumKernelHat 21 2 6 ≤ -(12000 : ℝ) / 10 ^ 5 := by
        have hv6 : sinPiRatApprox (4 * |6|) 21 ≤ (-433880 : ℤ) := by decide
        have hv6R : (sinPiRatApprox (4 * |6|) 21 : ℝ) ≤ (-433880 : ℝ) := by exact_mod_cast hv6
        have hneg6 : ¬ ((0 : ℤ) ≤ sinPiRatApprox 24 21 + 10) := by decide
        norm_num at h6_bounds hv6R ⊢
        simp only [hneg6, ↓reduceIte] at h6_bounds
        linarith
      have h0 : continuumKernelHat 21 2 (3 - 3) = 1 := by simp
      rw [h0]
      linarith
    · have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero (fun h ↦ hm (Fin.ext h))
      have hm_lt : m.1 < 21 := m.isLt
      have hp_ne : 3 + (m.1 : ℤ) ≠ 0 := by omega
      have hq_ne : 3 - (m.1 : ℤ) ≠ 0 := by omega
      let hiApprox (z : ℤ) : ℤ :=
        let s := sinPiRatApprox (4 * |z|) 21
        let d := if 0 ≤ s + 10 then 4 * |z| * 31415926 else 4 * |z| * 31415927
        (s + 10) * 210000000 / d + 1
      have hhi_le : ∀ z : ℤ, z ≠ 0 →
          continuumKernelHat 21 2 z ≤ (hiApprox z : ℝ) / 10 ^ 6 := by
        intro z hz
        have hb := (continuumKernelHat_21_2_bounds z hz).2
        set sZ := sinPiRatApprox (4 * |z|) 21
        set dZ := if 0 ≤ sZ + 10 then 4 * |z| * 31415926 else 4 * |z| * 31415927
        have habs_pos : (0 : ℤ) < dZ := by
          have : 0 < |z| := abs_pos.mpr hz
          dsimp [dZ]
          split_ifs <;> positivity
        have hdiv_le :
            (((sZ + 10) * 210000000 : ℤ) : ℝ) / ((dZ : ℤ) : ℝ) ≤
              ((sZ + 10) * 210000000 / dZ : ℤ) + 1 := by
          rw [div_le_iff₀ (by exact_mod_cast habs_pos)]
          have hltZ := Int.lt_ediv_add_one_mul_self ((sZ + 10) * 210000000) habs_pos
          exact_mod_cast hltZ.le
        have hstep : ((sZ : ℝ) / 10 ^ 6 + 1 / 10 ^ 5) /
              ((if 0 ≤ sZ + 10 then 4 * ((|z| : ℤ) : ℝ) * 31415926 / (21 * 10 ^ 7)
                else 4 * ((|z| : ℤ) : ℝ) * 31415927 / (21 * 10 ^ 7))) ≤
            (hiApprox z : ℝ) / 10 ^ 6 := by
          dsimp [hiApprox]
          have hdZ_cast : ((dZ : ℤ) : ℝ) / (21 * 10 ^ 7) =
              if 0 ≤ sZ + 10 then 4 * ((|z| : ℤ) : ℝ) * 31415926 / (21 * 10 ^ 7)
              else 4 * ((|z| : ℤ) : ℝ) * 31415927 / (21 * 10 ^ 7) := by
            dsimp [dZ]
            split_ifs <;> push_cast <;> rfl
          rw [← hdZ_cast]
          push_cast at hdiv_le ⊢
          have hdenR : (0 : ℝ) < ((dZ : ℤ) : ℝ) := by exact_mod_cast habs_pos
          have hid : ((sZ : ℝ) / 10 ^ 6 + 1 / 10 ^ 5) / (((dZ : ℤ) : ℝ) / (21 * 10 ^ 7)) =
              (((sZ : ℝ) + 10) * 210000000 / ((dZ : ℤ) : ℝ)) / 10 ^ 6 := by
            field_simp [hdenR.ne']
            ring
          rw [hid]
          linarith
        exact hb.trans hstep
      have hcert_cont : ∀ m : Fin 21, m.1 ≠ 0 → m.1 ≠ 3 →
          hiApprox (3 + (m.1 : ℤ)) + hiApprox (3 - (m.1 : ℤ)) < 1086000 := by decide
      have hm_ne0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      have hc := hcert_cont m hm_ne0 hm3
      have hcR : (hiApprox (3 + (m.1 : ℤ)) : ℝ) + (hiApprox (3 - (m.1 : ℤ)) : ℝ) < 1086000 := by
        exact_mod_cast hc
      have hp_hi := hhi_le (3 + (m.1 : ℤ)) hp_ne
      have hq_hi := hhi_le (3 - (m.1 : ℤ)) hq_ne
      linarith
  exact ⟨hfin_all, hinstab3, hcont3⟩

end Papers.arxiv_2504_06377
