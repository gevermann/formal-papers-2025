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
# Linear Stability in Networks with Heterogeneous Phase-Lag

Formalizes the Sakaguchi–Kuramoto heterogeneous distance-dependent phase-lag analysis on $k$-ring
networks from Sinha et al., *Geometric perspective of linear stability in finite networks of
nonlinear oscillators* (`arXiv:2504.06377v1`):

1. **Distance-dependent phase-lag generator and matrix**: `distPhaseLagGen`,
   `distPhaseLagGen_symm`, and `distPhaseLagMatrix` ($\phi^{(k)}_{ij} = \pi d_{ij} / k$).
2. **Closed-form cosine-product eigenvalues and universal $q = 0$ instability**:
   `cdtModeRealEigval_kRing_distPhaseLag` and
   `not_isCdtQStateLinearlyStable_kRing_distPhaseLag_zero` (proving that phase synchronization
   $q = 0$ is linearly unstable for every $N \ge 2$, $1 \le k \le \lfloor N / 2 \rfloor$, and
   $\varepsilon > 0$).
3. **Exact stability shift on $N = 101, k = 10$**: `kring_101_10_distPhaseLag_stability`
   (proving that without phase-lag the linearly stable states are $q \in \{0, \pm 1, \pm 2,
   \pm 3\}$ while $q = \pm 4$ is unstable, whereas under $\phi^{(10)}_{ij} = \pi d_{ij} / 10$
   the states $q \in \{0, \pm 1, \pm 2\}$ become unstable while
   $q \in \{\pm 3, \pm 4, \pm 5, \pm 6, \pm 7, \pm 8\}$ are linearly stable).

## Main declarations

* `Papers.«arxiv-2504.06377».distPhaseLagGen`,
  `Papers.«arxiv-2504.06377».distPhaseLagMatrix`,
  `Papers.«arxiv-2504.06377».cdtModeRealEigval_kRing_distPhaseLag`,
  `Papers.«arxiv-2504.06377».not_isCdtQStateLinearlyStable_kRing_distPhaseLag_zero`,
  `Papers.«arxiv-2504.06377».kring_101_10_distPhaseLag_stability`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2504.06377v1`):
- Section 5 ("Linear stability in networks with heterogeneous phase-lag",
  `\label{sec:phase_lag}`, lines 178–201, Fig. `fig:stability_phase_lag`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

open scoped BigOperators Matrix


/-- Distance-dependent phase-lag generator $\psi^{(k)}_r = \pi d_{0r} / k$ for $k$-ring
Sakaguchi–Kuramoto networks. -/
noncomputable def distPhaseLagGen (N k : ℕ) [NeZero N] (r : Fin N) : ℝ :=
  Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ)

theorem distPhaseLagGen_def (N k : ℕ) [NeZero N] (r : Fin N) :
    distPhaseLagGen N k r = Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ) := rfl

@[simp, grind =] theorem distPhaseLagGen_zero (N k : ℕ) [NeZero N] :
    distPhaseLagGen N k 0 = 0 := by
  simp [distPhaseLagGen_def]

/-- Cyclic even symmetry $\psi^{(k)}_{-r} = \psi^{(k)}_r$ of `distPhaseLagGen`. -/
theorem distPhaseLagGen_symm (N k : ℕ) [NeZero N] (r : Fin N) :
    distPhaseLagGen N k (-r) = distPhaseLagGen N k r := by
  simp only [distPhaseLagGen_def, ringDist_zero_neg]

/-- Row-circulant distance-dependent phase-lag matrix $\phi^{(k)}_{ij} = \pi d_{ij} / k$. -/
noncomputable def distPhaseLagMatrix (N k : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (distPhaseLagGen N k)

theorem distPhaseLagMatrix_def (N k : ℕ) [NeZero N] :
    distPhaseLagMatrix N k = Matrix.rowCirculant (distPhaseLagGen N k) := rfl

/-- Closed-form real eigenvalue $\gamma_z$ of the aggregated operator $\bm{K}$ for a $k$-ring
network with distance-dependent phase-lag $\phi^{(k)}_{ij} = \pi d_{ij} / k$:
$\gamma_z = \varepsilon \sum_{r=0}^{N-1} a^{(k)}_r \cos(2\pi z r / N) \cos(\pi d_{0r} / k)$. -/
theorem cdtModeRealEigval_kRing_distPhaseLag {N k : ℕ} [NeZero N] (ε : ℝ) (z : ℤ) :
    cdtModeRealEigval N ε (kRingVec N k) (distPhaseLagGen N k) z =
      ε * ∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
        Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ)) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [cdtModeRealEigval_def]
  congr 1
  have hsplit : (∑ r : Fin N, kRingVec N k r *
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ) + distPhaseLagGen N k r)) =
      (∑ r : Fin N, kRingVec N k r *
          Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
          Real.cos (distPhaseLagGen N k r)) -
        ∑ r : Fin N, kRingVec N k r *
          Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
          Real.sin (distPhaseLagGen N k r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.cos_add]
    ring
  have hsin_odd : (∑ r : Fin N, kRingVec N k r *
        Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
        Real.sin (distPhaseLagGen N k r)) = 0 := by
    have hneg_sum : (∑ r : Fin N, kRingVec N k r *
          Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
          Real.sin (distPhaseLagGen N k r)) =
        -(∑ r : Fin N, kRingVec N k r *
          Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
          Real.sin (distPhaseLagGen N k r)) := by
      calc
        ∑ r : Fin N, kRingVec N k r *
            Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
            Real.sin (distPhaseLagGen N k r)
          = ∑ r : Fin N, kRingVec N k (-r) *
              Real.sin (2 * Real.pi * (z : ℝ) * ((-r : Fin N) : ℝ) / (N : ℝ)) *
              Real.sin (distPhaseLagGen N k (-r)) :=
            (Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun _ ↦ rfl).symm
        _ = ∑ r : Fin N, -(kRingVec N k r *
              Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
              Real.sin (distPhaseLagGen N k r)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [kRingVec_symm, distPhaseLagGen_symm]
            have hsin_neg :
                Real.sin (2 * Real.pi * (z : ℝ) * ((-r : Fin N) : ℝ) / (N : ℝ)) =
                  -Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) := by
              by_cases hr : r = 0
              · subst hr; simp
              · have hr0 : (r : ℕ) ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
                have hcast : (((-r : Fin N) : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := by
                  rw [Fin.val_neg' r, Nat.mod_eq_of_lt (by omega), Nat.cast_sub r.isLt.le]
                have hang : 2 * Real.pi * (z : ℝ) * ((-r : Fin N) : ℝ) / (N : ℝ) =
                    -(2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) +
                      (z : ℝ) * (2 * Real.pi) := by
                  rw [hcast]; field_simp [hNne]; ring
                rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]
            rw [hsin_neg]
            ring
        _ = -(∑ r : Fin N, kRingVec N k r *
              Real.sin (2 * Real.pi * (z : ℝ) * (r : ℝ) / (N : ℝ)) *
              Real.sin (distPhaseLagGen N k r)) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  rw [hsplit, hsin_odd, sub_zero]
  simp only [distPhaseLagGen_def]

/-- Zero-trace sum identity for `cdtModeRealEigval`: whenever $a_0 = 0$, the real eigenvalues
$\gamma_0, \dots, \gamma_{N-1}$ sum to $0$. -/
theorem sum_cdtModeRealEigval_eq_zero_of_diag_zero {N : ℕ} [NeZero N] (ε : ℝ) {a : Fin N → ℝ}
    (ha0 : a 0 = 0) (ψ : Fin N → ℝ) :
    ∑ j : Fin N, cdtModeRealEigval N ε a ψ (j : ℤ) = 0 := by
  have htr :=
    Matrix.CirculantFourier.trace_rowCirculant_eq_sum_circulantEigval (kuramotoAggGen N ε a ψ)
  have htr0 : (Matrix.rowCirculant (kuramotoAggGen N ε a ψ)).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.rowCirculant_apply, sub_self,
      kuramotoAggGen_apply, ha0, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
  rw [htr0] at htr
  have hre := congrArg Complex.re htr
  rw [Complex.zero_re, Complex.re_sum] at hre
  simp_rw [cdtModeRealEigval_eq_re_circulantEigval]
  exact hre.symm

/-- Whenever $a_0 = 0$, the nonzero-mode operator stability eigenvalues at $q = 0$ satisfy
$\sum_{m \neq 0} \lambda_{m,0}^{\mathrm{CDT}} = -N \gamma_0$. -/
theorem sum_cdtStabilityEigenvalue_zero_mode {N : ℕ} [NeZero N] (ε : ℝ) {a : Fin N → ℝ}
    (ha0 : a 0 = 0) (ψ : Fin N → ℝ) :
    ∑ m ∈ Finset.univ.erase (0 : Fin N), cdtStabilityEigenvalue N ε a ψ (m : ℤ) 0 =
      -(N : ℝ) * cdtModeRealEigval N ε a ψ 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ m : Fin N,
      cdtStabilityEigenvalue N ε a ψ (m : ℤ) 0 =
        (cdtModeRealEigval N ε a ψ (m : ℤ) + cdtModeRealEigval N ε a ψ ((-m : Fin N) : ℤ)) / 2 -
          cdtModeRealEigval N ε a ψ 0 := by
    intro m
    rw [cdtStabilityEigenvalue_def, zero_add, zero_sub]
    congr 2
    by_cases hm : m = 0
    · subst hm; simp
    · have hm0 : (m : ℕ) ≠ 0 := fun h0 ↦ hm (Fin.ext h0)
      have hcast : (((-m : Fin N) : ℕ) : ℤ) = -(m : ℤ) + 1 * (N : ℤ) := by
        rw [Fin.val_neg' m, Nat.mod_eq_of_lt (by omega), Nat.cast_sub m.isLt.le]
        ring
      rw [hcast, cdtModeRealEigval_add_mul]
  have hall : ∑ m : Fin N, cdtStabilityEigenvalue N ε a ψ (m : ℤ) 0 =
      -(N : ℝ) * cdtModeRealEigval N ε a ψ 0 := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      Fintype.sum_equiv (Equiv.neg (Fin N))
        (fun x : Fin N ↦ cdtModeRealEigval N ε a ψ ((-x : Fin N) : ℤ))
        (fun x : Fin N ↦ cdtModeRealEigval N ε a ψ (x : ℤ)) (fun _ ↦ rfl),
      sum_cdtModeRealEigval_eq_zero_of_diag_zero ε ha0 ψ]
    simp only [zero_add, zero_div, zero_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, neg_mul]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun m : Fin N ↦ cdtStabilityEigenvalue N ε a ψ (m : ℤ) 0) (Finset.mem_univ (0 : Fin N))
  simp only [Fin.val_zero, Nat.cast_zero, cdtStabilityEigenvalue_zero_mode, zero_add] at hsplit
  linarith [hall, hsplit]

private lemma sum_cos_pi_div_eq_neg_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = -1 := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi / (k : ℝ)
  have hθ_half_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hθ_half_lt : θ / 2 < Real.pi := by
    dsimp [θ]
    have : Real.pi / (k : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
    linarith
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_half_pos hθ_half_lt
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have htel : ∀ r : ℕ,
      2 * Real.sin (θ / 2) * Real.cos (Real.pi * ((r + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.sin (((r + 1 : ℕ) : ℝ) * θ + θ / 2) - Real.sin ((r : ℝ) * θ + θ / 2) := by
    intro r
    have hang : Real.pi * ((r + 1 : ℕ) : ℝ) / (k : ℝ) = ((r + 1 : ℕ) : ℝ) * θ := by
      dsimp [θ]; ring
    rw [hang, Real.sin_add, Real.sin_add]
    have hstep : ((r + 1 : ℕ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
    rw [hstep, Real.sin_add, Real.cos_add, hsin2, hcos2]
    have hsq : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    ring_nf at hsq ⊢
    rw [hsq]
    ring
  have hsum_mul : 2 * Real.sin (θ / 2) *
      ∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) =
      -2 * Real.sin (θ / 2) := by
    rw [Finset.mul_sum]
    simp_rw [htel]
    rw [Fin.sum_univ_eq_sum_range
      (fun r : ℕ ↦ Real.sin (((r + 1 : ℕ) : ℝ) * θ + θ / 2) - Real.sin ((r : ℝ) * θ + θ / 2)),
      Finset.sum_range_sub (fun r : ℕ ↦ Real.sin ((r : ℝ) * θ + θ / 2)) k]
    have hkθ : (k : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp [hkR.ne']
    simp only [Nat.cast_zero, zero_mul, zero_add, hkθ]
    rw [show Real.pi + θ / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi]
    ring
  have h2sin : 2 * Real.sin (θ / 2) ≠ 0 := by linarith
  exact mul_left_cancel₀ h2sin (by linarith)

/-- For every $N \ge 2$, $1 \le k \le N / 2$, and $\varepsilon > 0$, the zero-mode eigenvalue
$\gamma_0$ under distance-dependent phase-lag $\phi_{ij} = \pi d_{ij} / k$ is strictly negative. -/
theorem cdtModeRealEigval_kRing_distPhaseLag_zero_neg {N k : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) {ε : ℝ} (hε : 0 < ε) :
    cdtModeRealEigval N ε (kRingVec N k) (distPhaseLagGen N k) 0 < 0 := by
  have hN0 : N ≠ 0 := by omega
  rw [cdtModeRealEigval_kRing_distPhaseLag]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
  suffices hneg : ∑ r : Fin N, kRingVec N k r *
      Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ)) < 0 from
    mul_neg_of_pos_of_neg hε hneg
  by_cases hlt : 2 * k < N
  · have hsum : (∑ r : Fin N, kRingVec N k r *
          Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ))) =
        2 * ∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      simp only [kRingVec_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hsplit : (Finset.univ.filter fun r : Fin N ↦ 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k) =
          (Finset.univ.filter fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k) ∪
            (Finset.univ.filter fun r : Fin N ↦ N - k ≤ r.1 ∧ r.1 < N) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have hr := r.isLt
        have hdist : ringDist N 0 r = min r.1 (N - r.1) := by
          rw [ringDist_eq_min_abs]
          simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
        rw [hdist]; omega
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k)
          (Finset.univ.filter fun r : Fin N ↦ N - k ≤ r.1 ∧ r.1 < N) := by
        rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsum1 : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k),
            Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ))) =
          ∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        refine Finset.sum_bij (fun (r : Fin N) hr ↦
            (⟨r.1 - 1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩ : Fin k))
          ?_ ?_ ?_ ?_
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
          have hdist : ringDist N 0 r = r.1 := by
            rw [ringDist_eq_min_abs]
            simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
            omega
          rw [hdist]
          congr 3
          have hsub : r.1 - 1 + 1 = r.1 := by omega
          exact congrArg (Nat.cast (R := ℝ)) hsub.symm
      have hsum2 : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ N - k ≤ r.1 ∧ r.1 < N),
            Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ))) =
          ∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        refine Finset.sum_bij (fun (r : Fin N) hr ↦
            (⟨N - r.1 - 1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩ : Fin k))
          ?_ ?_ ?_ ?_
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
          have hr_lt := r.isLt
          have hdist : ringDist N 0 r = N - r.1 := by
            rw [ringDist_eq_min_abs]
            simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
            omega
          rw [hdist]
          congr 3
          have hsub : N - r.1 - 1 + 1 = N - r.1 := by omega
          exact congrArg (Nat.cast (R := ℝ)) hsub.symm
      rw [hsum1, hsum2, two_mul]
    rw [hsum, sum_cos_pi_div_eq_neg_one hk1]
    norm_num
  · have hN2k : N = 2 * k := by omega
    have hsum : (∑ r : Fin N, kRingVec N k r *
          Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ))) =
        (∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ))) +
          ∑ j : Fin (k - 1), Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      simp only [kRingVec_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hsplit : (Finset.univ.filter fun r : Fin N ↦ 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k) =
          (Finset.univ.filter fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k) ∪
            (Finset.univ.filter fun r : Fin N ↦ k + 1 ≤ r.1 ∧ r.1 < N) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have hr := r.isLt
        have hdist : ringDist N 0 r = min r.1 (N - r.1) := by
          rw [ringDist_eq_min_abs]
          simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
        rw [hdist]; omega
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k)
          (Finset.univ.filter fun r : Fin N ↦ k + 1 ≤ r.1 ∧ r.1 < N) := by
        rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hsum1 : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ 1 ≤ r.1 ∧ r.1 ≤ k),
            Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ))) =
          ∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        refine Finset.sum_bij (fun (r : Fin N) hr ↦
            (⟨r.1 - 1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩ : Fin k))
          ?_ ?_ ?_ ?_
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
          have hdist : ringDist N 0 r = r.1 := by
            rw [ringDist_eq_min_abs]
            simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
            omega
          rw [hdist]
          congr 3
          have hsub : r.1 - 1 + 1 = r.1 := by omega
          exact congrArg (Nat.cast (R := ℝ)) hsub.symm
      have hsum2 : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ k + 1 ≤ r.1 ∧ r.1 < N),
            Real.cos (Real.pi * (ringDist N 0 r : ℝ) / (k : ℝ))) =
          ∑ j : Fin (k - 1), Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        refine Finset.sum_bij (fun (r : Fin N) hr ↦
            (⟨N - r.1 - 1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩ : Fin (k - 1)))
          ?_ ?_ ?_ ?_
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
          have hr_lt := r.isLt
          have hdist : ringDist N 0 r = N - r.1 := by
            rw [ringDist_eq_min_abs]
            simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
            omega
          rw [hdist]
          congr 3
          have hsub : N - r.1 - 1 + 1 = N - r.1 := by omega
          exact congrArg (Nat.cast (R := ℝ)) hsub.symm
      rw [hsum1, hsum2]
    have hsplit_k : (∑ j : Fin k, Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ))) =
        (∑ j : Fin (k - 1), Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ))) + (-1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have h1 := sum_cos_pi_div_eq_neg_one hk1
      rw [hk_eq, Fin.sum_univ_castSucc] at h1 ⊢
      have hlast :
          Real.cos (Real.pi * (((Fin.last (k - 1)).1 + 1 : ℕ) : ℝ) / ((k - 1 + 1 : ℕ) : ℝ)) =
          -1 := by
        have hkR : ((k - 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hang : Real.pi * (((Fin.last (k - 1)).1 + 1 : ℕ) : ℝ) / ((k - 1 + 1 : ℕ) : ℝ) =
            Real.pi := by
          simp only [Fin.val_last]
          field_simp [hkR]
        rw [hang, Real.cos_pi]
      simp only [Fin.val_castSucc] at h1 ⊢
      exact congrArg _ hlast
    have hsum1 := sum_cos_pi_div_eq_neg_one hk1
    rw [hsum, hsum1]
    linarith

/-- **Universal destabilization of phase synchronization ($q = 0$) under distance-dependent
phase-lag**: for every $N \ge 2$, every $1 \le k \le \lfloor N / 2 \rfloor$, and every
$\varepsilon > 0$, the phase-synchronized state $q = 0$ is linearly unstable under
$\phi_{ij} = \pi d_{ij} / k$. -/
theorem not_isCdtQStateLinearlyStable_kRing_distPhaseLag_zero {N k : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCdtQStateLinearlyStable N ε (kRingVec N k) (distPhaseLagGen N k) 0 := by
  intro hstab
  have ha0 : kRingVec N k 0 = 0 := by simp [kRingVec_apply]
  have hsum_neg : ∑ m ∈ Finset.univ.erase (0 : Fin N),
      cdtStabilityEigenvalue N ε (kRingVec N k) (distPhaseLagGen N k) (m : ℤ) 0 < 0 := by
    refine Finset.sum_neg ?_
      ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩⟩
    intro m hm
    exact hstab m (Finset.ne_of_mem_erase hm)
  rw [sum_cdtStabilityEigenvalue_zero_mode ε ha0] at hsum_neg
  have hγ0 := cdtModeRealEigval_kRing_distPhaseLag_zero_neg hN hk1 hk2 hε
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

private theorem kring_101_10_distPhaseLag_cert_lo {s : ℤ} (hs : s ∈ ({3, 4, 5} : Finset ℤ))
    {r : ℤ} (hr1 : 1 ≤ r) (hr2 : r ≤ 100) :
    ∑ j : Fin 10, (1 : ℤ) *
      (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
        cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
        2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1))) +
      (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by
  have hc1 : ∀ s ∈ ({3, 4, 5} : Finset ℤ), ∀ r ∈ Finset.Icc (1 : ℤ) 50,
      ∑ j : Fin 10, (1 : ℤ) *
        (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
          cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
          2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1))) +
        (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
  have hc2 : ∀ s ∈ ({3, 4, 5} : Finset ℤ), ∀ r ∈ Finset.Icc (51 : ℤ) 100,
      ∑ j : Fin 10, (1 : ℤ) *
        (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
          cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
          2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1))) +
        (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
  rcases le_or_gt r 50 with h | h
  · exact hc1 s hs r (Finset.mem_Icc.mpr ⟨hr1, h⟩)
  · exact hc2 s hs r (Finset.mem_Icc.mpr ⟨by omega, hr2⟩)

private theorem kring_101_10_distPhaseLag_cert_hi {s : ℤ} (hs : s ∈ ({6, 7, 8} : Finset ℤ))
    {r : ℤ} (hr1 : 1 ≤ r) (hr2 : r ≤ 100) :
    ∑ j : Fin 10, (1 : ℤ) *
      (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
        cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
        2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1))) +
      (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by
  have hc1 : ∀ s ∈ ({6, 7, 8} : Finset ℤ), ∀ r ∈ Finset.Icc (1 : ℤ) 50,
      ∑ j : Fin 10, (1 : ℤ) *
        (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
          cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
          2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1))) +
        (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
  have hc2 : ∀ s ∈ ({6, 7, 8} : Finset ℤ), ∀ r ∈ Finset.Icc (51 : ℤ) 100,
      ∑ j : Fin 10, (1 : ℤ) *
        (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
          cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
          2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1))) +
        (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
  rcases le_or_gt r 50 with h | h
  · exact hc1 s hs r (Finset.mem_Icc.mpr ⟨hr1, h⟩)
  · exact hc2 s hs r (Finset.mem_Icc.mpr ⟨by omega, hr2⟩)

private theorem kring_101_10_noLag_part {ε : ℝ} (hε : 0 < ε) :
    (∀ q ∈ ({0, 1, 2, 3, -1, -2, -3} : Finset ℤ),
      IsQStateLinearlyStable 101 ε (kRingVec 101 10) q) ∧
    ¬ IsQStateLinearlyStable 101 ε (kRingVec 101 10) 4 := by
  have hno_lag_q : ∀ q ∈ ({1, 2, 3} : Finset ℤ),
      IsQStateLinearlyStable 101 ε (kRingVec 101 10) q := by
    intro q hq m hm
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by decide),
      kRingHat_eq_two_sum_cos (by decide), kRingHat_eq_two_sum_cos (by decide)]
    simp only [Nat.cast_ofNat]
    have hcomb :
        (2 * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * ((q + (m.1 : ℤ) : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / 101) +
          2 * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ) : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / 101)) / 2 -
            2 * ∑ j : Fin 10,
              Real.cos (2 * Real.pi * (q : ℝ) * ((j.1 + 1 : ℕ) : ℝ) / 101) =
        ∑ j : Fin 10,
          (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
            2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring_nf
    rw [hcomb]
    suffices hsum : ∑ j : Fin 10,
        (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101)) < 0 from
      mul_neg_of_pos_of_neg hε hsum
    have happrox1 : ∀ (j : Fin 10), j ∈ Finset.univ →
        |(Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
            2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101)) -
          ((cosTwoPiIntApprox 101 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
              cosTwoPiIntApprox 101 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
              2 * cosTwoPiIntApprox 101 (q * ((j.1 : ℤ) + 1)) : ℤ) : ℝ) / 10 ^ 6| ≤
          ((20 : ℤ) : ℝ) / 10 ^ 6 := by
      intro j _
      have h1 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
        ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
      have h2 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
        ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1))
      have h3 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
        (q * ((j.1 : ℤ) + 1))
      rw [Nat.cast_ofNat, abs_le] at h1 h2 h3
      rw [abs_le]
      push_cast at h1 h2 h3 ⊢
      constructor <;> linarith
    have hcert123a : ∀ s ∈ ({1, 2, 3} : Finset ℤ), ∀ r ∈ Finset.Icc (1 : ℤ) 34,
        ∑ j : Fin 10, (1 : ℤ) *
          (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) +
            cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) -
            2 * cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1))) +
          20 * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
    have hcert123b : ∀ s ∈ ({1, 2, 3} : Finset ℤ), ∀ r ∈ Finset.Icc (35 : ℤ) 68,
        ∑ j : Fin 10, (1 : ℤ) *
          (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) +
            cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) -
            2 * cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1))) +
          20 * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
    have hcert123c : ∀ s ∈ ({1, 2, 3} : Finset ℤ), ∀ r ∈ Finset.Icc (69 : ℤ) 100,
        ∑ j : Fin 10, (1 : ℤ) *
          (cosTwoPiIntApprox 101 ((s + r) * ((j.1 : ℤ) + 1)) +
            cosTwoPiIntApprox 101 ((s - r) * ((j.1 : ℤ) + 1)) -
            2 * cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1))) +
          20 * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by decide
    have hcert_m :
        ∑ j : Fin 10, (1 : ℤ) *
          (cosTwoPiIntApprox 101 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
            cosTwoPiIntApprox 101 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
            2 * cosTwoPiIntApprox 101 (q * ((j.1 : ℤ) + 1))) +
          20 * ∑ _ : Fin 10, |(1 : ℤ)| < 0 := by
      have hm_ne : m.1 ≠ 0 := Fin.val_ne_of_ne hm
      have hm_lt : m.1 < 101 := m.isLt
      rcases lt_or_ge m.1 35 with h1 | h23
      · exact hcert123a q hq (m.1 : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rcases lt_or_ge m.1 69 with h2 | h3
        · exact hcert123b q hq (m.1 : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · exact hcert123c q hq (m.1 : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa only [Int.cast_one, one_mul] using sum_int_mul_neg_of_approx Finset.univ
      (fun _ : Fin 10 ↦ (1 : ℤ))
      (fun j : Fin 10 ↦
        cosTwoPiIntApprox 101 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) +
          cosTwoPiIntApprox 101 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) -
          2 * cosTwoPiIntApprox 101 (q * ((j.1 : ℤ) + 1)))
      (fun j : Fin 10 ↦
        Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
          2 * Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101))
      (by positivity : (0 : ℝ) < 10 ^ 6) (E := 20) happrox1 hcert_m
  have hno_lag_all : ∀ q ∈ ({0, 1, 2, 3, -1, -2, -3} : Finset ℤ),
      IsQStateLinearlyStable 101 ε (kRingVec 101 10) q := by
    intro q hq
    fin_cases hq
    · exact isQStateLinearlyStable_kRingVec_zero (by decide) (by decide) hε
    · exact hno_lag_q 1 (by decide)
    · exact hno_lag_q 2 (by decide)
    · exact hno_lag_q 3 (by decide)
    · exact (isQStateLinearlyStable_neg 101 ε (kRingVec 101 10) 1).mpr (hno_lag_q 1 (by decide))
    · exact (isQStateLinearlyStable_neg 101 ε (kRingVec 101 10) 2).mpr (hno_lag_q 2 (by decide))
    · exact (isQStateLinearlyStable_neg 101 ε (kRingVec 101 10) 3).mpr (hno_lag_q 3 (by decide))
  have hno_lag_4 : ¬ IsQStateLinearlyStable 101 ε (kRingVec 101 10) 4 := by
    intro hstab
    have hlt := hstab ⟨1, by decide⟩ (by decide)
    rw [stabilityEigenvalue_kRingVec_eq, kRingHat_eq_two_sum_cos (by decide),
      kRingHat_eq_two_sum_cos (by decide), kRingHat_eq_two_sum_cos (by decide)] at hlt
    simp only [Nat.cast_ofNat, Nat.cast_one] at hlt
    push_cast at hlt
    have hcomb :
        (2 * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * 5 * ((j.1 : ℝ) + 1) / 101) +
          2 * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * 3 * ((j.1 : ℝ) + 1) / 101)) / 2 -
            2 * ∑ j : Fin 10,
              Real.cos (2 * Real.pi * 4 * ((j.1 : ℝ) + 1) / 101) =
        ∑ j : Fin 10,
          (Real.cos (2 * Real.pi * ((4 + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
            Real.cos (2 * Real.pi * ((4 - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
            2 * Real.cos (2 * Real.pi * (4 * ((j.1 : ℤ) + 1) : ℤ) / 101)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have harg5 : ∀ j : Fin 10,
          2 * Real.pi * 5 * ((j.1 : ℝ) + 1) / 101 =
            2 * Real.pi * ((4 + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101 := fun j ↦ by push_cast; ring
      have harg3 : ∀ j : Fin 10,
          2 * Real.pi * 3 * ((j.1 : ℝ) + 1) / 101 =
            2 * Real.pi * ((4 - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101 := fun j ↦ by push_cast; ring
      have harg4 : ∀ j : Fin 10,
          2 * Real.pi * 4 * ((j.1 : ℝ) + 1) / 101 =
            2 * Real.pi * (4 * ((j.1 : ℤ) + 1) : ℤ) / 101 := fun j ↦ by push_cast; ring
      simp_rw [harg5, harg3, harg4]
      ring
    rw [hcomb] at hlt
    have hpos : 0 < ∑ j : Fin 10,
        (Real.cos (2 * Real.pi * ((4 + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
          Real.cos (2 * Real.pi * ((4 - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
          2 * Real.cos (2 * Real.pi * (4 * ((j.1 : ℤ) + 1) : ℤ) / 101)) := by
      have happrox4 : ∀ j ∈ (Finset.univ : Finset (Fin 10)),
          |(Real.cos (2 * Real.pi * ((4 + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
              Real.cos (2 * Real.pi * ((4 - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
              2 * Real.cos (2 * Real.pi * (4 * ((j.1 : ℤ) + 1) : ℤ) / 101)) -
            ((cosTwoPiIntApprox 101 ((4 + 1) * ((j.1 : ℤ) + 1)) +
                cosTwoPiIntApprox 101 ((4 - 1) * ((j.1 : ℤ) + 1)) -
                2 * cosTwoPiIntApprox 101 (4 * ((j.1 : ℤ) + 1)) : ℤ) : ℝ) / 10 ^ 6| ≤
            ((20 : ℤ) : ℝ) / 10 ^ 6 := by
        intro j _
        have h1 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
          ((4 + 1) * ((j.1 : ℤ) + 1))
        have h2 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
          ((4 - 1) * ((j.1 : ℤ) + 1))
        have h3 := abs_cos_two_pi_int_div_sub_approx_le_five (N := 101) (by decide)
          (4 * ((j.1 : ℤ) + 1))
        rw [Nat.cast_ofNat, abs_le] at h1 h2 h3
        rw [abs_le]
        push_cast at h1 h2 h3 ⊢
        constructor <;> linarith
      have hcert4 :
          (20 : ℤ) * ∑ _ : Fin 10, |(1 : ℤ)| <
            ∑ j : Fin 10, (1 : ℤ) *
              (cosTwoPiIntApprox 101 ((4 + 1) * ((j.1 : ℤ) + 1)) +
                cosTwoPiIntApprox 101 ((4 - 1) * ((j.1 : ℤ) + 1)) -
                2 * cosTwoPiIntApprox 101 (4 * ((j.1 : ℤ) + 1))) := by decide
      simpa only [Int.cast_one, one_mul] using sum_int_mul_pos_of_approx Finset.univ
        (fun _ : Fin 10 ↦ (1 : ℤ))
        (fun j : Fin 10 ↦
          cosTwoPiIntApprox 101 ((4 + 1) * ((j.1 : ℤ) + 1)) +
            cosTwoPiIntApprox 101 ((4 - 1) * ((j.1 : ℤ) + 1)) -
            2 * cosTwoPiIntApprox 101 (4 * ((j.1 : ℤ) + 1)))
        (fun j : Fin 10 ↦
          Real.cos (2 * Real.pi * ((4 + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) +
            Real.cos (2 * Real.pi * ((4 - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) -
            2 * Real.cos (2 * Real.pi * (4 * ((j.1 : ℤ) + 1) : ℤ) / 101))
        (by positivity : (0 : ℝ) < 10 ^ 6) (E := 20) happrox4 hcert4
    nlinarith
  exact ⟨hno_lag_all, hno_lag_4⟩

private theorem kring_101_10_distPhaseLag_gamma_eq (ε : ℝ) (z : ℤ) :
    cdtModeRealEigval 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) z =
      2 * ε * ∑ j : Fin 10,
        Real.cos (2 * Real.pi * (z * ((j.1 : ℤ) + 1) : ℤ) / 101) *
          Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) := by
  rw [cdtModeRealEigval_kRing_distPhaseLag]
  simp only [kRingVec_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Nat.cast_ofNat]
  have hsplit : (Finset.univ.filter fun r : Fin 101 ↦
        1 ≤ ringDist 101 0 r ∧ ringDist 101 0 r ≤ 10) =
      (Finset.univ.filter fun r : Fin 101 ↦ 1 ≤ r.1 ∧ r.1 ≤ 10) ∪
        (Finset.univ.filter fun r : Fin 101 ↦ 91 ≤ r.1 ∧ r.1 < 101) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hr := r.isLt
    have hdist : ringDist 101 0 r = min r.1 (101 - r.1) := by
      rw [ringDist_eq_min_abs]
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hdist]; omega
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin 101 ↦ 1 ≤ r.1 ∧ r.1 ≤ 10)
      (Finset.univ.filter fun r : Fin 101 ↦ 91 ≤ r.1 ∧ r.1 < 101) := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum1 : (∑ r ∈ Finset.univ.filter (fun r : Fin 101 ↦ 1 ≤ r.1 ∧ r.1 ≤ 10),
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / 101) *
          Real.cos (Real.pi * (ringDist 101 0 r : ℝ) / 10)) =
      ∑ j : Fin 10,
        Real.cos (2 * Real.pi * (z * ((j.1 : ℤ) + 1) : ℤ) / 101) *
          Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) := by
    refine Finset.sum_bij (fun (r : Fin 101) hr ↦
        (⟨r.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩ : Fin 10))
      ?_ ?_ ?_ ?_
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
      have hdist : ringDist 101 0 r = r.1 := by
        rw [ringDist_eq_min_abs]
        simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
        omega
      rw [hdist]
      have hsub : ((r.1 - 1 : ℕ) : ℤ) + 1 = (r.1 : ℤ) := by omega
      rw [hsub]
      have hsubN : r.1 - 1 + 1 = r.1 := by omega
      rw [hsubN]
      push_cast; ring_nf
  have hsum2 : (∑ r ∈ Finset.univ.filter (fun r : Fin 101 ↦ 91 ≤ r.1 ∧ r.1 < 101),
        Real.cos (2 * Real.pi * (z : ℝ) * (r : ℝ) / 101) *
          Real.cos (Real.pi * (ringDist 101 0 r : ℝ) / 10)) =
      ∑ j : Fin 10,
        Real.cos (2 * Real.pi * (z * ((j.1 : ℤ) + 1) : ℤ) / 101) *
          Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) := by
    refine Finset.sum_bij (fun (r : Fin 101) hr ↦
        (⟨101 - r.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩ : Fin 10))
      ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hv : 101 - r₁.1 - 1 = 101 - r₂.1 - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨101 - (j.1 + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr_lt := r.isLt
      have hdist : ringDist 101 0 r = 101 - r.1 := by
        rw [ringDist_eq_min_abs]
        simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
        omega
      rw [hdist]
      have hsub : ((101 - r.1 - 1 : ℕ) : ℤ) + 1 = 101 - (r.1 : ℤ) := by omega
      have hsubN : 101 - r.1 - 1 + 1 = 101 - r.1 := by omega
      rw [hsub, hsubN]
      have hcos_flip : Real.cos (2 * Real.pi * (z : ℝ) * (r.1 : ℝ) / 101) =
          Real.cos (2 * Real.pi * (z * (101 - (r.1 : ℤ)) : ℤ) / 101) := by
        have hang : 2 * Real.pi * ((z * (101 - (r.1 : ℤ)) : ℤ) : ℝ) / 101 =
            -(2 * Real.pi * (z : ℝ) * (r.1 : ℝ) / 101) + (z : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp; ring
        rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [hcos_flip]
  rw [hsum1, hsum2, ← two_mul]
  ring

private theorem kring_101_10_distPhaseLag_even (ε : ℝ) (m q : ℤ) :
    cdtStabilityEigenvalue 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) m (-q) =
      cdtStabilityEigenvalue 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) m q := by
  have hgamma_even : ∀ z : ℤ,
      cdtModeRealEigval 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) (-z) =
        cdtModeRealEigval 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) z := by
    intro z
    rw [kring_101_10_distPhaseLag_gamma_eq, kring_101_10_distPhaseLag_gamma_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hang : 2 * Real.pi * ((-z * ((j.1 : ℤ) + 1) : ℤ) : ℝ) / 101 =
        -(2 * Real.pi * ((z * ((j.1 : ℤ) + 1) : ℤ) : ℝ) / 101) := by
      push_cast; ring
    rw [hang, Real.cos_neg]
  simp only [cdtStabilityEigenvalue_def]
  have h1 : -q + m = -(q - m) := by ring
  have h2 : -q - m = -(q + m) := by ring
  rw [h1, h2, hgamma_even (q - m), hgamma_even (q + m), hgamma_even q, add_comm]

private theorem kring_101_10_distPhaseLag_unstable_part {ε : ℝ} (hε : 0 < ε) :
    ∀ q ∈ ({0, 1, 2, -1, -2} : Finset ℤ),
      ¬ IsCdtQStateLinearlyStable 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) q := by
  have hlag_unstable_12 : ∀ q ∈ ({1, 2} : Finset ℤ),
      ¬ IsCdtQStateLinearlyStable 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) q := by
    intro q hq hstab
    have hlt := hstab ⟨1, by decide⟩ (by decide)
    rw [cdtStabilityEigenvalue_def, kring_101_10_distPhaseLag_gamma_eq,
      kring_101_10_distPhaseLag_gamma_eq, kring_101_10_distPhaseLag_gamma_eq] at hlt
    have hcomb :
        (2 * ε * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * ((q + (1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
          2 * ε * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * ((q - (1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10)) / 2 -
            2 * ε * ∑ j : Fin 10,
              Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
                Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) =
        ε * ∑ j : Fin 10,
          (Real.cos (2 * Real.pi * ((q + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
            Real.cos (2 * Real.pi * ((q - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
            2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simp only [Int.ofNat_one] at hlt
    rw [hcomb] at hlt
    have hpos : 0 < ∑ j : Fin 10,
        (Real.cos (2 * Real.pi * ((q + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
          Real.cos (2 * Real.pi * ((q - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
          2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10))) := by
      have hpos_int : 0 < ∑ j : Fin 10, ((1 : ℤ) : ℝ) *
          (Real.cos (2 * Real.pi * ((q + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
            Real.cos (2 * Real.pi * ((q - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
            2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10))) := by
        refine sum_int_mul_pos_of_approx Finset.univ
          (fun _ : Fin 10 ↦ (1 : ℤ))
          (fun j : Fin 10 ↦
            cosTwoPiIntApprox 101 ((q + 1) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
              cosTwoPiIntApprox 101 ((q - 1) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
              2 * (cosTwoPiIntApprox 101 (q * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1)))
          (fun j : Fin 10 ↦
            Real.cos (2 * Real.pi * ((q + 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
                Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
              Real.cos (2 * Real.pi * ((q - 1) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
                Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
              2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
                Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10)))
          (by positivity : (0 : ℝ) < 10 ^ 12) (E := 4 * 10 ^ 7) ?_ ?_
        · intro j _
          have h1 := abs_cos_two_pi_mul_cos_pi_sub_approx_le (N := 101) (k := 10) (by decide)
            (by decide) ((q + 1) * ((j.1 : ℤ) + 1)) (j.1 + 1)
          have h2 := abs_cos_two_pi_mul_cos_pi_sub_approx_le (N := 101) (k := 10) (by decide)
            (by decide) ((q - 1) * ((j.1 : ℤ) + 1)) (j.1 + 1)
          have h3 := abs_cos_two_pi_mul_cos_pi_sub_approx_le (N := 101) (k := 10) (by decide)
            (by decide) (q * ((j.1 : ℤ) + 1)) (j.1 + 1)
          rw [abs_le] at h1 h2 h3 ⊢
          push_cast at h1 h2 h3 ⊢
          constructor <;> linarith
        · have hcert_u : ∀ s ∈ ({1, 2} : Finset ℤ),
              (4 * 10 ^ 7) * ∑ _ : Fin 10, |(1 : ℤ)| <
                ∑ j : Fin 10, (1 : ℤ) *
                  (cosTwoPiIntApprox 101 ((s + 1) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
                    cosTwoPiIntApprox 101 ((s - 1) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
                    2 * (cosTwoPiIntApprox 101 (s * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1)))
            := by decide
          exact hcert_u q hq
      simpa only [Int.cast_one, one_mul] using hpos_int
    nlinarith
  intro q hq
  fin_cases hq
  · exact not_isCdtQStateLinearlyStable_kRing_distPhaseLag_zero (N := 101) (k := 10)
      (by decide) (by decide) (by decide) hε
  · exact hlag_unstable_12 1 (by decide)
  · exact hlag_unstable_12 2 (by decide)
  · intro hstab; exact hlag_unstable_12 1 (by decide) (fun m hm ↦ by
      rw [← kring_101_10_distPhaseLag_even ε m 1]; exact hstab m hm)
  · intro hstab; exact hlag_unstable_12 2 (by decide) (fun m hm ↦ by
      rw [← kring_101_10_distPhaseLag_even ε m 2]; exact hstab m hm)

private theorem kring_101_10_distPhaseLag_stable_part {ε : ℝ} (hε : 0 < ε) :
    ∀ q ∈ ({3, 4, 5, 6, 7, 8, -3, -4, -5, -6, -7, -8} : Finset ℤ),
      IsCdtQStateLinearlyStable 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) q := by
  have hlag_stable_3_to_8 : ∀ q ∈ ({3, 4, 5, 6, 7, 8} : Finset ℤ),
      IsCdtQStateLinearlyStable 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) q := by
    intro q hq m hm
    rw [cdtStabilityEigenvalue_def, kring_101_10_distPhaseLag_gamma_eq,
      kring_101_10_distPhaseLag_gamma_eq, kring_101_10_distPhaseLag_gamma_eq]
    have hcomb :
        (2 * ε * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
          2 * ε * ∑ j : Fin 10,
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10)) / 2 -
            2 * ε * ∑ j : Fin 10,
              Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
                Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) =
        ε * ∑ j : Fin 10,
          (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
            2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hcomb]
    suffices hsum : ∑ j : Fin 10,
        (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
          2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10))) < 0 from
      mul_neg_of_pos_of_neg hε hsum
    have hneg_int : ∑ j : Fin 10, ((1 : ℤ) : ℝ) *
        (Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
          Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
          2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
            Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10))) < 0 := by
      refine sum_int_mul_neg_of_approx Finset.univ
        (fun _ : Fin 10 ↦ (1 : ℤ))
        (fun j : Fin 10 ↦
          cosTwoPiIntApprox 101 ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) +
            cosTwoPiIntApprox 101 ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1) -
            2 * (cosTwoPiIntApprox 101 (q * ((j.1 : ℤ) + 1)) * cosPiApprox 10 (j.1 + 1)))
        (fun j : Fin 10 ↦
          Real.cos (2 * Real.pi * ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) +
            Real.cos (2 * Real.pi * ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10) -
            2 * (Real.cos (2 * Real.pi * (q * ((j.1 : ℤ) + 1) : ℤ) / 101) *
              Real.cos (Real.pi * ((j.1 + 1 : ℕ) : ℝ) / 10)))
        (by positivity : (0 : ℝ) < 10 ^ 12) (E := 4 * 10 ^ 7) ?_ ?_
      · intro j _
        have h1 := abs_cos_two_pi_mul_cos_pi_sub_approx_le (N := 101) (k := 10) (by decide)
          (by decide) ((q + (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) (j.1 + 1)
        have h2 := abs_cos_two_pi_mul_cos_pi_sub_approx_le (N := 101) (k := 10) (by decide)
          (by decide) ((q - (m.1 : ℤ)) * ((j.1 : ℤ) + 1)) (j.1 + 1)
        have h3 := abs_cos_two_pi_mul_cos_pi_sub_approx_le (N := 101) (k := 10) (by decide)
          (by decide) (q * ((j.1 : ℤ) + 1)) (j.1 + 1)
        rw [abs_le] at h1 h2 h3 ⊢
        push_cast at h1 h2 h3 ⊢
        constructor <;> linarith
      · have hm_ne : m.1 ≠ 0 := Fin.val_ne_of_ne hm
        have hm_lt : m.1 < 101 := m.isLt
        rcases le_or_gt q 5 with hlo | hhi
        · have hq_lo : q ∈ ({3, 4, 5} : Finset ℤ) := by
            fin_cases hq <;> simp_all
          exact kring_101_10_distPhaseLag_cert_lo hq_lo (by omega) (by omega)
        · have hq_hi : q ∈ ({6, 7, 8} : Finset ℤ) := by
            fin_cases hq <;> simp_all
          exact kring_101_10_distPhaseLag_cert_hi hq_hi (by omega) (by omega)
    simpa only [Int.cast_one, one_mul] using hneg_int
  intro q hq
  fin_cases hq
  · exact hlag_stable_3_to_8 3 (by decide)
  · exact hlag_stable_3_to_8 4 (by decide)
  · exact hlag_stable_3_to_8 5 (by decide)
  · exact hlag_stable_3_to_8 6 (by decide)
  · exact hlag_stable_3_to_8 7 (by decide)
  · exact hlag_stable_3_to_8 8 (by decide)
  · intro m hm; rw [kring_101_10_distPhaseLag_even ε m 3]
    exact hlag_stable_3_to_8 3 (by decide) m hm
  · intro m hm; rw [kring_101_10_distPhaseLag_even ε m 4]
    exact hlag_stable_3_to_8 4 (by decide) m hm
  · intro m hm; rw [kring_101_10_distPhaseLag_even ε m 5]
    exact hlag_stable_3_to_8 5 (by decide) m hm
  · intro m hm; rw [kring_101_10_distPhaseLag_even ε m 6]
    exact hlag_stable_3_to_8 6 (by decide) m hm
  · intro m hm; rw [kring_101_10_distPhaseLag_even ε m 7]
    exact hlag_stable_3_to_8 7 (by decide) m hm
  · intro m hm; rw [kring_101_10_distPhaseLag_even ε m 8]
    exact hlag_stable_3_to_8 8 (by decide) m hm

/-- **Phase-lag stability shift on $N = 101, k = 10$**: for every $\varepsilon > 0$:
1. Without phase-lag ($\psi = 0$), $q \in \{0, \pm 1, \pm 2, \pm 3\}$ are linearly stable while
   $q = 4$ is linearly unstable;
2. With distance-dependent phase-lag $\phi_{ij} = \pi d_{ij} / 10$, $q \in \{0, \pm 1, \pm 2\}$
   become linearly unstable, while $q \in \{\pm 3, \pm 4, \pm 5, \pm 6, \pm 7, \pm 8\}$ are linearly
   stable. -/
theorem kring_101_10_distPhaseLag_stability {ε : ℝ} (hε : 0 < ε) :
    (∀ q ∈ ({0, 1, 2, 3, -1, -2, -3} : Finset ℤ),
      IsQStateLinearlyStable 101 ε (kRingVec 101 10) q) ∧
    ¬ IsQStateLinearlyStable 101 ε (kRingVec 101 10) 4 ∧
    (∀ q ∈ ({0, 1, 2, -1, -2} : Finset ℤ),
      ¬ IsCdtQStateLinearlyStable 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) q) ∧
    (∀ q ∈ ({3, 4, 5, 6, 7, 8, -3, -4, -5, -6, -7, -8} : Finset ℤ),
      IsCdtQStateLinearlyStable 101 ε (kRingVec 101 10) (distPhaseLagGen 101 10) q) :=
  ⟨(kring_101_10_noLag_part hε).1, (kring_101_10_noLag_part hε).2,
    kring_101_10_distPhaseLag_unstable_part hε, kring_101_10_distPhaseLag_stable_part hε⟩

/-- **Stability witness for $q = 3$ on $N = 101, k = 10$ with distance-dependent phase-lag**:
for $N = 101$, $k = 10$, and every $\varepsilon > 0$, the traveling wave $q = 3$ remains linearly
stable under $\phi_{ij} = \pi d_{ij} / 10$ ($\max_{m \neq 0} \lambda_{m,3} \approx
-0.1247\,\varepsilon < 0$). -/
theorem kring_101_10_distPhaseLag_q3_stable {N k : ℕ} [NeZero N] (hN : N = 101) (hk : k = 10)
    {ε : ℝ} (hε : 0 < ε) :
    IsCdtQStateLinearlyStable N ε (kRingVec N k) (distPhaseLagGen N k) 3 := by
  subst hN hk
  exact kring_101_10_distPhaseLag_stable_part hε 3 (Finset.mem_insert_self _ _)

end Papers.arxiv_2504_06377
