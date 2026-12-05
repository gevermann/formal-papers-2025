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
# Linear Stability in Networks with Distance-Dependent Coupling

Formalizes the weighted distance-dependent power-law coupling analysis from Sinha et al.,
*Geometric perspective of linear stability in finite networks of nonlinear oscillators*
(`arXiv:2504.06377v1`):

1. **Power-law normalization and adjacency matrix**: `distanceNormFactor`,
   `distanceNormFactor_pos`, `distanceDependentGen`, `distanceDependentMatrix`,
   `distanceDependentMatrix_isSymm`, and unit row-sum normalization
   (`sum_distanceDependentGen_eq_one`, `sum_row_distanceDependentMatrix_eq_one`).
2. **All-to-all uniqueness at $\alpha = 0$ and phase-synchronized stability**:
   `distanceDependentGen_zero_exp`, `isOnlySyncLinearlyStable_distanceDependent_zero`, and
   `isQStateLinearlyStable_distanceDependent_zero_mode` ($q = 0$ is linearly stable for all
   $N \ge 2$, $\alpha \in \mathbb{R}$, and $\varepsilon > 0$).
3. **Monotonic localization with decay exponent $\alpha$**:
   `distanceDependentGen_ratio_eq_rpow` and `distanceDependentGen_ratio_strictMono`.

## Main declarations

* `Papers.«arxiv-2504.06377».distanceNormFactor`,
  `Papers.«arxiv-2504.06377».distanceDependentGen`,
  `Papers.«arxiv-2504.06377».distanceDependentMatrix`,
  `Papers.«arxiv-2504.06377».sum_distanceDependentGen_eq_one`,
  `Papers.«arxiv-2504.06377».isOnlySyncLinearlyStable_distanceDependent_zero`,
  `Papers.«arxiv-2504.06377».isQStateLinearlyStable_distanceDependent_zero_mode`,
  `Papers.«arxiv-2504.06377».distanceDependentGen_ratio_strictMono`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2504.06377v1`):
- Section 4 ("Linear stability in networks with distance-dependent coupling", lines 165–177,
  Fig. `fig:distance_dependent`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

open scoped BigOperators Matrix


/-- Row-sum normalization factor $\rho(\alpha) = \sum_{r=1}^{N-1} d_{0r}^{-\alpha}$ for
distance-dependent power-law coupling on `Fin N` with decay exponent $\alpha \in \mathbb{R}$. -/
noncomputable def distanceNormFactor (N : ℕ) [NeZero N] (α : ℝ) : ℝ :=
  ∑ r : Fin N, if r = 0 then 0 else ((ringDist N 0 r : ℝ) ^ α)⁻¹

theorem distanceNormFactor_def (N : ℕ) [NeZero N] (α : ℝ) :
    distanceNormFactor N α =
      ∑ r : Fin N, if r = 0 then 0 else ((ringDist N 0 r : ℝ) ^ α)⁻¹ := rfl

/-- For $N \ge 2$ and every exponent $\alpha \in \mathbb{R}$, the normalization factor
`distanceNormFactor N α` is strictly positive. -/
theorem distanceNormFactor_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ) :
    0 < distanceNormFactor N α := by
  rw [distanceNormFactor_def]
  refine Finset.sum_pos' ?_ ?_
  · intro r _
    split_ifs with hr
    · exact le_rfl
    · have hd_pos : (0 : ℝ) < (ringDist N 0 r : ℝ) :=
        Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm hr))
      exact inv_nonneg.mpr (Real.rpow_nonneg hd_pos.le α)
  · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    have h1 : (⟨1, by omega⟩ : Fin N) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have hd_pos : (0 : ℝ) < (ringDist N 0 ⟨1, by omega⟩ : ℝ) :=
      Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm h1))
    simp only [h1, ↓reduceIte]
    exact inv_pos.mpr (Real.rpow_pos_of_pos hd_pos α)

/-- Generating vector $a^{(\alpha)}_r = (\rho(\alpha)\, d_{0r}^\alpha)^{-1}$ ($r \neq 0$, and $0$
at $r = 0$) of the distance-dependent power-law adjacency matrix on `Fin N`. -/
noncomputable def distanceDependentGen (N : ℕ) [NeZero N] (α : ℝ) (r : Fin N) : ℝ :=
  if r = 0 then 0 else (distanceNormFactor N α * (ringDist N 0 r : ℝ) ^ α)⁻¹

theorem distanceDependentGen_def (N : ℕ) [NeZero N] (α : ℝ) (r : Fin N) :
    distanceDependentGen N α r =
      if r = 0 then 0 else (distanceNormFactor N α * (ringDist N 0 r : ℝ) ^ α)⁻¹ := rfl

@[simp, grind =] theorem distanceDependentGen_zero (N : ℕ) [NeZero N] (α : ℝ) :
    distanceDependentGen N α 0 = 0 := by simp [distanceDependentGen_def]

/-- Cyclic even symmetry $a^{(\alpha)}_{-r} = a^{(\alpha)}_r$ of `distanceDependentGen`. -/
theorem distanceDependentGen_symm (N : ℕ) [NeZero N] (α : ℝ) (r : Fin N) :
    distanceDependentGen N α (-r) = distanceDependentGen N α r := by
  simp only [distanceDependentGen_def, neg_eq_zero, ringDist_zero_neg]

/-- Nonnegativity of `distanceDependentGen N α r` for $N \ge 2$. -/
theorem distanceDependentGen_nonneg {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ) (r : Fin N) :
    0 ≤ distanceDependentGen N α r := by
  rw [distanceDependentGen_def]
  split_ifs with hr
  · exact le_rfl
  · have hρ := distanceNormFactor_pos hN α
    have hd_pos : (0 : ℝ) < (ringDist N 0 r : ℝ) :=
      Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm hr))
    exact inv_nonneg.mpr (mul_nonneg hρ.le (Real.rpow_nonneg hd_pos.le α))

/-- Distance-dependent power-law adjacency matrix $A(\alpha) = \mathrm{rowCirculant}(a^{(\alpha)})$
with entries $A(\alpha)_{jk} = (\rho(\alpha)\, d_{jk}^\alpha)^{-1}$ for $j \neq k$. -/
noncomputable def distanceDependentMatrix (N : ℕ) [NeZero N] (α : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (distanceDependentGen N α)

theorem distanceDependentMatrix_def (N : ℕ) [NeZero N] (α : ℝ) :
    distanceDependentMatrix N α = Matrix.rowCirculant (distanceDependentGen N α) := rfl

theorem distanceDependentMatrix_isSymm (N : ℕ) [NeZero N] (α : ℝ) :
    (distanceDependentMatrix N α).IsSymm :=
  Matrix.CirculantFourier.isSymm_rowCirculant_of_symm (distanceDependentGen_symm N α)

/-- Unit row-sum normalization $\sum_{r=0}^{N-1} a^{(\alpha)}_r = 1$ for every $N \ge 2$ and
$\alpha \in \mathbb{R}$. -/
theorem sum_distanceDependentGen_eq_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ) :
    ∑ r : Fin N, distanceDependentGen N α r = 1 := by
  have hρ : distanceNormFactor N α ≠ 0 := (distanceNormFactor_pos hN α).ne'
  have hterm : ∀ r : Fin N,
      distanceDependentGen N α r =
        (distanceNormFactor N α)⁻¹ * (if r = 0 then 0 else ((ringDist N 0 r : ℝ) ^ α)⁻¹) := by
    intro r
    rw [distanceDependentGen_def]
    split_ifs with hr
    · simp
    · rw [mul_inv]
  simp_rw [hterm, ← Finset.mul_sum, ← distanceNormFactor_def, inv_mul_cancel₀ hρ]

/-- Every row of `distanceDependentMatrix N α` sums to $1$ when $N \ge 2$. -/
theorem sum_row_distanceDependentMatrix_eq_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ)
    (j : Fin N) :
    ∑ k : Fin N, distanceDependentMatrix N α j k = 1 := by
  simp only [distanceDependentMatrix_def, Matrix.rowCirculant_apply]
  rw [Fintype.sum_equiv (Equiv.subRight j) (fun k ↦ distanceDependentGen N α (k - j))
    (distanceDependentGen N α) fun _ ↦ rfl]
  exact sum_distanceDependentGen_eq_one hN α

/-- At $\alpha = 0$ ($N \ge 2$), `distanceDependentGen N 0` reduces to uniform all-to-all coupling
$((N - 1)^{-1} a^{(\lfloor N/2 \rfloor)}_r)$. -/
theorem distanceDependentGen_zero_exp {N : ℕ} [NeZero N] (r : Fin N) :
    distanceDependentGen N 0 r = ((N - 1 : ℝ))⁻¹ * kRingVec N (N / 2) r := by
  have hρ0 : distanceNormFactor N 0 = (N : ℝ) - 1 := by
    rw [distanceNormFactor_def]
    have hterm : ∀ s : Fin N,
        (if s = 0 then (0 : ℝ) else ((ringDist N 0 s : ℝ) ^ (0 : ℝ))⁻¹) =
          1 - if s = 0 then 1 else 0 := by
      intro s
      split_ifs with hs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp
  rw [distanceDependentGen_def, hρ0, kRingVec_apply]
  have hdiam := two_mul_ringDist_le N 0 r
  by_cases hr : r = 0
  · subst hr; simp
  · have h1 : 1 ≤ ringDist N 0 r := one_le_ringDist_iff.mpr (Ne.symm hr)
    have hle : ringDist N 0 r ≤ N / 2 := by omega
    simp [hr, h1, hle]

/-- **All-to-all uniqueness at $\alpha = 0$**: for $N \ge 3$ and $\varepsilon > 0$, phase
synchronization ($q \equiv 0 \pmod N$) is the unique linearly stable $q$-state of the
distance-dependent network at $\alpha = 0$. -/
theorem isOnlySyncLinearlyStable_distanceDependent_zero {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    IsOnlySyncLinearlyStable N ε (distanceDependentGen N 0) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  have hscale : ∀ m q : ℤ,
      stabilityEigenvalue N ε (distanceDependentGen N 0) m q =
        stabilityEigenvalue N (ε * ((N : ℝ) - 1)⁻¹) (kRingVec N (N / 2)) m q := by
    intro m q
    simp only [stabilityEigenvalue_def, distanceDependentGen_zero_exp]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  intro q
  have hiff : IsQStateLinearlyStable N ε (distanceDependentGen N 0) q ↔
      IsQStateLinearlyStable N (ε * ((N : ℝ) - 1)⁻¹) (kRingVec N (N / 2)) q := by
    simp only [isQStateLinearlyStable_iff, hscale]
  rw [hiff]
  exact isOnlySyncLinearlyStable_kRingVec_of_half_le hN le_rfl (mul_pos hε (inv_pos.mpr hN1)) q

/-- For every $N \ge 2$, $\alpha \in \mathbb{R}$, and $\varepsilon > 0$, the phase-synchronized
state $q = 0$ is linearly stable on `distanceDependentMatrix N α`. -/
theorem isQStateLinearlyStable_distanceDependent_zero_mode {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsQStateLinearlyStable N ε (distanceDependentGen N α) 0 := by
  intro m hm
  rw [stabilityEigenvalue_def]
  have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero (fun h ↦ hm (Fin.ext h))
  have hm_lt : m.1 < N := m.isLt
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcos1 : Real.cos (2 * Real.pi * (m.1 : ℝ) / (N : ℝ)) < 1 := by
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
  have hsum_lt : (∑ r : Fin N, distanceDependentGen N α r *
        Real.cos (2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ))) <
      ∑ r : Fin N, distanceDependentGen N α r *
        Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro r _
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
      exact mul_le_of_le_one_right (distanceDependentGen_nonneg hN α r) (Real.cos_le_one _)
    · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
      have h1_ne : (⟨1, by omega⟩ : Fin N) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have hgen_pos : 0 < distanceDependentGen N α ⟨1, by omega⟩ := by
        rw [distanceDependentGen_def]
        simp only [h1_ne, ↓reduceIte]
        have hρ := distanceNormFactor_pos hN α
        have hd_pos : (0 : ℝ) < (ringDist N 0 ⟨1, by omega⟩ : ℝ) :=
          Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm h1_ne))
        exact inv_pos.mpr (mul_pos hρ (Real.rpow_pos_of_pos hd_pos α))
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
      have hang : 2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (((1 : ℕ) : ℝ)) / (N : ℝ) =
          2 * Real.pi * (m.1 : ℝ) / (N : ℝ) := by
        simp only [zero_add, Int.cast_natCast, Nat.cast_one, mul_one]
      rw [hang]
      exact mul_lt_of_lt_one_right hgen_pos hcos1
  have hsum_neg : (∑ r : Fin N, distanceDependentGen N α r *
        Real.cos (2 * Real.pi * ((0 - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ))) =
      ∑ r : Fin N, distanceDependentGen N α r *
        Real.cos (2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hang : 2 * Real.pi * ((0 - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ) =
        -(2 * Real.pi * ((0 + (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / (N : ℝ)) := by
      push_cast; ring
    rw [hang, Real.cos_neg]
  rw [hsum_neg]
  nlinarith

/-- Exact power-law ratio between coupling weights at nonzero ring positions $r_1, r_2$:
$a^{(\alpha)}_{r_1} / a^{(\alpha)}_{r_2} = (d_{0 r_2} / d_{0 r_1})^\alpha$. -/
theorem distanceDependentGen_ratio_eq_rpow {N : ℕ} [NeZero N] (hN : 2 ≤ N) (α : ℝ)
    {r₁ r₂ : Fin N} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    distanceDependentGen N α r₁ / distanceDependentGen N α r₂ =
      ((ringDist N 0 r₂ : ℝ) / (ringDist N 0 r₁ : ℝ)) ^ α := by
  have hρ : distanceNormFactor N α ≠ 0 := (distanceNormFactor_pos hN α).ne'
  have hd₁_pos : (0 : ℝ) < (ringDist N 0 r₁ : ℝ) :=
    Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm hr₁))
  have hd₂_pos : (0 : ℝ) < (ringDist N 0 r₂ : ℝ) :=
    Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm hr₂))
  simp only [distanceDependentGen_def, hr₁, hr₂, ↓reduceIte]
  rw [inv_div_inv, mul_div_mul_left _ _ hρ, Real.div_rpow hd₂_pos.le hd₁_pos.le]

/-- **Monotonic localization of distance-dependent coupling**: whenever $r_1$ is strictly closer
to node $0$ than $r_2$ ($0 < d_{0 r_1} < d_{0 r_2}$), the coupling weight ratio
$a^{(\alpha)}_{r_1} / a^{(\alpha)}_{r_2}$ is strictly increasing in the decay exponent $\alpha$. -/
theorem distanceDependentGen_ratio_strictMono {N : ℕ} [NeZero N] (hN : 4 ≤ N) {r₁ r₂ : Fin N}
    (hr₁ : r₁ ≠ 0) (hd : ringDist N 0 r₁ < ringDist N 0 r₂) :
    StrictMono fun α : ℝ ↦ distanceDependentGen N α r₁ / distanceDependentGen N α r₂ := by
  have hr₂ : r₂ ≠ 0 := by
    intro h0
    subst h0
    simp only [ringDist_self] at hd
    omega
  have hd₁_pos : (0 : ℝ) < (ringDist N 0 r₁ : ℝ) :=
    Nat.cast_pos.mpr (one_le_ringDist_iff.mpr (Ne.symm hr₁))
  have hbase : 1 < (ringDist N 0 r₂ : ℝ) / (ringDist N 0 r₁ : ℝ) := by
    rw [one_lt_div hd₁_pos]
    exact Nat.cast_lt.mpr hd
  intro α β hαβ
  dsimp only
  rw [distanceDependentGen_ratio_eq_rpow (by omega) α hr₁ hr₂,
    distanceDependentGen_ratio_eq_rpow (by omega) β hr₁ hr₂]
  exact Real.rpow_lt_rpow_of_exponent_lt hbase hαβ


end Papers.arxiv_2504_06377
