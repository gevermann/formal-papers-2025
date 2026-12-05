module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namu Kroupa, Gábor Csányi, Will Handley,
   "Resonances in reflective Hamiltonian Monte Carlo", arXiv:2504.12374 (v1),
   https://arxiv.org/abs/2504.12374v1, DOI: https://doi.org/10.1103/PhysRevE.111.045308. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12374.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cube Dynamics, 1D Wave-Packet Focusing, and Momentum-Noised GMC

This module formalises the dynamics of Galilean Monte Carlo (GMC) in the $n$-dimensional unit
hypercube $[-1, 1]^n$, its one-dimensional reduction on $[-\ell, \ell]$, the non-existence of a
continuous-time Hamiltonian extension, cube chord lengths, and kinetic energy growth under
step-wise momentum noise, all proved under standard Lean axioms.

## Main declarations

* `cubeNormalField_norm`, `cube_reflectMomentum_zero`, `cube_reflectMomentum_coord`,
  `cube_gmcTrajectory_lattice`, `cube_rejected_trajectoryAcceptanceRate`: Unit-cube inward normal
  unit norm, single-coordinate momentum sign reversal, confinement of trajectories to a discrete
  coordinate lattice, and the $1/3$ trajectory-wise acceptance rate in the fully rejective regime.
* `gmcStep1D`, `gmcStep1D_eq_gmcStep`, `gmcStep1D_scale_invariant`,
  `gmcStep1D_order_preserving`, `gmcStep1D_wavepacket_focusing`, `gmcStep1D_period_four`:
  One-dimensional GMC step on $[-\ell, \ell]$, equivalence to unit-interval GMC, scale invariance,
  spatial order preservation under boundary reflection, exact collision/focusing of a diverging
  momentum-sorted wave packet, and the period-$4$ orbit of frequency $1/4\,\mathrm{MCS}^{-1}$.
* `no_continuous_time_hamiltonian_1d`: Non-existence of a continuous-time Hamiltonian trajectory
  matching the one-step discrete GMC reflection return on $[-\ell, \ell]$.
* `cubeChordLength`, `cubeChordLength_nonneg`, `cubeChordLength_1d_eq`,
  `cubeChordLength_1d_eq_two`: Chord length along a line through the unit cube and its exact
  value $2$ (with mean $2$) in one dimension.
* `noisyGmcStep`, `noisyGmcTrajectory`, `noisyGmcTrajectory_free_norm_sq`,
  `noisyGmcTrajectory_free_norm_sq_doubling`: Momentum-noised GMC step and $L$-step trajectory,
  Pythagorean kinetic energy growth for orthogonal perturbations, and doubling at
  $\sigma_{\delta p} = \sigma_p / \sqrt{L}$.

## Source correspondence

* `arXiv:2504.12374v1` (`gmc_problems.tex`): Sections `sec:gmc`
  (lines 169–173), `sec:dynamics-in-cube` (lines 345–433, Fig. 7), `Damping resonances`
  (lines 440–469), `sec:discussion` (line 519), and Appendix
  `sec:appendix-scaling-of-mean-chord-length` (lines 704–715).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12374

open MeasureTheory intervalIntegral

noncomputable section

/-! ### Unit-cube normal field, coordinate reflection, and lattice confinement -/

private lemma cubeNormalField_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    cubeNormalField q = by
      classical
      exact if hn : 0 < n then
        let j := (Finset.univ.exists_max_image (fun i : Fin n ↦ |q i|)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩).choose
        EuclideanSpace.single j (if 0 ≤ q j then (-1 : ℝ) else 1)
      else 0 :=
  rfl

private lemma cubeNormalField_eq_single {n : ℕ} (hn : 0 < n) (q : EuclideanSpace ℝ (Fin n)) :
    ∃ j : Fin n, cubeNormalField q =
      EuclideanSpace.single j (if 0 ≤ q j then (-1 : ℝ) else 1) := by
  rw [cubeNormalField_def]
  simp only [hn, ↓reduceDIte]
  exact ⟨_, rfl⟩

private lemma stepAcceptanceFrac_eq {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z : PhaseState n) :
    stepAcceptanceFrac U nHat τ m z = by
      classical
      let q₁ := z.1 + (τ / m) • z.2
      exact if q₁ ∈ U then 1
      else
        let p₁ := reflectMomentum (nHat q₁) z.2
        let q₂ := q₁ + (τ / m) • p₁
        if q₂ ∈ U then (1 / 2 : ℝ) else (1 / 3 : ℝ) :=
  rfl

private lemma trajectoryAcceptanceRate_eq {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (L : ℕ) (z : PhaseState n) :
    trajectoryAcceptanceRate U nHat τ m L z =
      (∑ t ∈ Finset.range L,
        stepAcceptanceFrac U nHat τ m (gmcTrajectory U nHat τ m t z)) / (L : ℝ) :=
  rfl

/-- For every positive dimension $n > 0$ and position $\mathbf{q} \in \mathbb{R}^n$, the unit-cube
inward normal vector $\hat{\mathbf{n}}(\mathbf{q})$ has Euclidean norm $1$. -/
theorem cubeNormalField_norm {n : ℕ} (hn : 0 < n) (q : EuclideanSpace ℝ (Fin n)) :
    ‖cubeNormalField q‖ = 1 := by
  obtain ⟨j, hcube⟩ := cubeNormalField_eq_single hn q
  rw [hcube]
  simp only [EuclideanSpace.single, PiLp.norm_single]
  split_ifs <;> norm_num

/-- In dimension $n = 0$, specular reflection across `cubeNormalField` leaves the momentum
unchanged. -/
theorem cube_reflectMomentum_zero (q p : EuclideanSpace ℝ (Fin 0)) :
    reflectMomentum (cubeNormalField q) p = p := by
  ext i
  exact Fin.elim0 i

/-- For $n > 0$ and any $\mathbf{q}, \mathbf{p} \in \mathbb{R}^n$, specular reflection across
$\hat{\mathbf{n}}(\mathbf{q})^\perp$ reverses the sign of a single coordinate $j$ of $\mathbf{p}$
and leaves all other coordinates $k \ne j$ unchanged. -/
theorem cube_reflectMomentum_coord {n : ℕ} (hn : 0 < n) (q p : EuclideanSpace ℝ (Fin n)) :
    ∃ j : Fin n, reflectMomentum (cubeNormalField q) p j = -p j ∧
      ∀ k : Fin n, k ≠ j → reflectMomentum (cubeNormalField q) p k = p k := by
  obtain ⟨j, hcube⟩ := cubeNormalField_eq_single hn q
  refine ⟨j, ?_, ?_⟩
  · rw [reflectMomentum_def, hcube, EuclideanSpace.inner_single_right]
    simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_eq_same, smul_eq_mul, RCLike.conj_to_real]
    split_ifs <;> ring
  · intro k hk
    rw [reflectMomentum_def, hcube]
    simp [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, hk]

/-- Discrete lattice confinement in the unit cube $[-1, 1]^n$ (Section IV.B): after $t$ GMC steps
with unit parameters $(\tau, m) = (1, 1)$ from $(\mathbf{q}_0, \mathbf{p}_0)$, every coordinate
$k$ satisfies $q_k(t) = q_{0,k} + m_k p_{0,k}$ for some integer $m_k \in \mathbb{Z}$ and
$p_k(t) \in \{p_{0,k}, -p_{0,k}\}$. -/
theorem cube_gmcTrajectory_lattice {n : ℕ} (t : ℕ) (z₀ : PhaseState n) (k : Fin n) :
    ∃ m : ℤ,
      (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z₀).1 k =
        z₀.1 k + (m : ℝ) * z₀.2 k ∧
      (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z₀).2 k ∈
        ({z₀.2 k, -z₀.2 k} : Set ℝ) := by
  have hn : 0 < n := Fin.pos k
  induction t with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
  | succ t ih =>
    rcases ih with ⟨m, hq, hp⟩
    have hsign : ∃ σ : ℤ,
        (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z₀).2 k =
          (σ : ℝ) * z₀.2 k := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp1 | hp2
      · exact ⟨1, by simp [hp1]⟩
      · exact ⟨-1, by simp [hp2]⟩
    rcases hsign with ⟨σ, hpσ⟩
    rw [gmcTrajectory_succ, ← Prod.mk.eta (p := gmcTrajectory _ _ _ _ t z₀), gmcStep_def]
    simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_smul]
    split_ifs with hq₁ hq₂
    · refine ⟨m + σ, ?_, hp⟩
      simp only [PiLp.add_apply, Int.cast_add]
      rw [hq, hpσ]
      ring
    · obtain ⟨j, hj_eq, hj_ne⟩ := cube_reflectMomentum_coord hn
        ((gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z₀).1 +
          (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z₀).2)
        (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z₀).2
      by_cases hkj : k = j
      · subst hkj
        refine ⟨m, ?_, ?_⟩
        · simp only [PiLp.add_apply, hj_eq]
          rw [hq]
          ring
        · simp only [hj_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
          rcases hp with hp1 | hp2
          · exact Or.inr (by simp [hp1])
          · exact Or.inl (by simp [hp2])
      · refine ⟨m + 2 * σ, ?_, ?_⟩
        · simp only [PiLp.add_apply, hj_ne k hkj, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          rw [hq, hpσ]
          ring
        · simpa [hj_ne k hkj] using hp
    · refine ⟨m, hq, ?_⟩
      simp only [PiLp.neg_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with hp1 | hp2
      · exact Or.inr (by simp [hp1])
      · exact Or.inl (by simp [hp2])

/-- In the fully rejective regime in $[-1, 1]^n$ (Section VI), where every step along a
trajectory of length $L > 0$ fails both the forward and reflection proposals, the trajectory-wise
acceptance rate equals $1/3$. -/
theorem cube_rejected_trajectoryAcceptanceRate {n L : ℕ} (hL : 0 < L) (z : PhaseState n)
    (hrej : ∀ t < L,
      let zt := gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z
      let q₁ := zt.1 + (1 / 1 : ℝ) • zt.2
      let q₂ := q₁ + (1 / 1 : ℝ) • reflectMomentum (cubeNormalField q₁) zt.2
      q₁ ∉ unitCubeDomain n ∧ q₂ ∉ unitCubeDomain n) :
    trajectoryAcceptanceRate (unitCubeDomain n) cubeNormalField 1 1 L z = 1 / 3 := by
  classical
  rw [trajectoryAcceptanceRate_eq]
  have hsum : ∑ t ∈ Finset.range L,
      stepAcceptanceFrac (unitCubeDomain n) cubeNormalField 1 1
        (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z) = (L : ℝ) * (1 / 3 : ℝ) := by
    have hterm : ∀ t ∈ Finset.range L,
        stepAcceptanceFrac (unitCubeDomain n) cubeNormalField 1 1
          (gmcTrajectory (unitCubeDomain n) cubeNormalField 1 1 t z) = (1 / 3 : ℝ) := by
      intro t ht
      obtain ⟨hq₁, hq₂⟩ := hrej t (Finset.mem_range.mp ht)
      rw [stepAcceptanceFrac_eq]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq₁,
        ite_eq_right_iff.mpr fun h ↦ absurd h hq₂]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))]

/-! ### 1D GMC dynamics on $[-\ell, \ell]$: scale invariance, focusing, and period-4 orbit -/

/-- Single step of one-dimensional Galilean Monte Carlo on the interval $[-\ell, \ell]$ with
unit parameters $(\tau, m) = (1, 1)$: the particle moves forward to $(q + p, p)$ when
$|q + p| \le \ell$, and reflects in-place to $(q, -p)$ otherwise. -/
@[expose] def gmcStep1D (ℓ q p : ℝ) : ℝ × ℝ :=
  if |q + p| ≤ ℓ then (q + p, p) else (q, -p)

/-- Definitional unfolding of `gmcStep1D`. -/
theorem gmcStep1D_def (ℓ q p : ℝ) :
    gmcStep1D ℓ q p = if |q + p| ≤ ℓ then (q + p, p) else (q, -p) :=
  rfl

/-- Coordinate-level equivalence between `gmcStep1D 1` and the 1D unit-cube GMC step
`gmcStep (unitCubeDomain 1) cubeNormalField 1 1`. -/
theorem gmcStep1D_eq_gmcStep (z : PhaseState 1) :
    ((gmcStep (unitCubeDomain 1) cubeNormalField 1 1 z).1 0,
     (gmcStep (unitCubeDomain 1) cubeNormalField 1 1 z).2 0) =
      gmcStep1D 1 (z.1 0) (z.2 0) := by
  classical
  rw [← Prod.mk.eta (p := z), gmcStep_def]
  simp only [gmcStep1D, div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_smul]
  have hmem₁ : z.1 + z.2 ∈ unitCubeDomain 1 ↔ |z.1 0 + z.2 0| ≤ 1 := by
    simp only [mem_unitCubeDomain_iff, PiLp.add_apply]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  by_cases h₁ : |z.1 0 + z.2 0| ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem₁.mpr h₁) h,
      ite_eq_left_iff.mpr fun h ↦ absurd h₁ h]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmem₁.mp h) h₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h h₁]
    obtain ⟨j, hj, -⟩ := cube_reflectMomentum_coord Nat.one_pos (z.1 + z.2) z.2
    have hj0 : (reflectMomentum (cubeNormalField (z.1 + z.2)) z.2) 0 = -(z.2 0) := by
      have hj_eq : j = 0 := Subsingleton.elim j 0
      simpa [hj_eq] using hj
    split_ifs with h₂
    · simp [hj0]
    · simp

/-- Scale invariance of one-dimensional GMC dynamics (Section IV.C): scaling the half-width
$\ell$, position $q$, and momentum $p$ by $\lambda > 0$ scales the updated state by $\lambda$. -/
theorem gmcStep1D_scale_invariant {lambda ℓ q p : ℝ} (hlam : 0 < lambda) :
    gmcStep1D (lambda * ℓ) (lambda * q) (lambda * p) =
      (lambda * (gmcStep1D ℓ q p).1, lambda * (gmcStep1D ℓ q p).2) := by
  simp only [gmcStep1D]
  have habs : |lambda * q + lambda * p| = lambda * |q + p| := by
    rw [← mul_add, abs_mul, abs_of_pos hlam]
  have hcond : |lambda * q + lambda * p| ≤ lambda * ℓ ↔ |q + p| ≤ ℓ := by
    rw [habs]
    exact mul_le_mul_iff_right₀ hlam
  by_cases h : |q + p| ≤ ℓ
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hcond.mpr h) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    ext <;> ring
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hcond.mp hp) h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    ext <;> ring

/-- Spatial order preservation under 1D GMC boundary reflection (Section IV.C & Fig. 7): if
$q_i < q_j < b$ and both particles overstep $+b$ ($b < q_i + p_i$ and
$b < q_j + p_j$), then their post-reflection positions preserve $q_i' < q_j' < b$. -/
theorem gmcStep1D_order_preserving {b qᵢ qⱼ pᵢ pⱼ : ℝ}
    (hq : qᵢ < qⱼ) (hqb : qⱼ < b) (hbi : b < qᵢ + pᵢ) (hbj : b < qⱼ + pⱼ) :
    (gmcStep1D b qᵢ pᵢ).1 < (gmcStep1D b qⱼ pⱼ).1 ∧
      (gmcStep1D b qⱼ pⱼ).1 < b := by
  have hni : ¬ |qᵢ + pᵢ| ≤ b := not_le.mpr (lt_of_lt_of_le hbi (le_abs_self _))
  have hnj : ¬ |qⱼ + pⱼ| ≤ b := not_le.mpr (lt_of_lt_of_le hbj (le_abs_self _))
  simp only [gmcStep1D, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnj]
  exact ⟨hq, hqb⟩

/-- Wave-packet focusing after inexact GMC reflection (Section IV.C): for a diverging
momentum-sorted pair $q_i < q_j$ with $0 < p_i < p_j$ where both particles overstep $+b$
($b < q_i + p_i$), after one step $(q_i', p_i')$ and $(q_j', p_j')$:
1. Spatial order is preserved ($q_i' < q_j'$) while momenta reverse with $p_j' < p_i' < 0$;
2. At focusing time $s^* = (q_j - q_i)/(p_j - p_i) > 0$, both trajectories coincide spatially:
   $q_i' + s^* p_i' = q_j' + s^* p_j'$. -/
theorem gmcStep1D_wavepacket_focusing {b qᵢ qⱼ pᵢ pⱼ : ℝ}
    (hq : qᵢ < qⱼ) (hp₀ : 0 < pᵢ) (hp : pᵢ < pⱼ) (hbi : b < qᵢ + pᵢ) :
    let zᵢ' := gmcStep1D b qᵢ pᵢ
    let zⱼ' := gmcStep1D b qⱼ pⱼ
    let sStar := (qⱼ - qᵢ) / (pⱼ - pᵢ)
    zᵢ'.1 < zⱼ'.1 ∧ zⱼ'.2 < zᵢ'.2 ∧ zᵢ'.2 < 0 ∧
      0 < sStar ∧ zᵢ'.1 + sStar * zᵢ'.2 = zⱼ'.1 + sStar * zⱼ'.2 := by
  have hbj : b < qⱼ + pⱼ := by linarith
  have hni : ¬ |qᵢ + pᵢ| ≤ b := not_le.mpr (lt_of_lt_of_le hbi (le_abs_self _))
  have hnj : ¬ |qⱼ + pⱼ| ≤ b := not_le.mpr (lt_of_lt_of_le hbj (le_abs_self _))
  simp only [gmcStep1D, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnj]
  have hpdiff : pⱼ - pᵢ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  refine ⟨hq, neg_lt_neg hp, neg_lt_zero.mpr hp₀, div_pos (sub_pos.mpr hq) (sub_pos.mpr hp), ?_⟩
  field_simp [hpdiff]
  ring

/-- Period-4 resonant orbit in $[-1, 1]$ (Section IV.C): for any momentum $p \in (2/3, 2)$,
starting at $(q_0, p_0) = (-p/2, p)$, four successive steps of `gmcStep1D 1` trace
$(-p/2, p) \mapsto (p/2, p) \mapsto (p/2, -p) \mapsto (-p/2, -p) \mapsto (-p/2, p)$, giving
exact phase-space return in $4\,\mathrm{MCS}$ and dominant frequency $1/4\,\mathrm{MCS}^{-1}$. -/
theorem gmcStep1D_period_four {p : ℝ} (hp_low : 2 / 3 < p) (hp_high : p < 2) :
    let z₀ : ℝ × ℝ := (-p / 2, p)
    let z₁ := gmcStep1D 1 z₀.1 z₀.2
    let z₂ := gmcStep1D 1 z₁.1 z₁.2
    let z₃ := gmcStep1D 1 z₂.1 z₂.2
    let z₄ := gmcStep1D 1 z₃.1 z₃.2
    |z₀.1| ≤ 1 ∧ z₁ = (p / 2, p) ∧ z₂ = (p / 2, -p) ∧ z₃ = (-p / 2, -p) ∧ z₄ = z₀ := by
  have h0 : |-p / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hstep1 : gmcStep1D 1 (-p / 2) p = (p / 2, p) := by
    have h1 : |-p / 2 + p| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    simp only [gmcStep1D, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    ext <;> ring
  have hstep2 : gmcStep1D 1 (p / 2) p = (p / 2, -p) := by
    have h2 : ¬ |p / 2 + p| ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      linarith
    simp only [gmcStep1D, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  have hstep3 : gmcStep1D 1 (p / 2) (-p) = (-p / 2, -p) := by
    have h3 : |p / 2 + -p| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    simp only [gmcStep1D, ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
    ext <;> ring
  have hstep4 : gmcStep1D 1 (-p / 2) (-p) = (-p / 2, p) := by
    have h4 : ¬ |-p / 2 + -p| ≤ 1 := by
      rw [abs_of_neg (by linarith)]
      linarith
    simp only [gmcStep1D, ite_eq_right_iff.mpr fun h ↦ absurd h h4, neg_neg]
  dsimp only
  rw [hstep1, hstep2, hstep3, hstep4]
  exact ⟨h0, rfl, rfl, rfl, rfl⟩

/-! ### Non-existence of a continuous-time Hamiltonian extension -/

/-- Non-existence of a continuous-time Hamiltonian extension of GMC in $[-\ell, \ell]$
(Section II.A): for $\ell > 0$, $0 < p \le 2\ell$, $0 < \varepsilon < p/2$, and
$q = \ell - p + \varepsilon \in [-\ell, \ell]$, a single discrete GMC step reflects back to
$(q, -p)$, whereas any continuous path $x : [0, 1] \to \mathbb{R}$ starting at $x(0) = q$,
reaching the boundary $x(t^*) \ge \ell$ at some $t^* \in [0, 1]$, and returning to $x(1) = q$
must traverse total variation $|x(t^*) - x(0)| + |x(1) - x(t^*)| \ge 2(p - \varepsilon) > p$. -/
theorem no_continuous_time_hamiltonian_1d {ℓ p ε : ℝ}
    (hp₀ : 0 < p) (hpℓ : p ≤ 2 * ℓ) (hε₀ : 0 < ε) (hεp : ε < p / 2) :
    let q := ℓ - p + ε
    |q| ≤ ℓ ∧ gmcStep1D ℓ q p = (q, -p) ∧
      ¬ ∃ (x : ℝ → ℝ) (tStar : ℝ),
        Continuous x ∧ tStar ∈ Set.Icc (0 : ℝ) 1 ∧
          x 0 = q ∧ ℓ ≤ x tStar ∧ x 1 = q ∧
          |x tStar - x 0| + |x 1 - x tStar| ≤ p := by
  dsimp only
  have hp_half : 0 < p / 2 := half_pos hp₀
  have hq_mem : |ℓ - p + ε| ≤ ℓ := by
    rw [abs_le]
    constructor <;> linarith
  have hstep : gmcStep1D ℓ (ℓ - p + ε) p = (ℓ - p + ε, -p) := by
    have h_over : ¬ |(ℓ - p + ε) + p| ≤ ℓ := by
      have : ℓ < (ℓ - p + ε) + p := by linarith
      exact not_le.mpr (lt_of_lt_of_le this (le_abs_self _))
    simp only [gmcStep1D, ite_eq_right_iff.mpr fun h ↦ absurd h h_over]
  refine ⟨hq_mem, hstep, ?_⟩
  rintro ⟨x, tStar, -, -, hx0, hxt, hx1, hlen⟩
  have hd1 : p - ε ≤ |x tStar - x 0| := by
    have hsub : p - ε ≤ x tStar - x 0 := by linarith
    exact le_trans hsub (le_abs_self _)
  have hd2 : p - ε ≤ |x 1 - x tStar| := by
    have hsub : p - ε ≤ x tStar - x 1 := by linarith
    rw [abs_sub_comm]
    exact le_trans hsub (le_abs_self _)
  linarith

/-! ### Cube chord length and 1D mean chord length -/

/-- Chord length of the unit hypercube $[-1, 1]^n$ along the line
$\mathbf{x}(s) = \mathbf{x}_0 + s\mathbf{v}$ (Section IV.B & Appendix E). -/
@[expose] def cubeChordLength {n : ℕ} (x₀ v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {s : ℝ | x₀ + s • v ∈ unitCubeDomain n} -
    sInf {s : ℝ | x₀ + s • v ∈ unitCubeDomain n}

/-- Definitional unfolding of `cubeChordLength`. -/
theorem cubeChordLength_def {n : ℕ} (x₀ v : EuclideanSpace ℝ (Fin n)) :
    cubeChordLength x₀ v =
      sSup {s : ℝ | x₀ + s • v ∈ unitCubeDomain n} -
        sInf {s : ℝ | x₀ + s • v ∈ unitCubeDomain n} :=
  rfl

/-- For every interior or boundary point $\mathbf{x}_0 \in [-1, 1]^n$ and direction
$\mathbf{v} \in \mathbb{R}^n$, the cube chord length `cubeChordLength x₀ v` is non-negative. -/
theorem cubeChordLength_nonneg {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ unitCubeDomain n) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cubeChordLength x₀ v := by
  unfold cubeChordLength
  set S : Set ℝ := {s : ℝ | x₀ + s • v ∈ unitCubeDomain n}
  by_cases hv : v = 0
  · have hS : S = Set.univ := by
      ext s
      simp [S, hv, hx₀]
    rw [hS, Real.sSup_univ, Real.sInf_univ, sub_zero]
  · have h0 : (0 : ℝ) ∈ S := by simpa [S] using hx₀
    have hv_coord : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext i
      exact hall i
    obtain ⟨i, hvi⟩ := hv_coord
    have hv_pos : 0 < |v i| := abs_pos.mpr hvi
    let B : ℝ := (1 + |x₀ i|) / |v i|
    have habs_bound : ∀ s ∈ S, |s| ≤ B := by
      intro s hs
      have hmem : |x₀ i + s * v i| ≤ 1 := by
        simpa [S, mem_unitCubeDomain_iff] using hs i
      have habs_mul : |s| * |v i| ≤ 1 + |x₀ i| := by
        rw [← abs_mul]
        have htri : |s * v i| ≤ |x₀ i + s * v i| + |x₀ i| := by
          calc
            |s * v i| = |(x₀ i + s * v i) - x₀ i| := by ring_nf
            _ ≤ |x₀ i + s * v i| + |x₀ i| := abs_sub _ _
        linarith
      exact (le_div_iff₀ hv_pos).mpr habs_mul
    have hB_upper : B ∈ upperBounds S := fun s hs ↦ le_trans (le_abs_self s) (habs_bound s hs)
    have hB_lower : -B ∈ lowerBounds S := by
      intro s hs
      have hs_abs := habs_bound s hs
      linarith [neg_abs_le s]
    have hinf : sInf S ≤ 0 := csInf_le ⟨-B, hB_lower⟩ h0
    have hsup : 0 ≤ sSup S := le_csSup ⟨B, hB_upper⟩ h0
    linarith

/-- Explicit chord length $2 / |v_0|$ in the 1D cube $[-1, 1]$ for any starting point
$x_0 \in [-1, 1]$ and nonzero velocity $v_0 \ne 0$. -/
theorem cubeChordLength_1d_eq {x₀ v : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : |x₀ 0| ≤ 1) (hv : v 0 ≠ 0) :
    cubeChordLength x₀ v = 2 / |v 0| := by
  unfold cubeChordLength
  have hx_bounds : -1 ≤ x₀ 0 ∧ x₀ 0 ≤ 1 := abs_le.mp hx₀
  rcases lt_trichotomy (v 0) 0 with hv_neg | hv_zero | hv_pos
  · have hset : {s : ℝ | x₀ + s • v ∈ unitCubeDomain 1} =
        Set.Icc ((-1 + x₀ 0) / (-v 0)) ((1 + x₀ 0) / (-v 0)) := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_unitCubeDomain_iff, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Set.mem_Icc]
      have hforall : (∀ i : Fin 1, |x₀ i + s * v i| ≤ 1) ↔ |x₀ 0 + s * v 0| ≤ 1 :=
        ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
      rw [hforall, abs_le]
      have hv_pos' : 0 < -v 0 := neg_pos.mpr hv_neg
      constructor
      · rintro ⟨hl, hu⟩
        refine ⟨(div_le_iff₀ hv_pos').mpr ?_, (le_div_iff₀ hv_pos').mpr ?_⟩ <;> linarith
      · rintro ⟨hl, hu⟩
        have hl' := (div_le_iff₀ hv_pos').mp hl
        have hu' := (le_div_iff₀ hv_pos').mp hu
        constructor <;> linarith
    have hab : (-1 + x₀ 0) / (-v 0) ≤ (1 + x₀ 0) / (-v 0) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (neg_pos.mpr hv_neg))
    rw [hset, csSup_Icc hab, csInf_Icc hab, abs_of_neg hv_neg]
    field_simp [ne_of_lt hv_neg]
    ring
  · exact absurd hv_zero hv
  · have hset : {s : ℝ | x₀ + s • v ∈ unitCubeDomain 1} =
        Set.Icc ((-1 - x₀ 0) / v 0) ((1 - x₀ 0) / v 0) := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_unitCubeDomain_iff, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Set.mem_Icc]
      have hforall : (∀ i : Fin 1, |x₀ i + s * v i| ≤ 1) ↔ |x₀ 0 + s * v 0| ≤ 1 :=
        ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
      rw [hforall, abs_le]
      constructor
      · rintro ⟨hl, hu⟩
        refine ⟨(div_le_iff₀ hv_pos).mpr ?_, (le_div_iff₀ hv_pos).mpr ?_⟩ <;> linarith
      · rintro ⟨hl, hu⟩
        have hl' := (div_le_iff₀ hv_pos).mp hl
        have hu' := (le_div_iff₀ hv_pos).mp hu
        constructor <;> linarith
    have hab : (-1 - x₀ 0) / v 0 ≤ (1 - x₀ 0) / v 0 :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hv_pos)
    rw [hset, csSup_Icc hab, csInf_Icc hab, abs_of_pos hv_pos]
    field_simp [ne_of_gt hv_pos]
    ring

/-- One-dimensional chord length and mean chord length $\langle\ell\rangle_{1\mathrm{d}} = 2$
on $[-1, 1]$ (Section IV.C, line 405): for any $x_0 \in [-1, 1]$ and unit direction
$|v_0| = 1$, `cubeChordLength x₀ v = 2`, and the uniform average over $[-1, 1]$ equals $2$. -/
theorem cubeChordLength_1d_eq_two {x₀ v : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : |x₀ 0| ≤ 1) (hv : |v 0| = 1) :
    cubeChordLength x₀ v = 2 ∧
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
        cubeChordLength (EuclideanSpace.single 0 x) v = 2 := by
  have hv_ne : v 0 ≠ 0 := by
    intro h0
    simp [h0] at hv
  have hchord : cubeChordLength x₀ v = 2 := by
    rw [cubeChordLength_1d_eq hx₀ hv_ne, hv, div_one]
  refine ⟨hchord, ?_⟩
  have hint_eq : Set.EqOn
      (fun x : ℝ ↦ cubeChordLength (EuclideanSpace.single 0 x) v)
      (fun _ : ℝ ↦ (2 : ℝ)) (Set.uIcc (-1 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    have hsingle : |(EuclideanSpace.single 0 x : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 := by
      simpa using hx'
    dsimp only
    rw [cubeChordLength_1d_eq hsingle hv_ne, hv, div_one]
  rw [integral_congr hint_eq, intervalIntegral.integral_const]
  norm_num

/-! ### Momentum-noised GMC kinetic energy growth -/

/-- Single step of momentum-noised GMC (Section V): applies `gmcStep` and adds a momentum
perturbation $\delta\mathbf{p}$ to the updated momentum vector. -/
@[expose] def noisyGmcStep {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (δp : EuclideanSpace ℝ (Fin n)) (z : PhaseState n) : PhaseState n :=
  let z' := gmcStep U nHat τ m z
  (z'.1, z'.2 + δp)

/-- Definitional unfolding of `noisyGmcStep`. -/
theorem noisyGmcStep_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (δp : EuclideanSpace ℝ (Fin n)) (z : PhaseState n) :
    noisyGmcStep U nHat τ m δp z =
      let z' := gmcStep U nHat τ m z
      (z'.1, z'.2 + δp) :=
  rfl

/-- $t$-step trajectory of momentum-noised GMC driven by perturbations $\delta\mathbf{p}(t)$. -/
@[expose] def noisyGmcTrajectory {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (δp : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → PhaseState n → PhaseState n
  | 0, z => z
  | t + 1, z => noisyGmcStep U nHat τ m (δp t) (noisyGmcTrajectory U nHat τ m δp t z)

/-- Zero-step unfolding of `noisyGmcTrajectory`. -/
@[simp]
theorem noisyGmcTrajectory_zero {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (δp : ℕ → EuclideanSpace ℝ (Fin n)) (z : PhaseState n) :
    noisyGmcTrajectory U nHat τ m δp 0 z = z :=
  rfl

/-- Successor-step unfolding of `noisyGmcTrajectory`. -/
@[simp]
theorem noisyGmcTrajectory_succ {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (δp : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) (z : PhaseState n) :
    noisyGmcTrajectory U nHat τ m δp (t + 1) z =
      noisyGmcStep U nHat τ m (δp t) (noisyGmcTrajectory U nHat τ m δp t z) :=
  rfl

private theorem norm_fin_sum_sq_of_orthogonal {n L : ℕ} (f : Fin L → EuclideanSpace ℝ (Fin n))
    (horth : ∀ s t : Fin L, s ≠ t → inner ℝ (f s) (f t) = 0) :
    ‖∑ t : Fin L, f t‖ ^ 2 = ∑ t : Fin L, ‖f t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single s]
  · exact real_inner_self_eq_norm_sq (f s)
  · intro t _ hts
    exact horth s t hts.symm
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Kinetic energy growth for free momentum-noised GMC trajectories (Section V): when all
$L$ steps remain inside $\mathcal{U}$ on the forward branch and the perturbations
$\delta\mathbf{p}_0, \dots, \delta\mathbf{p}_{L-1}$ are orthogonal to $\mathbf{p}_0$ and
pairwise orthogonal to each other, the squared momentum norm after $L$ steps equals
$\|\mathbf{p}_0\|^2 + \sum_{t=0}^{L-1} \|\delta\mathbf{p}_t\|^2$. -/
theorem noisyGmcTrajectory_free_norm_sq {n L : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m : ℝ) (z₀ : PhaseState n) (δp : Fin L → EuclideanSpace ℝ (Fin n))
    (hfree : ∀ t < L,
      let zt := noisyGmcTrajectory U nHat τ m
        (fun k ↦ if hk : k < L then δp ⟨k, hk⟩ else 0) t z₀
      zt.1 + (τ / m) • zt.2 ∈ U)
    (horth₀ : ∀ t : Fin L, inner ℝ z₀.2 (δp t) = 0)
    (horth : ∀ s t : Fin L, s ≠ t → inner ℝ (δp s) (δp t) = 0) :
    ‖(noisyGmcTrajectory U nHat τ m
      (fun k ↦ if hk : k < L then δp ⟨k, hk⟩ else 0) L z₀).2‖ ^ 2 =
      ‖z₀.2‖ ^ 2 + ∑ t : Fin L, ‖δp t‖ ^ 2 := by
  classical
  let δpExt : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if hk : k < L then δp ⟨k, hk⟩ else 0
  have hmom : ∀ (k : ℕ) (hk : k ≤ L),
      (noisyGmcTrajectory U nHat τ m δpExt k z₀).2 =
        z₀.2 + ∑ t ∈ Finset.range k, δpExt t := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkL : k < L := Nat.lt_of_succ_le hk
      have hf : (noisyGmcTrajectory U nHat τ m δpExt k z₀).1 +
          (τ / m) • (noisyGmcTrajectory U nHat τ m δpExt k z₀).2 ∈ U := hfree k hkL
      rw [noisyGmcTrajectory_succ, noisyGmcStep,
        ← Prod.mk.eta (p := noisyGmcTrajectory U nHat τ m δpExt k z₀), gmcStep_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h]
      dsimp only
      rw [ih (Nat.le_of_lt hkL), Finset.sum_range_succ, add_assoc]
  rw [hmom L le_rfl]
  have hsum_eq : ∑ t ∈ Finset.range L, δpExt t = ∑ t : Fin L, δp t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [δpExt, t.isLt]
  rw [hsum_eq, norm_add_sq_real, inner_sum]
  have horth_sum : ∑ t : Fin L, inner ℝ z₀.2 (δp t) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ horth₀ t
  rw [horth_sum, mul_zero, add_zero, norm_fin_sum_sq_of_orthogonal δp horth]

/-- Doubling of squared momentum norm at noise strength $\sigma_{\delta p} = \sigma_p / \sqrt{L}$
(Section V, line 454): under the hypotheses of `noisyGmcTrajectory_free_norm_sq` with
$\|\mathbf{p}_0\|^2 = n \sigma_p^2$, $\|\delta\mathbf{p}_t\|^2 = n \sigma_{\delta p}^2$,
$L > 0$, and $\sigma_{\delta p} = \sigma_p / \sqrt{L}$, the squared momentum norm after $L$
steps doubles to $2 n \sigma_p^2$. -/
theorem noisyGmcTrajectory_free_norm_sq_doubling {n L : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (nHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ m σp σδp : ℝ) (hL : 0 < L) (hnoise : σδp = σp / Real.sqrt L)
    (z₀ : PhaseState n) (δp : Fin L → EuclideanSpace ℝ (Fin n))
    (hp₀ : ‖z₀.2‖ ^ 2 = (n : ℝ) * σp ^ 2)
    (hδp : ∀ t : Fin L, ‖δp t‖ ^ 2 = (n : ℝ) * σδp ^ 2)
    (hfree : ∀ t < L,
      let zt := noisyGmcTrajectory U nHat τ m
        (fun k ↦ if hk : k < L then δp ⟨k, hk⟩ else 0) t z₀
      zt.1 + (τ / m) • zt.2 ∈ U)
    (horth₀ : ∀ t : Fin L, inner ℝ z₀.2 (δp t) = 0)
    (horth : ∀ s t : Fin L, s ≠ t → inner ℝ (δp s) (δp t) = 0) :
    ‖(noisyGmcTrajectory U nHat τ m
      (fun k ↦ if hk : k < L then δp ⟨k, hk⟩ else 0) L z₀).2‖ ^ 2 =
      2 * ((n : ℝ) * σp ^ 2) := by
  rw [noisyGmcTrajectory_free_norm_sq U nHat τ m z₀ δp hfree horth₀ horth, hp₀]
  have hsum : ∑ t : Fin L, ‖δp t‖ ^ 2 = (n : ℝ) * σp ^ 2 := by
    simp only [hδp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnoise]
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
    field_simp [hL_ne]
  rw [hsum]
  ring

end

end Papers.arxiv_2504_12374
