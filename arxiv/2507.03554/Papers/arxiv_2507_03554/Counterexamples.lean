module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Papers.arxiv_2507_03554.Defs

/-!
# Boundary Analysis and Repaired Proof of Lemma 1 (`arXiv:2507.03554v1`)

In Section 5 of `arXiv:2507.03554v1`, **Definition 6** (`weak_exp_real_number.tex:L439-447`) defines
relative minima of a full-rank lattice $\Lambda \subset \mathbb{R}^d$, **Definition 7**
(`\label{def:hyperbolic_minimum}`, `weak_exp_real_number.tex:L451-459`) defines hyperbolic minima
via strict decrease $\Pi(\mathbf{w}) < \Pi(\mathbf{z})$ on $|\mathbf{w}| \le |\mathbf{z}|$, and
**Lemma 1** (`\label{l:hyperbolic_is_also_relative}`, `weak_exp_real_number.tex:L467-469`) states
that every hyperbolic minimum of $\Lambda$ is also a relative minimum of $\Lambda$.

The author's proof of Lemma 1 (`weak_exp_real_number.tex:L471-473`) implicitly assumes
$\Pi(\mathbf{z}) > 0$ (i.e., $\mathbf{z}$ does not lie on a coordinate hyperplane, matching the
standing assumption on `weak_exp_real_number.tex:L465, L548`). When $\Pi(\mathbf{z}) = 0$, e.g. for
$\Lambda = \mathbb{Z}^2 \subset \mathbb{R}^2$ and $\mathbf{z} = (2, 0)$, $\Pi(\mathbf{w}) < 0$ is
impossible because $\Pi \ge 0$, so $(2, 0)$ satisfies Definition 7 while failing Definition 6
(witnessed by $\mathbf{w} = (1, 0) \in \mathbb{Z}^2 \setminus \{\mathbf{0}\}$).

This module establishes:
1. The shared-carrier counterexample on the full-rank lattice $\mathbb{Z}^2 \subset \mathbb{R}^2$
   (`counterexample_hyperbolic_is_also_relative_coord_zero` and
   `not_forall_hyperbolic_is_also_relative_literal`), together with a non-vacuity witness.
2. The sharp repaired **Lemma 1** (`IsHyperbolicMinimum.isRelativeMinimum_of_geomMeanAbs_pos`) for
   all $d \ge 1$ and all lattices $\Lambda \subset \mathbb{R}^d$ whenever $\Pi(\mathbf{z}) > 0$ (or
   $\mathbf{z} = \mathbf{0}$).
3. The unconditional corollary (`IsHyperbolicMinimum.isRelativeMinimum_thetaLattice`) that for every
   irrational $\theta \in \mathbb{R}$, every hyperbolic minimum of $\Lambda_\theta$ is a relative
   minimum of $\Lambda_\theta$, so all downstream results in Sections 5–6 hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

/-! ### Shared-carrier counterexample at a coordinate-hyperplane lattice point -/

/-- The nonzero lattice point $\mathbf{z} = (2, 0) \in \mathbb{Z}^2 \subset \mathbb{R}^2$. -/
def coordAxisWitnessVec : Fin 2 → ℝ :=
  ![2, 0]

theorem coordAxisWitnessVec_mem_stdIntLattice : coordAxisWitnessVec ∈ stdIntLattice 2 := by
  rw [mem_stdIntLattice_iff]
  intro i
  fin_cases i
  · exact ⟨2, by simp [coordAxisWitnessVec]⟩
  · exact ⟨0, by simp [coordAxisWitnessVec]⟩

theorem coordAxisWitnessVec_ne_zero : coordAxisWitnessVec ≠ 0 := by
  intro h
  have h0 : (2 : ℝ) = 0 := by simpa [coordAxisWitnessVec] using congr_fun h 0
  norm_num at h0

@[simp]
theorem geomMeanAbs_coordAxisWitnessVec : geomMeanAbs coordAxisWitnessVec = 0 := by
  have hsq : geomMeanAbs coordAxisWitnessVec ^ 2 = 0 := by
    rw [geomMeanAbs_sq_two]
    simp [coordAxisWitnessVec]
  nlinarith [geomMeanAbs_nonneg coordAxisWitnessVec]

theorem isHyperbolicMinimum_coordAxisWitnessVec :
    IsHyperbolicMinimum (stdIntLattice 2) coordAxisWitnessVec := by
  refine ⟨coordAxisWitnessVec_mem_stdIntLattice, ?_⟩
  rintro ⟨w, -, -, -, hlt⟩
  rw [geomMeanAbs_coordAxisWitnessVec] at hlt
  linarith [geomMeanAbs_nonneg w]

theorem not_isRelativeMinimum_coordAxisWitnessVec :
    ¬IsRelativeMinimum (stdIntLattice 2) coordAxisWitnessVec := by
  intro hrel
  refine hrel.2 ⟨![1, 0], ?_, ?_, ?_, ?_⟩
  · rw [mem_stdIntLattice_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · intro h0
    have h1 : (1 : ℝ) = 0 := by simpa using congr_fun h0 0
    norm_num at h1
  · intro i
    fin_cases i <;> norm_num [coordAxisWitnessVec]
  · simp [Fin.sum_univ_two, coordAxisWitnessVec]

/-- Counterexample to the unguarded coordinate-hyperplane case of **Lemma 1**
(`\label{l:hyperbolic_is_also_relative}`, `weak_exp_real_number.tex:L467-469`): on the full-rank
discrete $\mathbb{Z}$-lattice $\Lambda = \mathbb{Z}^2 \subset \mathbb{R}^2$, the nonzero point
$\mathbf{z} = (2, 0) \in \Lambda$ is a hyperbolic minimum under Definition 7 (since
$\Pi(2, 0) = 0 \le \Pi(\mathbf{w})$ for all $\mathbf{w}$) but is not a relative minimum under
Definition 6 (since $\mathbf{w} = (1, 0) \in \Lambda \setminus \{\mathbf{0}\}$ satisfies
$|w_i| \le |z_i|$ and $|w_1| + |w_2| = 1 < 2 = |z_1| + |z_2|$). -/
theorem counterexample_hyperbolic_is_also_relative_coord_zero :
    ∃ (Λ : Submodule ℤ (Fin 2 → ℝ)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
      (z : Fin 2 → ℝ),
      z ∈ Λ ∧ z ≠ 0 ∧ IsHyperbolicMinimum Λ z ∧ ¬IsRelativeMinimum Λ z :=
  ⟨stdIntLattice 2, discreteTopology_stdIntLattice 2, isZLattice_stdIntLattice 2,
    coordAxisWitnessVec, coordAxisWitnessVec_mem_stdIntLattice, coordAxisWitnessVec_ne_zero,
    isHyperbolicMinimum_coordAxisWitnessVec, not_isRelativeMinimum_coordAxisWitnessVec⟩

/-- Refutation of the literal unguarded universal statement of **Lemma 1**
(`\label{l:hyperbolic_is_also_relative}`, `weak_exp_real_number.tex:L467-469`) when points with
$\Pi(\mathbf{z}) = 0$ are not excluded. -/
theorem not_forall_hyperbolic_is_also_relative_literal :
    ¬∀ (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z : Fin 2 → ℝ),
      z ∈ Λ → z ≠ 0 → IsHyperbolicMinimum Λ z → IsRelativeMinimum Λ z := by
  intro hall
  obtain ⟨Λ, hdisc, hlat, z, hzΛ, hzne, hhyp, hnotrel⟩ :=
    counterexample_hyperbolic_is_also_relative_coord_zero
  exact hnotrel (@hall Λ hdisc hlat z hzΛ hzne hhyp)

/-! ### Sharp repaired Lemma 1 and unconditional $\Lambda_\theta$ specialization -/

/-- The origin $\mathbf{0} \in \Lambda$ is always both a relative minimum and a hyperbolic
minimum. -/
theorem isRelativeMinimum_zero {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    IsRelativeMinimum Λ 0 := by
  refine ⟨Λ.zero_mem, ?_⟩
  rintro ⟨w, -, -, -, hsum⟩
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin d, |w i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hsum
  linarith

/-- **Lemma 1** (`\label{l:hyperbolic_is_also_relative}`, `weak_exp_real_number.tex:L467-469`,
sharp condition $\Pi(\mathbf{z}) > 0$): for every $d \ge 1$ and every lattice
$\Lambda \subset \mathbb{R}^d$, every hyperbolic minimum $\mathbf{z} \in \Lambda$ with
$\Pi(\mathbf{z}) > 0$ is also a relative minimum of $\Lambda$. -/
theorem IsHyperbolicMinimum.isRelativeMinimum_of_geomMeanAbs_pos {d : ℕ} [NeZero d]
    {Λ : Submodule ℤ (Fin d → ℝ)} {z : Fin d → ℝ}
    (hhyp : IsHyperbolicMinimum Λ z) (hpos : 0 < geomMeanAbs z) :
    IsRelativeMinimum Λ z := by
  refine ⟨hhyp.1, ?_⟩
  rintro ⟨w, hwΛ, hw0, hle, hsum⟩
  have hnorm_le : ‖w‖ ≤ ‖z‖ := by
    rw [norm_eq_sup'_abs, norm_eq_sup'_abs]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    exact le_trans (hle i) (Finset.le_sup' (fun j : Fin d ↦ |z j|) (Finset.mem_univ i))
  have hex_lt : ∃ i₀ : Fin d, |w i₀| < |z i₀| := by
    by_contra! hall_ge
    have heq : ∑ i : Fin d, |w i| = ∑ i : Fin d, |z i| :=
      Finset.sum_congr rfl fun i _ ↦ le_antisymm (hle i) (hall_ge i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_lt
  have hpi_lt : geomMeanAbs w < geomMeanAbs z := by
    by_cases hw_pos : 0 < geomMeanAbs w
    · have hw_nz : ∀ i : Fin d, 0 < |w i| := fun i ↦
        abs_pos.mpr ((geomMeanAbs_pos_iff.mp hw_pos) i)
      have hprod_lt : ∏ i : Fin d, |w i| < ∏ i : Fin d, |z i| := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |w i|) (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ |z i|) (Finset.mem_univ i₀)]
        have herase_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, |w i| :=
          Finset.prod_pos fun i _ ↦ hw_nz i
        have herase_le :
            ∏ i ∈ Finset.univ.erase i₀, |w i| ≤ ∏ i ∈ Finset.univ.erase i₀, |z i| := by
          have haux : ∀ s : Finset (Fin d), ∏ i ∈ s, |w i| ≤ ∏ i ∈ s, |z i| := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (hle a) ih
                (Finset.prod_nonneg fun i _ ↦ abs_nonneg (w i)) (abs_nonneg (z a))
          exact haux (Finset.univ.erase i₀)
        calc |w i₀| * ∏ i ∈ Finset.univ.erase i₀, |w i|
            < |z i₀| * ∏ i ∈ Finset.univ.erase i₀, |w i| :=
              mul_lt_mul_of_pos_right hi₀ herase_pos
          _ ≤ |z i₀| * ∏ i ∈ Finset.univ.erase i₀, |z i| :=
              mul_le_mul_of_nonneg_left herase_le (abs_nonneg (z i₀))
      rw [geomMeanAbs_eq_rpow_prod, geomMeanAbs_eq_rpow_prod]
      exact Real.rpow_lt_rpow (Finset.prod_nonneg fun i _ ↦ abs_nonneg (w i))
        hprod_lt (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))
    · have hw_eq : geomMeanAbs w = 0 :=
        le_antisymm (not_lt.mp hw_pos) (geomMeanAbs_nonneg w)
      linarith
  exact hhyp.2 ⟨w, hwΛ, hw0, hnorm_le, hpi_lt⟩

/-- On $\Lambda_\theta$ for irrational $\theta \in \mathbb{R}$, the functional $\Pi(\mathbf{z})$ is
strictly positive at every nonzero lattice point $\mathbf{z} \in \Lambda_\theta \setminus
\{\mathbf{0}\}$. -/
theorem geomMeanAbs_pos_of_mem_thetaLattice {θ : ℝ} (hθ : Irrational θ)
    {z : Fin 2 → ℝ} (hz : z ∈ thetaLattice θ) (hne : z ≠ 0) :
    0 < geomMeanAbs z := by
  obtain ⟨x, y, rfl⟩ := mem_thetaLattice_iff.mp hz
  have hxy : ¬(x = 0 ∧ y = 0) := by
    rwa [← thetaLatticeVec_eq_zero_iff θ x y]
  rw [geomMeanAbs_pos_iff]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, thetaLatticeVec_zero_apply]
    intro h0
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hxy
      refine ⟨hx0, ?_⟩
      have hy0 : (y : ℝ) = 0 := by
        rw [hx0, Int.cast_zero, mul_zero, zero_sub, neg_eq_zero] at h0
        exact h0
      exact Int.cast_eq_zero.mp hy0
    have hrat : θ = ((y : ℚ) / (x : ℚ) : ℚ) := by
      have hxR : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx_ne
      push_cast
      rw [eq_div_iff hxR]
      linarith
    exact hθ ⟨(y : ℚ) / (x : ℚ), hrat.symm⟩
  · simp only [Fin.mk_one, thetaLatticeVec_one_apply]
    intro h1
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hxy
      refine ⟨?_, hy0⟩
      have hx0 : (x : ℝ) = 0 := by
        rw [hy0, Int.cast_zero, mul_zero, add_zero] at h1
        exact h1
      exact Int.cast_eq_zero.mp hx0
    have hrat : θ = (-(x : ℚ) / (y : ℚ) : ℚ) := by
      have hyR : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy_ne
      push_cast
      rw [eq_div_iff hyR]
      linarith
    exact hθ ⟨-(x : ℚ) / (y : ℚ), hrat.symm⟩

/-- **Lemma 1 for $\Lambda_\theta$** (`\label{l:hyperbolic_is_also_relative}`,
`weak_exp_real_number.tex:L467-469`): for every irrational $\theta \in \mathbb{R}$, every hyperbolic
minimum of $\Lambda_\theta$ (with zero extra coordinate hypotheses) is also a relative minimum of
$\Lambda_\theta$. -/
theorem IsHyperbolicMinimum.isRelativeMinimum_thetaLattice {θ : ℝ} (hθ : Irrational θ)
    {z : Fin 2 → ℝ} (hhyp : IsHyperbolicMinimum (thetaLattice θ) z) :
    IsRelativeMinimum (thetaLattice θ) z := by
  by_cases hz0 : z = 0
  · subst hz0
    exact isRelativeMinimum_zero (thetaLattice θ)
  · exact hhyp.isRelativeMinimum_of_geomMeanAbs_pos
      (geomMeanAbs_pos_of_mem_thetaLattice hθ hhyp.1 hz0)

/-- Non-vacuity witness confirming the hypotheses of
`IsHyperbolicMinimum.isRelativeMinimum_of_geomMeanAbs_pos` and
`IsHyperbolicMinimum.isRelativeMinimum_thetaLattice` hold jointly at $\mathbf{z} = (-1, \sqrt{2})
\in \Lambda_{\sqrt{2}}$. -/
theorem witness_hyperbolic_and_relative_minimum_thetaLattice :
    ∃ (θ : ℝ) (z : Fin 2 → ℝ),
      Irrational θ ∧ z ∈ thetaLattice θ ∧ z ≠ 0 ∧ 0 < geomMeanAbs z ∧
      IsHyperbolicMinimum (thetaLattice θ) z ∧ IsRelativeMinimum (thetaLattice θ) z := by
  refine ⟨√2, thetaLatticeVec √2 0 1, irrational_sqrt_two, thetaLatticeVec_mem √2 0 1, ?_, ?_, ?_⟩
  · rw [ne_eq, thetaLatticeVec_eq_zero_iff]
    omega
  · exact geomMeanAbs_pos_of_mem_thetaLattice irrational_sqrt_two (thetaLatticeVec_mem √2 0 1)
      (by rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega)
  · have hhyp : IsHyperbolicMinimum (thetaLattice √2) (thetaLatticeVec √2 0 1) := by
      refine ⟨thetaLatticeVec_mem √2 0 1, ?_⟩
      rintro ⟨w, hwΛ, hw0, hnorm, hpi⟩
      obtain ⟨x, y, rfl⟩ := mem_thetaLattice_iff.mp hwΛ
      have hxy : ¬(x = 0 ∧ y = 0) := by rwa [← thetaLatticeVec_eq_zero_iff √2 x y]
      have hnorm_z : ‖thetaLatticeVec √2 0 1‖ = √2 := by
        rw [norm_fin_two]
        simp only [thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply, Int.cast_zero, mul_zero,
          zero_sub, abs_neg, Int.cast_one, abs_one, zero_add, mul_one,
          abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact max_eq_right (Real.one_le_sqrt.mpr (by norm_num))
      rw [hnorm_z, norm_fin_two] at hnorm
      have hw0_le : |√2 * (x : ℝ) - (y : ℝ)| ≤ √2 := le_trans (le_max_left _ _) hnorm
      have hw1_le : |(x : ℝ) + √2 * (y : ℝ)| ≤ √2 := le_trans (le_max_right _ _) hnorm
      have hsq_sum : ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) * 3 =
          (√2 * (x : ℝ) - (y : ℝ)) ^ 2 + ((x : ℝ) + √2 * (y : ℝ)) ^ 2 := by
        have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hxy_le : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ 4 / 3 := by
        have hsum_le : (√2 * (x : ℝ) - (y : ℝ)) ^ 2 + ((x : ℝ) + √2 * (y : ℝ)) ^ 2 ≤ 4 := by
          have hs0 : (√2 * (x : ℝ) - (y : ℝ)) ^ 2 ≤ 2 := by
            nlinarith [abs_le.mp hw0_le, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
              Real.sqrt_nonneg 2]
          have hs1 : ((x : ℝ) + √2 * (y : ℝ)) ^ 2 ≤ 2 := by
            nlinarith [abs_le.mp hw1_le, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
              Real.sqrt_nonneg 2]
          linarith
        linarith
      have hxy_int : x ^ 2 + y ^ 2 ≤ 1 := by
        have hcast : ((x ^ 2 + y ^ 2 : ℤ) : ℝ) ≤ 4 / 3 := by exact_mod_cast hxy_le
        have hlt : ((x ^ 2 + y ^ 2 : ℤ) : ℝ) < (2 : ℤ) := by norm_num; linarith
        have hilt : x ^ 2 + y ^ 2 < 2 := Int.cast_lt.mp hlt
        omega
      have hpi_eq : geomMeanAbs (thetaLatticeVec √2 x y) ^ 2 =
          geomMeanAbs (thetaLatticeVec √2 0 1) ^ 2 := by
        rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]
        have hx_bdd : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        have hy_bdd : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl | rfl | rfl <;>
          rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with rfl | rfl | rfl
        · exfalso; norm_num at hxy_int
        · simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
        · exfalso; norm_num at hxy_int
        · simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
        · exfalso; exact hxy ⟨rfl, rfl⟩
        · simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
        · exfalso; norm_num at hxy_int
        · simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
        · exfalso; norm_num at hxy_int
      nlinarith [geomMeanAbs_nonneg (thetaLatticeVec √2 x y),
        geomMeanAbs_nonneg (thetaLatticeVec √2 0 1)]
    exact ⟨hhyp, hhyp.isRelativeMinimum_thetaLattice irrational_sqrt_two⟩

end Papers.arxiv_2507_03554
