module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Chen, Kegan Li, Yiran Meng, Zhiyi
   Xiao, Pengqi Wu, "BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary
   Information", arXiv:2501.08006 (v1), https://arxiv.org/abs/2501.08006. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08006.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Probabilistic Sample Covering Radius on Partitioned Sets (Lemma 2)

This module formalizes Lemma 2 (`\label{lemma_2}`) in Appendix A of `arXiv:2501.08006v1`
(citing Shin, Darbon, and Karniadakis, *Commun. Comput. Phys.* 2020, Appendix B), establishing
a high-probability upper bound on the covering radius of $n$ i.i.d. samples drawn from a
probability measure $\mu$ supported on a subset $X \subseteq \mathbb{R}^d$ admitting
$\varepsilon$-hypercube partitions with lower cell-mass bound $c \varepsilon^s$.

## Main declarations

* `Papers.«arxiv-2501.08006».hypercube_dist_le`:
  any two points in a hypercube of side length $\varepsilon$ in $\mathbb{R}^d$ lie within
  Euclidean distance $\sqrt{d}\,\varepsilon$.
* `Papers.«arxiv-2501.08006».card_le_of_cube_partition`:
  cell-count bound $K \leq (c \varepsilon^s)^{-1}$ for a disjoint partition with cell masses
  at least $c \varepsilon^s$.
* `Papers.«arxiv-2501.08006».prob_pi_all_cells_hit`:
  product-measure coupon-collector union bound showing that $n$ i.i.d. samples hit every
  cell of mass $\geq p$ with probability at least $1 - K (1 - p)^n$.
* `Papers.«arxiv-2501.08006».lemma2_sample_covering_radius`:
  complete proof of Lemma 2 (`\label{lemma_2}`), showing that with probability at least
  $1 - \sqrt{n}(1 - 1/\sqrt{n})^n$, every $x \in X$ lies within distance
  $\sqrt{d} c^{-1/s} n^{-1/(2s)}$ of at least one sample point.

## Source correspondence

* `article.tex` (`arXiv:2501.08006v1`):
  Appendix A, Lemma 2.
-/

public section

open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Metric

namespace Papers.arxiv_2501_08006

/-- Any two points in a hypercube of side length $\varepsilon \geq 0$ in $\mathbb{R}^d$ have
Euclidean distance at most $\sqrt{d}\,\varepsilon$. -/
theorem hypercube_dist_le {d : ℕ} {z x y : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : x ∈ hypercube z ε) (hy : y ∈ hypercube z ε) :
    dist x y ≤ Real.sqrt d * ε := by
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ r : Fin d, ‖x r - y r‖ ^ 2 ≤ ε ^ 2 := by
    intro r
    rw [Real.norm_eq_abs, sq_abs]
    have habs : |x r - y r| ≤ ε := by
      calc
        |x r - y r| = |(x r - z r) - (y r - z r)| := by ring_nf
        _ ≤ |x r - z r| + |y r - z r| := abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (mem_hypercube_iff.mp hx r) (mem_hypercube_iff.mp hy r)
        _ = ε := add_halves ε
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hε])
  have hsum : ∑ r : Fin d, ‖x r - y r‖ ^ 2 ≤ (d : ℝ) * ε ^ 2 := by
    calc
      ∑ r : Fin d, ‖x r - y r‖ ^ 2 ≤ ∑ _r : Fin d, ε ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hcoord r
      _ = (d : ℝ) * ε ^ 2 := by simp
  calc
    Real.sqrt (∑ r : Fin d, ‖x r - y r‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * ε ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * ε := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε]

/-- If a set $S$ with $\mu(S) \leq 1$ is partitioned into $K$ pairwise disjoint measurable
cells each having measure at least $c \varepsilon^s > 0$, then $K \leq (c \varepsilon^s)^{-1}$. -/
theorem card_le_of_cube_partition {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ S ≤ 1) {K : ℕ} {cells : Fin K → Set α}
    (hmeas : ∀ j : Fin K, MeasurableSet (cells j))
    (hdisj : Pairwise fun j k ↦ Disjoint (cells j) (cells k))
    (hunion : (⋃ j : Fin K, cells j) = S)
    {m0 : ℝ} (hm0 : 0 < m0)
    (hcell : ∀ j : Fin K, ENNReal.ofReal m0 ≤ μ (cells j)) :
    (K : ℝ) ≤ m0⁻¹ := by
  have hsum_le : ∑ j : Fin K, ENNReal.ofReal m0 ≤ μ S := by
    have hunion_fin : (⋃ j ∈ (Finset.univ : Finset (Fin K)), cells j) = S := by
      simpa using hunion
    calc
      ∑ j : Fin K, ENNReal.ofReal m0 ≤ ∑ j : Fin K, μ (cells j) :=
        Finset.sum_le_sum fun j _ ↦ hcell j
      _ = μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), cells j) :=
        (measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk) (fun j _ ↦ hmeas j)).symm
      _ = μ S := by rw [hunion_fin]
  have htot : ENNReal.ofReal ((K : ℝ) * m0) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
    simpa [ENNReal.ofReal_one] using hsum_le.trans hS
  have hreal : (K : ℝ) * m0 ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg K) hm0.le),
      ENNReal.toReal_ofReal zero_le_one] at this
  rw [inv_eq_one_div]
  exact (le_div_iff₀ hm0).mpr hreal

/-- In an $n$-fold i.i.d. product probability space $\mu^{\otimes n}$, if $K$ measurable cells
each have probability $\mu(X_j) \geq p \in [0, 1]$, then the event that every cell is visited
by at least one sample has probability at least $1 - K (1 - p)^n$. -/
theorem prob_pi_all_cells_hit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n K : ℕ} {cells : Fin K → Set α}
    (hmeas : ∀ j : Fin K, MeasurableSet (cells j))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcell : ∀ j : Fin K, ENNReal.ofReal p ≤ μ (cells j)) :
    ENNReal.ofReal (1 - (K : ℝ) * (1 - p) ^ n) ≤
      Measure.pi (fun _ : Fin n ↦ μ) {ω : Fin n → α | ∀ j : Fin K, ∃ i : Fin n, ω i ∈ cells j} := by
  let ℙ := Measure.pi (fun _ : Fin n ↦ μ)
  let miss : Fin K → Set (Fin n → α) := fun j ↦ Set.univ.pi (fun _ : Fin n ↦ (cells j)ᶜ)
  have hmiss_meas : ∀ j : Fin K, MeasurableSet (miss j) := fun j ↦
    MeasurableSet.univ_pi fun _ ↦ (hmeas j).compl
  have hmiss_le : ∀ j : Fin K, ℙ (miss j) ≤ ENNReal.ofReal ((1 - p) ^ n) := by
    intro j
    have hpi : ℙ (miss j) = ∏ _i : Fin n, μ (cells j)ᶜ :=
      Measure.pi_pi (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ (cells j)ᶜ)
    rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcompl : μ (cells j)ᶜ ≤ ENNReal.ofReal (1 - p) := by
      rw [prob_compl_eq_one_sub (hmeas j), ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0]
      exact tsub_le_tsub_left (hcell j) (ENNReal.ofReal 1)
    calc
      (μ (cells j)ᶜ) ^ n ≤ (ENNReal.ofReal (1 - p)) ^ n :=
        pow_le_pow_left' hcompl n
      _ = ENNReal.ofReal ((1 - p) ^ n) :=
        (ENNReal.ofReal_pow (sub_nonneg.mpr hp1) n).symm
  let bad : Set (Fin n → α) := ⋃ j : Fin K, miss j
  have hbad_meas : MeasurableSet bad := MeasurableSet.iUnion hmiss_meas
  have hbad_le : ℙ bad ≤ ENNReal.ofReal ((K : ℝ) * (1 - p) ^ n) := by
    calc
      ℙ bad ≤ ∑ j : Fin K, ℙ (miss j) := measure_iUnion_fintype_le ℙ miss
      _ ≤ ∑ _j : Fin K, ENNReal.ofReal ((1 - p) ^ n) :=
        Finset.sum_le_sum fun j _ ↦ hmiss_le j
      _ = (K : ℝ≥0∞) * ENNReal.ofReal ((1 - p) ^ n) := by simp
      _ = ENNReal.ofReal ((K : ℝ) * (1 - p) ^ n) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  have hcompl_eq :
      {ω : Fin n → α | ∀ j : Fin K, ∃ i : Fin n, ω i ∈ cells j} = badᶜ := by
    ext ω
    simp [bad, miss]
  rw [hcompl_eq, prob_compl_eq_one_sub hbad_meas, ← ENNReal.ofReal_one,
    ENNReal.ofReal_sub 1 (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (sub_nonneg.mpr hp1) n))]
  exact tsub_le_tsub_left hbad_le (ENNReal.ofReal 1)

/-- **Lemma 2** (`\label{lemma_2}`, Appendix A of `arXiv:2501.08006v1`):
Let $X \subseteq \mathbb{R}^d$ be equipped with a probability measure $\mu$ satisfying the
$\varepsilon$-hypercube partition and lower cell-mass hypothesis `CubePartitionHypothesis X μ s c`
with $s > 0$ and $c > 0$. Then for every sample size $n \geq 1$, with $\mu^{\otimes n}$-probability
at least $1 - \sqrt{n}(1 - 1/\sqrt{n})^n$, every $x \in X$ has a sample point $x_j$ within
Euclidean distance $\sqrt{d}\,c^{-1/s} n^{-1/(2s)}$. -/
theorem lemma2_sample_covering_radius {d n : ℕ} (hn : 1 ≤ n)
    {X : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {s c ε₀ : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hpart : CubePartitionHypothesis X μ s c ε₀)
    (hε_le : c ^ (-(1 / s)) * (n : ℝ) ^ (-(1 / (2 * s))) ≤ ε₀) :
    ENNReal.ofReal (1 - Real.sqrt n * (1 - 1 / Real.sqrt n) ^ n) ≤
      Measure.pi (fun _ : Fin n ↦ μ)
        {ω : Fin n → EuclideanSpace ℝ (Fin d) |
          ∀ x ∈ X, ∃ j : Fin n,
            dist x (ω j) ≤ Real.sqrt d * c ^ (-(1 / s)) * (n : ℝ) ^ (-(1 / (2 * s)))} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_ge_one
  let ε : ℝ := c ^ (-(1 / s)) * (n : ℝ) ^ (-(1 / (2 * s)))
  have hε_pos : 0 < ε := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hn_pos _)
  have hmass_eq : c * ε ^ s = 1 / Real.sqrt n := by
    have h1 : (c ^ (-(1 / s))) ^ s = c⁻¹ := by
      rw [← Real.rpow_mul hc.le]
      have hexp : -(1 / s) * s = -1 := by field_simp [hs.ne']
      rw [hexp, Real.rpow_neg_one]
    have h2 : ((n : ℝ) ^ (-(1 / (2 * s)))) ^ s = (Real.sqrt n)⁻¹ := by
      rw [← Real.rpow_mul hn_pos.le]
      have hexp : -(1 / (2 * s)) * s = -(1 / 2 : ℝ) := by field_simp [hs.ne']
      rw [hexp, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
    calc
      c * ε ^ s = c * ((c ^ (-(1 / s))) ^ s * ((n : ℝ) ^ (-(1 / (2 * s)))) ^ s) := by
        dsimp [ε]
        rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hn_pos.le _)]
      _ = (c * c⁻¹) * (Real.sqrt n)⁻¹ := by rw [h1, h2]; ring
      _ = 1 / Real.sqrt n := by rw [mul_inv_cancel₀ hc.ne', one_mul, one_div]
  obtain ⟨K, cells, centers, hmeas, hdisj, hunion, hsub, hcell⟩ :=
    ((cubePartitionHypothesis_def X μ s c ε₀).mp hpart).2 ε hε_pos hε_le
  have hK_le : (K : ℝ) ≤ Real.sqrt n := by
    have h1 := card_le_of_cube_partition (μ := μ) (S := X) prob_le_one
      hmeas hdisj hunion (m0 := 1 / Real.sqrt n) (by positivity)
      (fun j ↦ by simpa [hmass_eq] using hcell j)
    rwa [one_div, inv_inv] at h1
  have hp0 : 0 ≤ 1 / Real.sqrt n := by positivity
  have hp1 : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀ hsqrt_ge_one hsqrt_pos.le
  have hhit := prob_pi_all_cells_hit (n := n) hmeas hp0 hp1
    (fun j ↦ by simpa [hmass_eq] using hcell j)
  have hsub_event :
      {ω : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j : Fin K, ∃ i : Fin n, ω i ∈ cells j} ⊆
      {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ x ∈ X, ∃ j : Fin n,
          dist x (ω j) ≤ Real.sqrt d * c ^ (-(1 / s)) * (n : ℝ) ^ (-(1 / (2 * s)))} := by
    intro ω hω x hx
    rw [← hunion, Set.mem_iUnion] at hx
    rcases hx with ⟨k, hxk⟩
    rcases hω k with ⟨j, hωj⟩
    refine ⟨j, ?_⟩
    have hdist := hypercube_dist_le hε_pos.le (hsub k hxk) (hsub k hωj)
    simpa [ε, mul_assoc] using hdist
  have hprob_mono :
      ENNReal.ofReal (1 - Real.sqrt n * (1 - 1 / Real.sqrt n) ^ n) ≤
        ENNReal.ofReal (1 - (K : ℝ) * (1 - 1 / Real.sqrt n) ^ n) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_nonneg : 0 ≤ (1 - 1 / Real.sqrt n) ^ n := pow_nonneg (sub_nonneg.mpr hp1) n
    nlinarith [mul_le_mul_of_nonneg_right hK_le hpow_nonneg]
  exact hprob_mono.trans (hhit.trans (measure_mono hsub_event))

end Papers.arxiv_2501_08006
