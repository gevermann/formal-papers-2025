module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "$B_h$-sets of real
   and complex numbers", arXiv:2502.21272 (v3), https://arxiv.org/abs/2502.21272 (DOI:
   https://doi.org/10.4153/S0008439525100775). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21272.Defs

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Openness and Density of $B_h$-Vectors, $\mathcal{B}_\infty$, and $B_h[g]$-Vectors

This module proves that over $K = \mathbb{R}$ or $\mathbb{C}$ (`[RCLike K]`), the set
$\mathcal{B}_h$ of $B_h$-vectors in $K^n$ is open and dense for every $n, h \in \mathbb{N}$,
deduces via Baire's category theorem that the infinite intersection
$\mathcal{B}_\infty = \bigcap_{h \ge 1} \mathcal{B}_h$ is dense in $K^n$, establishes density
(for $g \ge 1$, with sharpness at $g = 0$) and openness of the set of $B_h[g]$-vectors in $K^n$
(resolving the closing problem of the paper affirmatively), and provides concrete non-vacuity
witnesses in $\mathbb{R}^3$ and $\mathbb{C}^3$.

## Main declarations

* `norm_sum_nsmul_sub_le_two_mul_norm`, `mem_bhVectorSet_add_of_norm_lt`, `isOpen_bhVectorSet`:
  quantitative $\ell^1$–$\ell^\infty$ perturbation bound on $\mathcal{X}_{h,n}$, stability of
  $\mathcal{B}_h$ under small additive perturbations, and openness of $\mathcal{B}_h$ in $K^n$.
* `exists_mem_bhVectorSet_norm_lt`: existence of $B_h$-vectors of arbitrarily small $\ell^\infty$
  norm via contraction of the $(h+2)$-adic vector `baseBhVector`.
* `exists_mem_bhVectorSet_norm_sub_lt`, `dense_bhVectorSet`: quantitative $(\mathcal{U},
  \mathcal{V})$-partition approximation of arbitrary vectors in $K^n$ by $B_h$-vectors, and
  density of $\mathcal{B}_h$ in $K^n$.
* `dense_and_isOpen_bhVectorSet`, `dense_bhInfVectorSet`: joint dense-open property of
  $\mathcal{B}_h$ and Baire density of $\mathcal{B}_\infty = \bigcap_{h \ge 1} \mathcal{B}_h$.
* `dense_bhgVectorSet`, `not_dense_bhgVectorSet_zero`, `isOpen_bhgVectorSet`,
  `dense_and_isOpen_bhgVectorSet`: density of $B_h[g]$-vectors for $1 \le g$, sharpness at
  $g = 0$, and openness of $B_h[g]$-vectors in $K^n$.
* `exists_ball_subset_bhVectorSet_complex`, `exists_mem_bhInfVectorSet_complex_approx_ap`,
  `exists_mem_bhInfVectorSet_real_approx_ap`: concrete open-ball and $\mathcal{B}_\infty$
  approximation witnesses around `![0, 1, I]` and `![1, 2, 3]` in $\mathbb{C}^3$ and
  $\mathbb{R}^3$.

## Source correspondence

* `main.tex`, Section 2, Theorem 1 (openness of $\mathcal{B}_h$):
  `norm_sum_nsmul_sub_le_two_mul_norm`, `mem_bhVectorSet_add_of_norm_lt`, `isOpen_bhVectorSet`.
* `main.tex`, Section 2, Lemma 1 (arbitrarily small $B_h$-vectors):
  `exists_mem_bhVectorSet_norm_lt`.
* `main.tex`, Section 2, Theorem 2 (density of $\mathcal{B}_h$):
  `exists_mem_bhVectorSet_norm_sub_lt`, `dense_bhVectorSet`.
* `main.tex`, Section 2 (dense open $\mathcal{B}_h$ and Baire
  density of $\mathcal{B}_\infty$): `dense_and_isOpen_bhVectorSet`, `dense_bhInfVectorSet`.
* `main.tex`, Section 3 ($B_h[g]$-vectors and closing openness
  problem): `dense_bhgVectorSet`, `not_dense_bhgVectorSet_zero`, `isOpen_bhgVectorSet`,
  `dense_and_isOpen_bhgVectorSet`.
-/

@[expose] public section

namespace Papers.arxiv_2502_21272

/-! ### Openness of $\mathcal{B}_h$ and Quantitative Metric Perturbation -/

private lemma sum_nsmul_add {G : Type*} [AddCommMonoid G] {n : ℕ}
    (x : Fin n → ℕ) (a b : Fin n → G) :
    (∑ i, x i • (a + b) i) = (∑ i, x i • a i) + ∑ i, x i • b i := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

private lemma finset_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ)
    {x : α} (hx : x ∈ s) :
    s.inf' hs f ≤ f x := by
  have heq : hs = ⟨x, hx⟩ := Subsingleton.elim _ _
  rw [heq]
  exact Finset.inf'_le f hx

private lemma isOpen_setOf_injective (K : Type*) [RCLike K] (n : ℕ) :
    IsOpen {a : Fin n → K | Function.Injective a} := by
  have heq : {a : Fin n → K | Function.Injective a} =
      ⋂ (i : Fin n) (j : Fin n), {a : Fin n → K | i ≠ j → a i ≠ a j} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ha i j hij heq ↦ hij (ha heq),
      fun h i j heq ↦ by_contra fun hij ↦ h i j hij heq⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hset : {a : Fin n → K | i ≠ i → a i ≠ a i} = Set.univ :=
      Set.eq_univ_of_forall fun _ hne ↦ False.elim (hne rfl)
    rw [hset]
    exact isOpen_univ
  · have hset : {a : Fin n → K | i ≠ j → a i ≠ a j} = {a : Fin n → K | a i ≠ a j} := by
      ext a
      simp [hij]
    rw [hset]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- For integer-simplex vectors `x, y ∈ Set.natSimplex h n` and any `b : Fin n → K`, the norm of
the difference of their $\mathbb{N}$-linear combinations is bounded by `2 * h * ‖b‖`. -/
theorem norm_sum_nsmul_sub_le_two_mul_norm {K : Type*} [RCLike K] {n h : ℕ}
    {x y : Fin n → ℕ} (hx : x ∈ Set.natSimplex h n) (hy : y ∈ Set.natSimplex h n)
    (b : Fin n → K) :
    ‖∑ i, x i • b i - ∑ i, y i • b i‖ ≤ 2 * (h : ℝ) * ‖b‖ := by
  have hdiff : ∑ i, x i • b i - ∑ i, y i • b i =
      ∑ i, RCLike.ofReal ((x i : ℝ) - (y i : ℝ)) * b i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nsmul_eq_mul, nsmul_eq_mul, ← sub_mul, RCLike.ofReal_sub, RCLike.ofReal_natCast,
      RCLike.ofReal_natCast]
  rw [hdiff]
  calc
    ‖∑ i, RCLike.ofReal ((x i : ℝ) - (y i : ℝ)) * b i‖
        ≤ ∑ i, ‖RCLike.ofReal ((x i : ℝ) - (y i : ℝ)) * b i‖ := norm_sum_le _ _
    _ = ∑ i, |(x i : ℝ) - (y i : ℝ)| * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, RCLike.norm_ofReal]
    _ ≤ ∑ i, |(x i : ℝ) - (y i : ℝ)| * ‖b‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm b i) (abs_nonneg _)
    _ = (∑ i, |(x i : ℝ) - (y i : ℝ)|) * ‖b‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (h : ℝ) * ‖b‖ :=
        mul_le_mul_of_nonneg_right
          (Set.sum_abs_sub_le_two_mul_of_mem_natSimplex hx hy) (norm_nonneg b)

/-- Quantitative perturbation stability of $\mathcal{B}_h$: if `1 ≤ h` and all distinct simplex
sums of `a` are separated by at least `Δ`, then `a + b ∈ bhVectorSet K n h` for every perturbation
`b` with `‖b‖ < Δ / (2 * h)`. -/
theorem mem_bhVectorSet_add_of_norm_lt {K : Type*} [RCLike K] {n h : ℕ} (hh : 1 ≤ h)
    {a b : Fin n → K} {Δ : ℝ}
    (hΔ : ∀ x ∈ Set.natSimplex h n, ∀ y ∈ Set.natSimplex h n, x ≠ y →
      Δ ≤ ‖∑ i, x i • a i - ∑ i, y i • a i‖)
    (hb : ‖b‖ < Δ / (2 * (h : ℝ))) :
    a + b ∈ bhVectorSet K n h := by
  rw [mem_bhVectorSet_iff, isBhVector_iff_injOn_natSimplex hh]
  intro x hx y hy hsum
  dsimp only at hsum
  by_contra hxy
  rw [sum_nsmul_add, sum_nsmul_add] at hsum
  have hsub : ∑ i, x i • a i - ∑ i, y i • a i = ∑ i, y i • b i - ∑ i, x i • b i :=
    sub_eq_sub_iff_add_eq_add.mpr (hsum.trans (add_comm _ _))
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    linarith
  have hlt : 2 * (h : ℝ) * ‖b‖ < Δ := by
    have hmul := mul_lt_mul_of_pos_left hb h2h_pos
    rwa [mul_div_cancel₀ Δ h2h_pos.ne'] at hmul
  have habs : Δ < Δ := calc
    Δ ≤ ‖∑ i, x i • a i - ∑ i, y i • a i‖ := hΔ x hx y hy hxy
    _ = ‖∑ i, y i • b i - ∑ i, x i • b i‖ := by rw [hsub]
    _ ≤ 2 * (h : ℝ) * ‖b‖ := norm_sum_nsmul_sub_le_two_mul_norm hy hx b
    _ < Δ := hlt
  exact lt_irrefl Δ habs

/-- For $K = \mathbb{R}$ or $\mathbb{C}$ (`[RCLike K]`), the set `bhVectorSet K n h` of
$B_h$-vectors is an open subset of `Fin n → K` for all `n, h : ℕ`. -/
theorem isOpen_bhVectorSet (K : Type*) [RCLike K] (n h : ℕ) :
    IsOpen (bhVectorSet K n h) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [bhVectorSet_zero_eq K n]
    exact isOpen_setOf_injective K n
  · rw [Metric.isOpen_iff]
    intro a ha
    let P : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
      ((Finset.natSimplex h n) ×ˢ (Finset.natSimplex h n)).filter fun p ↦ p.1 ≠ p.2
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨1, one_pos, fun c hc ↦ ?_⟩
      have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
        have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
        linarith
      have hnorm : ‖c - a‖ < (2 * (h : ℝ)) / (2 * (h : ℝ)) := by
        rw [div_self h2h_pos.ne', ← dist_eq_norm]
        exact Metric.mem_ball.mp hc
      have hvac : ∀ x ∈ Set.natSimplex h n, ∀ y ∈ Set.natSimplex h n, x ≠ y →
          2 * (h : ℝ) ≤ ‖∑ i, x i • a i - ∑ i, y i • a i‖ := by
        intro x hx y hy hxy
        have hmem : (x, y) ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_natSimplex_iff.mpr hx,
            Finset.mem_natSimplex_iff.mpr hy⟩, hxy⟩
        rw [hP] at hmem
        exact False.elim (Finset.notMem_empty _ hmem)
      simpa only [add_sub_cancel] using mem_bhVectorSet_add_of_norm_lt hh hvac hnorm
    · let Δ : ℝ := P.inf' hP fun p ↦ ‖∑ i, p.1 i • a i - ∑ i, p.2 i • a i‖
      have hΔ_pos : 0 < Δ := by
        rw [Finset.lt_inf'_iff hP]
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩
        rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
        have hsum_ne : ∑ i, p.1 i • a i ≠ ∑ i, p.2 i • a i := fun heq ↦
          hne ((isBhVector_iff_injOn_natSimplex hh).mp (mem_bhVectorSet_iff.mp ha)
            (Finset.mem_natSimplex_iff.mp hp1) (Finset.mem_natSimplex_iff.mp hp2) heq)
        exact norm_sub_pos_iff.mpr hsum_ne
      have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
        have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
        linarith
      refine ⟨Δ / (2 * (h : ℝ)), div_pos hΔ_pos h2h_pos, fun c hc ↦ ?_⟩
      have hnorm : ‖c - a‖ < Δ / (2 * (h : ℝ)) := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hc
      have hΔ_le : ∀ x ∈ Set.natSimplex h n, ∀ y ∈ Set.natSimplex h n, x ≠ y →
          Δ ≤ ‖∑ i, x i • a i - ∑ i, y i • a i‖ := by
        intro x hx y hy hxy
        have hmem : (x, y) ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_natSimplex_iff.mpr hx,
            Finset.mem_natSimplex_iff.mpr hy⟩, hxy⟩
        exact finset_inf'_le hP (fun p ↦ ‖∑ i, p.1 i • a i - ∑ i, p.2 i • a i‖) hmem
      simpa only [add_sub_cancel] using mem_bhVectorSet_add_of_norm_lt hh hΔ_le hnorm

/-! ### Arbitrarily Small $B_h$-Vectors -/

private lemma exists_smul_norm_lt {K : Type*} [RCLike K] {n : ℕ} (w : Fin n → K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : K, c ≠ 0 ∧ ‖c • w‖ < δ := by
  have hden_pos : 0 < 2 * (‖w‖ + 1) := by
    have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
    linarith
  have hr_pos : 0 < δ / (2 * (‖w‖ + 1)) := div_pos hδ hden_pos
  refine ⟨algebraMap ℝ K (δ / (2 * (‖w‖ + 1))), ?_, ?_⟩
  · exact fun h0 ↦ hr_pos.ne' ((algebraMap ℝ K).injective (h0.trans (map_zero _).symm))
  · rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos hr_pos]
    have hw_lt : ‖w‖ < 2 * (‖w‖ + 1) := by
      have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
      linarith
    calc
      δ / (2 * (‖w‖ + 1)) * ‖w‖ = δ * ‖w‖ / (2 * (‖w‖ + 1)) := div_mul_eq_mul_div δ _ ‖w‖
      _ < δ := (div_lt_iff₀ hden_pos).mpr (mul_lt_mul_of_pos_left hw_lt hδ)

/-- For every `δ > 0`, there exists a $B_h$-vector `b ∈ bhVectorSet K n h` with `‖b‖ < δ`. -/
theorem exists_mem_bhVectorSet_norm_lt (K : Type*) [RCLike K] (n h : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ bhVectorSet K n h, ‖b‖ < δ := by
  obtain ⟨c, hc_ne, hnorm⟩ := exists_smul_norm_lt (baseBhVector K h n) hδ
  refine ⟨c • baseBhVector K h n, ?_, hnorm⟩
  rw [mem_bhVectorSet_iff, isBhVector_smul_iff hc_ne]
  exact isBhVector_baseBhVector K h n

/-! ### Density of $\mathcal{B}_h$ and Baire Density of $\mathcal{B}_\infty$ -/

private lemma exists_mem_bhVectorSet_norm_sub_lt_of_pos {K : Type*} [RCLike K] {n h : ℕ}
    (hh : 1 ≤ h) (a : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ bhVectorSet K n h, ‖c - a‖ < ε := by
  classical
  let U : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
    ((Finset.natSimplex h n) ×ˢ (Finset.natSimplex h n)).filter fun p ↦
      p.1 ≠ p.2 ∧ ∑ i, p.1 i • a i ≠ ∑ i, p.2 i • a i
  rcases U.eq_empty_or_nonempty with hU | hU
  · obtain ⟨b, hb, hb_norm⟩ := exists_mem_bhVectorSet_norm_lt K n h hε
    refine ⟨a + b, ?_, by simpa only [add_sub_cancel_left] using hb_norm⟩
    rw [mem_bhVectorSet_iff, isBhVector_iff_injOn_natSimplex hh]
    intro x hx y hy hsum
    dsimp only at hsum
    by_contra hxy
    have ha_eq : ∑ i, x i • a i = ∑ i, y i • a i := by
      by_contra ha_ne
      have hmem : (x, y) ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_natSimplex_iff.mpr hx,
          Finset.mem_natSimplex_iff.mpr hy⟩, hxy, ha_ne⟩
      rw [hU] at hmem
      exact Finset.notMem_empty _ hmem
    rw [sum_nsmul_add, sum_nsmul_add, ha_eq] at hsum
    have hb_eq : ∑ i, x i • b i = ∑ i, y i • b i := add_left_cancel hsum
    exact hxy ((isBhVector_iff_injOn_natSimplex hh).mp (mem_bhVectorSet_iff.mp hb) hx hy hb_eq)
  · let Δ : ℝ := U.inf' hU fun p ↦ ‖∑ i, p.1 i • a i - ∑ i, p.2 i • a i‖
    have hΔ_pos : 0 < Δ := by
      rw [Finset.lt_inf'_iff hU]
      intro p hp
      exact norm_sub_pos_iff.mpr (Finset.mem_filter.mp hp).2.2
    have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
      linarith
    have hmin_pos : 0 < min ε (Δ / (2 * (h : ℝ))) := lt_min hε (div_pos hΔ_pos h2h_pos)
    obtain ⟨b, hb, hb_norm⟩ := exists_mem_bhVectorSet_norm_lt K n h hmin_pos
    have hb_ε : ‖b‖ < ε := hb_norm.trans_le (min_le_left _ _)
    have hb_Δ : ‖b‖ < Δ / (2 * (h : ℝ)) := hb_norm.trans_le (min_le_right _ _)
    refine ⟨a + b, ?_, by simpa only [add_sub_cancel_left] using hb_ε⟩
    rw [mem_bhVectorSet_iff, isBhVector_iff_injOn_natSimplex hh]
    intro x hx y hy hsum
    dsimp only at hsum
    by_contra hxy
    rw [sum_nsmul_add, sum_nsmul_add] at hsum
    by_cases ha_eq : ∑ i, x i • a i = ∑ i, y i • a i
    · rw [ha_eq] at hsum
      have hb_eq : ∑ i, x i • b i = ∑ i, y i • b i := add_left_cancel hsum
      exact hxy ((isBhVector_iff_injOn_natSimplex hh).mp (mem_bhVectorSet_iff.mp hb) hx hy hb_eq)
    · have hmem : (x, y) ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_natSimplex_iff.mpr hx,
          Finset.mem_natSimplex_iff.mpr hy⟩, hxy, ha_eq⟩
      have hΔ_le : Δ ≤ ‖∑ i, x i • a i - ∑ i, y i • a i‖ :=
        finset_inf'_le hU (fun p ↦ ‖∑ i, p.1 i • a i - ∑ i, p.2 i • a i‖) hmem
      have hsub : ∑ i, x i • a i - ∑ i, y i • a i = ∑ i, y i • b i - ∑ i, x i • b i :=
        sub_eq_sub_iff_add_eq_add.mpr (hsum.trans (add_comm _ _))
      have hlt : 2 * (h : ℝ) * ‖b‖ < Δ := by
        have hmul := mul_lt_mul_of_pos_left hb_Δ h2h_pos
        rwa [mul_div_cancel₀ Δ h2h_pos.ne'] at hmul
      have habs : Δ < Δ := calc
        Δ ≤ ‖∑ i, x i • a i - ∑ i, y i • a i‖ := hΔ_le
        _ = ‖∑ i, y i • b i - ∑ i, x i • b i‖ := by rw [hsub]
        _ ≤ 2 * (h : ℝ) * ‖b‖ := norm_sum_nsmul_sub_le_two_mul_norm hy hx b
        _ < Δ := hlt
      exact lt_irrefl Δ habs

/-- Every vector `a : Fin n → K` can be approximated within any `ε > 0` in $\ell^\infty$ norm by a
$B_h$-vector `c ∈ bhVectorSet K n h`. -/
theorem exists_mem_bhVectorSet_norm_sub_lt (K : Type*) [RCLike K] (n h : ℕ)
    (a : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ bhVectorSet K n h, ‖c - a‖ < ε := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · obtain ⟨c, hc, hca⟩ := exists_mem_bhVectorSet_norm_sub_lt_of_pos (le_refl 1) a hε
    exact ⟨c, bhVectorSet_subset_zero K n 1 hc, hca⟩
  · exact exists_mem_bhVectorSet_norm_sub_lt_of_pos hh a hε

/-- For $K = \mathbb{R}$ or $\mathbb{C}$ (`[RCLike K]`), the set `bhVectorSet K n h` of
$B_h$-vectors is dense in `Fin n → K` for all `n, h : ℕ`. -/
theorem dense_bhVectorSet (K : Type*) [RCLike K] (n h : ℕ) :
    Dense (bhVectorSet K n h) := by
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨c, hc, hca⟩ := exists_mem_bhVectorSet_norm_sub_lt K n h a hε
  exact ⟨c, Metric.mem_ball.mpr (by rwa [dist_eq_norm]), hc⟩

/-- For $K = \mathbb{R}$ or $\mathbb{C}$ (`[RCLike K]`), `bhVectorSet K n h` is both dense and open
in `Fin n → K` for all `n, h : ℕ`. -/
theorem dense_and_isOpen_bhVectorSet (K : Type*) [RCLike K] (n h : ℕ) :
    Dense (bhVectorSet K n h) ∧ IsOpen (bhVectorSet K n h) :=
  ⟨dense_bhVectorSet K n h, isOpen_bhVectorSet K n h⟩

/-- By Baire's category theorem, the intersection `bhInfVectorSet K n = ⋂_{h ≥ 1} bhVectorSet K n h`
of $B_h$-vector sets across all positive orders `h` is dense in `Fin n → K`. -/
theorem dense_bhInfVectorSet (K : Type*) [RCLike K] (n : ℕ) :
    Dense (bhInfVectorSet K n) := by
  rw [bhInfVectorSet_def]
  exact dense_biInter_of_isOpen (S := {h : ℕ | 1 ≤ h})
    (fun h _ ↦ isOpen_bhVectorSet K n h)
    (Set.to_countable _)
    (fun h _ ↦ dense_bhVectorSet K n h)

/-! ### Density and Openness of $B_h[g]$-Vectors -/

/-- Whenever `1 ≤ g`, the set `bhgVectorSet K n h g` of $B_h[g]$-vectors is dense in
`Fin n → K`. -/
theorem dense_bhgVectorSet (K : Type*) [RCLike K] (n h : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    Dense (bhgVectorSet K n h g) :=
  (dense_bhVectorSet K n h).mono (bhVectorSet_subset_bhgVectorSet hg)

/-- Sharpness of `1 ≤ g` in `dense_bhgVectorSet`: for `1 ≤ h` and `1 ≤ n`, `bhgVectorSet K n h 0`
is not dense in `Fin n → K`. -/
theorem not_dense_bhgVectorSet_zero (K : Type*) [RCLike K] {n h : ℕ}
    (hh : 1 ≤ h) (hn : 1 ≤ n) :
    ¬ Dense (bhgVectorSet K n h 0) := by
  rw [bhgVectorSet_zero_eq_empty hh hn]
  intro hd
  have hmem : (0 : Fin n → K) ∈ closure (∅ : Set (Fin n → K)) := hd 0
  rw [closure_empty] at hmem
  exact hmem

private lemma continuous_sum_nsmul {K : Type*} [RCLike K] {n : ℕ} (x : Fin n → ℕ) :
    Continuous (fun a : Fin n → K ↦ ∑ i, x i • a i) := by
  suffices ∀ s : Finset (Fin n), Continuous (fun a : Fin n → K ↦ ∑ i ∈ s, x i • a i) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert i s hi ih =>
    have hfun : (fun a : Fin n → K ↦ ∑ j ∈ insert i s, x j • a j) =
        fun a ↦ x i • a i + ∑ j ∈ s, x j • a j :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfun]
    exact ((continuous_apply i).nsmul (x i)).add ih

/-- Affirmative solution to the openness problem for $B_h[g]$-vectors: for $K = \mathbb{R}$ or
$\mathbb{C}$ (`[RCLike K]`), `bhgVectorSet K n h g` is an open subset of `Fin n → K` for all
`n, h, g : ℕ`. -/
theorem isOpen_bhgVectorSet (K : Type*) [RCLike K] (n h g : ℕ) :
    IsOpen (bhgVectorSet K n h g) := by
  have heq : bhgVectorSet K n h g =
      {a : Fin n → K | Function.Injective a} ∩
        ⋂ S ∈ (Finset.natSimplex h n).powersetCard (g + 1),
          {a : Fin n → K | ∀ x ∈ S, ∀ y ∈ S, ∑ i, x i • a i = ∑ i, y i • a i}ᶜ := by
    ext a
    rw [mem_bhgVectorSet_iff, isBhgVector_iff_forall_powersetCard]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [heq]
  refine (isOpen_setOf_injective K n).inter ?_
  refine Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun S _ ↦ isOpen_compl_iff.mpr ?_
  have hS_eq : {a : Fin n → K | ∀ x ∈ S, ∀ y ∈ S, ∑ i, x i • a i = ∑ i, y i • a i} =
      ⋂ x ∈ S, ⋂ y ∈ S, {a : Fin n → K | ∑ i, x i • a i = ∑ i, y i • a i} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hS_eq]
  refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦ ?_
  exact isClosed_eq (continuous_sum_nsmul x) (continuous_sum_nsmul y)

/-- Whenever `1 ≤ g`, the set `bhgVectorSet K n h g` of $B_h[g]$-vectors is both dense and open in
`Fin n → K`. -/
theorem dense_and_isOpen_bhgVectorSet (K : Type*) [RCLike K] (n h : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    Dense (bhgVectorSet K n h g) ∧ IsOpen (bhgVectorSet K n h g) :=
  ⟨dense_bhgVectorSet K n h hg, isOpen_bhgVectorSet K n h g⟩

/-! ### Concrete Non-Vacuity Witnesses in $\mathbb{R}^3$ and $\mathbb{C}^3$ -/

/-- There exists an open $\ell^\infty$-ball of positive radius around `![0, 1, I]` in `ℂ³`
consisting entirely of $B_2$-vectors. -/
theorem exists_ball_subset_bhVectorSet_complex :
    ∃ r > 0, Metric.ball ![(0 : ℂ), 1, Complex.I] r ⊆ bhVectorSet ℂ 3 2 := by
  have hmem : ![(0 : ℂ), 1, Complex.I] ∈ bhVectorSet ℂ 3 2 :=
    mem_bhVectorSet_iff.mpr
      (mem_bhInfVectorSet_iff.mp complex_witness_mem_bhInfVectorSet 2 (by decide))
  exact Metric.isOpen_iff.mp (isOpen_bhVectorSet ℂ 3 2) _ hmem

/-- Every neighborhood of the non-$B_2$ arithmetic progression `![1, 2, 3]` in `ℂ³` contains a
distinct vector belonging to `bhInfVectorSet ℂ 3` (simultaneously a $B_h$-vector for all
`1 ≤ h`). -/
theorem exists_mem_bhInfVectorSet_complex_approx_ap {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ bhInfVectorSet ℂ 3,
      ‖c - ![(1 : ℂ), 2, 3]‖ < ε ∧ c ≠ ![(1 : ℂ), 2, 3] := by
  obtain ⟨c, hc_ball, hc_inf⟩ :=
    Metric.dense_iff.mp (dense_bhInfVectorSet ℂ 3) ![(1 : ℂ), 2, 3] ε hε
  refine ⟨c, hc_inf, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hc_ball
  · rintro rfl
    exact complex_ap_notMem_bhVectorSet
      (mem_bhVectorSet_iff.mpr (mem_bhInfVectorSet_iff.mp hc_inf 2 (by decide)))

/-- Every neighborhood of the non-$B_2$ arithmetic progression `![1, 2, 3]` in `ℝ³` contains a
distinct vector belonging to `bhInfVectorSet ℝ 3` (simultaneously a $B_h$-vector for all
`1 ≤ h`). -/
theorem exists_mem_bhInfVectorSet_real_approx_ap {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ bhInfVectorSet ℝ 3,
      ‖c - ![(1 : ℝ), 2, 3]‖ < ε ∧ c ≠ ![(1 : ℝ), 2, 3] := by
  obtain ⟨c, hc_ball, hc_inf⟩ :=
    Metric.dense_iff.mp (dense_bhInfVectorSet ℝ 3) ![(1 : ℝ), 2, 3] ε hε
  refine ⟨c, hc_inf, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hc_ball
  · rintro rfl
    exact real_ap_notMem_bhVectorSet
      (mem_bhVectorSet_iff.mpr (mem_bhInfVectorSet_iff.mp hc_inf 2 (by decide)))

end Papers.arxiv_2502_21272

end
