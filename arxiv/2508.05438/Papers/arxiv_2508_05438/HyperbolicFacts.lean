module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.GeodesicGeometry
public import PaperLib.Geometry.Metric.MorseStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hyperbolic Geometry Prerequisites for Random Walks and Proper Powers

This module formalizes the geometric facts from Section 1 (`\label{prop:hyperbolic}` and
`\label{lem:criterion_for_quasi_geodesic}`) of de la Salle's paper `arXiv:2508.05438` together with
Bridson–Haefliger Theorem III.H.1.13 on local-to-global stability of $k$-local geodesics for
$k > 8\delta$ in Rips $\delta$-hyperbolic geodesic spaces.

## Main declarations

- `Papers.arxiv_2508_05438.IsHyperbolicConst`: bundled hyperbolicity constant $\delta$ satisfying
  the four properties of Proposition 1.1 (`\label{prop:hyperbolic}`): Rips $\delta$-slimness,
  the four-point Gromov-product inequality, geodesic-segment distance approximation, and both
  discrete and continuous logarithmic detour bounds.
- `Papers.arxiv_2508_05438.exists_isHyperbolicConst_ge_two`: existence of a constant
  $\delta \ge 2$ satisfying `IsHyperbolicConst X δ` in any Gromov-hyperbolic geodesic space.
- `Papers.arxiv_2508_05438.dist_add_dist_add_dist_le_of_gromovProduct`: Lemma 1.2
  (`\label{lem:criterion_for_quasi_geodesic}`), piecewise quasi-geodesic concatenation criterion
  via Gromov products.
- `Papers.arxiv_2508_05438.IsLocalGeodesic`: $k$-local geodesic curve on $[0, L]$.
- `Papers.arxiv_2508_05438.localGeodesic_dist_to_geodesic_le` and
  `Papers.arxiv_2508_05438.geodesic_dist_to_localGeodesic_le`: Bridson–Haefliger
  Theorem III.H.1.13 showing that any $k$-local geodesic with $k > 8\delta$ lies in a
  $2\delta$-neighborhood of a geodesic segment joining its endpoints, while the geodesic lies in a
  $3\delta$-neighborhood of the local geodesic.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - `\label{prop:hyperbolic}` (`exists_isHyperbolicConst_ge_two`)
  - `\label{lem:criterion_for_quasi_geodesic}` (`dist_add_dist_add_dist_le_of_gromovProduct`)
  - Bridson–Haefliger Theorem III.H.1.13 (`localGeodesic_dist_to_geodesic_le`,
    `geodesic_dist_to_localGeodesic_le`)
-/

@[expose] public section

namespace Papers.arxiv_2508_05438

open Filter Metric Set TauCeti

section PropHyperbolic

/-- A constant $\delta \ge 0$ satisfies `IsHyperbolicConst X δ` for a geodesic space $X$ when
the four consequences of hyperbolicity in Proposition 1.1 hold:
1. $X$ is Rips $\delta$-hyperbolic;
2. $\min((x, z)_w, (y, z)_w) \le (x, y)_w + \delta$ for all $w, x, y, z \in X$;
3. every geodesic segment $[x, y]$ satisfies $(x, y)_z \le d(z, [x, y]) \le (x, y)_z + \delta$;
4. every continuous path of length $\le n$ ($n \ge 1$) and every unit-step discrete path of at
   most $n$ steps ($n \in \mathbb{N}$) from $x$ to $y$ comes within distance
   $(x, y)_z + \delta(\log n + 1)$ of any point $z \in X$. -/
structure IsHyperbolicConst (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop where
  /-- Nonnegativity of $\delta$. -/
  nonneg : 0 ≤ δ
  /-- (1) Rips $\delta$-slimness of geodesic triangles. -/
  isRipsHyperbolic : IsRipsHyperbolic X δ
  /-- (2) Four-point Gromov-product inequality. -/
  gromovProduct_le : ∀ w x y z : X,
    min (gromovProduct w x z) (gromovProduct w y z) ≤ gromovProduct w x y + δ
  /-- (3) Distance from any point $z$ to any geodesic segment $[x, y]$. -/
  geodesic_dist_bounds : ∀ (x y z : X) (γ : ℝ → X), IsGeodesicSegment γ x y →
    (∀ t ∈ Icc (0 : ℝ) 1, gromovProduct z x y ≤ dist z (γ t)) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, dist z (γ t) ≤ gromovProduct z x y + δ
  /-- (4a) Discrete unit-step path detour bound. -/
  discrete_path_dist_le : ∀ (n N : ℕ) (p : ℕ → X),
    N ≤ n → (∀ i < N, dist (p i) (p (i + 1)) ≤ 1) → ∀ z : X,
    ∃ i ≤ N, dist z (p i) ≤ gromovProduct z (p 0) (p N) + δ * (Real.log n + 1)
  /-- (4b) Continuous rectifiable path detour bound. -/
  curve_dist_le : ∀ (x y z : X) (p : ℝ → X) {n : ℝ}, 1 ≤ n →
    IsCurveJoining p x y → eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal n →
    ∃ t ∈ Icc (0 : ℝ) 1, dist z (p t) ≤ gromovProduct z x y + δ * (Real.log n + 1)

private lemma gromovProduct_le_dist_geodesicSegment {X : Type*} [PseudoMetricSpace X]
    {x y z : X} {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gromovProduct z x y ≤ dist z (γ t) := by
  have hsum : dist x (γ t) + dist (γ t) y = dist x y := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
  rw [gromovProduct_eq]
  linarith [dist_triangle z (γ t) x, dist_triangle z (γ t) y,
    dist_comm (γ t) x, dist_comm z x, dist_comm z y]

private lemma exists_dist_geodesicSegment_le_gromovProduct_add {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] {δ : ℝ} (hX : IsThinHyperbolic X δ) (x y z : X) {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) :
    ∃ t ∈ Icc (0 : ℝ) 1, dist z (γ t) ≤ gromovProduct z x y + δ := by
  have hu : gromovProduct x y z ∈ Icc 0 (dist x y) :=
    ⟨gromovProduct_nonneg x y z, gromovProduct_le_dist_left x y z⟩
  obtain ⟨t, ht, hxt, hty⟩ := exists_mem_Icc_dist_source_eq hγ hu
  refine ⟨t, ht, ?_⟩
  have hbd := hX.dist_le_max_sub_of_geodesicSegment (x := z) hγ ht
  have h1 : dist z x - dist x (γ t) = gromovProduct z x y := by
    rw [hxt, gromovProduct_eq, gromovProduct_eq, dist_comm z x, dist_comm z y, dist_comm y z]
    ring
  have h2 : dist z y - dist (γ t) y = gromovProduct z x y := by
    rw [hty, gromovProduct_eq, gromovProduct_eq, dist_comm z x, dist_comm z y, dist_comm y z]
    ring
  rwa [h1, h2, max_self] at hbd

private lemma discrete_path_detour_bound {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hX : IsGromovHyperbolicWith δ₀ X)
    (hthin : IsThinHyperbolic X (4 * δ₀))
    {N : ℕ} {M : ℝ} (hM1 : 1 ≤ M) (hNM : (N : ℝ) ≤ M) (p : ℕ → X)
    (hstep : ∀ i < N, dist (p i) (p (i + 1)) ≤ 1) (z : X) :
    ∃ i ≤ N, dist z (p i) ≤ gromovProduct z (p 0) (p N) +
      (4 * δ₀ / Real.log 2) * Real.log M + (8 * δ₀ + 1 / 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine ⟨0, le_rfl, ?_⟩
    have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hcoeff : 0 ≤ 4 * δ₀ / Real.log 2 := div_nonneg (by linarith) (Real.log_pos one_lt_two).le
    rw [gromovProduct_self]
    nlinarith [mul_nonneg hcoeff hlog]
  · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (p 0) (p N)
    obtain ⟨t, ht, hzt⟩ := exists_dist_geodesicSegment_le_gromovProduct_add hthin (p 0) (p N) z hγ
    obtain ⟨i₀, hi₀mem, hi₀min⟩ :=
      Finset.exists_min_image (Finset.range (N + 1)) (fun i ↦ dist (γ t) (p i))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    have hi₀N : i₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀mem)
    have hdetour : ∀ i ≤ N, dist (γ t) (p i₀) ≤ dist (γ t) (p i) := fun i hi ↦
      hi₀min i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hexp := hX.exponential_detour_discrete hδ₀ hNpos zero_le_one hstep hγ ht hdetour
    have hle_M : (2 : ℝ) ^ ((dist (γ t) (p i₀) - 4 * δ₀ - 1 / 2) / (4 * δ₀)) ≤ M :=
      hexp.trans hNM
    have hlog_le : Real.log ((2 : ℝ) ^ ((dist (γ t) (p i₀) - 4 * δ₀ - 1 / 2) / (4 * δ₀))) ≤
        Real.log M :=
      Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) hle_M
    rw [Real.log_rpow zero_lt_two] at hlog_le
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdist_R : dist (γ t) (p i₀) ≤
        (4 * δ₀ / Real.log 2) * Real.log M + (4 * δ₀ + 1 / 2) := by
      have hdiv : (dist (γ t) (p i₀) - 4 * δ₀ - 1 / 2) / (4 * δ₀) ≤ Real.log M / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr hlog_le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ 4 * δ₀)
      rw [mul_div_cancel₀ _ (by linarith : 4 * δ₀ ≠ 0)] at hmul
      linarith [show 4 * δ₀ * (Real.log M / Real.log 2) = (4 * δ₀ / Real.log 2) * Real.log M by
        ring]
    refine ⟨i₀, hi₀N, ?_⟩
    linarith [dist_triangle z (γ t) (p i₀)]

private lemma exists_greedy_curve_chain {X : Type*} [PseudoMetricSpace X]
    {x y : X} {p : ℝ → X} {n : ℝ} (hn : 1 ≤ n) (hp : IsCurveJoining p x y)
    (hlen : eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal n) :
    ∃ (N : ℕ) (q : ℕ → X), 1 ≤ N ∧ (N : ℝ) ≤ 4 * n ∧ q 0 = x ∧ q N = y ∧
      (∀ i ≤ N, ∃ t ∈ Icc (0 : ℝ) 1, q i = p t) ∧
      (∀ i < N, dist (q i) (q (i + 1)) ≤ 1) := by
  classical
  have huc : UniformContinuousOn p (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hp.continuousOn
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 2) (by norm_num)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hηpos
  let m : ℕ := m₀ + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_inv : (1 : ℝ) / m < η := by simpa [m] using hm₀
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / m
  have hpt_mem : ∀ {k : ℕ}, k ≤ m → pt k ∈ Icc (0 : ℝ) 1 := fun {k} hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hm_pos.le, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hpt_mono : Monotone pt := fun a b hab ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hm_pos.le
  have htiny_dist : ∀ k < m, dist (p (pt k)) (p (pt (k + 1))) ≤ 1 := fun k hk ↦ by
    have hdiff : dist (pt k) (pt (k + 1)) < η := by
      rw [Real.dist_eq, show pt k - pt (k + 1) = -((1 : ℝ) / m) by simp [pt]; ring,
        abs_neg, abs_of_pos (one_div_pos.mpr hm_pos)]
      exact hm_inv
    exact (hη (pt k) (hpt_mem hk.le) (pt (k + 1)) (hpt_mem hk) hdiff).le.trans (by norm_num)
  let nextIdx : ℕ → ℕ := fun i ↦
    if hi : i < m then
      let S := (Finset.Icc (i + 1) m).filter fun k ↦
        eVariationOn p (Icc (pt i) (pt k)) ≤ ENNReal.ofReal 1
      if hS : S.Nonempty then S.max' hS else i + 1
    else m
  have hnext_gt : ∀ {i : ℕ}, i < m → i < nextIdx i ∧ nextIdx i ≤ m := fun {i} hi ↦ by
    simp only [nextIdx, hi, ↓reduceDIte]
    split_ifs with hS
    · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
      exact ⟨(Finset.mem_Icc.mp hmem.1).1, (Finset.mem_Icc.mp hmem.1).2⟩
    · exact ⟨Nat.lt_succ_self i, hi⟩
  have hnext_ge : ∀ i : ℕ, nextIdx i ≤ m := fun i ↦ by
    by_cases hi : i < m
    · exact (hnext_gt hi).2
    · simp [nextIdx, hi]
  let idx : ℕ → ℕ := fun r ↦ nextIdx^[r] 0
  have hidx_zero : idx 0 = 0 := rfl
  have hidx_succ : ∀ r : ℕ, idx (r + 1) = nextIdx (idx r) := fun r ↦
    Function.iterate_succ_apply' nextIdx r 0
  have hidx_le : ∀ r, idx r ≤ m := fun r ↦ by
    cases r with
    | zero => exact Nat.zero_le m
    | succ r => rw [hidx_succ]; exact hnext_ge _
  have hidx_step_dist : ∀ r, dist (p (pt (idx r))) (p (pt (idx (r + 1)))) ≤ 1 := fun r ↦ by
    rw [hidx_succ]
    by_cases hlt : idx r < m
    · simp only [nextIdx, hlt, ↓reduceDIte]
      split_ifs with hS
      · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
        have hle : pt (idx r) ≤ pt (Finset.max' _ hS) :=
          hpt_mono (Nat.le_of_succ_le (Finset.mem_Icc.mp hmem.1).1)
        have hed := (eVariationOn.edist_le p (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)).trans
          hmem.2
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hed
      · exact htiny_dist (idx r) hlt
    · have heq : idx r = m := le_antisymm (hidx_le r) (not_lt.mp hlt)
      rw [show nextIdx (idx r) = m by
        dsimp only [nextIdx]; exact dite_eq_right fun h ↦ False.elim (hlt h), heq, dist_self]
      exact zero_le_one
  have hidx_two_step_eVar : ∀ r, idx (r + 1) < m →
      ENNReal.ofReal 1 < eVariationOn p (Icc (pt (idx r)) (pt (idx (r + 2)))) := fun r hr1 ↦ by
    have hr0 : idx r < m := by
      by_contra hnot
      have heq : idx r = m := le_antisymm (hidx_le r) (not_lt.mp hnot)
      have h1 : idx (r + 1) = m := by rw [hidx_succ]; simp [nextIdx, heq]
      omega
    rw [hidx_succ (r + 1)]
    have hr1' : idx (r + 1) = nextIdx (idx r) := hidx_succ r
    simp only [nextIdx, hr0, ↓reduceDIte] at hr1'
    split_ifs at hr1' with hS
    · have hmax := Finset.max'_mem _ hS
      have h1_ge : idx r + 1 ≤ idx (r + 1) :=
        hr1'.symm ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax).1).1
      have hlt_max : idx (r + 1) + 1 ≤ m := by omega
      have hnot_mem : idx (r + 1) + 1 ∉ (Finset.Icc (idx r + 1) m).filter fun k ↦
          eVariationOn p (Icc (pt (idx r)) (pt k)) ≤ ENNReal.ofReal 1 := fun hmem ↦ by
        have hle := Finset.le_max' _ _ hmem
        omega
      rw [Finset.mem_filter, not_and, not_le] at hnot_mem
      have hgt1 : ENNReal.ofReal 1 < eVariationOn p (Icc (pt (idx r)) (pt (idx (r + 1) + 1))) :=
        hnot_mem (Finset.mem_Icc.mpr ⟨by omega, hlt_max⟩)
      have hsub : Icc (pt (idx r)) (pt (idx (r + 1) + 1)) ⊆
          Icc (pt (idx r)) (pt (nextIdx (idx (r + 1)))) :=
        Icc_subset_Icc le_rfl (hpt_mono (hnext_gt hr1).1)
      exact lt_of_lt_of_le hgt1 (eVariationOn.mono _ hsub)
    · have h1 : idx (r + 1) = idx r + 1 := hr1'
      have hnot_mem : idx (r + 1) ∉ (Finset.Icc (idx r + 1) m).filter fun k ↦
          eVariationOn p (Icc (pt (idx r)) (pt k)) ≤ ENNReal.ofReal 1 := fun hmem ↦
        hS ⟨idx (r + 1), hmem⟩
      rw [Finset.mem_filter, not_and, not_le] at hnot_mem
      have hgt1 : ENNReal.ofReal 1 < eVariationOn p (Icc (pt (idx r)) (pt (idx (r + 1)))) :=
        hnot_mem (Finset.mem_Icc.mpr ⟨by omega, hr1.le⟩)
      have hsub : Icc (pt (idx r)) (pt (idx (r + 1))) ⊆
          Icc (pt (idx r)) (pt (nextIdx (idx (r + 1)))) :=
        Icc_subset_Icc le_rfl (hpt_mono (hnext_gt hr1).1.le)
      exact lt_of_lt_of_le hgt1 (eVariationOn.mono _ hsub)
  have hblocks_eVar : ∀ K : ℕ, (∀ i < K, idx (2 * i + 1) < m) →
      (K : ENNReal) * ENNReal.ofReal 1 ≤ eVariationOn p (Icc (0 : ℝ) (pt (idx (2 * K)))) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have hprev := ih (fun i hi ↦ hK i (Nat.lt_succ_of_lt hi))
      have h0le : (0 : ℝ) ≤ pt (idx (2 * K)) := (hpt_mem (hidx_le (2 * K))).1
      have h2le : pt (idx (2 * K)) ≤ pt (idx (2 * (K + 1))) := by
        have hlt2k : idx (2 * K) < m := by
          by_contra hnot
          have h1 : idx (2 * K) = m := le_antisymm (hidx_le (2 * K)) (not_lt.mp hnot)
          have h2 : idx (2 * K + 1) = m := by rw [hidx_succ]; simp [nextIdx, h1]
          have := hK K (Nat.lt_succ_self K)
          omega
        refine hpt_mono ?_
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, hidx_succ, hidx_succ]
        exact le_trans (hnext_gt hlt2k).1.le
          (hnext_gt (by simpa only [hidx_succ] using hK K (Nat.lt_succ_self K))).1.le
      have hadd := eVariationOn.Icc_add_Icc p (s := Set.univ) h0le h2le (mem_univ _)
      simp only [univ_inter] at hadd
      have hstep_gt : ENNReal.ofReal 1 < eVariationOn p (Icc (pt (idx (2 * K)))
          (pt (idx (2 * (K + 1))))) := by
        simpa only [Nat.mul_add, Nat.mul_one] using
          hidx_two_step_eVar (2 * K) (hK K (Nat.lt_succ_self K))
      rw [← hadd]
      calc ((K + 1 : ℕ) : ENNReal) * ENNReal.ofReal 1
          = (K : ENNReal) * ENNReal.ofReal 1 + ENNReal.ofReal 1 := by
            push_cast; ring
        _ ≤ eVariationOn p (Icc 0 (pt (idx (2 * K)))) +
              eVariationOn p (Icc (pt (idx (2 * K))) (pt (idx (2 * (K + 1))))) :=
            add_le_add hprev hstep_gt.le
  have hex : ∃ N : ℕ, idx N = m := by
    have hreach : ∀ r, min m r ≤ idx r := fun r ↦ by
      induction r with
      | zero => simp [hidx_zero]
      | succ r ih =>
        rw [hidx_succ]
        by_cases hlt : idx r < m
        · have := (hnext_gt hlt).1; omega
        · have heq : idx r = m := le_antisymm (hidx_le r) (not_lt.mp hlt)
          simp [nextIdx, heq]
    exact ⟨m, le_antisymm (hidx_le m) (by simpa using hreach m)⟩
  let N := Nat.find hex
  have hN_spec : idx N = m := Nat.find_spec hex
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hm0 : idx 0 = m := hN0 ▸ hN_spec
    rw [hidx_zero] at hm0
    linarith [show (0 : ℝ) < m from hm_pos, show (m : ℝ) = 0 from by exact_mod_cast hm0.symm]
  have hN_bound : (N : ℝ) ≤ 4 * n := by
    let K : ℕ := (N - 1) / 2
    have hK_lt : ∀ i < K, idx (2 * i + 1) < m := fun i hi ↦ by
      have hltN : 2 * i + 1 < N := by omega
      exact lt_of_le_of_ne (hidx_le (2 * i + 1)) (Nat.find_min hex hltN)
    have hK_evar := hblocks_eVar K hK_lt
    have hsub : Icc (0 : ℝ) (pt (idx (2 * K))) ⊆ Icc 0 1 :=
      Icc_subset_Icc le_rfl (hpt_mem (hidx_le (2 * K))).2
    have hK_le_n : (K : ENNReal) * ENNReal.ofReal 1 ≤ ENNReal.ofReal n :=
      hK_evar.trans ((eVariationOn.mono p hsub).trans hlen)
    rw [ENNReal.ofReal_one, mul_one] at hK_le_n
    have hK_real : (K : ℝ) ≤ n := by
      have : (K : ENNReal) = ENNReal.ofReal (K : ℝ) := by simp
      rw [this] at hK_le_n
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hK_le_n
    have hN_le_K : (N : ℝ) ≤ 2 * (K : ℝ) + 2 := by exact_mod_cast (by omega : N ≤ 2 * K + 2)
    linarith
  refine ⟨N, fun i ↦ p (pt (idx i)), hN_pos, hN_bound, ?_, ?_, ?_, fun i _ ↦ hidx_step_dist i⟩
  · simp [hidx_zero, pt, hp.source]
  · simp [hN_spec, pt, hp.target]
  · intro i _
    exact ⟨pt (idx i), hpt_mem (hidx_le i), rfl⟩

/-- **Proposition 1.1** (`\label{prop:hyperbolic}`): any Gromov-hyperbolic geodesic space $X$
admits a constant $\delta \ge 2$ satisfying Rips $\delta$-slimness, the four-point Gromov-product
inequality, geodesic-segment distance approximation, and logarithmic path-detour bounds for both
discrete unit-step paths and continuous rectifiable paths. -/
theorem exists_isHyperbolicConst_ge_two (X : Type*) [PseudoMetricSpace X]
    [IsGeodesicSpace X] [IsGromovHyperbolic X] :
    ∃ δ : ℝ, 2 ≤ δ ∧ IsHyperbolicConst X δ := by
  obtain ⟨δ₀, hδ₀⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  let δ₁ : ℝ := max δ₀ 1
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₁ : IsGromovHyperbolicWith δ₁ X := hδ₀.mono (le_max_left _ _)
  have hdelta₁ : IsDeltaHyperbolic X δ₁ := hδ₁
  have hthin : IsThinHyperbolic X (4 * δ₁) := hdelta₁.isThinHyperbolic
  have hrips4 : IsRipsHyperbolic X (4 * δ₁) := hthin.isRipsHyperbolic
  let C_log : ℝ := 4 * δ₁ / Real.log 2
  let δ : ℝ := max 2 (max C_log (C_log * Real.log 4 + (8 * δ₁ + 1 / 2)))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C_log := div_pos (by linarith) hlog2
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hδ_ge_2 : 2 ≤ δ := le_max_left _ _
  have hC_le_δ : C_log ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hδ_ge_const : C_log * Real.log 4 + (8 * δ₁ + 1 / 2) ≤ δ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hδ_ge_4δ₁ : 4 * δ₁ ≤ δ := by
    have : 0 ≤ C_log * Real.log 4 := mul_nonneg hC_pos.le hlog4_nn
    linarith
  have hδ_ge_δ₁ : δ₁ ≤ δ := by linarith
  refine ⟨δ, hδ_ge_2, ⟨by linarith, hrips4.mono hδ_ge_4δ₁, fun w x y z ↦ ?_, fun x y z γ hγ ↦ ?_,
      fun n N p hNn hstep z ↦ ?_, fun x y z p {n} hn hp hlen ↦ ?_⟩⟩
  · have hgp := (hδ₁.mono hδ_ge_δ₁).le_gromovProduct w x z y
    rw [gromovProduct_comm w z y] at hgp
    linarith
  · refine ⟨fun t ht ↦ gromovProduct_le_dist_geodesicSegment hγ ht, ?_⟩
    obtain ⟨t, ht, hdist⟩ := exists_dist_geodesicSegment_le_gromovProduct_add hthin x y z hγ
    exact ⟨t, ht, by linarith⟩
  · have hm : 1 ≤ (max n 1 : ℝ) := le_max_right _ _
    have hNm : (N : ℝ) ≤ (max n 1 : ℝ) :=
      (Nat.cast_le.mpr hNn).trans (le_max_left _ _)
    obtain ⟨i, hiN, hi_bd⟩ := discrete_path_detour_bound hδ₁_pos hδ₁ hthin hm hNm p hstep z
    have hlog_eq : Real.log (max (n : ℝ) 1) = Real.log n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [max_eq_left this]
    rw [hlog_eq] at hi_bd
    have hlog_nn : 0 ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn)
    refine ⟨i, hiN, hi_bd.trans ?_⟩
    have h1 : C_log * Real.log n ≤ δ * Real.log n :=
      mul_le_mul_of_nonneg_right hC_le_δ hlog_nn
    have h2 : 8 * δ₁ + 1 / 2 ≤ δ := by
      have : 0 ≤ C_log * Real.log 4 := mul_nonneg hC_pos.le hlog4_nn
      linarith
    linarith
  · obtain ⟨N, q, hN1, hN4n, hq0, hqN, hq_on, hstep⟩ := exists_greedy_curve_chain hn hp hlen
    have hm : 1 ≤ 4 * n := by linarith
    obtain ⟨i, hiN, hi_bd⟩ := discrete_path_detour_bound hδ₁_pos hδ₁ hthin hm hN4n q hstep z
    obtain ⟨t, ht, hqit⟩ := hq_on i hiN
    refine ⟨t, ht, ?_⟩
    rw [← hqit]
    rw [hq0, hqN] at hi_bd
    have hlog_eq : Real.log (4 * n) = Real.log 4 + Real.log n :=
      Real.log_mul (by norm_num) (by linarith)
    rw [hlog_eq] at hi_bd
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn
    have hmul_le : C_log * Real.log n ≤ δ * Real.log n :=
      mul_le_mul_of_nonneg_right hC_le_δ hlog_nn
    linarith

end PropHyperbolic

section CriterionForQuasiGeodesic

/-- **Lemma 1.2** (`\label{lem:criterion_for_quasi_geodesic}`): if a quadruple $(x, y, z, w)$ in a
hyperbolic space satisfies $(x, z)_y \le \alpha$, $(y, w)_z \le \alpha$, and
$d(y, z) > 2\alpha + \delta$, then
$d(x, y) + d(y, z) + d(z, w) \le d(x, w) + 4\alpha + 2\delta$. -/
theorem dist_add_dist_add_dist_le_of_gromovProduct {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h4 : ∀ a b c d : X, min (gromovProduct a b d) (gromovProduct a c d) ≤
      gromovProduct a b c + δ)
    {x y z w : X} {α : ℝ} (hxz : gromovProduct y x z ≤ α) (hyw : gromovProduct z y w ≤ α)
    (hdyz : 2 * α + δ < dist y z) :
    dist x y + dist y z + dist z w ≤ dist x w + 4 * α + 2 * δ := by
  have hgp_sum : gromovProduct y z w + gromovProduct z y w = dist y z :=
    gromovProduct_add_gromovProduct₁₂ y z w
  have hzw_y : α + δ < gromovProduct y z w := by linarith
  have hmin := h4 y x z w
  have hxwy : gromovProduct y x w ≤ α + δ := by
    rcases min_le_iff.mp (by linarith :
        min (gromovProduct y x w) (gromovProduct y z w) ≤ α + δ) with h1 | h2
    · exact h1
    · exfalso; linarith
  have hxwy_dist : dist x y + dist y w - dist x w ≤ 2 * α + 2 * δ := by
    rw [gromovProduct_eq, dist_comm y x] at hxwy
    linarith
  have hyzw_dist : dist y z + dist z w - dist y w ≤ 2 * α := by
    rw [gromovProduct_eq, dist_comm z y] at hyw
    linarith
  linarith

end CriterionForQuasiGeodesic

section LocalGeodesicStability

/-- A curve $c : \mathbb{R} \to X$ is a **$k$-local geodesic** on $[0, L]$ if $0 \le L$, $k > 0$,
and for all $s, t \in [0, L]$ with $|s - t| \le k$, $\mathrm{dist}(c(s), c(t)) = |s - t|$. -/
def IsLocalGeodesic {X : Type*} [PseudoMetricSpace X] (k : ℝ) (c : ℝ → X) (L : ℝ) : Prop :=
  0 ≤ L ∧ 0 < k ∧ ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, |s - t| ≤ k → dist (c s) (c t) = |s - t|

private lemma IsLocalGeodesic.continuousOn {X : Type*} [PseudoMetricSpace X] {k L : ℝ}
    {c : ℝ → X} (hc : IsLocalGeodesic k c L) : ContinuousOn c (Icc 0 L) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨min k ε, lt_min hc.2.1 hε, fun t ht hst ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hst
  have hk : |s - t| ≤ k := hst.le.trans (min_le_left _ _)
  rw [dist_comm, hc.2.2 s hs t ht hk]
  exact hst.trans_le (min_le_right _ _)

private lemma IsLocalGeodesic.isGeodesicSegment_sub {X : Type*} [PseudoMetricSpace X]
    {k L : ℝ} {c : ℝ → X} (hc : IsLocalGeodesic k c L) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 L) (hs₂ : s₂ ∈ Icc 0 L) (hle : s₁ ≤ s₂) (hk : s₂ - s₁ ≤ k) :
    IsGeodesicSegment (fun u ↦ c (s₁ + (s₂ - s₁) * u)) (c s₁) (c s₂) where
  source := by simp
  target := by simp
  dist_eq u hu v hv := by
    have hmem : ∀ w ∈ Icc (0 : ℝ) 1, s₁ + (s₂ - s₁) * w ∈ Icc 0 L := fun w hw ↦
      ⟨by linarith [hs₁.1, mul_nonneg (sub_nonneg.mpr hle) hw.1],
        by linarith [hs₂.2, mul_le_of_le_one_right (sub_nonneg.mpr hle) hw.2]⟩
    have hdiff_uv : |(s₁ + (s₂ - s₁) * u) - (s₁ + (s₂ - s₁) * v)| = |u - v| * (s₂ - s₁) := by
      rw [show (s₁ + (s₂ - s₁) * u) - (s₁ + (s₂ - s₁) * v) = (u - v) * (s₂ - s₁) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hle_k : |(s₁ + (s₂ - s₁) * u) - (s₁ + (s₂ - s₁) * v)| ≤ k := by
      rw [hdiff_uv]
      have huv : |u - v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      nlinarith [sub_nonneg.mpr hle]
    have hd_end : dist (c s₁) (c s₂) = s₂ - s₁ := by
      rw [hc.2.2 s₁ hs₁ s₂ hs₂ (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hc.2.2 _ (hmem u hu) _ (hmem v hv) hle_k, hdiff_uv, hd_end]

/-- **Bridson–Haefliger Theorem III.H.1.13 (Part 1)**: in a Rips $\delta$-hyperbolic geodesic space,
every point on a $k$-local geodesic $c : [0, L] \to X$ with $k > 8\delta$ lies within distance
$2\delta$ of any geodesic segment $\gamma$ joining $c(0)$ to $c(L)$. -/
theorem localGeodesic_dist_to_geodesic_le {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    {δ k L : ℝ} (hX : IsRipsHyperbolic X δ) (hk : 8 * δ < k) {c γ : ℝ → X}
    (hc : IsLocalGeodesic k c L) (hγ : IsGeodesicSegment γ (c 0) (c L)) :
    ∀ t ∈ Icc 0 L, ∃ u ∈ Icc (0 : ℝ) 1, dist (c t) (γ u) ≤ 2 * δ := by
  have hδ : 0 ≤ δ := hX.nonneg
  let Sγ : Set X := γ '' Icc 0 1
  have hSγ_comp : IsCompact Sγ := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hSγ_ne : Sγ.Nonempty := ⟨γ 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  let f : ℝ → ℝ := fun t ↦ infDist (c t) Sγ
  have hf_cont : ContinuousOn f (Icc 0 L) :=
    (continuous_infDist_pt Sγ).comp_continuousOn hc.continuousOn
  have hIcc_ne : (Icc 0 L).Nonempty := ⟨0, left_mem_Icc.mpr hc.1⟩
  obtain ⟨t₀, ht₀, ht₀max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hf_cont
  let D : ℝ := f t₀
  have hD_bd : ∀ t ∈ Icc 0 L, f t ≤ D := fun t ht ↦ ht₀max ht
  by_cases hD_le : D ≤ 2 * δ
  · intro t ht
    obtain ⟨q, ⟨u, hu, rfl⟩, hq⟩ := hSγ_comp.exists_infDist_eq_dist hSγ_ne (c t)
    have hft_le : f t ≤ 2 * δ := (hD_bd t ht).trans hD_le
    exact ⟨u, hu, hq ▸ hft_le⟩
  · exfalso
    push Not at hD_le
    let s₁ : ℝ := max 0 (t₀ - k / 2)
    let s₂ : ℝ := min L (t₀ + k / 2)
    have hs₁_mem : s₁ ∈ Icc 0 L := ⟨le_max_left _ _, max_le hc.1 (by linarith [ht₀.2, hc.2.1])⟩
    have hs₂_mem : s₂ ∈ Icc 0 L := ⟨le_min hc.1 (by linarith [ht₀.1, hc.2.1]), min_le_left _ _⟩
    have hs₁_le_t₀ : s₁ ≤ t₀ := max_le ht₀.1 (by linarith [hc.2.1])
    have ht₀_le_s₂ : t₀ ≤ s₂ := le_min ht₀.2 (by linarith [hc.2.1])
    have hs₁_le_s₂ : s₁ ≤ s₂ := hs₁_le_t₀.trans ht₀_le_s₂
    have hs₂_sub_s₁ : s₂ - s₁ ≤ k := by
      have ha : t₀ - k / 2 ≤ s₁ := le_max_right _ _
      have hb : s₂ ≤ t₀ + k / 2 := min_le_right _ _
      linarith
    have hseg_c := hc.isGeodesicSegment_sub hs₁_mem hs₂_mem hs₁_le_s₂ hs₂_sub_s₁
    let u₀ : ℝ := if s₂ - s₁ = 0 then 0 else (t₀ - s₁) / (s₂ - s₁)
    have hu₀_mem : u₀ ∈ Icc (0 : ℝ) 1 := by
      dsimp only [u₀]; split_ifs with h0
      · exact left_mem_Icc.mpr zero_le_one
      · have hpos : 0 < s₂ - s₁ := lt_of_le_of_ne (sub_nonneg.mpr hs₁_le_s₂) (Ne.symm h0)
        exact ⟨div_nonneg (sub_nonneg.mpr hs₁_le_t₀) hpos.le,
          (div_le_one hpos).mpr (by linarith)⟩
    have hcu₀ : c (s₁ + (s₂ - s₁) * u₀) = c t₀ := by
      dsimp only [u₀]; split_ifs with h0
      · have : t₀ = s₁ := by linarith
        simp [this]
      · rw [mul_div_cancel₀ _ h0, add_sub_cancel]
    obtain ⟨p₁, ⟨r₁, hr₁, rfl⟩, hp₁_eq⟩ := hSγ_comp.exists_infDist_eq_dist hSγ_ne (c s₁)
    obtain ⟨p₂, ⟨r₂, hr₂, rfl⟩, hp₂_eq⟩ := hSγ_comp.exists_infDist_eq_dist hSγ_ne (c s₂)
    have hp₁_le : dist (c s₁) (γ r₁) ≤ D := hp₁_eq ▸ hD_bd s₁ hs₁_mem
    have hp₂_le : dist (c s₂) (γ r₂) ≤ D := hp₂_eq ▸ hD_bd s₂ hs₂_mem
    obtain ⟨γ₁, hγ₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment (c s₁) (γ r₁)
    obtain ⟨γ₂, hγ₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment (c s₂) (γ r₂)
    obtain ⟨γd, hγd⟩ := IsGeodesicSpace.exists_isGeodesicSegment (c s₁) (γ r₂)
    let γ₁₂ : ℝ → X := fun w ↦ γ (AffineMap.lineMap r₁ r₂ w)
    have hγ₁₂ : IsGeodesicSegment γ₁₂ (γ r₁) (γ r₂) := hγ.comp_lineMap hr₁ hr₂
    have htri1 := hX.2 (c s₁) (c s₂) (γ r₂) _ γ₂ γd hseg_c hγ₂ hγd
    obtain ⟨q₁, hq₁ | hq₁, hd₁⟩ := htri1.2.1 u₀ hu₀_mem
    · rcases hq₁ with ⟨v, hv, rfl⟩
      dsimp only at hd₁
      rw [hcu₀] at hd₁
      have htri2 := hX.2 (c s₁) (γ r₁) (γ r₂) γ₁ γ₁₂ γd hγ₁ hγ₁₂ hγd
      obtain ⟨q₂, hq₂ | hq₂, hd₂⟩ := htri2.2.2.2 v hv
      · rcases hq₂ with ⟨w, hw, rfl⟩
        have hclose : dist (c t₀) (γ₁ w) ≤ 2 * δ := (dist_triangle _ _ _).trans (by linarith)
        by_cases hs₁_zero : s₁ = 0
        · have hf0 : f 0 = 0 := by
            have : (0 : ℝ) ≤ f 0 := infDist_nonneg
            have : f 0 ≤ dist (c 0) (γ 0) :=
              infDist_le_dist_of_mem ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
            rw [hγ.source, dist_self] at this; linarith
          have hp₁_zero : dist (c s₁) (γ r₁) = 0 := by
            rw [← hp₁_eq]; change f s₁ = 0; rw [hs₁_zero, hf0]
          have hγ₁_w_r₁ : dist (γ₁ w) (γ r₁) = 0 := by
            have h1 := hγ₁.dist_apply_target hw
            rw [hp₁_zero, mul_zero] at h1
            exact h1
          have hmem_Sγ : γ r₁ ∈ Sγ := ⟨r₁, hr₁, rfl⟩
          have hft₀ : D ≤ 2 * δ := (infDist_le_dist_of_mem hmem_Sγ).trans
            (by linarith [dist_triangle (c t₀) (γ₁ w) (γ r₁)])
          linarith
        · have hs₁_eq : s₁ = t₀ - k / 2 :=
            max_eq_right (le_of_not_gt fun hlt ↦ hs₁_zero (max_eq_left hlt.le))
          have hD_le_sum : D ≤ dist (c t₀) (γ₁ w) + dist (γ₁ w) (γ r₁) := by
            have hft₀ : D ≤ dist (c t₀) (γ r₁) := infDist_le_dist_of_mem ⟨r₁, hr₁, rfl⟩
            exact hft₀.trans (dist_triangle _ _ _)
          have hseg1_sum : dist (c s₁) (γ₁ w) + dist (γ₁ w) (γ r₁) = dist (c s₁) (γ r₁) := by
            rw [hγ₁.dist_source_apply hw, hγ₁.dist_apply_target hw]; ring
          have hcs₁_w : dist (c s₁) (γ₁ w) ≤ 2 * δ := by linarith
          have hcs₁_t₀ : dist (c s₁) (c t₀) ≤ 4 * δ := by
            linarith [dist_triangle (c s₁) (γ₁ w) (c t₀), dist_comm (γ₁ w) (c t₀)]
          have hdist_eq : dist (c s₁) (c t₀) = k / 2 := by
            have hle_k : |s₁ - t₀| ≤ k := by
              rw [hs₁_eq, show t₀ - k / 2 - t₀ = -(k / 2) by ring, abs_neg,
                abs_of_pos (by linarith [hc.2.1])]
              linarith [hc.2.1]
            rw [hc.2.2 s₁ hs₁_mem t₀ ht₀ hle_k, hs₁_eq,
              show t₀ - k / 2 - t₀ = -(k / 2) by ring, abs_neg, abs_of_pos (by linarith [hc.2.1])]
          linarith
      · rcases hq₂ with ⟨w, hw, rfl⟩
        have hw_mem : AffineMap.lineMap r₁ r₂ w ∈ Icc (0 : ℝ) 1 := by
          rw [AffineMap.lineMap_apply_ring']
          constructor <;> nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2, hw.1, hw.2,
            mul_nonneg hw.1 hr₂.1, mul_nonneg (sub_nonneg.mpr hw.2) hr₁.1,
            mul_nonneg hw.1 (sub_nonneg.mpr hr₂.2),
            mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hr₁.2)]
        have hft₀ : D ≤ dist (c t₀) (γ₁₂ w) := infDist_le_dist_of_mem ⟨_, hw_mem, rfl⟩
        have hclose : dist (c t₀) (γ₁₂ w) ≤ 2 * δ :=
          (dist_triangle (c t₀) (γd v) (γ₁₂ w)).trans (by linarith)
        linarith
    · rcases hq₁ with ⟨w, hw, rfl⟩
      dsimp only at hd₁
      rw [hcu₀] at hd₁
      have hclose : dist (c t₀) (γ₂ w) ≤ 2 * δ := by linarith
      by_cases hs₂_L : s₂ = L
      · have hfL : f L = 0 := by
          have : (0 : ℝ) ≤ f L := infDist_nonneg
          have : f L ≤ dist (c L) (γ 1) :=
            infDist_le_dist_of_mem ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
          rw [hγ.target, dist_self] at this; linarith
        have hp₂_zero : dist (c s₂) (γ r₂) = 0 := by
          rw [← hp₂_eq]; change f s₂ = 0; rw [hs₂_L, hfL]
        have hγ₂_w_r₂ : dist (γ₂ w) (γ r₂) = 0 := by
          have h1 := hγ₂.dist_apply_target hw
          rw [hp₂_zero, mul_zero] at h1
          exact h1
        have hmem_Sγ : γ r₂ ∈ Sγ := ⟨r₂, hr₂, rfl⟩
        have hft₀ : D ≤ 2 * δ := (infDist_le_dist_of_mem hmem_Sγ).trans
          (by linarith [dist_triangle (c t₀) (γ₂ w) (γ r₂)])
        linarith
      · have hs₂_eq : s₂ = t₀ + k / 2 :=
          min_eq_right (le_of_not_gt fun hlt ↦ hs₂_L (min_eq_left hlt.le))
        have hD_le_sum : D ≤ dist (c t₀) (γ₂ w) + dist (γ₂ w) (γ r₂) := by
          have hft₀ : D ≤ dist (c t₀) (γ r₂) := infDist_le_dist_of_mem ⟨r₂, hr₂, rfl⟩
          exact hft₀.trans (dist_triangle _ _ _)
        have hseg2_sum : dist (c s₂) (γ₂ w) + dist (γ₂ w) (γ r₂) = dist (c s₂) (γ r₂) := by
          rw [hγ₂.dist_source_apply hw, hγ₂.dist_apply_target hw]; ring
        have hcs₂_w : dist (c s₂) (γ₂ w) ≤ 2 * δ := by linarith
        have hcs₂_t₀ : dist (c s₂) (c t₀) ≤ 4 * δ := by
          linarith [dist_triangle (c s₂) (γ₂ w) (c t₀), dist_comm (γ₂ w) (c t₀)]
        have hdist_eq : dist (c s₂) (c t₀) = k / 2 := by
          have hle_k : |s₂ - t₀| ≤ k := by
            rw [hs₂_eq, add_sub_cancel_left, abs_of_pos (by linarith [hc.2.1])]
            linarith [hc.2.1]
          rw [hc.2.2 s₂ hs₂_mem t₀ ht₀ hle_k, hs₂_eq, add_sub_cancel_left,
            abs_of_pos (by linarith [hc.2.1])]
        linarith

/-- **Bridson–Haefliger Theorem III.H.1.13 (Part 2)**: in a Rips $\delta$-hyperbolic geodesic space,
every point on any geodesic segment $\gamma$ joining the endpoints of a $k$-local geodesic
$c : [0, L] \to X$ with $k > 8\delta$ lies within distance $3\delta$ of $c([0, L])$. -/
theorem geodesic_dist_to_localGeodesic_le {X : Type*} [PseudoMetricSpace X] [IsGeodesicSpace X]
    {δ k L : ℝ} (hX : IsRipsHyperbolic X δ) (hk : 8 * δ < k) {c γ : ℝ → X}
    (hc : IsLocalGeodesic k c L) (hγ : IsGeodesicSegment γ (c 0) (c L)) :
    ∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc 0 L, dist (γ u) (c t) ≤ 3 * δ := by
  intro u₀ hu₀
  have hpart1 := localGeodesic_dist_to_geodesic_le hX hk hc hγ
  have hδ : 0 ≤ δ := hX.nonneg
  let S₁ : Set X := γ '' Icc 0 u₀
  let S₂ : Set X := γ '' Icc u₀ 1
  let A : Set ℝ := Icc 0 L ∩ (fun t ↦ infDist (c t) S₁) ⁻¹' Iic (2 * δ)
  let B : Set ℝ := Icc 0 L ∩ (fun t ↦ infDist (c t) S₂) ⁻¹' Iic (2 * δ)
  have hA_closed : IsClosed A :=
    ((continuous_infDist_pt S₁).comp_continuousOn hc.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hB_closed : IsClosed B :=
    ((continuous_infDist_pt S₂).comp_continuousOn hc.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨left_mem_Icc.mpr hc.1, ?_⟩
    have hmem : c 0 ∈ S₁ := ⟨0, ⟨le_rfl, hu₀.1⟩, hγ.source⟩
    change infDist (c 0) S₁ ≤ 2 * δ
    rw [infDist_zero_of_mem hmem]
    linarith
  have hLB : L ∈ B := by
    refine ⟨right_mem_Icc.mpr hc.1, ?_⟩
    have hmem : c L ∈ S₂ := ⟨1, ⟨hu₀.2, le_rfl⟩, hγ.target⟩
    change infDist (c L) S₂ ≤ 2 * δ
    rw [infDist_zero_of_mem hmem]
    linarith
  have hcov : Icc 0 L ⊆ A ∪ B := fun t ht ↦ by
    obtain ⟨u, hu, hdu⟩ := hpart1 t ht
    rcases le_total u u₀ with hu_le | hu_ge
    · left; refine ⟨ht, ?_⟩
      change infDist (c t) S₁ ≤ 2 * δ
      exact (infDist_le_dist_of_mem (s := S₁) ⟨u, ⟨hu.1, hu_le⟩, rfl⟩).trans hdu
    · right; refine ⟨ht, ?_⟩
      change infDist (c t) S₂ ≤ 2 * δ
      exact (infDist_le_dist_of_mem (s := S₂) ⟨u, ⟨hu_ge, hu.2⟩, rfl⟩).trans hdu
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc A B
        hA_closed hB_closed hcov (by rw [hempty, Set.inter_empty]) with hsubA | hsubB
    · exact hempty.subset ⟨hsubA (right_mem_Icc.mpr hc.1), hLB⟩
    · exact hempty.subset ⟨h0A, hsubB (left_mem_Icc.mpr hc.1)⟩
  obtain ⟨t, ⟨ht_mem, htA⟩, ⟨_, htB⟩⟩ := hinter
  have hS₁_comp : IsCompact S₁ :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono (Icc_subset_Icc le_rfl hu₀.2))
  have hS₁_ne : S₁.Nonempty := ⟨γ 0, 0, ⟨le_rfl, hu₀.1⟩, rfl⟩
  have hS₂_comp : IsCompact S₂ :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono (Icc_subset_Icc hu₀.1 le_rfl))
  have hS₂_ne : S₂.Nonempty := ⟨γ 1, 1, ⟨hu₀.2, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hu₁_eq⟩ := hS₁_comp.exists_infDist_eq_dist hS₁_ne (c t)
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hu₂_eq⟩ := hS₂_comp.exists_infDist_eq_dist hS₂_ne (c t)
  have hd₁ : dist (c t) (γ u₁) ≤ 2 * δ := hu₁_eq ▸ htA
  have hd₂ : dist (c t) (γ u₂) ≤ 2 * δ := hu₂_eq ▸ htB
  have hu₁I : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hu₁.1, hu₁.2.trans hu₀.2⟩
  have hu₂I : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hu₀.1.trans hu₂.1, hu₂.2⟩
  let γ₁₂ : ℝ → X := fun w ↦ γ (AffineMap.lineMap u₁ u₂ w)
  have hγ₁₂ : IsGeodesicSegment γ₁₂ (γ u₁) (γ u₂) := hγ.comp_lineMap hu₁I hu₂I
  obtain ⟨γ₁t, hγ₁t⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ u₁) (c t)
  obtain ⟨γ₂t, hγ₂t⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ u₂) (c t)
  have htri := hX.2 (γ u₁) (γ u₂) (c t) γ₁₂ γ₂t γ₁t hγ₁₂ hγ₂t hγ₁t
  let w₀ : ℝ := if u₂ - u₁ = 0 then 0 else (u₀ - u₁) / (u₂ - u₁)
  have hw₀_mem : w₀ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [w₀]; split_ifs with h0
    · exact left_mem_Icc.mpr zero_le_one
    · have hpos : 0 < u₂ - u₁ := lt_of_le_of_ne (by linarith [hu₁.2, hu₂.1]) (Ne.symm h0)
      exact ⟨div_nonneg (by linarith [hu₁.2]) hpos.le,
        (div_le_one hpos).mpr (by linarith [hu₂.1])⟩
  have hγw₀ : γ₁₂ w₀ = γ u₀ := by
    dsimp only [γ₁₂, w₀]; rw [AffineMap.lineMap_apply_ring']
    split_ifs with h0
    · have hu_eq : u₀ = u₁ := by linarith [hu₁.2, hu₂.1]
      simp [hu_eq]
    · congr 1
      field_simp [h0]
      ring
  obtain ⟨q, hq | hq, hdq⟩ := htri.2.1 w₀ hw₀_mem
  · rcases hq with ⟨s, hs, rfl⟩
    have hqt : dist (γ₁t s) (c t) ≤ 2 * δ := by
      rw [hγ₁t.dist_apply_target hs, dist_comm (γ u₁) (c t)]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self 1 hs.1) |>.trans hd₁
    refine ⟨t, ht_mem, ?_⟩
    rw [← hγw₀]
    linarith [dist_triangle (γ₁₂ w₀) (γ₁t s) (c t)]
  · rcases hq with ⟨s, hs, rfl⟩
    have hqt : dist (γ₂t s) (c t) ≤ 2 * δ := by
      rw [hγ₂t.dist_apply_target hs, dist_comm (γ u₂) (c t)]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self 1 hs.1) |>.trans hd₂
    refine ⟨t, ht_mem, ?_⟩
    rw [← hγw₀]
    linarith [dist_triangle (γ₁₂ w₀) (γ₂t s) (c t)]

end LocalGeodesicStability

end Papers.arxiv_2508_05438
