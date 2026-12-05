module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemayehu Negash, Meaza Bogale, "Weakly
   Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions",
   arXiv:2507.00035 (v1), https://arxiv.org/abs/2507.00035v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00035.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Section 1: Introduction — Classical and Generalized Common Fixed-Point Theorems

This module formalizes all theorems, definitions, and structural observations from Section 1
(Introduction, pp. 1–3) of Alemayehu Negash and Meaza Bogale, *"Weakly Compatible Mappings and
Common Fixed Points Under Generalized Contractive Conditions"* (`arXiv:2507.00035v1`):

* **Properties of compatibility and reciprocal continuity** (Definitions 1.3 and 1.4, p. 2, and
  Definition 2.1 observation, p. 3): `Compatible.weaklyCompatible`,
  `CompatibleOn.weaklyCompatibleOn`, `exists_weaklyCompatible_not_compatible`,
  `ReciprocalContinuous.of_continuous`, `ReciprocalContinuousOn.of_continuousOn`, and
  `exists_reciprocalContinuous_not_continuous`.
* **Theorem 1.1** (`theorem_1_1_jungck_unique_common_fixed_point`, `theorem_1_1_jungck_iff`,
  Jungck 1976): a continuous self-map $f$ on a complete metric space has a fixed point if and
  only if there exist $r \in [0, 1)$ and a self-map $T$ commuting with $f$ such that
  $T(X) \subseteq f(X)$ and $d(Tx, Ty) \le r \, d(fx, fy)$ for all $x, y \in X$; moreover, $f$
  and $T$ have a unique common fixed point.
* **Theorem 1.2** (`theorem_1_2_singh`, Singh 1997a): unique common fixed point for continuous
  commuting self-maps $T, f$ on a complete metric space satisfying $T(X) \subseteq f(X)$ and the
  five-term linear contraction with $0 < 2a + 2b + c < 1$.
* **Theorem 1.5** (`theorem_1_5_babu_et_al`, Babu et al. 2007, Corollary 4.2) and
  **Theorem 1.8** (`theorem_1_8_babu_et_al`, Babu et al. 2007, Theorem 3.1): Cauchy convergence
  of every Jungck–Picard sequence $y_n = Tx_n = fx_{n+1}$ and existence and uniqueness of a
  common fixed point ($F(T) \cap F(f) = \{z\}$) for a compatible pair $(T, f)$ satisfying
  $d(Tx, Ty) \le r \, \mathrm{pairMax}(T, f, x, y)$ with $r \in [0, 1)$ when either $T$ or $f$
  is continuous or $(T, f)$ is reciprocally continuous.
* **Theorem 1.6** (`theorem_1_6_som`, Som 2003, Theorem 3): unique common fixed point for a
  sequence $\{T_n\}$ of self-maps and a continuous self-map $f$ on a complete metric space when
  each $(T_n, f)$ is compatible, $T_n(X) \subseteq f(X)$, and the pairwise five-coefficient
  contractive inequality holds with $\sum_{k=1}^5 a_k < 1$.
* **Theorem 1.7** (`theorem_1_7_babu_et_al`, Babu et al. 2004): unique common fixed point for a
  weakly compatible pair $(T, f)$ on a metric space satisfying $T(X) \subseteq f(X)$,
  $d(Tx, Ty) \le c_1 \max\{d(Tx, fy), d(Ty, fx), d(fx, fy)\}$ with $c_1 \in [0, 1)$, and
  completeness of either $T(X)$ or $f(X)$.
-/

public noncomputable section

namespace Papers.arxiv_2507_00035

open Filter Topology Set Function

variable {X : Type*}

/-! ## Properties of Compatibility and Reciprocal Continuity (Definitions 1.3 and 1.4) -/

/-- Symmetry of metric compatibility (`Compatible`, Definition 1.3). -/
lemma Compatible.symm [PseudoMetricSpace X] {f T : X → X} (h : Compatible f T) :
    Compatible T f := by
  rw [compatible_def] at h ⊢; exact h.symm

/-- Symmetry equivalence for `Compatible`. -/
lemma compatible_comm [PseudoMetricSpace X] {f T : X → X} :
    Compatible f T ↔ Compatible T f :=
  ⟨Compatible.symm, Compatible.symm⟩

/-- Every commuting pair of self-maps on a pseudometric space is compatible. -/
lemma Compatible.of_commute [PseudoMetricSpace X] {f T : X → X} (h : Function.Commute f T) :
    Compatible f T := by
  rw [compatible_def]; exact h.metricCompatible

/-- Observation after Definition 2.1 (p. 3, l. 160): every compatible pair of self-maps on a
metric space is weakly compatible. -/
theorem Compatible.weaklyCompatible [MetricSpace X] {f T : X → X} (h : Compatible f T) :
    Function.WeaklyCompatible f T := by
  rw [compatible_def] at h; exact h.weaklyCompatible

/-- Subset-relative version of the observation after Definition 2.1 (p. 3, l. 160): if `(f, T)`
is compatible on `K` and `f` maps `K` into `K`, then `(f, T)` is weakly compatible on `K`. -/
theorem CompatibleOn.weaklyCompatibleOn [MetricSpace X] {K : Set X} {f T : X → X}
    (h : CompatibleOn K f T) (hf : MapsTo f K K) :
    WeaklyCompatibleOn K f T := by
  rw [weaklyCompatibleOn_iff]
  rw [compatibleOn_iff] at h
  intro x hx hfx
  have hlim : Tendsto (fun _ : ℕ ↦ dist (f (T x)) (T (f x))) atTop (𝓝 0) :=
    h (fun _ ↦ x) (f x) (fun _ ↦ hx) (hf hx) tendsto_const_nhds
      (by simpa only [← hfx] using (tendsto_const_nhds (x := f x)))
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Observation after Definition 2.1 (p. 3, l. 160): a weakly compatible pair of self-maps need
not be compatible. -/
theorem exists_weaklyCompatible_not_compatible :
    ∃ f T : ℝ → ℝ, Function.WeaklyCompatible f T ∧ ¬ Compatible f T := by
  simpa only [compatible_def] using Function.exists_weaklyCompatible_not_metricCompatible

/-- Symmetry of reciprocal continuity (`ReciprocalContinuous`, Definition 1.4). -/
lemma ReciprocalContinuous.symm [PseudoMetricSpace X] {f T : X → X}
    (h : ReciprocalContinuous f T) : ReciprocalContinuous T f := by
  rw [reciprocalContinuous_iff] at h ⊢
  exact fun x t hTx hfx ↦ (h x t hfx hTx).symm

/-- Observation after Definition 1.4 (p. 2, l. 101): if `f` and `T` are continuous, then they
are reciprocally continuous. -/
theorem ReciprocalContinuous.of_continuous [PseudoMetricSpace X] {f T : X → X}
    (hf : Continuous f) (hT : Continuous T) :
    ReciprocalContinuous f T := by
  rw [reciprocalContinuous_iff]
  exact fun x t hfx hTx ↦ ⟨(hf.tendsto t).comp hTx, (hT.tendsto t).comp hfx⟩

/-- Subset-relative version of the observation after Definition 1.4 (p. 2, l. 101): if `f` and
`T` are continuous on `K` and map `K` into `K`, then they are reciprocally continuous on `K`. -/
theorem ReciprocalContinuousOn.of_continuousOn [PseudoMetricSpace X] {K : Set X} {f T : X → X}
    (hf : ContinuousOn f K) (hT : ContinuousOn T K) (hfK : MapsTo f K K) (hTK : MapsTo T K K) :
    ReciprocalContinuousOn K f T := by
  rw [reciprocalContinuousOn_iff]
  intro x t hxK htK hfx hTx
  have hTxK : Tendsto (fun n ↦ T (x n)) atTop (𝓝[K] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTx
      (Filter.Eventually.of_forall fun n ↦ hTK (hxK n))
  have hfxK : Tendsto (fun n ↦ f (x n)) atTop (𝓝[K] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hfx
      (Filter.Eventually.of_forall fun n ↦ hfK (hxK n))
  exact ⟨(hf t htK).tendsto.comp hTxK, (hT t htK).tendsto.comp hfxK⟩

/-- Observation after Definition 1.4 (Pant 1998, p. 2, l. 101): the converse of
`ReciprocalContinuous.of_continuous` fails; there exist reciprocally continuous self-maps `f` and
`T` on `ℝ` such that neither `f` nor `T` is continuous. -/
theorem exists_reciprocalContinuous_not_continuous :
    ∃ f T : ℝ → ℝ, ReciprocalContinuous f T ∧ ¬ Continuous f ∧ ¬ Continuous T := by
  classical
  let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
  let T : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 2
  refine ⟨f, T, ?_, ?_, ?_⟩
  · rw [reciprocalContinuous_iff]
    intro x t hfx hTx
    have hdist0 : Tendsto (fun n ↦ dist (f (x n)) (T (x n))) atTop (𝓝 0) := by
      simpa only [dist_self] using hfx.dist hTx
    have hev_le : ∀ᶠ n in atTop, x n ≤ 0 := by
      filter_upwards [(tendsto_order.mp hdist0).2 1 zero_lt_one] with n hn
      by_contra hpos
      have hfn : f (x n) = 1 := by simp [f, hpos]
      have hTn : T (x n) = 2 := by simp [T, hpos]
      rw [hfn, hTn, Real.dist_eq] at hn; norm_num at hn
    have hfx_ev : (fun n ↦ f (x n)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev_le] with n hn; simp [f, hn]
    have ht0 : t = 0 :=
      tendsto_nhds_unique hfx ((tendsto_const_nhds (x := (0 : ℝ))).congr' hfx_ev.symm)
    subst ht0
    have hf0 : f 0 = 0 := by simp [f]
    have hT0 : T 0 = 0 := by simp [T]
    rw [hf0, hT0]
    have hfT_ev : (fun n ↦ f (T (x n))) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev_le] with n hn; simp [f, T, hn]
    have hTf_ev : (fun n ↦ T (f (x n))) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev_le] with n hn; simp [f, T, hn]
    exact ⟨(tendsto_const_nhds (x := (0 : ℝ))).congr' hfT_ev.symm,
      (tendsto_const_nhds (x := (0 : ℝ))).congr' hTf_ev.symm⟩
  · intro hf_cont
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hu_pos : ∀ n : ℕ, ¬ u n ≤ 0 := fun n ↦ not_le.mpr (by positivity)
    have hfu_tend : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f 0)) :=
      (hf_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hfu_eq : (fun n ↦ f (u n)) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by simp [f, hu_pos n]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hfu_eq, hf0] at hfu_tend
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hfu_tend)
  · intro hT_cont
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hu_pos : ∀ n : ℕ, ¬ u n ≤ 0 := fun n ↦ not_le.mpr (by positivity)
    have hTu_tend : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T 0)) :=
      (hT_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hTu_eq : (fun n ↦ T (u n)) = fun _ ↦ (2 : ℝ) := funext fun n ↦ by simp [T, hu_pos n]
    have hT0 : T 0 = 0 := by simp [T]
    rw [hTu_eq, hT0] at hTu_tend
    exact two_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) hTu_tend)

/-! ## Jungck–Picard Iteration and Generalized Pair-Max Contractions (Theorems 1.5 and 1.8) -/

/-- Existence of a Jungck–Picard sequence `y n = T (x n) = f (x (n + 1))` starting from any initial
point `x₀ ∈ X` when `range T ⊆ range f`. -/
theorem exists_jungckPicardSeq {T f : X → X} (hrange : range T ⊆ range f) (x₀ : X) :
    ∃ x y : ℕ → X, x 0 = x₀ ∧ ∀ n, y n = T (x n) ∧ y n = f (x (n + 1)) := by
  classical
  have hstep : ∀ u : X, ∃ v : X, f v = T u := fun u ↦ hrange (mem_range_self u)
  choose next hnext using hstep
  let x : ℕ → X := Nat.rec x₀ (fun _ u ↦ next u)
  exact ⟨x, fun n ↦ T (x n), rfl, fun n ↦ ⟨rfl, (hnext (x n)).symm⟩⟩

private lemma dist_succ_le_of_pairMax [PseudoMetricSpace X] {T f : X → X} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) (n : ℕ) :
    dist (y (n + 1)) (y (n + 2)) ≤ r * dist (y n) (y (n + 1)) := by
  have hstep := hcontr (x (n + 1)) (x (n + 2))
  rw [pairMax_apply, ← (hy (n + 1)).1, ← (hy n).2, ← (hy (n + 2)).1, ← (hy (n + 1)).2,
    dist_self, zero_add, dist_comm (y (n + 1)) (y n), dist_comm (y (n + 2)) (y (n + 1))] at hstep
  set d₁ := dist (y n) (y (n + 1))
  set d₂ := dist (y (n + 1)) (y (n + 2))
  have htri : dist (y (n + 2)) (y n) / 2 ≤ max d₁ d₂ := by
    have h1 : dist (y (n + 2)) (y n) ≤ d₂ + d₁ := by
      simpa only [d₁, d₂, dist_comm] using dist_triangle (y (n + 2)) (y (n + 1)) (y n)
    linarith [le_max_left d₁ d₂, le_max_right d₁ d₂]
  have hmax : max d₁ (max d₁ (max d₂ (dist (y (n + 2)) (y n) / 2))) ≤ max d₁ d₂ :=
    max_le (le_max_left d₁ d₂) (max_le (le_max_left d₁ d₂) (max_le (le_max_right d₁ d₂) htri))
  have hd₂_le : d₂ ≤ r * max d₁ d₂ := le_trans hstep (mul_le_mul_of_nonneg_left hmax hr0)
  by_cases hle : d₂ ≤ d₁
  · rwa [max_eq_left hle] at hd₂_le
  · push Not at hle
    rw [max_eq_right (le_of_lt hle)] at hd₂_le
    nlinarith [lt_of_le_of_lt (dist_nonneg : 0 ≤ d₁) hle]

/-- Any Jungck–Picard sequence `y n = T (x n) = f (x (n + 1))` for a pair satisfying
`dist (T x) (T y) ≤ r * pairMax T f x y` with `r ∈ [0, 1)` is a Cauchy sequence. -/
theorem cauchySeq_jungckPicardSeq [PseudoMetricSpace X] {T f : X → X} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) :
    CauchySeq y := by
  have hgeom : ∀ n, dist (y n) (y (n + 1)) ≤ dist (y 0) (y 1) * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc dist (y (k + 1)) (y (k + 2))
          ≤ r * dist (y k) (y (k + 1)) := dist_succ_le_of_pairMax hr0 hr1 hcontr hy k
        _ ≤ r * (dist (y 0) (y 1) * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = dist (y 0) (y 1) * r ^ (k + 1) := by ring
  exact cauchySeq_of_le_geometric r (dist (y 0) (y 1)) hr1 hgeom

private lemma eq_limit_of_tendsto_pairMax [MetricSpace X] {T f : X → X} {r : ℝ}
    (hr1 : r < 1) (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    {u v : ℕ → X} {z p : X}
    (hTu : Tendsto (fun n ↦ T (u n)) atTop (𝓝 z))
    (hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 z))
    (hTv : Tendsto (fun n ↦ T (v n)) atTop (𝓝 p))
    (hfv : Tendsto (fun n ↦ f (v n)) atTop (𝓝 p)) :
    p = z := by
  have h1 : Tendsto (fun n ↦ dist (f (v n)) (f (u n))) atTop (𝓝 (dist p z)) := hfv.dist hfu
  have h2 : Tendsto (fun n ↦ dist (T (v n)) (f (v n))) atTop (𝓝 0) := by
    simpa only [dist_self] using hTv.dist hfv
  have h3 : Tendsto (fun n ↦ dist (T (u n)) (f (u n))) atTop (𝓝 0) := by
    simpa only [dist_self] using hTu.dist hfu
  have h4 : Tendsto (fun n ↦ (dist (T (v n)) (f (u n)) + dist (T (u n)) (f (v n))) / 2)
      atTop (𝓝 (dist p z)) := by
    have hsum : (dist p z + dist z p) / 2 = dist p z := by rw [dist_comm z p]; ring
    rw [← hsum]
    exact ((hTv.dist hfu).add (hTu.dist hfv)).div_const 2
  have h_pm : Tendsto (fun n ↦ pairMax T f (v n) (u n)) atTop (𝓝 (dist p z)) := by
    simp only [pairMax_apply]
    have hmax_eq : max (dist p z) (max 0 (max 0 (dist p z))) = dist p z := by simp [dist_nonneg]
    rw [← hmax_eq]
    exact h1.max (h2.max (h3.max h4))
  have hle : dist p z ≤ r * dist p z :=
    le_of_tendsto_of_tendsto' (hTv.dist hTu) (h_pm.const_mul r) fun n ↦ hcontr (v n) (u n)
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := p) (y := z)])

private lemma apply_eq_limit_of_map_eq [MetricSpace X] {T f : X → X} {r : ℝ}
    (hr1 : r < 1) (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    {u : ℕ → X} {z a : X}
    (hTu : Tendsto (fun n ↦ T (u n)) atTop (𝓝 z))
    (hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 z))
    (hfa : f a = z) :
    T a = z := by
  have h1 : Tendsto (fun n ↦ dist (f a) (f (u n))) atTop (𝓝 0) := by
    simpa only [hfa, dist_self] using (tendsto_const_nhds (x := f a)).dist hfu
  have h2 : Tendsto (fun _ : ℕ ↦ dist (T a) (f a)) atTop (𝓝 (dist (T a) z)) := by
    simpa only [hfa] using (tendsto_const_nhds (x := dist (T a) (f a)))
  have h3 : Tendsto (fun n ↦ dist (T (u n)) (f (u n))) atTop (𝓝 0) := by
    simpa only [dist_self] using hTu.dist hfu
  have h4 : Tendsto (fun n ↦ (dist (T a) (f (u n)) + dist (T (u n)) (f a)) / 2)
      atTop (𝓝 (dist (T a) z / 2)) := by
    have hsum : (dist (T a) z + dist z z) / 2 = dist (T a) z / 2 := by simp
    rw [← hsum]
    have hfa_tend : Tendsto (fun n ↦ dist (T (u n)) (f a)) atTop (𝓝 (dist z z)) := by
      simpa only [hfa] using hTu.dist (tendsto_const_nhds (x := f a))
    exact (((tendsto_const_nhds (x := T a)).dist hfu).add hfa_tend).div_const 2
  have h_pm : Tendsto (fun n ↦ pairMax T f a (u n)) atTop (𝓝 (dist (T a) z)) := by
    simp only [pairMax_apply]
    have hmax_eq : max 0 (max (dist (T a) z) (max 0 (dist (T a) z / 2))) = dist (T a) z := by
      have hd : 0 ≤ dist (T a) z := dist_nonneg
      rw [max_eq_right (div_nonneg hd zero_le_two), max_eq_left (half_le_self hd), max_eq_right hd]
    rw [← hmax_eq]
    exact h1.max (h2.max (h3.max h4))
  have hle : dist (T a) z ≤ r * dist (T a) z :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := T a)).dist hTu) (h_pm.const_mul r)
      fun n ↦ hcontr a (u n)
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := T a) (y := z)])

private lemma commonFixedPt_of_tendsto_jungckPicardSeq [MetricSpace X] {T f : X → X} {r : ℝ}
    (hrange : range T ⊆ range f) (hcompat : Compatible T f)
    (hr1 : r < 1) (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    (hcont : Continuous T ∨ Continuous f ∨ ReciprocalContinuous T f)
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1)))
    {z : X} (hz : Tendsto y atTop (𝓝 z)) :
    (T z = z ∧ f z = z) ∧ ∀ w : X, T w = w ∧ f w = w → w = z := by
  let u : ℕ → X := fun n ↦ x (n + 1)
  have hTu : Tendsto (fun n ↦ T (u n)) atTop (𝓝 z) := by
    rw [show (fun n ↦ T (u n)) = fun n ↦ y (n + 1) from funext fun n ↦ ((hy (n + 1)).1).symm]
    exact (tendsto_add_atTop_iff_nat 1).mpr hz
  have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 z) := by
    rwa [show (fun n ↦ f (u n)) = y from funext fun n ↦ ((hy n).2).symm]
  have hequiv : Metric.EquivSeq (fun n ↦ T (f (u n))) (fun n ↦ f (T (u n))) :=
    compatible_iff.mp hcompat u z hTu hfu
  have hfix : T z = z ∧ f z = z := by
    rcases hcont with hT_cont | hf_cont | hrecip
    · have hTTu : Tendsto (fun n ↦ T (T (u n))) atTop (𝓝 (T z)) := (hT_cont.tendsto z).comp hTu
      have hTfu : Tendsto (fun n ↦ T (f (u n))) atTop (𝓝 (T z)) := (hT_cont.tendsto z).comp hfu
      have hTz : T z = z :=
        eq_limit_of_tendsto_pairMax hr1 hcontr hTu hfu hTTu (hequiv.tendsto_iff.mp hTfu)
      obtain ⟨a, ha⟩ := hrange ⟨z, hTz⟩
      have hTa : T a = z := apply_eq_limit_of_map_eq hr1 hcontr hTu hfu ha
      have hcomm_a : T (f a) = f (T a) := hcompat.weaklyCompatible a (hTa.trans ha.symm)
      rw [ha, hTa] at hcomm_a
      exact ⟨hTz, hcomm_a.symm.trans hTz⟩
    · have hffu : Tendsto (fun n ↦ f (f (u n))) atTop (𝓝 (f z)) := (hf_cont.tendsto z).comp hfu
      have hfTu : Tendsto (fun n ↦ f (T (u n))) atTop (𝓝 (f z)) := (hf_cont.tendsto z).comp hTu
      have hfz : f z = z :=
        eq_limit_of_tendsto_pairMax hr1 hcontr hTu hfu (hequiv.tendsto_iff.mpr hfTu) hffu
      exact ⟨apply_eq_limit_of_map_eq hr1 hcontr hTu hfu hfz, hfz⟩
    · obtain ⟨hTfu, hfTu⟩ := reciprocalContinuous_iff.mp hrecip u z hTu hfu
      have hTf_eq : T z = f z := hequiv.eq_of_tendsto hTfu hfTu
      have hTz : T z = z :=
        eq_limit_of_tendsto_pairMax (v := fun _ ↦ z) hr1 hcontr hTu hfu
          tendsto_const_nhds (by simpa only [← hTf_eq] using (tendsto_const_nhds (x := f z)))
      exact ⟨hTz, hTf_eq.symm.trans hTz⟩
  refine ⟨hfix, fun w ⟨hTw, hfw⟩ ↦ ?_⟩
  exact eq_limit_of_tendsto_pairMax (v := fun _ ↦ w) hr1 hcontr hTu hfu
    (by simpa only [hTw] using (tendsto_const_nhds (x := T w)))
    (by simpa only [hfw] using (tendsto_const_nhds (x := f w)))

/-- **Theorem 1.5** (Babu et al. 2007, Corollary 4.2, p. 2, l. 105): let `T` and `f` be self-maps
of a complete metric space `(X, d)` satisfying `T(X) ⊆ f(X)` such that `(T, f)` is compatible and
`d(Tx, Ty) ≤ r * pairMax T f x y` for all `x, y ∈ X` with `r ∈ [0, 1)`. If either `T` or `f` is
continuous, then for every `x₀ ∈ X`, any sequence defined by `y_n = T x_n = f x_{n+1}` is Cauchy
in `X` and converges to the unique common fixed point `z` of `T` and `f`. -/
theorem theorem_1_5_babu_et_al [MetricSpace X] [CompleteSpace X] {T f : X → X} {r : ℝ}
    (hrange : range T ⊆ range f) (hcompat : Compatible T f)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    (hcont : Continuous T ∨ Continuous f)
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) :
    CauchySeq y ∧ ∃ z : X, Tendsto y atTop (𝓝 z) ∧
      (T z = z ∧ f z = z) ∧ ∀ w : X, T w = w ∧ f w = w → w = z := by
  have hcauchy : CauchySeq y := cauchySeq_jungckPicardSeq hr0 hr1 hcontr hy
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont' : Continuous T ∨ Continuous f ∨ ReciprocalContinuous T f :=
    hcont.elim Or.inl (fun hf ↦ Or.inr (Or.inl hf))
  obtain ⟨hfix, huniq⟩ :=
    commonFixedPt_of_tendsto_jungckPicardSeq hrange hcompat hr1 hcontr hcont' hy hz
  exact ⟨hcauchy, z, hz, hfix, huniq⟩

/-- **Theorem 1.8** (Babu et al. 2007, Theorem 3.1, p. 3, l. 140): let `T` and `f` be self-maps
of a nonempty complete metric space `(X, d)` satisfying `T(X) ⊆ f(X)`, compatibility of `(T, f)`,
and `d(Tx, Ty) ≤ r * pairMax T f x y` for all `x, y ∈ X` with `r ∈ [0, 1)`. If either `T` or `f`
is continuous, or `(T, f)` is reciprocally continuous, then `F(T) ∩ F(f)` is a singleton. -/
theorem theorem_1_8_babu_et_al [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T f : X → X} {r : ℝ}
    (hrange : range T ⊆ range f) (hcompat : Compatible T f)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ x y : X, dist (T x) (T y) ≤ r * pairMax T f x y)
    (hcont : Continuous T ∨ Continuous f ∨ ReciprocalContinuous T f) :
    ∃ z : X, Function.fixedPoints T ∩ Function.fixedPoints f = {z} := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, y, _, hy⟩ := exists_jungckPicardSeq hrange x₀
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_jungckPicardSeq hr0 hr1 hcontr hy)
  obtain ⟨⟨hTz, hfz⟩, huniq⟩ :=
    commonFixedPt_of_tendsto_jungckPicardSeq hrange hcompat hr1 hcontr hcont hy hz
  refine ⟨z, Set.ext fun w ↦ ?_⟩
  simp only [mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt, mem_singleton_iff]
  exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ ⟨hTz, hfz⟩⟩

/-! ## Theorem 1.1 (Jungck 1976), Theorem 1.2 (Singh 1997a), and Theorem 1.6 (Som 2003) -/

/-- **Theorem 1.1, uniqueness and common fixed point** (Jungck 1976, p. 1, l. 64): if `f` is a
continuous self-map of a nonempty complete metric space `(X, d)` and `T : X → X` commutes with
`f`, satisfies `T(X) ⊆ f(X)`, and is an `f`-contraction (`d(Tx, Ty) ≤ r * d(fx, fy)` with
`r ∈ [0, 1)`), then `f` and `T` have a unique common fixed point in `X`. -/
theorem theorem_1_1_jungck_unique_common_fixed_point [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f T : X → X} {r : ℝ} (hf : Continuous f) (hcomm : Function.Commute f T)
    (hrange : range T ⊆ range f) (hcontr : IsFContraction r T f) :
    ∃! z : X, f z = z ∧ T z = z := by
  obtain ⟨hr0, hr1, hdist⟩ := isFContraction_iff.mp hcontr
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, y, _, hy⟩ := exists_jungckPicardSeq hrange x₀
  have hpair : ∀ u v : X, dist (T u) (T v) ≤ r * pairMax T f u v := fun u v ↦ by
    rw [pairMax_apply]
    exact le_trans (hdist u v) (mul_le_mul_of_nonneg_left (le_max_left _ _) hr0)
  obtain ⟨_, z, _, ⟨hTz, hfz⟩, huniq⟩ :=
    theorem_1_5_babu_et_al hrange (Compatible.of_commute hcomm.symm) hr0 hr1 hpair (Or.inr hf) hy
  exact ⟨z, ⟨hfz, hTz⟩, fun w ⟨hfw, hTw⟩ ↦ huniq w ⟨hTw, hfw⟩⟩

/-- **Theorem 1.1, fixed-point equivalence** (Jungck 1976, p. 1, l. 64): a continuous self-map `f`
of a nonempty complete metric space `(X, d)` has a fixed point in `X` if and only if there exist
`r ∈ [0, 1)` and a self-map `T : X → X` commuting with `f` such that `T(X) ⊆ f(X)` and `T` is an
`f`-contraction with constant `r`. -/
theorem theorem_1_1_jungck_iff [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} (hf : Continuous f) :
    (∃ z : X, f z = z) ↔
      ∃ (r : ℝ) (T : X → X),
        Function.Commute f T ∧ range T ⊆ range f ∧ IsFContraction r T f := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨0, fun _ ↦ z, fun x ↦ by simp [hz], ?_,
      isFContraction_iff.mpr ⟨le_rfl, zero_lt_one, fun x y ↦ by simp⟩⟩
    rintro _ ⟨x, rfl⟩; exact ⟨z, hz⟩
  · rintro ⟨r, T, hcomm, hrange, hcontr⟩
    obtain ⟨z, ⟨hfz, _⟩, _⟩ := theorem_1_1_jungck_unique_common_fixed_point hf hcomm hrange hcontr
    exact ⟨z, hfz⟩

private lemma dist_le_sum_mul_pairMax [PseudoMetricSpace X] {S f : X → X}
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (ha₅ : 0 ≤ a₅)
    (hineq : ∀ x y : X,
      dist (S x) (S y) ≤
        a₁ * dist (S x) (f x) + a₂ * dist (S y) (f y) +
          a₃ * dist (S x) (f y) + a₄ * dist (S y) (f x) + a₅ * dist (f x) (f y))
    (x y : X) :
    dist (S x) (S y) ≤ (a₁ + a₂ + a₃ + a₄ + a₅) * pairMax S f x y := by
  have hxy := hineq x y
  have hyx := hineq y x
  rw [dist_comm (S y) (S x), dist_comm (f y) (f x)] at hyx
  have h1 : dist (f x) (f y) ≤ pairMax S f x y := by
    rw [pairMax_def]; exact dist_fg_le_hybridMax S f f x y
  have h2 : dist (S x) (f x) ≤ pairMax S f x y := by
    rw [pairMax_def]; exact dist_Tf_le_hybridMax S f f x y
  have h3 : dist (S y) (f y) ≤ pairMax S f x y := by
    rw [pairMax_def]; exact dist_Tg_le_hybridMax S f f x y
  have h4 : (dist (S x) (f y) + dist (S y) (f x)) / 2 ≤ pairMax S f x y := by
    rw [pairMax_def]; exact half_add_dist_le_hybridMax S f f x y
  have hm1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (a₁ + a₂) / 2)
  have hm2 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (a₁ + a₂) / 2)
  have hm3 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ a₃ + a₄)
  have hm4 := mul_le_mul_of_nonneg_left h1 ha₅
  linarith

/-- **Theorem 1.2** (Singh 1997a, p. 2, l. 83): let `T` and `f` be continuous commuting self-maps
of a nonempty complete metric space `(X, d)` satisfying `T(X) ⊆ f(X)` and
`d(Tx, Ty) ≤ a [d(Tx, fx) + d(Ty, fy)] + b [d(Tx, fy) + d(Ty, fx)] + c d(fx, fy)` for all
`x, y ∈ X`, where `a, b, c ≥ 0` and `0 < 2a + 2b + c < 1`. Then `f` and `T` have a unique common
fixed point in `X`. -/
theorem theorem_1_2_singh [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T f : X → X} {a b c : ℝ}
    (_hT : Continuous T) (hf : Continuous f) (hcomm : Function.Commute T f)
    (hrange : range T ⊆ range f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_hpos : 0 < 2 * a + 2 * b + c) (hlt1 : 2 * a + 2 * b + c < 1)
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤
        a * (dist (T x) (f x) + dist (T y) (f y)) +
          b * (dist (T x) (f y) + dist (T y) (f x)) +
          c * dist (f x) (f y)) :
    ∃! z : X, f z = z ∧ T z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, y, _, hy⟩ := exists_jungckPicardSeq hrange x₀
  have hpair : ∀ u v : X, dist (T u) (T v) ≤ (2 * a + 2 * b + c) * pairMax T f u v := by
    intro u v
    have hsum := dist_le_sum_mul_pairMax ha ha hb hb hc
      (fun p q ↦ by have hpq := hcontr p q; linarith) u v
    linarith
  obtain ⟨_, z, _, ⟨hTz, hfz⟩, huniq⟩ :=
    theorem_1_5_babu_et_al hrange (Compatible.of_commute hcomm)
      (by linarith) hlt1 hpair (Or.inr hf) hy
  exact ⟨z, ⟨hfz, hTz⟩, fun w ⟨hfw, hTw⟩ ↦ huniq w ⟨hTw, hfw⟩⟩

/-- **Theorem 1.6** (Som 2003, Theorem 3, p. 311; p. 2, l. 116): let `(X, d)` be a nonempty
complete metric space, `{T_n}` a sequence of self-maps of `X`, and `f` a continuous self-map of
`X` such that `(T_n, f)` is compatible and `T_n(X) ⊆ f(X)` for each `n`, and for all `i, j ∈ ℕ`
and `x, y ∈ X`,
`d(T_i x, T_j y) ≤ a₁ d(T_i x, fx) + a₂ d(T_j y, fy) + a₃ d(T_i x, fy) + a₄ d(T_j y, fx) +
a₅ d(fx, fy)`
with `a_k ≥ 0` and `a₁ + a₂ + a₃ + a₄ + a₅ < 1`. Then `{T_n}` and `f` have a unique common fixed
point in `X`. -/
theorem theorem_1_6_som [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : ℕ → X → X} {f : X → X} {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hf : Continuous f)
    (hcompat : ∀ n : ℕ, Compatible (T n) f)
    (hrange : ∀ n : ℕ, range (T n) ⊆ range f)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅)
    (hsum : a₁ + a₂ + a₃ + a₄ + a₅ < 1)
    (hcontr : ∀ (i j : ℕ) (x y : X),
      dist (T i x) (T j y) ≤
        a₁ * dist (T i x) (f x) + a₂ * dist (T j y) (f y) +
          a₃ * dist (T i x) (f y) + a₄ * dist (T j y) (f x) + a₅ * dist (f x) (f y)) :
    ∃! z : X, f z = z ∧ ∀ n : ℕ, T n z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, y, _, hy⟩ := exists_jungckPicardSeq (hrange 0) x₀
  have hpair0 : ∀ u v : X,
      dist (T 0 u) (T 0 v) ≤ (a₁ + a₂ + a₃ + a₄ + a₅) * pairMax (T 0) f u v :=
    dist_le_sum_mul_pairMax ha₁ ha₂ ha₃ ha₄ ha₅ (hcontr 0 0)
  obtain ⟨_, z, _, ⟨hT0z, hfz⟩, huniq0⟩ :=
    theorem_1_5_babu_et_al (hrange 0) (hcompat 0) (by linarith) hsum hpair0 (Or.inr hf) hy
  have hTnz : ∀ n : ℕ, T n z = z := by
    intro n
    have h0n := hcontr 0 n z z
    rw [hT0z, hfz, dist_self, dist_comm (T n z) z] at h0n
    exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := z) (y := T n z)])).symm
  exact ⟨z, ⟨hfz, hTnz⟩, fun w ⟨hfw, hTnw⟩ ↦ huniq0 w ⟨hTnw 0, hfw⟩⟩

/-! ## Theorem 1.7 (Babu et al. 2004): Three-Term Contraction Under Weak Compatibility -/

private def orbitWindow (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Iic N ×ˢ Finset.Iic N

private lemma orbitWindow_nonempty (N : ℕ) : (orbitWindow N).Nonempty :=
  ⟨(0, 0), by simp [orbitWindow]⟩

private def orbitWindowDiam [PseudoMetricSpace X] (y : ℕ → X) (n N : ℕ) : ℝ :=
  (orbitWindow N).sup' (orbitWindow_nonempty N) (fun p ↦ dist (y (n + p.1)) (y (n + p.2)))

private lemma dist_le_orbitWindowDiam [PseudoMetricSpace X] (y : ℕ → X) (n : ℕ)
    {i j N : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    dist (y (n + i)) (y (n + j)) ≤ orbitWindowDiam y n N := by
  rw [orbitWindowDiam]
  exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ dist (y (n + p.1)) (y (n + p.2))) (b := (i, j))
    (by simp [orbitWindow, hi, hj])

private lemma orbitWindowDiam_nonneg [PseudoMetricSpace X] (y : ℕ → X) (n N : ℕ) :
    0 ≤ orbitWindowDiam y n N :=
  le_trans dist_nonneg (dist_le_orbitWindowDiam y n (Nat.zero_le N) (Nat.zero_le N))

private lemma orbitWindowDiam_le_iff [PseudoMetricSpace X] (y : ℕ → X) (n N : ℕ) {B : ℝ} :
    orbitWindowDiam y n N ≤ B ↔
      ∀ i ≤ N, ∀ j ≤ N, dist (y (n + i)) (y (n + j)) ≤ B := by
  rw [orbitWindowDiam, Finset.sup'_le_iff]
  refine ⟨fun h i hi j hj ↦ h (i, j) (by simp [orbitWindow, hi, hj]), ?_⟩
  rintro h ⟨i, j⟩ hij
  simp only [orbitWindow, Finset.mem_product, Finset.mem_Iic] at hij
  exact h i hij.1 j hij.2

private lemma dist_succ_le_threeTerm [PseudoMetricSpace X] {T f : X → X} {c₁ : ℝ}
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))))
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) (i j : ℕ) :
    dist (y (i + 1)) (y (j + 1)) ≤
      c₁ * max (dist (y (i + 1)) (y j)) (max (dist (y (j + 1)) (y i)) (dist (y i) (y j))) := by
  have h := hcontr (x (i + 1)) (x (j + 1))
  rwa [← (hy (i + 1)).1, ← (hy (j + 1)).1, ← (hy i).2, ← (hy j).2] at h

private lemma orbitWindowDiam_succ_le [PseudoMetricSpace X] {T f : X → X} {c₁ : ℝ}
    (hc₀ : 0 ≤ c₁)
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))))
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) (n N : ℕ) :
    orbitWindowDiam y (n + 1) N ≤ c₁ * orbitWindowDiam y n (N + 1) := by
  rw [orbitWindowDiam_le_iff]
  intro i hi j hj
  rw [show n + 1 + i = (n + i) + 1 by omega, show n + 1 + j = (n + j) + 1 by omega]
  refine le_trans (dist_succ_le_threeTerm hcontr hy (n + i) (n + j)) ?_
  refine mul_le_mul_of_nonneg_left (max_le ?_ (max_le ?_ ?_)) hc₀
  · simpa only [Nat.add_assoc] using
      dist_le_orbitWindowDiam y n (Nat.add_le_add_right hi 1) (Nat.le_succ_of_le hj)
  · simpa only [Nat.add_assoc] using
      dist_le_orbitWindowDiam y n (Nat.add_le_add_right hj 1) (Nat.le_succ_of_le hi)
  · exact dist_le_orbitWindowDiam y n (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)

private lemma dist_pos_indices_le_orbitWindowDiam_zero [PseudoMetricSpace X]
    {T f : X → X} {c₁ : ℝ} (hc₀ : 0 ≤ c₁)
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))))
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1)))
    {i j N : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    dist (y i) (y j) ≤ c₁ * orbitWindowDiam y 0 N := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
  refine le_trans (dist_succ_le_threeTerm hcontr hy i' j') ?_
  refine mul_le_mul_of_nonneg_left (max_le ?_ (max_le ?_ ?_)) hc₀
  · simpa only [zero_add] using dist_le_orbitWindowDiam y 0 hiN (by omega)
  · simpa only [zero_add] using dist_le_orbitWindowDiam y 0 hjN (by omega)
  · simpa only [zero_add] using dist_le_orbitWindowDiam y 0 (by omega) (by omega)

private lemma orbitWindowDiam_zero_le [PseudoMetricSpace X] {T f : X → X} {c₁ : ℝ}
    (hc₀ : 0 ≤ c₁) (hc₁ : c₁ < 1)
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))))
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) (N : ℕ) :
    orbitWindowDiam y 0 N ≤ dist (y 0) (y 1) / (1 - c₁) := by
  have hbound : orbitWindowDiam y 0 N ≤ dist (y 0) (y 1) + c₁ * orbitWindowDiam y 0 N := by
    rw [orbitWindowDiam_le_iff]
    intro i hi j hj
    simp only [zero_add]
    have hd0 : 0 ≤ dist (y 0) (y 1) := dist_nonneg
    have hD0 : 0 ≤ c₁ * orbitWindowDiam y 0 N := mul_nonneg hc₀ (orbitWindowDiam_nonneg y 0 N)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simpa only [dist_self] using add_nonneg hd0 hD0
      · have h1j := dist_pos_indices_le_orbitWindowDiam_zero hc₀ hcontr hy
          le_rfl (le_trans hj_pos hj) hj_pos hj
        linarith [dist_triangle (y 0) (y 1) (y j)]
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h1i := dist_pos_indices_le_orbitWindowDiam_zero hc₀ hcontr hy
          le_rfl (le_trans hi_pos hi) hi_pos hi
        linarith [dist_triangle (y 0) (y 1) (y i), dist_comm (y i) (y 0)]
      · linarith [dist_pos_indices_le_orbitWindowDiam_zero hc₀ hcontr hy hi_pos hi hj_pos hj]
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma cauchySeq_of_threeTerm [PseudoMetricSpace X] {T f : X → X} {c₁ : ℝ}
    (hc₀ : 0 ≤ c₁) (hc₁ : c₁ < 1)
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))))
    {x y : ℕ → X} (hy : ∀ n, y n = T (x n) ∧ y n = f (x (n + 1))) :
    CauchySeq y := by
  let C : ℝ := dist (y 0) (y 1) / (1 - c₁)
  have hdiam : ∀ n N : ℕ, orbitWindowDiam y n N ≤ C * c₁ ^ n := by
    intro n
    induction n with
    | zero =>
      intro N
      simpa only [pow_zero, mul_one, C] using orbitWindowDiam_zero_le hc₀ hc₁ hcontr hy N
    | succ k ih =>
      intro N
      calc orbitWindowDiam y (k + 1) N
          ≤ c₁ * orbitWindowDiam y k (N + 1) := orbitWindowDiam_succ_le hc₀ hcontr hy k N
        _ ≤ c₁ * (C * c₁ ^ k) := mul_le_mul_of_nonneg_left (ih (N + 1)) hc₀
        _ = C * c₁ ^ (k + 1) := by ring
  refine cauchySeq_of_le_geometric c₁ C hc₁ fun n ↦ ?_
  have hstep : dist (y (n + 0)) (y (n + 1)) ≤ orbitWindowDiam y n 1 :=
    dist_le_orbitWindowDiam y n (Nat.zero_le 1) le_rfl
  simpa only [Nat.add_zero] using le_trans hstep (hdiam n 1)

/-- **Theorem 1.7** (Babu et al. 2004, p. 2, l. 126): let `T` and `f` be self-maps of a nonempty
metric space `(X, d)` satisfying `T(X) ⊆ f(X)` and
`d(Tx, Ty) ≤ c₁ max{d(Tx, fy), d(Ty, fx), d(fx, fy)}` for all `x, y ∈ X` with `c₁ ∈ [0, 1)`.
If `(T, f)` is weakly compatible and either `T(X)` or `f(X)` is complete, then `T` and `f` have a
unique common fixed point in `X`. -/
theorem theorem_1_7_babu_et_al [MetricSpace X] [Nonempty X] {T f : X → X} {c₁ : ℝ}
    (hrange : range T ⊆ range f) (hc₀ : 0 ≤ c₁) (hc₁ : c₁ < 1)
    (hcontr : ∀ x y : X,
      dist (T x) (T y) ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))))
    (hwc : Function.WeaklyCompatible T f)
    (hcomp : IsComplete (range T) ∨ IsComplete (range f)) :
    ∃! z : X, T z = z ∧ f z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, y, _, hy⟩ := exists_jungckPicardSeq hrange x₀
  have hcauchy : CauchySeq y := cauchySeq_of_threeTerm hc₀ hc₁ hcontr hy
  have hyT : ∀ n, y n ∈ range T := fun n ↦ ⟨x n, (hy n).1.symm⟩
  have hyf : ∀ n, y n ∈ range f := fun n ↦ hrange (hyT n)
  have hex_lim : ∃ z ∈ range f, Tendsto y atTop (𝓝 z) := by
    rcases hcomp with hcompT | hcompf
    · obtain ⟨z, hzT, hz⟩ := cauchySeq_tendsto_of_isComplete hcompT hyT hcauchy
      exact ⟨z, hrange hzT, hz⟩
    · exact cauchySeq_tendsto_of_isComplete hcompf hyf hcauchy
  obtain ⟨z, ⟨u, hfu⟩, hz⟩ := hex_lim
  have hy1 : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mpr hz
  have hTu_le : dist z (T u) ≤ c₁ * dist z (T u) := by
    have h1 : Tendsto (fun n ↦ dist (y (n + 1)) z) atTop (𝓝 0) := by
      simpa only [dist_self] using hy1.dist (tendsto_const_nhds (x := z))
    have h2 : Tendsto (fun n ↦ dist (T u) (y n)) atTop (𝓝 (dist z (T u))) := by
      simpa only [dist_comm (T u) z] using (tendsto_const_nhds (x := T u)).dist hz
    have h3 : Tendsto (fun n ↦ dist (y n) z) atTop (𝓝 0) := by
      simpa only [dist_self] using hz.dist (tendsto_const_nhds (x := z))
    have h_max : Tendsto
        (fun n ↦ c₁ * max (dist (y (n + 1)) z) (max (dist (T u) (y n)) (dist (y n) z)))
        atTop (𝓝 (c₁ * dist z (T u))) := by
      have hmax_eq : max 0 (max (dist z (T u)) 0) = dist z (T u) := by simp [dist_nonneg]
      rw [← hmax_eq]
      exact (h1.max (h2.max h3)).const_mul c₁
    refine le_of_tendsto_of_tendsto' (hy1.dist (tendsto_const_nhds (x := T u))) h_max fun n ↦ ?_
    have hstep := hcontr (x (n + 1)) u
    rwa [← (hy (n + 1)).1, ← (hy n).2, hfu] at hstep
  have hTu : T u = z :=
    (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := z) (y := T u)])).symm
  have hTz_eq_fz : T z = f z := by
    have hcomm_u := hwc u (hTu.trans hfu.symm)
    rwa [hfu, hTu] at hcomm_u
  have hTz_le : dist (T z) z ≤ c₁ * dist (T z) z := by
    have hstep := hcontr z u
    rwa [hTu, hfu, ← hTz_eq_fz, dist_comm z (T z), max_self, max_self] at hstep
  have hTz : T z = z := dist_eq_zero.mp (by nlinarith [dist_nonneg (x := T z) (y := z)])
  have hfz : f z = z := hTz_eq_fz.symm.trans hTz
  refine ⟨z, ⟨hTz, hfz⟩, fun w ⟨hTw, hfw⟩ ↦ ?_⟩
  have hzw := hcontr w z
  rw [hTw, hTz, hfw, hfz, dist_comm z w, max_self, max_self] at hzw
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := w) (y := z)])

end Papers.arxiv_2507_00035
