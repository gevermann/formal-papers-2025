module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25209.Defs

/-!
# Globally Optimal Recovery for Monotone and Linear Quantities of Interest

This module formalizes the general global optimality of local Chebyshev centers and Section 3.1
of Simon Foucart, *"Learning the Maximum of a Hölder Function from Inexact
Data"* (`arXiv:2509.25209v1`), establishing globally optimal recovery algorithms for monotone
quantities of interest via local Chebyshev centers and for monotone linear quantities of interest
via tie-broken Voronoi partitions.

## Main declarations

* `Papers.arxiv_2509_25209.egwce_localRecoveryPoint_le`,
  `Papers.arxiv_2509_25209.isOptimalRecovery_localRecoveryPoint`: global worst-case optimality of
  `localRecoveryPoint` (`OR_Max_final.tex`, lines 451, 853, 941).
* `Papers.arxiv_2509_25209.nonStrictVoronoiCell`, `Papers.arxiv_2509_25209.voronoiCell`,
  `Papers.arxiv_2509_25209.linearGlobalRecovery`, `Papers.arxiv_2509_25209.thmLinearQ`,
  `Papers.arxiv_2509_25209.thmLinearQ_sInf`, `Papers.arxiv_2509_25209.thmLinearQ_iInf`,
  `Papers.arxiv_2509_25209.thmLinearQ_id`,
  `Papers.arxiv_2509_25209.voronoiCell_overlap_counterexample`: tie-broken Voronoi partition
  `Ṽ_{ε,m}`, linear global recovery `Δ^glo`, its global optimality (Theorem 3), and
  the tie-breaking counterexample (`README.md`, `## Formalization Notes`).
* `Papers.arxiv_2509_25209.localRecoveryPoint_const_noise_eq`,
  `Papers.arxiv_2509_25209.voronoiCell_const_noise_eq`,
  `Papers.arxiv_2509_25209.localRecoveryPoint_id_holderWith`,
  `Papers.arxiv_2509_25209.localRecoveryPoint_id_consistent`,
  `Papers.arxiv_2509_25209.linearGlobalRecovery_not_continuous_example`: Section 3.1 remarks on
  uniform-noise independence, consistency of `Δ^loc`, and discontinuity of `Δ^glo`.
* `Papers.arxiv_2509_25209.thmLinearQ_witness`: non-degenerate joint-hypothesis witness.
-/

public section

open Filter Set Metric
open scoped NNReal ENNReal

namespace Papers.arxiv_2509_25209

section GlobalOptimalityOfLocal

private lemma add_self_le_add_self_of_lattice {Z : Type*} [AddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] {a b : Z} (h : a + a ≤ b + b) : a ≤ b := by
  set d : Z := b - a
  have hd : 0 ≤ d + d := by
    have hsub : 0 ≤ (b + b) - (a + a) := sub_nonneg.mpr h
    rwa [show (b + b) - (a + a) = d + d from by simp only [d]; abel] at hsub
  have h0 : (d ⊓ 0) + (d ⊓ 0) = d ⊓ 0 := by
    calc (d ⊓ 0) + (d ⊓ 0) = ((d + d) ⊓ d) ⊓ (d ⊓ 0) := by simp [add_inf, inf_add]
      _ = ((d + d) ⊓ (d ⊓ d)) ⊓ 0 := by rw [inf_idem, ← inf_assoc]; simp
      _ = ((d + d) ⊓ 0) ⊓ d := by rw [inf_idem, inf_right_comm]
      _ = d ⊓ 0 := by rw [inf_of_le_right hd, inf_comm]
  exact sub_nonneg.mp (inf_eq_right.mp
    (add_left_cancel (a := d ⊓ 0) (b := d ⊓ 0) (c := 0) (by simpa using h0)))

private lemma norm_sub_localRecoveryPoint_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
    [HasSolidNorm Z] {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (Γ : BoundedFun X → Z) (hΓ : Monotone Γ)
    {f : X → ℝ} (hf : HolderWith 1 α f) (hcons : IsDataConsistent sites ε y f) :
    ‖Γ (BoundedFun.ofHolder hα0 hf) - localRecoveryPoint sites α hα0 hα1 ε Γ y‖ ≤
      localRecoveryRadius sites α hα0 hα1 ε Γ y := by
  set ℓ := lowerBoundedFun sites hα0 hα1 ε y
  set u := upperBoundedFun sites hα0 hα1 ε y
  set fb := BoundedFun.ofHolder hα0 hf
  set zhat := localRecoveryPoint sites α hα0 hα1 ε Γ y
  set rvec : Z := (1 / 2 : ℝ) • (Γ u - Γ ℓ)
  have hℓ_le : Γ ℓ ≤ Γ fb := hΓ fun x ↦ lowerBoundFun_le_of_consistent hf hcons x
  have h_le_u : Γ fb ≤ Γ u := hΓ fun x ↦ le_upperBoundFun_of_consistent hf hcons x
  have hzhat_double : zhat + zhat = Γ ℓ + Γ u := by
    change (1 / 2 : ℝ) • (Γ ℓ + Γ u) + (1 / 2 : ℝ) • (Γ ℓ + Γ u) = Γ ℓ + Γ u
    rw [← add_smul]; norm_num
  have hrvec_double : rvec + rvec = Γ u - Γ ℓ := by simp only [rvec, ← add_smul]; norm_num
  have hsum : (Γ fb - zhat) + (Γ fb - zhat) = (Γ fb - Γ ℓ) + (Γ fb - Γ u) := by
    calc (Γ fb - zhat) + (Γ fb - zhat) = (Γ fb + Γ fb) - (zhat + zhat) := by abel
      _ = (Γ fb + Γ fb) - (Γ ℓ + Γ u) := by rw [hzhat_double]
      _ = (Γ fb - Γ ℓ) + (Γ fb - Γ u) := by abel
  have hupper : Γ fb - zhat ≤ rvec := by
    refine add_self_le_add_self_of_lattice ?_; rw [hsum, hrvec_double]
    simpa using add_le_add (sub_le_sub_right h_le_u (Γ ℓ)) (sub_nonpos.mpr h_le_u)
  have hlower : -rvec ≤ Γ fb - zhat := by
    refine add_self_le_add_self_of_lattice ?_
    have hneg : (-rvec) + (-rvec) = Γ ℓ - Γ u := by
      calc (-rvec) + (-rvec) = -(rvec + rvec) := by abel
        _ = -(Γ u - Γ ℓ) := by rw [hrvec_double]
        _ = Γ ℓ - Γ u := by abel
    rw [hsum, hneg]; simpa using add_le_add (sub_nonneg.mpr hℓ_le) (sub_le_sub_right hℓ_le (Γ u))
  have habs : |Γ fb - zhat| ≤ rvec := abs_le'.mpr ⟨hupper, neg_le.mp hlower⟩
  have hsolid : ‖Γ fb - zhat‖ ≤ ‖rvec‖ :=
    HasSolidNorm.solid (by rwa [abs_of_nonneg ((abs_nonneg _).trans habs)])
  have hrnorm : ‖rvec‖ = localRecoveryRadius sites α hα0 hα1 ε Γ y := by
    change ‖(1 / 2 : ℝ) • (Γ u - Γ ℓ)‖ = ‖Γ u - Γ ℓ‖ / 2
    simp only [norm_smul, Real.norm_eq_abs]; norm_num [div_eq_inv_mul]
  exact hsolid.trans_eq hrnorm

/-- The locally optimal recovery map `Δ^loc(y) = (Γ(ℓ_{y,ε}) + Γ(u_{y,ε})) / 2` achieves the
smallest extended global worst-case error among all recovery maps `Δ : (Fin M → ℝ) → Z`
(`OR_Max_final.tex`, lines 451, 853, 941). -/
theorem egwce_localRecoveryPoint_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (hΓ : Monotone Γ)
    (Δ : (Fin M → ℝ) → Z) :
    egwce sites α hα0 ε Γ (localRecoveryPoint sites α hα0 hα1 ε Γ) ≤
      egwce sites α hα0 ε Γ Δ := by
  refine iSup_le fun f ↦ iSup_le fun e ↦ ?_
  let y : Fin M → ℝ := evalAt sites f.1 + e.1
  have hcons : IsDataConsistent sites ε y f.1 := fun m ↦ by simp [y, e.2 m]
  set ℓ := lowerBoundedFun sites hα0 hα1 ε y
  set u := upperBoundedFun sites hα0 hα1 ε y
  have hℓeq : BoundedFun.ofHolder hα0 (lowerBoundFun_holderWith sites hα1 ε y) = ℓ := by
    ext x; simp [ℓ]
  have hueq : BoundedFun.ofHolder hα0 (upperBoundFun_holderWith sites hα1 ε y) = u := by
    ext x; simp [u]
  have hℓ_le : edist (Γ ℓ) (Δ y) ≤ egwce sites α hα0 ε Γ Δ := by
    have hmem := ofReal_le_egwce_of_mem sites α hα0 ε Γ Δ
      (lowerBoundFun_holderWith sites hα1 ε y) (lowerBoundFun_consistent hα0 f.2 hcons)
    rw [add_sub_cancel, hℓeq, ← dist_eq_norm, ← edist_dist] at hmem
    exact hmem
  have hu_le : edist (Γ u) (Δ y) ≤ egwce sites α hα0 ε Γ Δ := by
    have hmem := ofReal_le_egwce_of_mem sites α hα0 ε Γ Δ
      (upperBoundFun_holderWith sites hα1 ε y) (upperBoundFun_consistent hα0 f.2 hcons)
    rw [add_sub_cancel, hueq, ← dist_eq_norm, ← edist_dist] at hmem
    exact hmem
  have hloc := norm_sub_localRecoveryPoint_le sites hα0 hα1 ε y Γ hΓ f.2 hcons
  have hrad : localRecoveryRadius sites α hα0 hα1 ε Γ y = ‖Γ u - Γ ℓ‖ / 2 :=
    localRecoveryRadius_def sites α hα0 hα1 ε Γ y
  have htri : 2 * ‖Γ (BoundedFun.ofHolder hα0 f.2) -
      localRecoveryPoint sites α hα0 hα1 ε Γ y‖ ≤ ‖Γ u - Δ y‖ + ‖Γ ℓ - Δ y‖ := by
    have h1 : ‖Γ u - Γ ℓ‖ ≤ ‖Γ u - Δ y‖ + ‖Γ ℓ - Δ y‖ := by
      calc ‖Γ u - Γ ℓ‖ = ‖(Γ u - Δ y) + (Δ y - Γ ℓ)‖ := by congr 1; abel
        _ ≤ ‖Γ u - Δ y‖ + ‖Δ y - Γ ℓ‖ := norm_add_le _ _
        _ = ‖Γ u - Δ y‖ + ‖Γ ℓ - Δ y‖ := by rw [norm_sub_rev (Δ y) (Γ ℓ)]
    linarith
  have hed : 2 * edist (Γ (BoundedFun.ofHolder hα0 f.2))
      (localRecoveryPoint sites α hα0 hα1 ε Γ y) ≤ 2 * egwce sites α hα0 ε Γ Δ := by
    have hofReal := ENNReal.ofReal_le_ofReal htri
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← dist_eq_norm, ← edist_dist,
      ← dist_eq_norm, ← edist_dist, ← dist_eq_norm, ← edist_dist] at hofReal
    calc 2 * edist (Γ (BoundedFun.ofHolder hα0 f.2))
          (localRecoveryPoint sites α hα0 hα1 ε Γ y)
        ≤ edist (Γ u) (Δ y) + edist (Γ ℓ) (Δ y) := hofReal
      _ ≤ egwce sites α hα0 ε Γ Δ + egwce sites α hα0 ε Γ Δ := add_le_add hu_le hℓ_le
      _ = 2 * egwce sites α hα0 ε Γ Δ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp hed

/-- `localRecoveryPoint` is an optimal recovery operator in the abstract Golomb–Weinberger sense
`NumericalAnalysis.OptimalRecovery.IsOptimalRecovery` on the Hölder-noise model set. -/
theorem isOptimalRecovery_localRecoveryPoint {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X → Z) (hΓ : Monotone Γ) :
    let W : Set (BoundedFun X × (Fin M → ℝ)) :=
      { p | HolderWith 1 α (p.1 : X → ℝ) ∧ p.2 ∈ noiseBox ε }
    let I : BoundedFun X × (Fin M → ℝ) → (Fin M → ℝ) := fun p ↦ evalAt sites p.1 + p.2
    let S : BoundedFun X × (Fin M → ℝ) → Z := fun p ↦ Γ p.1
    NumericalAnalysis.OptimalRecovery.IsOptimalRecovery S I W
      (localRecoveryPoint sites α hα0 hα1 ε Γ) := by
  intro W I S
  rw [NumericalAnalysis.OptimalRecovery.isOptimalRecovery_iff_le,
    NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_def]
  refine le_iInf fun Δ ↦ ?_
  rw [← egwce_eq_recoveryError sites α hα0 ε Γ (localRecoveryPoint sites α hα0 hα1 ε Γ),
    ← egwce_eq_recoveryError sites α hα0 ε Γ Δ]
  exact egwce_localRecoveryPoint_le sites hα0 hα1 ε Γ hΓ Δ

end GlobalOptimalityOfLocal

section LinearQOI

/-- Literal (non-tie-broken) Voronoi cell `V_{ε,m} = {x ∈ X | ∀ n, ε_m + dist(x, x^{(m)})^α ≤
ε_n + dist(x, x^{(n)})^α}` from `OR_Max_final.tex` (line 870), which can overlap on ties. -/
@[expose] def nonStrictVoronoiCell {X : Type*} [MetricSpace X] {M : ℕ} (sites : Fin M → X)
    (α : ℝ≥0) (ε : Fin M → ℝ≥0) (m : Fin M) : Set X :=
  { x | ∀ n : Fin M, (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) ≤
          (ε n : ℝ) + dist x (sites n) ^ (α : ℝ) }

@[simp]
theorem mem_nonStrictVoronoiCell_iff {X : Type*} [MetricSpace X] {M : ℕ} {sites : Fin M → X}
    {α : ℝ≥0} {ε : Fin M → ℝ≥0} {m : Fin M} {x : X} :
    x ∈ nonStrictVoronoiCell sites α ε m ↔
      ∀ n : Fin M, (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) ≤
        (ε n : ℝ) + dist x (sites n) ^ (α : ℝ) := Iff.rfl

/-- Tie-broken Voronoi cell `Ṽ_{ε,m} ⊆ V_{ε,m}` consisting of points `x ∈ X` where `m` is the
smallest index minimizing `ε_m + dist(x, x^{(m)})^α`. -/
@[expose] def voronoiCell {X : Type*} [MetricSpace X] {M : ℕ} (sites : Fin M → X) (α : ℝ≥0)
    (ε : Fin M → ℝ≥0) (m : Fin M) : Set X :=
  { x | (∀ n < m, (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) <
          (ε n : ℝ) + dist x (sites n) ^ (α : ℝ)) ∧
        (∀ n > m, (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) ≤
          (ε n : ℝ) + dist x (sites n) ^ (α : ℝ)) }

@[simp]
theorem mem_voronoiCell_iff {X : Type*} [MetricSpace X] {M : ℕ} {sites : Fin M → X}
    {α : ℝ≥0} {ε : Fin M → ℝ≥0} {m : Fin M} {x : X} :
    x ∈ voronoiCell sites α ε m ↔
      (∀ n < m, (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) <
        (ε n : ℝ) + dist x (sites n) ^ (α : ℝ)) ∧
      (∀ n > m, (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) ≤
        (ε n : ℝ) + dist x (sites n) ^ (α : ℝ)) := Iff.rfl

theorem voronoiCell_le {X : Type*} [MetricSpace X] {M : ℕ} {sites : Fin M → X}
    {α : ℝ≥0} {ε : Fin M → ℝ≥0} {m : Fin M} {x : X} (hx : x ∈ voronoiCell sites α ε m)
    (n : Fin M) :
    (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) ≤ (ε n : ℝ) + dist x (sites n) ^ (α : ℝ) := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact le_of_lt (hx.1 n hlt)
  · exact le_rfl
  · exact hx.2 n hgt

theorem voronoiCell_subset_nonStrictVoronoiCell {X : Type*} [MetricSpace X] {M : ℕ}
    (sites : Fin M → X) (α : ℝ≥0) (ε : Fin M → ℝ≥0) (m : Fin M) :
    voronoiCell sites α ε m ⊆ nonStrictVoronoiCell sites α ε m :=
  fun _ hx n ↦ voronoiCell_le hx n

theorem voronoiCell_pairwise_disjoint {X : Type*} [MetricSpace X] {M : ℕ}
    {sites : Fin M → X} {α : ℝ≥0} {ε : Fin M → ℝ≥0} {m₁ m₂ : Fin M} {x : X}
    (hx₁ : x ∈ voronoiCell sites α ε m₁) (hx₂ : x ∈ voronoiCell sites α ε m₂) :
    m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have h1 := hx₁.2 m₂ hlt; have h2 := hx₂.1 m₁ hlt; linarith
  · rfl
  · have h1 := hx₁.1 m₂ hgt; have h2 := hx₂.2 m₁ hgt; linarith

theorem exists_mem_voronoiCell {X : Type*} [MetricSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) (α : ℝ≥0) (ε : Fin M → ℝ≥0) (x : X) :
    ∃ m : Fin M, x ∈ voronoiCell sites α ε m := by
  let φ : Fin M → ℝ := fun n ↦ (ε n : ℝ) + dist x (sites n) ^ (α : ℝ)
  let S : Finset (Fin M) := Finset.univ.filter (fun m ↦ ∀ n : Fin M, φ m ≤ φ n)
  have hS : S.Nonempty := by
    obtain ⟨m₀, _, hm₀⟩ := Finset.exists_min_image Finset.univ φ Finset.univ_nonempty
    exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, fun n ↦ hm₀ n (Finset.mem_univ n)⟩⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · intro n hn; by_contra! hle
    have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hn_mem : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ n, fun k ↦ hle.trans (hm_mem.2 k)⟩
    exact not_lt.mpr (Finset.min'_le S n hn_mem) hn
  · intro n _; exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2 n

theorem eq_zeroDataUpperFun_of_mem_voronoiCell {X : Type*} [MetricSpace X] {M : ℕ} [NeZero M]
    {sites : Fin M → X} {α : ℝ≥0} {ε : Fin M → ℝ≥0} {m : Fin M} {x : X}
    (hx : x ∈ voronoiCell sites α ε m) :
    (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) = zeroDataUpperFun sites α ε x := by
  rw [zeroDataUpperFun_def]
  exact le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun n _ ↦ voronoiCell_le hx n)
    (Finset.inf'_le (fun n ↦ (ε n : ℝ) + dist x (sites n) ^ (α : ℝ)) (Finset.mem_univ m))

/-- The globally optimal linear recovery operator
`Δ^glo : y ∈ ℝ^M ↦ ∑_{m=1}^M y_m 𝟙_{Ṽ_{ε,m}} ∈ B(X)` (Theorem 3). -/
@[expose] noncomputable def linearGlobalRecovery {X : Type*} [MetricSpace X] {M : ℕ}
    (sites : Fin M → X) (α : ℝ≥0) (ε : Fin M → ℝ≥0) :
    (Fin M → ℝ) →ₗ[ℝ] BoundedFun X where
  toFun y := ∑ m : Fin M, y m • BoundedFun.indicator (voronoiCell sites α ε m)
  map_add' y z := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem linearGlobalRecovery_apply {X : Type*} [MetricSpace X] {M : ℕ}
    (sites : Fin M → X) (α : ℝ≥0) (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (x : X) :
    linearGlobalRecovery sites α ε y x =
      ∑ m : Fin M, y m * (voronoiCell sites α ε m).indicator 1 x := by
  change (∑ m : Fin M, y m • BoundedFun.indicator (voronoiCell sites α ε m)) x = _
  rw [lp.coeFn_sum, Finset.sum_apply]; simp [smul_eq_mul]

theorem linearGlobalRecovery_apply_of_mem_voronoiCell {X : Type*} [MetricSpace X] {M : ℕ}
    (sites : Fin M → X) (α : ℝ≥0) (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) {m : Fin M} {x : X}
    (hx : x ∈ voronoiCell sites α ε m) :
    linearGlobalRecovery sites α ε y x = y m := by
  rw [linearGlobalRecovery_apply, Finset.sum_eq_single m]
  · simp [hx]
  · intro k _ hkm
    have hnot : x ∉ voronoiCell sites α ε k := fun hxk ↦ hkm (voronoiCell_pairwise_disjoint hxk hx)
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma norm_zeroDataUpper_le_egwce {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (Δ : (Fin M → ℝ) → Z) :
    ENNReal.ofReal ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ ≤
      egwce sites α hα0 ε Γ Δ := by
  let u₀ := zeroDataUpperBoundedFun sites hα0 hα1 ε
  have heu : -evalAt sites (zeroDataUpperFun sites α ε) ∈ noiseBox ε := fun m ↦ by
    simpa using zeroDataUpperFun_consistent sites hα0 ε m
  have h1 : ENNReal.ofReal ‖Γ u₀ - Δ 0‖ ≤ egwce sites α hα0 ε Γ Δ := by
    have hmem := ofReal_le_egwce_of_mem sites α hα0 ε Γ Δ
      (zeroDataUpperFun_holderWith sites hα1 ε) heu
    rwa [add_neg_cancel] at hmem
  let l₀ := lowerBoundedFun sites hα0 hα1 ε 0
  have hl_eq : l₀ = -u₀ := by
    ext x; exact congrFun (lowerBoundFun_zero_eq_neg_zeroDataUpperFun sites α ε) x
  have hel : -evalAt sites (lowerBoundFun sites α ε 0) ∈ noiseBox ε := fun m ↦ by
    simpa using lowerBoundFun_consistent (y := 0) hα0
      (HolderWith.zero (C := 1) (r := α)) (fun _ ↦ by simp) m
  have h2 : ENNReal.ofReal ‖-Γ u₀ - Δ 0‖ ≤ egwce sites α hα0 ε Γ Δ := by
    have hmem := ofReal_le_egwce_of_mem sites α hα0 ε Γ Δ
      (lowerBoundFun_holderWith sites hα1 ε 0) hel
    change ENNReal.ofReal ‖Γ l₀ - Δ (evalAt sites (lowerBoundFun sites α ε 0) +
      (-evalAt sites (lowerBoundFun sites α ε 0)))‖ ≤ egwce sites α hα0 ε Γ Δ at hmem
    rwa [add_neg_cancel, hl_eq, map_neg] at hmem
  have htri : 2 * ‖Γ u₀‖ ≤ ‖Γ u₀ - Δ 0‖ + ‖-Γ u₀ - Δ 0‖ := by
    have hnorm : ‖(2 : ℝ) • Γ u₀‖ ≤ ‖Γ u₀ - Δ 0‖ + ‖-Γ u₀ - Δ 0‖ := by
      calc ‖(2 : ℝ) • Γ u₀‖ = ‖(Γ u₀ - Δ 0) - (-Γ u₀ - Δ 0)‖ := by rw [two_smul]; congr 1; abel
        _ ≤ ‖Γ u₀ - Δ 0‖ + ‖-Γ u₀ - Δ 0‖ := norm_sub_le _ _
    rwa [norm_smul, Real.norm_ofNat] at hnorm
  have hed : 2 * ENNReal.ofReal ‖Γ u₀‖ ≤ 2 * egwce sites α hα0 ε Γ Δ := by
    have hofReal := ENNReal.ofReal_le_ofReal htri
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hofReal
    calc 2 * ENNReal.ofReal ‖Γ u₀‖
        ≤ ENNReal.ofReal ‖Γ u₀ - Δ 0‖ + ENNReal.ofReal ‖-Γ u₀ - Δ 0‖ := hofReal
      _ ≤ egwce sites α hα0 ε Γ Δ + egwce sites α hα0 ε Γ Δ := add_le_add h1 h2
      _ = 2 * egwce sites α hα0 ε Γ Δ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp hed

private lemma linearGlobalRecovery_pointwise_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (hΓ : Monotone Γ)
    (f : X → ℝ) (hf : HolderWith 1 α f) (e : Fin M → ℝ) (he : e ∈ noiseBox ε) :
    ‖Γ (BoundedFun.ofHolder hα0 hf) -
      Γ (linearGlobalRecovery sites α ε (evalAt sites f + e))‖ ≤
      ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ := by
  let u₀ := zeroDataUpperBoundedFun sites hα0 hα1 ε
  let fb := BoundedFun.ofHolder hα0 hf
  let g := linearGlobalRecovery sites α ε (evalAt sites f + e)
  have hpt : ∀ x : X, |fb x - g x| ≤ u₀ x := by
    intro x
    obtain ⟨m, hm⟩ := exists_mem_voronoiCell sites α ε x
    have hgm : g x = f (sites m) + e m :=
      linearGlobalRecovery_apply_of_mem_voronoiCell sites α ε (evalAt sites f + e) hm
    have hlip : |f x - f (sites m)| ≤ dist x (sites m) ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hf.dist_le x (sites m)
    have hum : (ε m : ℝ) + dist x (sites m) ^ (α : ℝ) = u₀ x := by
      rw [zeroDataUpperBoundedFun_apply]; exact eq_zeroDataUpperFun_of_mem_voronoiCell hm
    change |f x - g x| ≤ u₀ x
    rw [hgm, show f x - (f (sites m) + e m) = (f x - f (sites m)) - e m from by ring]
    calc |(f x - f (sites m)) - e m| ≤ |f x - f (sites m)| + |e m| := abs_sub _ _
      _ ≤ dist x (sites m) ^ (α : ℝ) + ε m := add_le_add hlip (he m)
      _ = u₀ x := by linarith
  have hΓ1 : Γ fb - Γ g ≤ Γ u₀ := by rw [← map_sub]; exact hΓ fun x ↦ (abs_le.mp (hpt x)).2
  have hΓ2 : -Γ u₀ ≤ Γ fb - Γ g := by
    rw [← map_neg, ← map_sub]; exact hΓ fun x ↦ (abs_le.mp (hpt x)).1
  exact HasSolidNorm.solid ((sup_le hΓ1 (neg_le.mp hΓ2)).trans (le_abs_self (Γ u₀)))

theorem bddAbove_gwceSet_linearGlobalRecovery {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (hΓ : Monotone Γ) :
    BddAbove (gwceSet sites α hα0 ε Γ (Γ.comp (linearGlobalRecovery sites α ε))) :=
  ⟨‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖, fun _ ⟨f, hf, e, he, h⟩ ↦
    h ▸ linearGlobalRecovery_pointwise_le sites hα0 hα1 ε Γ hΓ f hf e he⟩

/-- Global optimality of `Γ ∘ Δ^glo` for a monotone linear quantity of interest
`Γ : B(X) → Z` (Theorem 3, `OR_Max_final.tex`, lines 877–893). -/
theorem thmLinearQ {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (hΓ : Monotone Γ) :
    (∀ Δ : (Fin M → ℝ) → Z, BddAbove (gwceSet sites α hα0 ε Γ Δ) →
      ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ ≤ gwce sites α hα0 ε Γ Δ) ∧
    gwce sites α hα0 ε Γ (Γ.comp (linearGlobalRecovery sites α ε)) =
      ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ := by
  have hlower : ∀ Δ : (Fin M → ℝ) → Z, BddAbove (gwceSet sites α hα0 ε Γ Δ) →
      ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ ≤ gwce sites α hα0 ε Γ Δ := by
    intro Δ hbdd
    have hed := norm_zeroDataUpper_le_egwce sites hα0 hα1 ε Γ Δ
    rw [← ofReal_gwce_eq_egwce hbdd] at hed
    have hnonneg : 0 ≤ gwce sites α hα0 ε Γ Δ := by
      obtain ⟨_, ⟨f, hf, e, he, rfl⟩⟩ := gwceSet_nonempty sites α hα0 ε Γ Δ
      exact (norm_nonneg _).trans (le_csSup hbdd ⟨f, hf, e, he, rfl⟩)
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hed
  have hupper : gwce sites α hα0 ε Γ (Γ.comp (linearGlobalRecovery sites α ε)) ≤
      ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ :=
    gwce_le_of_forall sites α hα0 ε Γ _
      (linearGlobalRecovery_pointwise_le sites hα0 hα1 ε Γ hΓ)
  exact ⟨hlower, le_antisymm hupper
    (hlower _ (bddAbove_gwceSet_linearGlobalRecovery sites hα0 hα1 ε Γ hΓ))⟩

/-- Infimum formulation of `thmLinearQ` over bounded-error recovery maps. -/
theorem thmLinearQ_sInf {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (hΓ : Monotone Γ) :
    sInf { r : ℝ | ∃ Δ : (Fin M → ℝ) → Z,
      BddAbove (gwceSet sites α hα0 ε Γ Δ) ∧ gwce sites α hα0 ε Γ Δ = r } =
      ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ := by
  obtain ⟨hlower, heq⟩ := thmLinearQ sites hα0 hα1 ε Γ hΓ
  have hmem : ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ ∈
      { r : ℝ | ∃ Δ : (Fin M → ℝ) → Z,
        BddAbove (gwceSet sites α hα0 ε Γ Δ) ∧ gwce sites α hα0 ε Γ Δ = r } :=
    ⟨Γ.comp (linearGlobalRecovery sites α ε),
      bddAbove_gwceSet_linearGlobalRecovery sites hα0 hα1 ε Γ hΓ, heq⟩
  exact le_antisymm
    (csInf_le ⟨_, fun _ ⟨Δ, hbdd, h⟩ ↦ h ▸ hlower Δ hbdd⟩ hmem)
    (le_csInf ⟨_, hmem⟩ fun _ ⟨Δ, hbdd, h⟩ ↦ h ▸ hlower Δ hbdd)

/-- Unconditional extended-real infimum formulation of `thmLinearQ` without `BddAbove`
assumptions. -/
theorem thmLinearQ_iInf {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (hΓ : Monotone Γ) :
    (⨅ Δ : (Fin M → ℝ) → Z, egwce sites α hα0 ε Γ Δ) =
      ENNReal.ofReal ‖Γ (zeroDataUpperBoundedFun sites hα0 hα1 ε)‖ := by
  refine le_antisymm ?_ (le_iInf fun Δ ↦ norm_zeroDataUpper_le_egwce sites hα0 hα1 ε Γ Δ)
  refine (iInf_le (fun Δ ↦ egwce sites α hα0 ε Γ Δ)
    (Γ.comp (linearGlobalRecovery sites α ε))).trans_eq ?_
  rw [← ofReal_gwce_eq_egwce (bddAbove_gwceSet_linearGlobalRecovery sites hα0 hα1 ε Γ hΓ),
    (thmLinearQ sites hα0 hα1 ε Γ hΓ).2]

/-- Specialization of `thmLinearQ` to full function recovery `Γ = LinearMap.id`. -/
theorem thmLinearQ_id {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) :
    (∀ Δ : (Fin M → ℝ) → BoundedFun X,
      BddAbove (gwceSet sites α hα0 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) Δ) →
      ‖zeroDataUpperBoundedFun sites hα0 hα1 ε‖ ≤
        gwce sites α hα0 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) Δ) ∧
    gwce sites α hα0 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X)
        (linearGlobalRecovery sites α ε) =
      ‖zeroDataUpperBoundedFun sites hα0 hα1 ε‖ :=
  thmLinearQ sites hα0 hα1 ε LinearMap.id monotone_id

/-- Counterexample showing why tie-breaking in `voronoiCell` is necessary for Theorem 3:
on `X = [-1, 1]` with `M = 2`, `sites = ![-1/2, 1/2]`, `α = 1`, `ε = 0`, `f = 1`, and
`Γ(g) = g(0)`, summing over non-strict Voronoi cells `V_{0,m}` yields `2` at `x = 0` (error `1`),
violating the optimal error bound `‖Γ(u_{0,0})‖ = 1/2` (`README.md`, `## Formalization Notes`). -/
theorem voronoiCell_overlap_counterexample :
    let X := Set.Icc (-1 : ℝ) 1
    let sites : Fin 2 → X :=
      ![⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
        ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩]
    let Γ : BoundedFun X →ₗ[ℝ] ℝ :=
      { toFun := fun g ↦ g ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let f : X → ℝ := fun _ ↦ 1
    let hf : HolderWith 1 (1 : ℝ≥0) f := fun _ _ ↦ by dsimp only [f]; simp
    let ΔOverlap : (Fin 2 → ℝ) → BoundedFun X :=
      fun y ↦ ∑ m : Fin 2, y m • BoundedFun.indicator (nonStrictVoronoiCell sites 1 0 m)
    ‖Γ (fillBoundedFun sites zero_lt_one le_rfl)‖ = 1 / 2 ∧
    |Γ (BoundedFun.ofHolder zero_lt_one hf) - Γ (ΔOverlap (evalAt sites f))| = 1 := by
  intro X sites Γ f hf ΔOverlap
  let x₀ : X := ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hd0 : dist x₀ (sites 0) = 1 / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, sites]
  have hd1 : dist x₀ (sites 1) = 1 / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, sites]
  have hu₀ : zeroDataUpperFun sites 1 0 x₀ = 1 / 2 := by
    rw [zeroDataUpperFun_def]
    refine le_antisymm
      ((Finset.inf'_le (fun m : Fin 2 ↦ ((0 : Fin 2 → ℝ≥0) m : ℝ) +
        dist x₀ (sites m) ^ ((1 : ℝ≥0) : ℝ)) (Finset.mem_univ 0)).trans (by simp [hd0]))
      (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ by fin_cases m <;> simp [hd0, hd1])
  have hmem0 : x₀ ∈ nonStrictVoronoiCell sites 1 0 0 := fun n ↦ by fin_cases n <;> simp [hd0, hd1]
  have hmem1 : x₀ ∈ nonStrictVoronoiCell sites 1 0 1 := fun n ↦ by fin_cases n <;> simp [hd0, hd1]
  have hΔ : Γ (ΔOverlap (evalAt sites f)) = 2 := by
    change ΔOverlap (evalAt sites f) x₀ = 2
    dsimp only [ΔOverlap]
    rw [lp.coeFn_sum, Finset.sum_apply, Fin.sum_univ_two]; simp [f, hmem0, hmem1]; norm_num
  refine ⟨by rw [show Γ (fillBoundedFun sites zero_lt_one le_rfl) = 1 / 2 from hu₀,
    Real.norm_of_nonneg (by norm_num)], ?_⟩
  rw [show Γ (BoundedFun.ofHolder zero_lt_one hf) = 1 from rfl, hΔ]; norm_num

private lemma lowerBoundFun_const_noise {X : Type*} [MetricSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) (α : ℝ≥0) (ε₀ : ℝ≥0) (y : Fin M → ℝ) (x : X) :
    lowerBoundFun sites α (fun _ ↦ ε₀) y x = lowerBoundFun sites α 0 y x - (ε₀ : ℝ) := by
  have h1 : lowerBoundFun sites α (fun _ ↦ ε₀) y x + (ε₀ : ℝ) ≤
      lowerBoundFun sites α 0 y x := by
    rw [← le_sub_iff_add_le]
    refine lowerBoundFun_le sites α (fun _ ↦ ε₀) y x fun m ↦ ?_
    have hm := le_lowerBoundFun sites α 0 y x m
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hm ⊢; linarith
  have h2 : lowerBoundFun sites α 0 y x - (ε₀ : ℝ) ≤
      lowerBoundFun sites α (fun _ ↦ ε₀) y x := by
    rw [sub_le_iff_le_add]
    refine lowerBoundFun_le sites α 0 y x fun m ↦ ?_
    have hm := le_lowerBoundFun sites α (fun _ ↦ ε₀) y x m
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hm ⊢; linarith
  exact le_antisymm (by linarith) h2

private lemma upperBoundFun_const_noise {X : Type*} [MetricSpace X] {M : ℕ} [NeZero M]
    (sites : Fin M → X) (α : ℝ≥0) (ε₀ : ℝ≥0) (y : Fin M → ℝ) (x : X) :
    upperBoundFun sites α (fun _ ↦ ε₀) y x = upperBoundFun sites α 0 y x + (ε₀ : ℝ) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_upperBoundFun sites α 0 y x fun m ↦ ?_
    have hm := upperBoundFun_le sites α (fun _ ↦ ε₀) y x m
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]; linarith
  · refine le_upperBoundFun sites α (fun _ ↦ ε₀) y x fun m ↦ ?_
    have hm := upperBoundFun_le sites α 0 y x m
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero] at hm ⊢; linarith

/-- Under uniform noise bounds `ε_m = ε₀`, the locally optimal recovery map `Γ ∘ Δ^loc` for any
linear quantity of interest `Γ` is independent of `ε₀` (`OR_Max_final.tex`, line 951). -/
theorem localRecoveryPoint_const_noise_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε₀ : ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (y : Fin M → ℝ) :
    localRecoveryPoint sites α hα0 hα1 (fun _ ↦ ε₀) Γ y =
      localRecoveryPoint sites α hα0 hα1 0 Γ y := by
  have hsum : lowerBoundedFun sites hα0 hα1 (fun _ ↦ ε₀) y +
      upperBoundedFun sites hα0 hα1 (fun _ ↦ ε₀) y =
      lowerBoundedFun sites hα0 hα1 0 y + upperBoundedFun sites hα0 hα1 0 y := by
    ext x
    simp only [lp.coeFn_add, Pi.add_apply, lowerBoundedFun_apply, upperBoundedFun_apply,
      lowerBoundFun_const_noise, upperBoundFun_const_noise]
    ring
  rw [localRecoveryPoint_def, localRecoveryPoint_def, ← map_add, ← map_add, hsum]

/-- Under uniform noise bounds `ε_m = ε₀`, the tie-broken Voronoi cells `Ṽ_{ε,m}` are
independent of `ε₀` (`OR_Max_final.tex`, line 951). -/
theorem voronoiCell_const_noise_eq {X : Type*} [MetricSpace X] {M : ℕ}
    (sites : Fin M → X) (α : ℝ≥0) (ε₀ : ℝ≥0) (m : Fin M) :
    voronoiCell sites α (fun _ ↦ ε₀) m = voronoiCell sites α 0 m := by
  ext x
  simp only [mem_voronoiCell_iff, Pi.zero_apply, NNReal.coe_zero, zero_add,
    add_lt_add_iff_left, add_le_add_iff_left]

private lemma localRecoveryPoint_id_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (z : X) :
    ⇑(localRecoveryPoint sites α hα0 hα1 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) y) z =
      (lowerBoundFun sites α ε y z + upperBoundFun sites α ε y z) / 2 := by
  change ((1 / 2 : ℝ) •
    (lowerBoundedFun sites hα0 hα1 ε y + upperBoundedFun sites hα0 hα1 ε y)) z = _
  rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    lowerBoundedFun_apply, upperBoundedFun_apply]
  ring

/-- Model consistency of `Δ^loc(y) = (ℓ_{y,ε} + u_{y,ε}) / 2`: for `α ∈ (0, 1]`,
`Δ^loc(y) ∈ H_α` (`OR_Max_final.tex`, line 952). -/
theorem localRecoveryPoint_id_holderWith {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) :
    HolderWith 1 α
      ⇑(localRecoveryPoint sites α hα0 hα1 ε
        (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) y) := by
  intro x x'
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x x') α.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hℓ := (lowerBoundFun_holderWith sites hα1 ε y).dist_le x x'
  have hu := (upperBoundFun_holderWith sites hα1 ε y).dist_le x x'
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hℓ hu
  rw [localRecoveryPoint_id_apply, localRecoveryPoint_id_apply,
    show (lowerBoundFun sites α ε y x + upperBoundFun sites α ε y x) / 2 -
      (lowerBoundFun sites α ε y x' + upperBoundFun sites α ε y x') / 2 =
      ((lowerBoundFun sites α ε y x - lowerBoundFun sites α ε y x') +
        (upperBoundFun sites α ε y x - upperBoundFun sites α ε y x')) / 2 from by ring,
    abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  calc |(lowerBoundFun sites α ε y x - lowerBoundFun sites α ε y x') +
        (upperBoundFun sites α ε y x - upperBoundFun sites α ε y x')| / 2
      ≤ (|lowerBoundFun sites α ε y x - lowerBoundFun sites α ε y x'| +
          |upperBoundFun sites α ε y x - upperBoundFun sites α ε y x'|) / 2 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (dist x x' ^ (α : ℝ) + dist x x' ^ (α : ℝ)) / 2 := by gcongr
    _ = dist x x' ^ (α : ℝ) := by ring

/-- Data consistency of `Δ^loc(y) = (ℓ_{y,ε} + u_{y,ε}) / 2` whenever `y` is generated by a
consistent `f₀ ∈ H_α` (`OR_Max_final.tex`, line 952). -/
theorem localRecoveryPoint_id_consistent {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) :
    IsDataConsistent sites ε y
      ⇑(localRecoveryPoint sites α hα0 hα1 ε
        (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) y) := by
  obtain ⟨f₀, hf₀, hcons₀⟩ := hfeas
  have hℓ := lowerBoundFun_consistent hα0 hf₀ hcons₀
  have hu := upperBoundFun_consistent hα0 hf₀ hcons₀
  rw [isDataConsistent_iff] at hℓ hu ⊢
  intro m; rw [localRecoveryPoint_id_apply, abs_le]
  have hℓm := abs_le.mp (hℓ m); have hum := abs_le.mp (hu m)
  refine ⟨?_, ?_⟩ <;> linarith

/-- Counterexample showing that `Δ^glo(y) = ∑_m y_m 𝟙_{Ṽ_{ε,m}}` is discontinuous (hence not
Hölder) even for feasible noiseless Lipschitz data: on `X = [-1, 1]` with `M = 2`,
`sites = ![-1/2, 1/2]`, `ε = 0`, and `y = ![0, 1]`, `Δ^glo(y)(0) = 0` whereas `Δ^glo(y)(x) = 1`
for all `x > 0` (`OR_Max_final.tex`, line 953). -/
theorem linearGlobalRecovery_not_continuous_example :
    let X := Set.Icc (-1 : ℝ) 1
    let sites : Fin 2 → X :=
      ![⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
        ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩]
    let y : Fin 2 → ℝ := ![0, 1]
    (∃ f₀ : X → ℝ, HolderWith 1 (1 : ℝ≥0) f₀ ∧ IsDataConsistent sites 0 y f₀) ∧
      ¬ Continuous (linearGlobalRecovery sites 1 0 y : X → ℝ) ∧
      ∀ C β : ℝ≥0, 0 < β → ¬ HolderWith C β (linearGlobalRecovery sites 1 0 y : X → ℝ) := by
  intro X sites y
  have hfeas : ∃ f₀ : X → ℝ, HolderWith 1 (1 : ℝ≥0) f₀ ∧ IsDataConsistent sites 0 y f₀ := by
    refine ⟨fun x ↦ (x : ℝ) + 1 / 2, fun x x' ↦ ?_, fun m ↦ ?_⟩
    · simp only [ENNReal.coe_one, one_mul, edist_dist, Subtype.dist_eq, Real.dist_eq,
        NNReal.coe_one, ENNReal.rpow_one]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (congrArg abs (by ring)))
    · fin_cases m <;> (simp [sites, y]; norm_num)
  have hnotCont : ¬ Continuous (linearGlobalRecovery sites 1 0 y : X → ℝ) := by
    intro hg
    let x₀ : X := ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    have hx₀_mem : x₀ ∈ voronoiCell sites 1 0 0 := by
      rw [mem_voronoiCell_iff]
      refine ⟨fun n hn ↦ absurd hn (Fin.not_lt_zero n), fun n hn ↦ ?_⟩
      fin_cases n
      · exact absurd hn (lt_irrefl _)
      · simp [sites, x₀, Subtype.dist_eq, Real.dist_eq]; norm_num
    have hg0 : (linearGlobalRecovery sites 1 0 y : X → ℝ) x₀ = 0 :=
      linearGlobalRecovery_apply_of_mem_voronoiCell sites 1 0 y hx₀_mem
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hg x₀ (1 / 2) (by norm_num)
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let x₁ : X := ⟨t, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
    have hx₁_mem : x₁ ∈ voronoiCell sites 1 0 1 := by
      rw [mem_voronoiCell_iff]
      refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · fin_cases n
        · change (0 : ℝ) + dist x₁ (sites 1) ^ (1 : ℝ) < (0 : ℝ) + dist x₁ (sites 0) ^ (1 : ℝ)
          simp only [zero_add, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, sites, x₁,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
        · exact absurd hn (lt_irrefl _)
      · fin_cases n
        · exact absurd (Fin.lt_def.mp hn) (by decide)
        · exact absurd hn (lt_irrefl _)
    have hg1 : (linearGlobalRecovery sites 1 0 y : X → ℝ) x₁ = 1 :=
      linearGlobalRecovery_apply_of_mem_voronoiCell sites 1 0 y hx₁_mem
    have hdist_x : dist x₁ x₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]; change |t - 0| < δ
      rw [sub_zero, abs_of_pos ht_pos]; exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hdist_g := hδ x₁ hdist_x
    rw [hg1, hg0, Real.dist_eq] at hdist_g; norm_num at hdist_g
  exact ⟨hfeas, hnotCont, fun C β hβ hH ↦ hnotCont (hH.continuous hβ)⟩

end LinearQOI

section JointNonDegeneracyWitnesses

private lemma icc_half_third_ne :
    (⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (-1 : ℝ) 1) ≠
      ⟨1 / 3, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ := fun h ↦ by
  have hval := congrArg Subtype.val h; norm_num at hval

/-- Non-degenerate joint-hypothesis witness inhabiting `thmLinearQ` on `X = Set.Icc (-1 : ℝ) 1`
with `M = 2` distinct sites `![-1/2, 1/3]`, `α = 1/2`, `ε = ![1/4, 1/8]`, `Z = BoundedFun X`,
and `Γ = LinearMap.id`. -/
theorem thmLinearQ_witness :
    let X := Set.Icc (-1 : ℝ) 1
    let sites : Fin 2 → X :=
      ![⟨-1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩,
        ⟨1 / 3, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩]
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let ε : Fin 2 → ℝ≥0 := ![⟨1 / 4, by norm_num⟩, ⟨1 / 8, by norm_num⟩]
    ∃ (hα0 : 0 < α) (hα1 : α ≤ 1), sites 0 ≠ sites 1 ∧
      Monotone (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) ∧
      (∀ Δ : (Fin 2 → ℝ) → BoundedFun X,
        BddAbove (gwceSet sites α hα0 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) Δ) →
        ‖zeroDataUpperBoundedFun sites hα0 hα1 ε‖ ≤
          gwce sites α hα0 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X) Δ) ∧
      gwce sites α hα0 ε (LinearMap.id : BoundedFun X →ₗ[ℝ] BoundedFun X)
          (linearGlobalRecovery sites α ε) =
        ‖zeroDataUpperBoundedFun sites hα0 hα1 ε‖ := by
  intro X sites α ε
  have hα0 : 0 < α := Subtype.mk_lt_mk.mpr (by norm_num)
  have hα1 : α ≤ 1 := Subtype.mk_le_mk.mpr (by norm_num)
  obtain ⟨hlo, heq⟩ := thmLinearQ_id sites hα0 hα1 ε
  exact ⟨hα0, hα1, icc_half_third_ne, monotone_id, hlo, heq⟩

end JointNonDegeneracyWitnesses

end Papers.arxiv_2509_25209
