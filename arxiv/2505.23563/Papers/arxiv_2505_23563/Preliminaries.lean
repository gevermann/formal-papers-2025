module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Nesterov, "On the Gromov-Hausdorff
   distance between the cloud of bounded metric spaces and a cloud with nontrivial stabilizer",
   arXiv:2505.23563, https://arxiv.org/abs/2505.23563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.StabilizerCenter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Preliminaries, Stabilizer Examples, and Cloud Cardinality

This module formalizes Sections 2 and 3 of B. A. Nesterov's paper under standard Lean axioms:
scaling compatibility for clouds, stabilizer computations for the lacunary exponential sequence
$X_q = \{q^{\phi(n)} : n \in \mathbb{N}\}$ and the geometric progression
$X_p = \{p^n : n \in \mathbb{Z}\}$, cloud centers and bounded-cloud homothety and ultrametric
properties, Levy's cardinal upper bound and proper-class size of all clouds, cardinality equality
and bijections between arbitrary clouds, nonemptiness of cloud correspondences, and the cloud
Gromov–Hausdorff distance formula.

## Main declarations

- `Papers.arxiv_2505_23563.remOneCloud`, `Papers.arxiv_2505_23563.remOneCloud_ghCloudRel`:
  rescaling preserves finite Gromov–Hausdorff distance and cloud membership.
- `Papers.arxiv_2505_23563.expGapSet`, `Papers.arxiv_2505_23563.stabilizer_expGapSet`:
  triviality of the stabilizer of $X_q = \{q^{\phi(n)} : n \in \mathbb{N}\}$ when $q > 1$ and
  $\phi(n + 1) - \phi(n) \to +\infty$.
- `Papers.arxiv_2505_23563.geomZSet`, `Papers.arxiv_2505_23563.stabilizer_geomZSet`,
  `Papers.arxiv_2505_23563.stabilizer_geomZSet_of_prime`: exact stabilizer
  $\{p^n : n \in \mathbb{Z}\}$ for $X_p = \{p^n : n \in \mathbb{Z}\}$ ($p > 1$, and prime $p$).
- `Papers.arxiv_2505_23563.centerLemma`,
  `Papers.arxiv_2505_23563.remBoundedHomothetyDist`,
  `Papers.arxiv_2505_23563.remUltraMetric`: cloud center existence/uniqueness, bounded-cloud
  homothety distance formula, and basepoint ultrametric inequality.
- `Papers.arxiv_2505_23563.bddAbove_of_small_cardinal`, `Papers.arxiv_2505_23563.colCardinal`,
  `Papers.arxiv_2505_23563.not_small_cardinal_univ`,
  `Papers.arxiv_2505_23563.exists_cloud_rep_cardinal_ge`,
  `Papers.arxiv_2505_23563.ghCloud_not_small`: Levy's boundedness lemma for small sets of
  cardinals, proper-class size of unbounded cardinals and all Gromov–Hausdorff clouds.
- `Papers.arxiv_2505_23563.cardinal_ghCloud_eq`,
  `Papers.arxiv_2505_23563.nonempty_equiv_ghCloud`,
  `Papers.arxiv_2505_23563.isCorrespondence_graph_equiv`,
  `Papers.arxiv_2505_23563.nonempty_isCorrespondence_ghCloud`,
  `Papers.arxiv_2505_23563.ghCloud_correspondenceEGHDist_eq`: equinumerosity of any cloud with
  `Cardinal.{u}`, existence of bijections and correspondences between arbitrary clouds, and the
  cloud Gromov–Hausdorff distance formula.

## Source correspondence

- `\label{defSootvet}`: `Metric.IsCorrespondence`, `Metric.edistortion`, `Metric.distortion`,
  `Metric.correspondenceEGHDist`, `Metric.GHRealization`, `Metric.realizationEGHDist`,
  `Metric.realizationEGHDist_eq_correspondenceEGHDist`, `Metric.GHZeroClass`, `Metric.ghCloudRel`,
  `Metric.GHCloud`, `Metric.ScaledMetric`
- `\label{remOneCloud}`: `Papers.arxiv_2505_23563.remOneCloud`,
  `Papers.arxiv_2505_23563.remOneCloud_ghCloudRel`
- Stabilizer examples ($\Delta_1$, $\mathbb{R}$, $X_q$, $X_p$):
  `Metric.GHCloud.stabilizer_ulift_punit`, `Metric.GHCloud.stabilizer_real`,
  `Papers.arxiv_2505_23563.expGapSet`, `Papers.arxiv_2505_23563.stabilizer_expGapSet`,
  `Papers.arxiv_2505_23563.geomZSet`, `Papers.arxiv_2505_23563.stabilizer_geomZSet`,
  `Papers.arxiv_2505_23563.stabilizer_geomZSet_of_prime`
- `\label{centerLemma}`: `Papers.arxiv_2505_23563.centerLemma`,
  `Metric.GHCloud.existsUnique_isCenter`, `Metric.GHCloud.center`
- Bounded-cloud homothety distance and `\label{remUltraMetric}`:
  `Papers.arxiv_2505_23563.remBoundedHomothetyDist`,
  `Papers.arxiv_2505_23563.remBoundedHomothetyDist_space`,
  `Papers.arxiv_2505_23563.remUltraMetric`,
  `Papers.arxiv_2505_23563.remUltraMetric_space`
- Section 3, Levy's lemma and `\label{colCardinal}`:
  `Papers.arxiv_2505_23563.bddAbove_of_small_cardinal`,
  `Papers.arxiv_2505_23563.colCardinal`,
  `Papers.arxiv_2505_23563.not_small_cardinal_univ`
- Section 3, proper-class size of clouds:
  `Papers.arxiv_2505_23563.exists_cloud_rep_cardinal_ge`,
  `Papers.arxiv_2505_23563.ghCloud_not_small`
- Section 3, bijections, correspondences, and cloud GH distance:
  `Papers.arxiv_2505_23563.cardinal_ghCloud_eq`,
  `Papers.arxiv_2505_23563.nonempty_equiv_ghCloud`,
  `Papers.arxiv_2505_23563.isCorrespondence_graph_equiv`,
  `Papers.arxiv_2505_23563.nonempty_isCorrespondence_ghCloud`,
  `Papers.arxiv_2505_23563.ghCloud_correspondenceEGHDist_eq`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Cardinal

universe u

namespace Papers.arxiv_2505_23563

/-! ### Section 2: Cloud Rescaling, Stabilizer Examples, Centers, and Bounded-Cloud Geometry -/

section ScalingAndExamples

/-- Rescaling two nonempty pseudometric spaces at finite Gromov–Hausdorff distance scales their
Gromov–Hausdorff distance by `r` and preserves finiteness of the distance. -/
theorem remOneCloud {X Y : Type*} [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y]
    [Nonempty Y] (hXY : Metric.correspondenceEGHDist X Y < ⊤) (r : ℝ≥0) :
    Metric.correspondenceEGHDist (Metric.ScaledMetric r X) (Metric.ScaledMetric r Y) =
        (r : ℝ≥0∞) * Metric.correspondenceEGHDist X Y ∧
      Metric.correspondenceEGHDist (Metric.ScaledMetric r X) (Metric.ScaledMetric r Y) < ⊤ := by
  have heq := Metric.correspondenceEGHDist_scaledMetric (X := X) (Y := Y) r
  exact ⟨heq, heq ▸ ENNReal.mul_lt_top ENNReal.coe_lt_top hXY⟩

/-- Rescaling by a positive factor preserves membership in the same Gromov–Hausdorff cloud
relation. -/
theorem remOneCloud_ghCloudRel {X Y : Metric.NonemptyMetricSpace.{u}}
    (hXY : Metric.ghCloudRel (Quotient.mk Metric.ghZeroSetoid.{u} X)
      (Quotient.mk Metric.ghZeroSetoid.{u} Y))
    (r : ℝ≥0ˣ) :
    Metric.ghCloudRel
      (Quotient.mk Metric.ghZeroSetoid.{u} ⟨Metric.ScaledMetric (r : ℝ≥0) X.Carrier⟩)
      (Quotient.mk Metric.ghZeroSetoid.{u} ⟨Metric.ScaledMetric (r : ℝ≥0) Y.Carrier⟩) := by
  rw [Metric.ghCloudRel_mk] at hXY ⊢
  exact (remOneCloud hXY (r : ℝ≥0)).2

/-- The lacunary exponential subspace $X_q = \{q^{\phi(n)} : n \in \mathbb{N}\} \subseteq
\mathbb{R}$. -/
def expGapSet (φ : ℕ → ℝ) (q : ℝ) : Set ℝ :=
  Set.range (fun n : ℕ ↦ q ^ (φ n))

/-- Equational unfolding of `expGapSet`. -/
theorem expGapSet_def (φ : ℕ → ℝ) (q : ℝ) :
    expGapSet φ q = Set.range (fun n : ℕ ↦ q ^ (φ n)) := rfl

@[simp, grind =]
theorem mem_expGapSet_iff {φ : ℕ → ℝ} {q x : ℝ} :
    x ∈ expGapSet φ q ↔ ∃ n : ℕ, q ^ (φ n) = x := Iff.rfl

instance instNonemptyExpGapSet (φ : ℕ → ℝ) (q : ℝ) : Nonempty (expGapSet φ q) :=
  ⟨⟨q ^ (φ 0), 0, rfl⟩⟩

private lemma exists_correspondence_edistortion_ne_top {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (h : Metric.correspondenceEGHDist X Y < ⊤) :
    ∃ R : Set (X × Y), Metric.IsCorrespondence R ∧ Metric.edistortion R ≠ ⊤ := by
  rw [Metric.correspondenceEGHDist_def] at h
  have hinf : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) < ⊤ := by
    by_contra! htop
    have hge : (⊤ : ℝ≥0∞) ≤
        (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) / 2 := by
      simpa only [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] using
        ENNReal.div_le_div_right htop 2
    exact hge.not_gt h
  obtain ⟨R, hR⟩ := iInf_lt_iff.mp hinf
  obtain ⟨hR_corr, hR_lt⟩ := iInf_lt_iff.mp hR
  exact ⟨R, hR_corr, hR_lt.ne⟩

private lemma abs_sub_mul_le_of_dist_sub {a b c d r σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hdist : abs (r * |b - d| - |a - c|) ≤ σ) :
    |a - r * b| ≤ σ + |c| + r * |d| := by
  have h1 : a - |c| ≤ |a - c| := by linarith [abs_sub_abs_le_abs_sub a c, abs_of_pos ha]
  have h2 : |a - c| ≤ a + |c| := by linarith [abs_sub a c, abs_of_pos ha]
  have h3 : r * b - r * |d| ≤ r * |b - d| := by
    have h3' : b - |d| ≤ |b - d| := by linarith [abs_sub_abs_le_abs_sub b d, abs_of_pos hb]
    linarith [mul_le_mul_of_nonneg_left h3' hr.le]
  have h4 : r * |b - d| ≤ r * b + r * |d| := by
    have h4' : |b - d| ≤ b + |d| := by linarith [abs_sub b d, abs_of_pos hb]
    linarith [mul_le_mul_of_nonneg_left h4' hr.le]
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hdist
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma not_mem_stabilizer_expGapSet_of_one_lt {φ : ℕ → ℝ} {q : ℝ}
    (hφ : Filter.Tendsto (fun n : ℕ ↦ φ (n + 1) - φ n) Filter.atTop Filter.atTop)
    (hq : 1 < q) {r : ℝ≥0ˣ} (hr1 : 1 < ((r : ℝ≥0) : ℝ)) :
    r ∉ Metric.GHCloud.stabilizer (expGapSet φ q) := by
  intro hr
  rw [Metric.GHCloud.mem_stabilizer_iff] at hr
  obtain ⟨R, hR_corr, hfin⟩ := exists_correspondence_edistortion_ne_top hr
  set σ : ℝ := Metric.distortion R
  set rr : ℝ := ((r : ℝ≥0) : ℝ)
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hr_pos : 0 < rr := by linarith
  let x : ℕ → expGapSet φ q := fun n ↦ ⟨q ^ (φ n), n, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hR_corr.exists_right (Metric.ScaledMetric.ofVal (r : ℝ≥0) (x 0))
  have hg_ex : ∀ n : ℕ, ∃ m : ℕ, (Metric.ScaledMetric.ofVal (r : ℝ≥0) (x n), x m) ∈ R := by
    intro n
    obtain ⟨w, hw⟩ := hR_corr.exists_right (Metric.ScaledMetric.ofVal (r : ℝ≥0) (x n))
    obtain ⟨m, hm⟩ := w.2
    have hwx : w = x m := Subtype.ext hm.symm
    exact ⟨m, hwx ▸ hw⟩
  let g : ℕ → ℕ := fun n ↦ (hg_ex n).choose
  have hg : ∀ n : ℕ, (Metric.ScaledMetric.ofVal (r : ℝ≥0) (x n), x (g n)) ∈ R :=
    fun n ↦ (hg_ex n).choose_spec
  set C : ℝ := σ + |(y₀ : ℝ)| + rr * |q ^ (φ 0)|
  have hC : ∀ n : ℕ, |q ^ (φ (g n)) - rr * q ^ (φ n)| ≤ C := fun n ↦ by
    have hdis := Metric.abs_dist_sub_le_distortion hfin (hg n) hy₀
    have hleft : dist (Metric.ScaledMetric.ofVal (r : ℝ≥0) (x n))
        (Metric.ScaledMetric.ofVal (r : ℝ≥0) (x 0)) = rr * |q ^ (φ n) - q ^ (φ 0)| := by
      rw [Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.ofVal_val,
        Metric.ScaledMetric.ofVal_val, Subtype.dist_eq, Real.dist_eq]
    have hright : dist (x (g n)) y₀ = |q ^ (φ (g n)) - (y₀ : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hleft, hright] at hdis
    exact abs_sub_mul_le_of_dist_sub (Real.rpow_pos_of_pos hq_pos _)
      (Real.rpow_pos_of_pos hq_pos _) hr_pos hdis
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hφ.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  have hstep : ∀ k ≥ N₀, ∀ d : ℕ, (d : ℝ) ≤ φ (k + d) - φ k := fun k hk d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_d := hN₀ (k + d) (le_trans hk (Nat.le_add_right k d))
      rw [← add_assoc]
      push_cast
      linarith
  have hmono : ∀ ⦃a b : ℕ⦄, N₀ ≤ a → a ≤ b → φ a ≤ φ b := fun a b ha hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    linarith [hstep a ha d, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (B - φ N₀)
    refine ⟨N₀ + K, fun n hn ↦ ?_⟩
    have hn' := hstep N₀ le_rfl (n - N₀)
    rw [Nat.add_sub_cancel' (le_trans (Nat.le_add_right N₀ K) hn)] at hn'
    have hKd : (K : ℝ) ≤ ((n - N₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_of_add_le' hn
    linarith
  have hpow_top : Filter.Tendsto (fun n : ℕ ↦ q ^ (φ n)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop_of_base_gt_one q hq).comp hφ_top
  have hgap_top : Filter.Tendsto (fun n : ℕ ↦ q ^ (φ (n + 1) - φ n)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop_of_base_gt_one q hq).comp hφ
  set M₀ : ℝ := ∑ k ∈ Finset.range (N₀ + 1), q ^ (φ k)
  have hM₀_bd : ∀ k ≤ N₀, q ^ (φ k) ≤ M₀ := fun k hk ↦
    Finset.single_le_sum (fun j _ ↦ (Real.rpow_pos_of_pos hq_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hev_n : ∃ n : ℕ, N₀ ≤ n ∧ M₀ ≤ q ^ (φ n) ∧ C < (rr - 1) * q ^ (φ n) ∧
      rr + 1 ≤ q ^ (φ (n + 1) - φ n) ∧ C < q ^ (φ n) := by
    have h1 := Filter.eventually_ge_atTop N₀
    have h2 := hpow_top.eventually (Filter.eventually_ge_atTop M₀)
    have h3 := hpow_top.eventually (Filter.eventually_gt_atTop (C / (rr - 1)))
    have h4 := hgap_top.eventually (Filter.eventually_ge_atTop (rr + 1))
    have h5 := hpow_top.eventually (Filter.eventually_gt_atTop C)
    obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
    exact ⟨n, hn1, hn2, by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hr1)).mp hn3, hn4, hn5⟩
  obtain ⟨n, hnN₀, hnM₀, hn_rr, hn_gap, hn_C⟩ := hev_n
  have hCn := (abs_le.mp (hC n)).1
  have hCn' := (abs_le.mp (hC n)).2
  rcases le_or_gt (g n) n with hgn | hgn
  · have hq_gn_le : q ^ (φ (g n)) ≤ q ^ (φ n) := by
      rcases le_or_gt (g n) N₀ with hleN₀ | hgtN₀
      · exact (hM₀_bd (g n) hleN₀).trans hnM₀
      · exact Real.rpow_le_rpow_of_exponent_le hq.le (hmono hgtN₀.le hgn)
    linarith
  · have hgap_le : φ (n + 1) - φ n ≤ φ (g n) - φ n := by
      linarith [hmono (Nat.le_trans hnN₀ (Nat.le_succ n)) hgn]
    have hpow_mul : q ^ (φ (g n)) = q ^ (φ (g n) - φ n) * q ^ (φ n) := by
      rw [← Real.rpow_add hq_pos, sub_add_cancel]
    have hpow_ge : (rr + 1) * q ^ (φ n) ≤ q ^ (φ (g n)) := by
      rw [hpow_mul]
      exact mul_le_mul_of_nonneg_right
        (hn_gap.trans (Real.rpow_le_rpow_of_exponent_le hq.le hgap_le))
        (Real.rpow_pos_of_pos hq_pos _).le
    linarith

/-- If $\phi(n + 1) - \phi(n) \to +\infty$ and $q > 1$, then the Gromov–Hausdorff cloud
stabilizer of $X_q = \{q^{\phi(n)} : n \in \mathbb{N}\}$ is trivial. -/
theorem stabilizer_expGapSet {φ : ℕ → ℝ} {q : ℝ}
    (hφ : Filter.Tendsto (fun n : ℕ ↦ φ (n + 1) - φ n) Filter.atTop Filter.atTop)
    (hq : 1 < q) :
    Metric.GHCloud.stabilizer (expGapSet φ q) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Subgroup.mem_bot]
  rcases lt_trichotomy ((r : ℝ≥0) : ℝ) 1 with hlt | heq | hgt
  · let r' : ℝ≥0ˣ := r⁻¹
    have hr_inv : r' ∈ Metric.GHCloud.stabilizer (expGapSet φ q) :=
      Subgroup.inv_mem _ hr
    have hr_pos : (0 : ℝ) < ((r : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_of_ne_zero (Units.ne_zero r))
    have hinv_gt : 1 < ((r' : ℝ≥0) : ℝ) := by
      dsimp only [r']
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      exact (one_lt_inv₀ hr_pos).mpr hlt
    exact False.elim (not_mem_stabilizer_expGapSet_of_one_lt hφ hq hinv_gt hr_inv)
  · exact Units.ext (NNReal.coe_injective (by simpa using heq))
  · exact False.elim (not_mem_stabilizer_expGapSet_of_one_lt hφ hq hgt hr)

/-- The geometric progression subspace $X_p = \{p^n : n \in \mathbb{Z}\} \subseteq \mathbb{R}$. -/
def geomZSet (p : ℕ) : Set ℝ :=
  Set.range (fun n : ℤ ↦ (p : ℝ) ^ n)

/-- Equational unfolding of `geomZSet`. -/
theorem geomZSet_def (p : ℕ) :
    geomZSet p = Set.range (fun n : ℤ ↦ (p : ℝ) ^ n) := rfl

@[simp, grind =]
theorem mem_geomZSet_iff {p : ℕ} {x : ℝ} :
    x ∈ geomZSet p ↔ ∃ n : ℤ, (p : ℝ) ^ n = x := Iff.rfl

instance instNonemptyGeomZSet (p : ℕ) : Nonempty (geomZSet p) :=
  ⟨⟨(p : ℝ) ^ (0 : ℤ), 0, rfl⟩⟩

private def scaledGeomZIsometryEquiv {p : ℕ} (hp : 1 < p) :
    Metric.ScaledMetric (Units.mk0 (p : ℝ≥0) (by positivity) : ℝ≥0) (geomZSet p) ≃ᵢ
      geomZSet p where
  toFun x := ⟨(p : ℝ) * (x.val : ℝ), by
    obtain ⟨n, hn⟩ := x.val.2
    exact ⟨n + 1, by dsimp only at hn ⊢; rw [← hn, mul_comm, zpow_add_one₀ (by positivity)]⟩⟩
  invFun y := ⟨⟨(p : ℝ)⁻¹ * (y : ℝ), by
    obtain ⟨n, hn⟩ := y.2
    exact ⟨n - 1, by dsimp only at hn ⊢; rw [← hn, mul_comm, zpow_sub_one₀ (by positivity)]⟩⟩⟩
  left_inv x := by
    ext
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  right_inv y := by
    ext
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist ((p : ℝ) * (x.val : ℝ)) ((p : ℝ) * (y.val : ℝ)) =
      ((p : ℝ≥0) : ℝ) * dist x.val y.val
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), Subtype.dist_eq,
      Real.dist_eq]
    rfl

private lemma not_mem_stabilizer_geomZSet_of_one_lt_lt {p : ℕ} (hp : 1 < p) {s : ℝ≥0ˣ}
    (hs1 : 1 < ((s : ℝ≥0) : ℝ)) (hsp : ((s : ℝ≥0) : ℝ) < (p : ℝ)) :
    s ∉ Metric.GHCloud.stabilizer (geomZSet p) := by
  intro hs
  rw [Metric.GHCloud.mem_stabilizer_iff] at hs
  obtain ⟨R, hR_corr, hfin⟩ := exists_correspondence_edistortion_ne_top hs
  set σ : ℝ := Metric.distortion R
  set ss : ℝ := ((s : ℝ≥0) : ℝ)
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt
  have hs_pos : 0 < ss := lt_trans zero_lt_one hs1
  let z : ℤ → geomZSet p := fun m ↦ ⟨(p : ℝ) ^ m, m, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hR_corr.exists_right (Metric.ScaledMetric.ofVal (s : ℝ≥0) (z 0))
  have hm_ex : ∀ n : ℕ, ∃ m : ℤ,
      (Metric.ScaledMetric.ofVal (s : ℝ≥0) (z (n : ℤ)), z m) ∈ R := by
    intro n
    obtain ⟨w, hw⟩ := hR_corr.exists_right (Metric.ScaledMetric.ofVal (s : ℝ≥0) (z (n : ℤ)))
    obtain ⟨m, hm⟩ := w.2
    have hwx : w = z m := Subtype.ext hm.symm
    exact ⟨m, hwx ▸ hw⟩
  let m : ℕ → ℤ := fun n ↦ (hm_ex n).choose
  have hm : ∀ n : ℕ, (Metric.ScaledMetric.ofVal (s : ℝ≥0) (z (n : ℤ)), z (m n)) ∈ R :=
    fun n ↦ (hm_ex n).choose_spec
  set C : ℝ := σ + |(y₀ : ℝ)| + ss * |(p : ℝ) ^ (0 : ℤ)|
  have hC : ∀ n : ℕ, |(p : ℝ) ^ (m n) - ss * (p : ℝ) ^ (n : ℕ)| ≤ C := fun n ↦ by
    have hdis := Metric.abs_dist_sub_le_distortion hfin (hm n) hy₀
    have hleft : dist (Metric.ScaledMetric.ofVal (s : ℝ≥0) (z (n : ℤ)))
        (Metric.ScaledMetric.ofVal (s : ℝ≥0) (z 0)) =
        ss * |(p : ℝ) ^ (n : ℤ) - (p : ℝ) ^ (0 : ℤ)| := by
      rw [Metric.ScaledMetric.dist_eq, Metric.ScaledMetric.ofVal_val,
        Metric.ScaledMetric.ofVal_val, Subtype.dist_eq, Real.dist_eq]
    have hright : dist (z (m n)) y₀ = |(p : ℝ) ^ (m n) - (y₀ : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hleft, hright] at hdis
    simpa only [zpow_natCast] using abs_sub_mul_le_of_dist_sub (zpow_pos hp_pos (m n))
      (zpow_pos hp_pos (n : ℤ)) hs_pos hdis
  set δ : ℝ := min (ss - 1) ((p : ℝ) - ss)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hs1) (sub_pos.mpr hsp)
  have h_unbd : ∀ n : ℕ, (p : ℝ) ^ n ≤ C / δ := fun n ↦ by
    rw [le_div_iff₀ hδ, mul_comm]
    have hCn := (abs_le.mp (hC n)).1
    have hCn' := (abs_le.mp (hC n)).2
    have hpow_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ n := pow_nonneg hp_pos.le n
    rcases le_or_gt (m n) (n : ℤ) with hle | hgt
    · have hmn_le : (p : ℝ) ^ (m n) ≤ (p : ℝ) ^ n := by
        calc (p : ℝ) ^ (m n) ≤ (p : ℝ) ^ (n : ℤ) := zpow_le_zpow_right₀ hp_gt.le hle
        _ = (p : ℝ) ^ n := zpow_natCast (p : ℝ) n
      calc δ * (p : ℝ) ^ n ≤ (ss - 1) * (p : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_nonneg
      _ ≤ C := by linarith
    · have hmn_ge : (p : ℝ) * (p : ℝ) ^ n ≤ (p : ℝ) ^ (m n) := by
        calc (p : ℝ) * (p : ℝ) ^ n = (p : ℝ) ^ ((n : ℤ) + 1) := by
              rw [zpow_add_one₀ hp_pos.ne', zpow_natCast, mul_comm]
        _ ≤ (p : ℝ) ^ (m n) := zpow_le_zpow_right₀ hp_gt.le (Int.add_one_le_of_lt hgt)
      calc δ * (p : ℝ) ^ n ≤ ((p : ℝ) - ss) * (p : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpow_nonneg
      _ ≤ C := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / δ) hp_gt
  exact (h_unbd n).not_gt hn

/-- For any natural number $p > 1$, the Gromov–Hausdorff cloud stabilizer of
$X_p = \{p^n : n \in \mathbb{Z}\}$ equals the cyclic subgroup generated by $p$. -/
theorem stabilizer_geomZSet {p : ℕ} (hp : 1 < p) :
    Metric.GHCloud.stabilizer (geomZSet p) =
      Subgroup.zpowers (Units.mk0 (p : ℝ≥0) (by positivity)) := by
  let u : ℝ≥0ˣ := Units.mk0 (p : ℝ≥0) (by positivity)
  have hu_mem : u ∈ Metric.GHCloud.stabilizer (geomZSet p) := by
    rw [Metric.GHCloud.mem_stabilizer_iff]
    exact (Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv
      (scaledGeomZIsometryEquiv hp)).trans_lt (by simp)
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hu_mem)
  intro r hr
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hr_pos : 0 < ((r : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_of_ne_zero (Units.ne_zero r))
  let k : ℤ := ⌊Real.log ((r : ℝ≥0) : ℝ) / Real.log (p : ℝ)⌋
  let s : ℝ≥0ˣ := r * u ^ (-k)
  have hs_mem : s ∈ Metric.GHCloud.stabilizer (geomZSet p) :=
    Subgroup.mul_mem _ hr (Subgroup.zpow_mem _ hu_mem (-k))
  have hk_le : (k : ℝ) ≤ Real.log ((r : ℝ≥0) : ℝ) / Real.log (p : ℝ) := Int.floor_le _
  have hlt_k1 : Real.log ((r : ℝ≥0) : ℝ) / Real.log (p : ℝ) < (k : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hlog_le : (k : ℝ) * Real.log (p : ℝ) ≤ Real.log ((r : ℝ≥0) : ℝ) :=
    (le_div_iff₀ hlogp).mp hk_le
  have hlog_lt : Real.log ((r : ℝ≥0) : ℝ) < ((k : ℝ) + 1) * Real.log (p : ℝ) :=
    (div_lt_iff₀ hlogp).mp hlt_k1
  have hexp_le : (p : ℝ) ^ k ≤ ((r : ℝ≥0) : ℝ) := by
    have := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hr_pos, mul_comm, ← Real.rpow_def_of_pos hp_pos, Real.rpow_intCast] at this
    exact this
  have hexp_lt : ((r : ℝ≥0) : ℝ) < (p : ℝ) * (p : ℝ) ^ k := by
    have hlt' := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hr_pos, mul_comm, ← Real.rpow_def_of_pos hp_pos] at hlt'
    have hpow : (p : ℝ) ^ ((k : ℝ) + 1) = (p : ℝ) * (p : ℝ) ^ k := by
      rw [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast, mul_comm, zpow_add_one₀ hp_pos.ne']
    exact hpow ▸ hlt'
  have hs_val : ((s : ℝ≥0) : ℝ) = ((r : ℝ≥0) : ℝ) * ((p : ℝ) ^ k)⁻¹ := by
    change (((r * u ^ (-k) : ℝ≥0ˣ) : ℝ≥0) : ℝ) = _
    rw [Units.val_mul, NNReal.coe_mul, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
      zpow_neg]
    rfl
  have hpk_pos : 0 < (p : ℝ) ^ k := zpow_pos hp_pos k
  have hs_ge1 : 1 ≤ ((s : ℝ≥0) : ℝ) := by
    rw [hs_val, ← div_eq_mul_inv, one_le_div hpk_pos]
    exact hexp_le
  have hs_ltp : ((s : ℝ≥0) : ℝ) < (p : ℝ) := by
    rw [hs_val, ← div_eq_mul_inv, div_lt_iff₀ hpk_pos]
    exact hexp_lt
  rcases eq_or_lt_of_le hs_ge1 with hs_eq1 | hs_gt1
  · have hs1 : s = 1 := Units.ext (NNReal.coe_injective hs_eq1.symm)
    have hr_eq : r = u ^ k := by
      calc r = r * (u ^ (-k) * u ^ k) := by rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = s * u ^ k := by dsimp only [s]; rw [mul_assoc]
      _ = u ^ k := by rw [hs1, one_mul]
    exact hr_eq ▸ ⟨k, rfl⟩
  · exact False.elim (not_mem_stabilizer_geomZSet_of_one_lt_lt hp hs_gt1 hs_ltp hs_mem)

/-- For any prime number $p$, the Gromov–Hausdorff cloud stabilizer of
$X_p = \{p^n : n \in \mathbb{Z}\}$ equals the cyclic subgroup generated by $p$. -/
theorem stabilizer_geomZSet_of_prime {p : ℕ} (hp : Nat.Prime p) :
    Metric.GHCloud.stabilizer (geomZSet p) =
      Subgroup.zpowers (Units.mk0 (p : ℝ≥0) (Nat.cast_ne_zero.mpr hp.ne_zero)) :=
  stabilizer_geomZSet hp.one_lt

/-- Every nonempty Gromov–Hausdorff cloud with a nontrivial stabilizer admits a unique cloud
center fixed under the stabilizer action. -/
theorem centerLemma {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀]
    (hSt : Metric.GHCloud.stabilizer X₀ ≠ ⊥) :
    ∃! C : Metric.GHCloud.{u} X₀,
      ∀ ⦃r : ℝ≥0ˣ⦄ (hr : r ∈ Metric.GHCloud.stabilizer X₀),
        Metric.GHCloud.stabilizerAct hr C = C := by
  simpa only [Metric.GHCloud.isCenter_iff] using Metric.GHCloud.existsUnique_isCenter hSt

/-- For any bounded cloud element $A \in [\Delta_1]$ and scales $a, b \in \mathbb{R}_{\ge 0}$,
the distance between $a A$ and $b A$ equals $|a - b| \cdot \mathrm{dist}(A, [\Delta_1])$. -/
theorem remBoundedHomothetyDist (A : Metric.BoundedGHCloud.{u}) (a b : ℝ≥0) :
    dist (Metric.BoundedGHCloud.homothety (A, a))
        (Metric.BoundedGHCloud.homothety (A, b)) =
      |(a : ℝ) - (b : ℝ)| * dist A Metric.GHCloud.basepoint :=
  Metric.BoundedGHCloud.dist_homothety_eq A a b

/-- Representative-space form of the bounded-cloud homothety distance identity. -/
theorem remBoundedHomothetyDist_space {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (hX : Metric.correspondenceEGHDist X PUnit < ⊤) (a b : ℝ≥0) :
    (Metric.correspondenceEGHDist (Metric.ScaledMetric a X) (Metric.ScaledMetric b X)).toReal =
      |(a : ℝ) - (b : ℝ)| * (Metric.correspondenceEGHDist X PUnit).toReal := by
  let _ : BoundedSpace X := Metric.correspondenceEGHDist_punit_lt_top_iff.mp hX
  rw [Metric.correspondenceEGHDist_scaledMetric_self, Metric.correspondenceEGHDist_punit_eq,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Ultrametric inequality relative to the basepoint $[\Delta_1]$ in `Metric.BoundedGHCloud`. -/
theorem remUltraMetric (A B : Metric.BoundedGHCloud.{u}) :
    dist A B ≤ max (dist A Metric.GHCloud.basepoint) (dist B Metric.GHCloud.basepoint) :=
  Metric.BoundedGHCloud.dist_le_max_dist_basepoint A B

/-- Representative-space form of the basepoint ultrametric inequality relative to `PUnit`. -/
theorem remUltraMetric_space {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [Nonempty X₁]
    [PseudoMetricSpace X₂] [Nonempty X₂] :
    Metric.correspondenceEGHDist X₁ X₂ ≤
      max (Metric.correspondenceEGHDist X₁ PUnit) (Metric.correspondenceEGHDist X₂ PUnit) :=
  Metric.correspondenceEGHDist_le_max_punit

end ScalingAndExamples

/-! ### Section 3: Cloud Cardinality and Cloud Gromov–Hausdorff Distance -/

section CloudCardinality

/-- Every `Small.{u}` set of cardinals in `Cardinal.{u}` is bounded above. -/
theorem bddAbove_of_small_cardinal {S : Set Cardinal.{u}} (hS : Small.{u} S) : BddAbove S :=
  @Cardinal.bddAbove_of_small S hS

/-- Any unbounded set of cardinals in `Cardinal.{u}` is not `Small.{u}`. -/
theorem colCardinal {S : Set Cardinal.{u}} (hS : ¬ BddAbove S) : ¬ Small.{u} S :=
  fun hSmall ↦ hS (bddAbove_of_small_cardinal hSmall)

/-- The universe of cardinals `(Set.univ : Set Cardinal.{u})` is not `Small.{u}`. -/
theorem not_small_cardinal_univ : ¬ Small.{u} (Set.univ : Set Cardinal.{u}) :=
  colCardinal not_bddAbove_univ

/-- Every nonempty cloud contains metric spaces of arbitrarily large cardinality within distance
at most $1$ from `X₀`. -/
theorem exists_cloud_rep_cardinal_ge (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀]
    (κ : Cardinal.{u}) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : Nonempty M),
      κ ≤ #M ∧ Metric.correspondenceEGHDist M X₀ ≤ 1 := by
  let x₀ : X₀ := Classical.arbitrary X₀
  let M : Type u := Metric.SimplexAttach x₀ κ.out
  refine ⟨M, inferInstance, inferInstance, ?_,
    Metric.SimplexAttach.correspondenceEGHDist_le_one x₀ κ.out⟩
  have hle := Metric.SimplexAttach.mk_le_mk_simplexAttach (x₀ := x₀) (I := κ.out)
  simpa only [Cardinal.lift_id, Cardinal.mk_out] using hle

/-- Every nonempty Gromov–Hausdorff cloud `Metric.GHCloud.{u} X₀` is not `Small.{u}`. -/
theorem ghCloud_not_small (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] :
    ¬ Small.{u} (Metric.GHCloud.{u} X₀) :=
  Metric.GHCloud.not_small X₀

private lemma mk_le_mk_cardinal_of_small {α : Type (u + 1)} [Small.{u} α] :
    #α ≤ #(Cardinal.{u}) := by
  by_contra! hlt
  obtain ⟨f⟩ := (Cardinal.le_def Cardinal.{u} α).mp hlt.le
  exact not_small_cardinal.{u, u} (small_of_injective f.injective)

private lemma simplexAttach_cardinal_eq {X₀ : Type u} (x₀ : X₀) (I : Type u) :
    #(Metric.SimplexAttach x₀ I) = #X₀ + #I := by
  have e : Metric.SimplexAttach x₀ I ≃ X₀ ⊕ I :=
    ⟨fun a ↦ a.toSum, fun s ↦ ⟨s⟩, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]

private lemma nonempty_isometryEquiv_of_sigma_eq {M₁ M₂ : Type u} [PseudoMetricSpace M₁]
    [PseudoMetricSpace M₂] {κ₁ κ₂ : Cardinal.{u}} (e₁ : M₁ ≃ κ₁.out) (e₂ : M₂ ≃ κ₂.out)
    (h : (⟨κ₁, ULift.up (fun p : κ₁.out × κ₁.out ↦ dist (e₁.symm p.1) (e₁.symm p.2))⟩ :
        Σ κ : Cardinal.{u}, ULift.{u + 1, u} (κ.out × κ.out → ℝ)) =
      ⟨κ₂, ULift.up (fun p : κ₂.out × κ₂.out ↦ dist (e₂.symm p.1) (e₂.symm p.2))⟩) :
    Nonempty (M₁ ≃ᵢ M₂) := by
  have hκ : κ₁ = κ₂ := congrArg Sigma.fst h
  subst hκ
  have hfun : (fun p : κ₁.out × κ₁.out ↦ dist (e₁.symm p.1) (e₁.symm p.2)) =
      (fun p : κ₁.out × κ₁.out ↦ dist (e₂.symm p.1) (e₂.symm p.2)) := by
    have hu : ULift.up (fun p : κ₁.out × κ₁.out ↦ dist (e₁.symm p.1) (e₁.symm p.2)) =
        ULift.up (fun p : κ₁.out × κ₁.out ↦ dist (e₂.symm p.1) (e₂.symm p.2)) :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    exact congrArg ULift.down hu
  refine ⟨⟨e₁.trans e₂.symm, Isometry.of_dist_eq fun x y ↦ ?_⟩⟩
  change dist (e₂.symm (e₁ x)) (e₂.symm (e₁ y)) = dist x y
  have hpt := congrFun hfun (e₁ x, e₁ y)
  dsimp only at hpt
  rw [← hpt, e₁.symm_apply_apply, e₁.symm_apply_apply]

/-- Every nonempty Gromov–Hausdorff cloud `Metric.GHCloud.{u} X₀` has the same cardinality as
`Cardinal.{u}` in `Cardinal.{u + 1}`. -/
theorem cardinal_ghCloud_eq (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] :
    #(Metric.GHCloud.{u} X₀) = #(Cardinal.{u}) := by
  refine le_antisymm ?_ ?_
  · let rep : Metric.GHCloud.{u} X₀ → Metric.NonemptyMetricSpace.{u} :=
      fun A ↦ (Metric.GHCloud.exists_rep A).choose
    have hrep_fin : ∀ A : Metric.GHCloud.{u} X₀,
        Metric.correspondenceEGHDist (rep A).Carrier X₀ < ⊤ :=
      fun A ↦ (Metric.GHCloud.exists_rep A).choose_spec.choose
    have hrep_eq : ∀ A : Metric.GHCloud.{u} X₀,
        Metric.GHCloud.mkOfFinite (rep A).Carrier (hrep_fin A) = A :=
      fun A ↦ (Metric.GHCloud.exists_rep A).choose_spec.choose_spec
    let eqv : ∀ A : Metric.GHCloud.{u} X₀, (rep A).Carrier ≃ (#(rep A).Carrier).out :=
      fun _ ↦ Cardinal.outMkEquiv.symm
    let ψ : Metric.GHCloud.{u} X₀ →
        (Σ κ : Cardinal.{u}, ULift.{u + 1, u} (κ.out × κ.out → ℝ)) :=
      fun A ↦ ⟨#(rep A).Carrier,
        ULift.up (fun p : (#(rep A).Carrier).out × (#(rep A).Carrier).out ↦
          dist ((eqv A).symm p.1) ((eqv A).symm p.2))⟩
    have hψ_inj : Function.Injective ψ := fun A₁ A₂ h ↦ by
      obtain ⟨iso⟩ := nonempty_isometryEquiv_of_sigma_eq (eqv A₁) (eqv A₂) h
      have h0 : Metric.correspondenceEGHDist (rep A₁).Carrier (rep A₂).Carrier = 0 :=
        Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv iso
      rw [← hrep_eq A₁, ← hrep_eq A₂, Metric.GHCloud.mkOfFinite_eq_iff]
      exact h0
    have hσ_le : #(Σ κ : Cardinal.{u}, ULift.{u + 1, u} (κ.out × κ.out → ℝ)) ≤
        #(Cardinal.{u}) := by
      rw [Cardinal.mk_sigma]
      calc (Cardinal.sum fun κ : Cardinal.{u} ↦ #(ULift.{u + 1, u} (κ.out × κ.out → ℝ)))
          ≤ Cardinal.sum fun _ : Cardinal.{u} ↦ #(Cardinal.{u}) :=
            Cardinal.sum_le_sum _ _ fun _ ↦ mk_le_mk_cardinal_of_small
      _ = #(Cardinal.{u}) * #(Cardinal.{u}) := Cardinal.sum_const' _ _
      _ = #(Cardinal.{u}) := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk Cardinal.{u})
    exact (Cardinal.mk_le_of_injective hψ_inj).trans hσ_le
  · let c₀ : Cardinal.{u} := max Cardinal.aleph0 (Order.succ #X₀)
    have hIio_lt : #(Set.Iio c₀) < #(Cardinal.{u}) := by
      by_contra! hle
      obtain ⟨f⟩ := (Cardinal.le_def Cardinal.{u} (Set.Iio c₀)).mp hle
      exact not_small_cardinal.{u, u} (small_of_injective f.injective)
    have hcompl : (Set.Iio c₀)ᶜ = Set.Ici c₀ := by
      ext κ
      simp
    have hsum : #(Set.Iio c₀) + #(Set.Ici c₀) = #(Cardinal.{u}) := by
      rw [← hcompl]
      exact Cardinal.mk_sum_compl (Set.Iio c₀)
    have hIci_eq : #(Set.Ici c₀) = #(Cardinal.{u}) :=
      Cardinal.eq_of_add_eq_of_aleph0_le hsum hIio_lt (Cardinal.aleph0_le_mk Cardinal.{u})
    let x₀ : X₀ := Classical.arbitrary X₀
    let Φ : Set.Ici c₀ → Metric.GHCloud.{u} X₀ := fun κ ↦
      Metric.GHCloud.mkOfFinite (Metric.SimplexAttach x₀ κ.1.out)
        ((Metric.SimplexAttach.correspondenceEGHDist_le_half x₀ κ.1.out).trans_lt (by simp))
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨κ₁, hκ₁⟩ ⟨κ₂, hκ₂⟩ h
      have h0 : Metric.correspondenceEGHDist (Metric.SimplexAttach x₀ κ₁.out)
          (Metric.SimplexAttach x₀ κ₂.out) = 0 :=
        (Metric.GHCloud.mkOfFinite_eq_iff _ _).mp h
      have h_le_of_eq : ∀ {α₁ α₂ : Cardinal.{u}}, c₀ ≤ α₂ →
          Metric.correspondenceEGHDist (Metric.SimplexAttach x₀ α₁.out)
            (Metric.SimplexAttach x₀ α₂.out) = 0 → α₁ ≤ α₂ := by
        intro α₁ α₂ hα₂ hdist0
        have hlt : Metric.correspondenceEGHDist (Metric.SimplexAttach x₀ α₁.out)
            (Metric.SimplexAttach x₀ α₂.out) < 2⁻¹ := by
          rw [hdist0]
          simp
        have hcard := Metric.SimplexAttach.cardinal_le_of_correspondenceEGHDist_lt_half hlt
        rw [Cardinal.mk_out, simplexAttach_cardinal_eq, Cardinal.mk_out,
          Cardinal.add_eq_right ((le_max_left _ _).trans hα₂)
            ((Order.lt_succ _).le.trans ((le_max_right _ _).trans hα₂))] at hcard
        exact hcard
      have h12 : κ₁ ≤ κ₂ := h_le_of_eq hκ₂ h0
      have h21 : κ₂ ≤ κ₁ := h_le_of_eq hκ₁ (by rw [Metric.correspondenceEGHDist_comm, h0])
      exact Subtype.ext (le_antisymm h12 h21)
    rw [← hIci_eq]
    exact Cardinal.mk_le_of_injective hΦ_inj

/-- There exists a bijection between any two nonempty Gromov–Hausdorff clouds in the same
universe. -/
theorem nonempty_equiv_ghCloud (X₀ Y₀ : Type u) [MetricSpace X₀] [Nonempty X₀]
    [MetricSpace Y₀] [Nonempty Y₀] :
    Nonempty (Metric.GHCloud.{u} X₀ ≃ Metric.GHCloud.{u} Y₀) :=
  Cardinal.eq.mp ((cardinal_ghCloud_eq X₀).trans (cardinal_ghCloud_eq Y₀).symm)

/-- The graph of any equivalence `e : α ≃ β` is a correspondence between `α` and `β`. -/
theorem isCorrespondence_graph_equiv {α β : Type*} (e : α ≃ β) :
    Metric.IsCorrespondence ({p : α × β | p.2 = e p.1} : Set (α × β)) :=
  Metric.isCorrespondence_iff.mpr
    ⟨fun x ↦ ⟨e x, rfl⟩, fun y ↦ ⟨e.symm y, (e.apply_symm_apply y).symm⟩⟩

/-- The set of correspondences between any two nonempty Gromov–Hausdorff clouds in the same
universe is nonempty. -/
theorem nonempty_isCorrespondence_ghCloud (X₀ Y₀ : Type u) [MetricSpace X₀] [Nonempty X₀]
    [MetricSpace Y₀] [Nonempty Y₀] :
    {R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀) |
      Metric.IsCorrespondence R}.Nonempty := by
  obtain ⟨e⟩ := nonempty_equiv_ghCloud X₀ Y₀
  exact ⟨{p | p.2 = e p.1}, isCorrespondence_graph_equiv e⟩

/-- The extended Gromov–Hausdorff distance between two clouds `Metric.GHCloud.{u} X₀` and
`Metric.GHCloud.{u} Y₀` equals half the infimum of extended distortions of correspondences between
them, and coincides with `Metric.realizationEGHDist`. -/
theorem ghCloud_correspondenceEGHDist_eq (X₀ Y₀ : Type u) [MetricSpace X₀] [MetricSpace Y₀] :
    Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) =
        (⨅ (R : Set (Metric.GHCloud.{u} X₀ × Metric.GHCloud.{u} Y₀))
          (_ : Metric.IsCorrespondence R), Metric.edistortion R) / 2 ∧
      Metric.correspondenceEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) =
        Metric.realizationEGHDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) :=
  ⟨Metric.correspondenceEGHDist_def _ _,
    (Metric.realizationEGHDist_eq_correspondenceEGHDist _ _).symm⟩

end CloudCardinality

end Papers.arxiv_2505_23563
