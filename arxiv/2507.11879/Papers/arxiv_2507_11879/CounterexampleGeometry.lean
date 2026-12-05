module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11879.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexample Geometries: Sharp Right-Triangular Prism and Unit Hypercube

This module constructs the canonical unit-volume compact convex simply-connected regions in
$\mathbb{R}^d$ ($d \ge 3$) used to refute the higher-dimensional edge-asymptotic claims in
`arXiv:2507.11879v1` (Theorems 2 and 3, Propositions 1, 2, 4, and 6):

- `prismRegion d`: the right-triangular prism
  $\{x \in \mathbb{R}^d : 0 \le x_0 \le 4,\; 0 \le x_1 \le x_0 / 8,\;
  0 \le x_i \le 1 \text{ for } i \ge 2\}$,
  which has unit volume, positive finite $(d-1)$-dimensional Hausdorff boundary area, convexity,
  simple connectivity, and Assumption I, while its $(d-2)$-dimensional sharp edge
  $\{x_0 = x_1 = 0\}$ reduces local ball intersections to at most $V_d(R)/12$ (proved via 12
  explicit rational orthogonal linear isometries, with no trigonometry).
- `unitCubeRegion d`: the canonical unit hypercube $[0, 1]^d$, enjoying the same regularity
  properties and a $V_d(R)/4$ ball-intersection bound along its $(d-2)$-dimensional edge
  $\{x_0 = x_1 = 0\}$ via 4 coordinate sign-flip isometries.

Edge tubes, disjoint box packings, and public non-vacuity witnesses are developed in
`Papers.«arxiv-2507.11879».CounterexamplePacking`. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real
open scoped ENNReal NNReal Topology

/-! ### Private Geometric and Measure-Theoretic Infrastructure -/

private lemma fin0_ne_fin1 {d : ℕ} (hd : 2 ≤ d) :
    (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ :=
  Fin.ne_of_val_ne (by norm_num)

private lemma erase_fin01_eq_filter {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩ =
      Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨h1, h0⟩
    have hv0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hv1 : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    omega
  · intro hi
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩

private lemma card_filter_ge_two {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1)).card = d - 2 := by
  rw [← erase_fin01_eq_filter hd,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(fin0_ne_fin1 hd).symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

private lemma sum_split01 {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), f i := by
  have h1mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨(fin0_ne_fin1 hd).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
    ← Finset.add_sum_erase _ _ h1mem, erase_fin01_eq_filter hd, add_assoc]

private lemma prod_split01 {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∏ i : Fin d, f i =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), f i := by
  have h1mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨(fin0_ne_fin1 hd).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
    ← Finset.mul_prod_erase _ _ h1mem, erase_fin01_eq_filter hd, mul_assoc]

private lemma norm_euclidean_single_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Norm bound from uniform coordinate bounds in $\mathbb{R}^d$. -/
theorem norm_le_of_coord_le {d : ℕ} {v : EuclideanSpaceDim d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin d, |v i| ≤ M) : ‖v‖ ≤ M * √(d : ℝ) := by
  have hsq : ‖v‖ ^ 2 ≤ (M * √(d : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (v i), h i]) (h i)
      _ = M ^ 2 * (d : ℝ) := by simp [mul_comm]
  exact le_of_sq_le_sq hsq (mul_nonneg hM (Real.sqrt_nonneg _))

/-- Closed axis-aligned box $\prod_i [a_i, b_i] \subset \mathbb{R}^d$. -/
def closedBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpaceDim d) :=
  {x | ∀ i : Fin d, a i ≤ x i ∧ x i ≤ b i}

theorem mem_closedBox_iff {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpaceDim d) :
    x ∈ closedBox a b ↔ ∀ i : Fin d, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

theorem isClosed_closedBox {d : ℕ} (a b : Fin d → ℝ) : IsClosed (closedBox a b) := by
  rw [show closedBox a b =
      ⋂ i : Fin d, (fun x : EuclideanSpaceDim d ↦ x i) ⁻¹' Set.Icc (a i) (b i) by
    ext x; simp [closedBox]]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private lemma isCompact_of_isClosed_coord_bounds {d : ℕ} {S : Set (EuclideanSpaceDim d)}
    (hclosed : IsClosed S) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ S, ∀ i : Fin d, |x i| ≤ M) :
    IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpaceDim d)]
  exact ⟨M * √(d : ℝ), fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_coord_le hM (hbound x hx)⟩

private lemma volume_closedBox {d : ℕ} (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpaceDim d)) (closedBox a b) =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpre : closedBox a b =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (b i)) := by
    ext x; simp [closedBox, Pi.le_def, forall_and]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc

theorem volume_real_closedBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    (volume : Measure (EuclideanSpaceDim d)).real (closedBox a b) = ∏ i : Fin d, (b i - a i) := by
  rw [Measure.real, volume_closedBox, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))

private lemma volume_closedBox_lt_top {d : ℕ} (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpaceDim d)) (closedBox a b) < ∞ := by
  rw [volume_closedBox]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- A general right-triangular prism crossed with a coordinate box in coordinates `i ≥ 2`. -/
def triangleBox (d : ℕ) (L c : ℝ) (a b : Fin d → ℝ) : Set (EuclideanSpaceDim d) :=
  {x | (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ L) ∧
       (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
         x ⟨1, h1⟩ ≤ c * x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩) ∧
       (∀ i : Fin d, 2 ≤ i.1 → a i ≤ x i ∧ x i ≤ b i)}

theorem mem_triangleBox_iff (d : ℕ) (L c : ℝ) (a b : Fin d → ℝ) (x : EuclideanSpaceDim d) :
    x ∈ triangleBox d L c a b ↔
      (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ L) ∧
      (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
        x ⟨1, h1⟩ ≤ c * x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩) ∧
      (∀ i : Fin d, 2 ≤ i.1 → a i ≤ x i ∧ x i ≤ b i) := Iff.rfl

theorem isClosed_triangleBox (d : ℕ) (L c : ℝ) (a b : Fin d → ℝ) :
    IsClosed (triangleBox d L c a b) := by
  let ev := fun i : Fin d ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have h1 : IsClosed {x : EuclideanSpaceDim d |
      ∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ L} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun h0 ↦ isClosed_Icc.preimage (ev ⟨0, h0⟩)
  have h2 : IsClosed {x : EuclideanSpaceDim d |
      ∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧ x ⟨1, h1⟩ ≤ c * x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun h1 ↦ (isClosed_le continuous_const (ev ⟨1, h1⟩)).inter
      (isClosed_le (ev ⟨1, h1⟩) (continuous_const.mul (ev ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩)))
  have h3 : IsClosed {x : EuclideanSpaceDim d |
      ∀ i : Fin d, 2 ≤ i.1 → a i ≤ x i ∧ x i ≤ b i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ by
      rw [Set.ofPred_forall]; exact isClosed_iInter fun _ ↦ isClosed_Icc.preimage (ev i)
  exact h1.inter (h2.inter h3)

private lemma volume_coord_eq_zero {d : ℕ} (k : Fin d) :
    (volume : Measure (EuclideanSpaceDim d)) {x | x k = 0} = 0 := by
  let f : EuclideanSpaceDim d →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Measure.addHaar_submodule volume (LinearMap.ker f) fun htop ↦ ?_
  have hmem : EuclideanSpace.single k (1 : ℝ) ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
  have h1 : (EuclideanSpace.single k (1 : ℝ)) k = 0 := hmem
  simp at h1

private lemma volume_linear_plane_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) (c : ℝ) :
    (volume : Measure (EuclideanSpaceDim d)) {x | x i = c * x j} = 0 := by
  let f : EuclideanSpaceDim d →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x i - c * x j
      map_add' := fun x y ↦ by
        change (x i + y i) - c * (x j + y j) = (x i - c * x j) + (y i - c * y j); ring
      map_smul' := fun r x ↦ by
        change r * x i - c * (r * x j) = r * (x i - c * x j); ring }
  rw [show ({x : EuclideanSpaceDim d | x i = c * x j} : Set (EuclideanSpaceDim d)) =
      (LinearMap.ker f : Set (EuclideanSpaceDim d)) by ext x; exact sub_eq_zero.symm]
  refine Measure.addHaar_submodule volume (LinearMap.ker f) fun htop ↦ ?_
  have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
  have h1 : (EuclideanSpace.single i (1 : ℝ)) i - c * (EuclideanSpace.single i (1 : ℝ)) j = 0 :=
    hmem
  simp [hij.symm] at h1

/-- Linear map acting on coordinates `(0, 1)` by a `2 × 2` matrix and fixing coordinates `≥ 2`. -/
private noncomputable def planeLin {d : ℕ} (hd : 2 ≤ d) (a b c e : ℝ) :
    EuclideanSpaceDim d →ₗ[ℝ] EuclideanSpaceDim d where
  toFun x := WithLp.toLp 2 fun i : Fin d ↦
    if i.1 = 0 then a * x ⟨0, by omega⟩ + b * x ⟨1, by omega⟩
    else if i.1 = 1 then c * x ⟨0, by omega⟩ + e * x ⟨1, by omega⟩
    else x i
  map_add' x y := by
    ext i; by_cases h0 : i.1 = 0
    · simp [h0]; ring
    · by_cases h1 : i.1 = 1 <;> [ (simp [h1]; ring); simp [h0, h1] ]
  map_smul' r x := by
    ext i; by_cases h0 : i.1 = 0
    · simp [h0]; ring
    · by_cases h1 : i.1 = 1 <;> [ (simp [h1]; ring); simp [h0, h1] ]

private lemma planeLin_comp_eq_id {d : ℕ} (hd : 2 ≤ d) {a b c e a' b' c' e' : ℝ}
    (h11 : a * a' + b * c' = 1) (h12 : a * b' + b * e' = 0)
    (h21 : c * a' + e * c' = 0) (h22 : c * b' + e * e' = 1) :
    (planeLin hd a b c e).comp (planeLin hd a' b' c' e') = LinearMap.id := by
  ext x i
  change (planeLin hd a b c e (planeLin hd a' b' c' e' x)) i = x i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
    simp only [planeLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, ↓reduceIte,
      show ¬(1 : ℕ) = 0 from by decide]
    calc
      a * (a' * x ⟨0, by omega⟩ + b' * x ⟨1, by omega⟩) +
          b * (c' * x ⟨0, by omega⟩ + e' * x ⟨1, by omega⟩)
        = (a * a' + b * c') * x ⟨0, by omega⟩ + (a * b' + b * e') * x ⟨1, by omega⟩ := by ring
      _ = x ⟨0, by omega⟩ := by rw [h11, h12]; ring
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
      simp only [planeLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, ↓reduceIte,
        show ¬(1 : ℕ) = 0 from by decide]
      calc
        c * (a' * x ⟨0, by omega⟩ + b' * x ⟨1, by omega⟩) +
            e * (c' * x ⟨0, by omega⟩ + e' * x ⟨1, by omega⟩)
          = (c * a' + e * c') * x ⟨0, by omega⟩ + (c * b' + e * e') * x ⟨1, by omega⟩ := by ring
        _ = x ⟨1, by omega⟩ := by rw [h21, h22]; ring
    · simp [planeLin, h0, h1]

/-- Orthogonal `2 × 2` linear isometry on coordinates `(0, 1)`, fixing coordinates `≥ 2`. -/
private noncomputable def planeIso {d : ℕ} (hd : 2 ≤ d) (a b c e : ℝ)
    (hcol1 : a ^ 2 + c ^ 2 = 1) (hcol2 : b ^ 2 + e ^ 2 = 1) (hcol12 : a * b + c * e = 0)
    (hrow1 : a ^ 2 + b ^ 2 = 1) (hrow2 : c ^ 2 + e ^ 2 = 1) (hrow12 : a * c + b * e = 0) :
    EuclideanSpaceDim d ≃ₗᵢ[ℝ] EuclideanSpaceDim d where
  toLinearEquiv := LinearEquiv.ofLinearMap (planeLin hd a b c e) (planeLin hd a c b e)
    (planeLin_comp_eq_id hd (by linear_combination hrow1) (by linear_combination hrow12)
      (by linear_combination hrow12) (by linear_combination hrow2))
    (planeLin_comp_eq_id hd (by linear_combination hcol1) (by linear_combination hcol12)
      (by linear_combination hcol12) (by linear_combination hcol2))
  norm_map' x := by
    have hsq : ‖planeLin hd a b c e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_split01 hd, sum_split01 hd]
      have hrest :
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), ‖(planeLin hd a b c e x) i‖ ^ 2 =
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), ‖x i‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have h2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
          simp [planeLin, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
      rw [hrest]
      simp only [planeLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, ↓reduceIte,
        show ¬(1 : ℕ) = 0 from by decide, Real.norm_eq_abs, sq_abs]
      have hq :
          (a * x ⟨0, by omega⟩ + b * x ⟨1, by omega⟩) ^ 2 +
            (c * x ⟨0, by omega⟩ + e * x ⟨1, by omega⟩) ^ 2 =
            x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
        calc
          _ = (a ^ 2 + c ^ 2) * x ⟨0, by omega⟩ ^ 2 +
                2 * (a * b + c * e) * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) +
                (b ^ 2 + e ^ 2) * x ⟨1, by omega⟩ ^ 2 := by ring
          _ = x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by rw [hcol1, hcol12, hcol2]; ring
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma planeIso_apply_zero {d : ℕ} (hd : 2 ≤ d) (a b c e : ℝ)
    (h1 h2 h3 h4 h5 h6) (x : EuclideanSpaceDim d) :
    planeIso hd a b c e h1 h2 h3 h4 h5 h6 x ⟨0, by omega⟩ =
      a * x ⟨0, by omega⟩ + b * x ⟨1, by omega⟩ := by simp [planeIso, planeLin]

private lemma planeIso_apply_one {d : ℕ} (hd : 2 ≤ d) (a b c e : ℝ)
    (h1 h2 h3 h4 h5 h6) (x : EuclideanSpaceDim d) :
    planeIso hd a b c e h1 h2 h3 h4 h5 h6 x ⟨1, by omega⟩ =
      c * x ⟨0, by omega⟩ + e * x ⟨1, by omega⟩ := by simp [planeIso, planeLin]

private lemma planeIso_apply_ge_two {d : ℕ} (hd : 2 ≤ d) (a b c e : ℝ)
    (h1 h2 h3 h4 h5 h6) (x : EuclideanSpaceDim d) (i : Fin d) (hi : 2 ≤ i.1) :
    planeIso hd a b c e h1 h2 h3 h4 h5 h6 x i = x i := by
  simp [planeIso, planeLin, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]

/-- Volume of `triangleBox d L c a b` via the measure-preserving involution
$(x_0, x_1, x_{\ge 2}) \mapsto (L - x_0, c L - x_1, x_{\ge 2})$. -/
theorem volume_real_triangleBox {d : ℕ} (hd : 2 ≤ d) {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (a b : Fin d → ℝ) (hab : ∀ i : Fin d, 2 ≤ i.1 → a i ≤ b i) :
    (volume : Measure (EuclideanSpaceDim d)).real (triangleBox d L c a b) =
      c * L ^ 2 / 2 *
        ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), (b i - a i) := by
  let a' : Fin d → ℝ := fun i ↦ if 2 ≤ i.1 then a i else 0
  let b' : Fin d → ℝ := fun i ↦ if i.1 = 0 then L else if i.1 = 1 then c * L else b i
  have hab' : ∀ i : Fin d, a' i ≤ b' i := fun i ↦ by
    by_cases h0 : i.1 = 0
    · simp [a', b', h0, hL]
    · by_cases h1 : i.1 = 1
      · simp [a', b', h1, mul_nonneg hc hL]
      · have h2 : 2 ≤ i.1 := by omega
        simp [a', b', h0, h1, h2, hab i h2]
  let σ := planeIso hd (-1) 0 0 (-1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  let v : EuclideanSpaceDim d := WithLp.toLp 2 fun i : Fin d ↦
    if i.1 = 0 then L else if i.1 = 1 then c * L else 0
  let φ : EuclideanSpaceDim d → EuclideanSpaceDim d := fun x ↦ v + σ x
  let T := triangleBox d L c a b
  have hφ0 : ∀ x, (φ x) ⟨0, by omega⟩ = L - x ⟨0, by omega⟩ := fun x ↦ by
    change v ⟨0, by omega⟩ + (σ x) ⟨0, by omega⟩ = _; rw [planeIso_apply_zero]; simp [v]; ring
  have hφ1 : ∀ x, (φ x) ⟨1, by omega⟩ = c * L - x ⟨1, by omega⟩ := fun x ↦ by
    change v ⟨1, by omega⟩ + (σ x) ⟨1, by omega⟩ = _; rw [planeIso_apply_one]; simp [v]; ring
  have hφi : ∀ x (i : Fin d), 2 ≤ i.1 → (φ x) i = x i := fun x i hi ↦ by
    change v i + (σ x) i = x i
    rw [planeIso_apply_ge_two _ _ _ _ _ _ _ _ _ _ _ _ i hi]
    simp [v, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
  have hT_sub : T ⊆ closedBox a' b' := fun x ⟨hx0, hx1, hxrest⟩ i ↦ by
    by_cases h0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simpa [a', b'] using hx0 (by omega)
    · by_cases h1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
        have ⟨h1l, h1u⟩ := hx1 (by omega); have ⟨_, h0u⟩ := hx0 (by omega)
        simpa [a', b'] using ⟨h1l, h1u.trans (mul_le_mul_of_nonneg_left h0u hc)⟩
      · have h2 : 2 ≤ i.1 := by omega
        simpa [a', b', h0, h1, h2] using hxrest i h2
  have hT'_sub : φ ⁻¹' T ⊆ closedBox a' b' := fun x ⟨hx0, hx1, hxrest⟩ i ↦ by
    have h0' := hx0 (by omega); rw [hφ0] at h0'
    have h1' := hx1 (by omega); rw [hφ1, hφ0] at h1'
    by_cases h0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
      change (if (2 : ℕ) ≤ 0 then a ⟨0, by omega⟩ else 0) ≤ x ⟨0, by omega⟩ ∧
        x ⟨0, by omega⟩ ≤
          (if (0 : ℕ) = 0 then L else if (0 : ℕ) = 1 then c * L else b ⟨0, by omega⟩)
      simp only [show ¬(2 : ℕ) ≤ 0 by decide, ↓reduceIte]
      constructor <;> linarith
    · by_cases h1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]
        change (if (2 : ℕ) ≤ 1 then a ⟨1, by omega⟩ else 0) ≤ x ⟨1, by omega⟩ ∧
          x ⟨1, by omega⟩ ≤
            (if (1 : ℕ) = 0 then L else if (1 : ℕ) = 1 then c * L else b ⟨1, by omega⟩)
        simp only [show ¬(2 : ℕ) ≤ 1 by decide, show ¬(1 : ℕ) = 0 by decide, ↓reduceIte]
        exact ⟨by nlinarith, by linarith⟩
      · have h2 : 2 ≤ i.1 := by omega
        have hxi := hxrest i h2
        rw [hφi x i h2] at hxi
        simpa [a', b', h0, h1, h2] using hxi
  have hunion : T ∪ φ ⁻¹' T = closedBox a' b' :=
    Set.Subset.antisymm (Set.union_subset hT_sub hT'_sub) fun x hx ↦ by
      have hx0 : 0 ≤ x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ ≤ L := by
        simpa [a', b'] using hx ⟨0, by omega⟩
      have hx1 : 0 ≤ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≤ c * L := by
        simpa [a', b'] using hx ⟨1, by omega⟩
      have hxrest : ∀ i : Fin d, 2 ≤ i.1 → a i ≤ x i ∧ x i ≤ b i := fun i h2 ↦ by
        simpa [a', b', show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, h2] using hx i
      rcases le_total (x ⟨1, by omega⟩) (c * x ⟨0, by omega⟩) with hle | hge
      · exact Or.inl ⟨fun _ ↦ hx0, fun _ ↦ ⟨hx1.1, hle⟩, hxrest⟩
      · refine Or.inr ⟨fun _ ↦ by rw [hφ0]; constructor <;> linarith,
          fun _ ↦ by rw [hφ1, hφ0]; constructor <;> linarith,
          fun i hi ↦ by rw [hφi x i hi]; exact hxrest i hi⟩
  have hinter : (volume : Measure (EuclideanSpaceDim d)) (T ∩ φ ⁻¹' T) = 0 :=
    measure_mono_null (fun x ⟨hxT, hxT'⟩ ↦ by
      have h1 := (hxT.2.1 (by omega)).2
      have h2 := (hxT'.2.1 (by omega)).2; rw [hφ1, hφ0] at h2
      have hexp : c * (L - x ⟨0, by omega⟩) = c * L - c * x ⟨0, by omega⟩ := by ring
      change x ⟨1, by omega⟩ = c * x ⟨0, by omega⟩
      linarith) (volume_linear_plane_eq_zero (fin0_ne_fin1 hd).symm c)
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_add_left volume v).comp σ.measurePreserving
  have hT_meas : MeasurableSet T := (isClosed_triangleBox d L c a b).measurableSet
  have hadd := measure_union_add_inter (μ := (volume : Measure (EuclideanSpaceDim d)))
    T (hφ_mp.measurable hT_meas)
  rw [hunion, hinter, add_zero, hφ_mp.measure_preimage hT_meas.nullMeasurableSet] at hadd
  have hT_ne : (volume : Measure (EuclideanSpaceDim d)) T ≠ ∞ :=
    ((measure_mono hT_sub).trans_lt (volume_closedBox_lt_top a' b')).ne
  have hreal_R : (volume : Measure (EuclideanSpaceDim d)).real (closedBox a' b') =
      2 * (volume : Measure (EuclideanSpaceDim d)).real T := by
    rw [Measure.real, Measure.real, hadd, ENNReal.toReal_add hT_ne hT_ne]; ring
  have hR_val : (volume : Measure (EuclideanSpaceDim d)).real (closedBox a' b') =
      c * L ^ 2 * ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), (b i - a i) := by
    rw [volume_real_closedBox hab', prod_split01 hd]
    have hprod_rest :
        ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), (b' i - a' i) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1), (b i - a i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have h2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
        simp [a', b', show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, h2]
    rw [hprod_rest]
    simp only [a', b', show ¬(2 : ℕ) ≤ 0 by decide, show ¬(2 : ℕ) ≤ 1 by decide,
      show ¬(1 : ℕ) = 0 by decide, ↓reduceIte]
    ring
  linarith

/-- Isometric affine embedding of $\mathbb{R}^{d-1}$ onto the hyperplane $\{x_k = c\}$. -/
private noncomputable def coordHyperplaneEmbed {d : ℕ} (hd : 1 ≤ d) (k : Fin d) (c : ℝ) :
    EuclideanSpaceDim (d - 1) → EuclideanSpaceDim d := fun y ↦
  let k' : Fin ((d - 1) + 1) := Fin.cast (by omega) k
  WithLp.toLp 2 fun i : Fin d ↦
    k'.insertNth (α := fun _ ↦ ℝ) c (fun j ↦ y j) (Fin.cast (by omega) i)

private lemma isometry_coordHyperplaneEmbed {d : ℕ} (hd : 1 ≤ d) (k : Fin d) (c : ℝ) :
    Isometry (coordHyperplaneEmbed hd k c) := by
  rw [isometry_iff_dist_eq]; intro y z; rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖coordHyperplaneEmbed hd k c y - coordHyperplaneEmbed hd k c z‖ ^ 2 =
      ‖y - z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr (by omega)
    let k' : Fin ((d - 1) + 1) := Fin.cast (by omega) k
    rw [Fintype.sum_equiv e.symm _
      (fun i ↦ ‖k'.insertNth (α := fun _ ↦ ℝ) c (fun j ↦ y j) i -
        k'.insertNth (α := fun _ ↦ ℝ) c (fun j ↦ z j) i‖ ^ 2)
      (fun i ↦ by simp [coordHyperplaneEmbed, e, k']), Fin.sum_univ_succAbove _ k']
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma mem_range_coordHyperplaneEmbed {d : ℕ} (hd : 1 ≤ d) (k : Fin d) (c : ℝ)
    {x : EuclideanSpaceDim d} (hx : x k = c) {M : ℝ} (hbound : ∀ i : Fin d, |x i| ≤ M) :
    x ∈ coordHyperplaneEmbed hd k c '' closedBox (fun _ ↦ -M) (fun _ ↦ M) := by
  let k' : Fin ((d - 1) + 1) := Fin.cast (by omega) k
  let y : EuclideanSpaceDim (d - 1) := WithLp.toLp 2 fun j : Fin (d - 1) ↦
    x (Fin.cast (by omega) (k'.succAbove j))
  refine ⟨y, fun j ↦ abs_le.mp (hbound _), ?_⟩
  ext i
  change k'.insertNth (α := fun _ ↦ ℝ) c (fun j ↦ y j) (Fin.cast (by omega) i) = x i
  by_cases hik : (Fin.cast (by omega) i : Fin ((d - 1) + 1)) = k'
  · rw [hik, Fin.insertNth_apply_same,
      show i = k from Fin.ext (by simpa [k'] using congrArg Fin.val hik), hx]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik
    rw [← hj, Fin.insertNth_apply_succAbove]
    exact congrArg (fun idx : Fin d ↦ x idx) (Fin.ext (by simpa using congrArg Fin.val hj))

private lemma hausdorff_coordHyperplane_lt_top {d : ℕ} (hd : 1 ≤ d) (k : Fin d) (c M : ℝ) :
    Measure.euclideanHausdorffMeasure (d - 1)
      (coordHyperplaneEmbed hd k c '' closedBox (fun _ ↦ -M) (fun _ ↦ M)) < ∞ := by
  rw [(isometry_coordHyperplaneEmbed hd k c).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]
  exact volume_closedBox_lt_top _ _

private lemma hausdorff_iUnion_coordHyperplanes_lt_top {d : ℕ} (hd : 1 ≤ d) (c M : ℝ) :
    Measure.euclideanHausdorffMeasure (d - 1)
      (⋃ k : Fin d, coordHyperplaneEmbed hd k c '' closedBox (fun _ ↦ -M) (fun _ ↦ M)) < ∞ := by
  rw [show (⋃ k : Fin d, coordHyperplaneEmbed hd k c '' closedBox (fun _ ↦ -M) (fun _ ↦ M)) =
      ⋃ k ∈ (Set.univ : Set (Fin d)),
        coordHyperplaneEmbed hd k c '' closedBox (fun _ ↦ -M) (fun _ ↦ M) by simp]
  exact measure_biUnion_lt_top (Set.toFinite _) fun k _ ↦ hausdorff_coordHyperplane_lt_top hd k c M

/-- Isometric linear embedding of $\mathbb{R}^{d-1}$ onto $\{x_1 = x_0 / 8\}$. -/
private noncomputable def hypHyperplaneEmbed {d : ℕ} (hd : 2 ≤ d) :
    EuclideanSpaceDim (d - 1) → EuclideanSpaceDim d := fun y ↦
  WithLp.toLp 2 fun i : Fin d ↦
    if i.1 = 0 then (8 / √65) * y ⟨0, by omega⟩
    else if i.1 = 1 then (1 / √65) * y ⟨0, by omega⟩
    else y ⟨i.1 - 1, by omega⟩

private lemma isometry_hypHyperplaneEmbed {d : ℕ} (hd : 2 ≤ d) :
    Isometry (hypHyperplaneEmbed hd) := by
  rw [isometry_iff_dist_eq]; intro y z; rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖hypHyperplaneEmbed hd y - hypHyperplaneEmbed hd z‖ ^ 2 = ‖y - z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_split01 hd,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (d - 1)))]
    have hfront :
        ‖(hypHyperplaneEmbed hd y - hypHyperplaneEmbed hd z) ⟨0, by omega⟩‖ ^ 2 +
          ‖(hypHyperplaneEmbed hd y - hypHyperplaneEmbed hd z) ⟨1, by omega⟩‖ ^ 2 =
          ‖(y - z) ⟨0, by omega⟩‖ ^ 2 := by
      have h0v : (hypHyperplaneEmbed hd y - hypHyperplaneEmbed hd z) ⟨0, by omega⟩ =
          (8 / √65) * (y ⟨0, by omega⟩ - z ⟨0, by omega⟩) := by simp [hypHyperplaneEmbed]; ring
      have h1v : (hypHyperplaneEmbed hd y - hypHyperplaneEmbed hd z) ⟨1, by omega⟩ =
          (1 / √65) * (y ⟨0, by omega⟩ - z ⟨0, by omega⟩) := by simp [hypHyperplaneEmbed]; ring
      rw [h0v, h1v]
      have h65 : (√(65 : ℝ)) ^ 2 = 65 := Real.sq_sqrt (by norm_num)
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 65)]
      nlinarith [h65]
    rw [hfront]; congr 1
    refine Finset.sum_bij
      (fun (i : Fin d) (hi : i ∈ Finset.univ.filter (fun i : Fin d ↦ 2 ≤ i.1)) ↦
        (⟨i.1 - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (d - 1))) ?_ ?_ ?_ ?_
    · intro i hi; have h2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : 2 ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
      have h2 : 2 ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro j hj
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by simp)⟩
    · intro i hi; have h2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      simp [hypHyperplaneEmbed, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Shared lower-bound lemma for positive boundary area via an embedded positive-volume face on
`{x_0 = c}` where `x_0 ≤ c` holds on all of `Ω`. -/
private lemma boundaryArea_pos_of_top_face {d : ℕ} (hd : 3 ≤ d) {Ω : Set (EuclideanSpaceDim d)}
    (hlt : Measure.euclideanHausdorffMeasure (d - 1) (frontier Ω) < ∞)
    (c : ℝ) (hmax : ∀ x ∈ Ω, x ⟨0, by omega⟩ ≤ c) (a b : Fin (d - 1) → ℝ)
    (hab_lt : ∀ j, a j < b j)
    (hface : coordHyperplaneEmbed (by omega) ⟨0, by omega⟩ c '' closedBox a b ⊆ Ω) :
    0 < boundaryArea d Ω := by
  have hd1 : 1 ≤ d := by omega
  let i0 : Fin d := ⟨0, by omega⟩
  have hsub : coordHyperplaneEmbed hd1 i0 c '' closedBox a b ⊆ frontier Ω := by
    rintro _ ⟨y, hy, rfl⟩
    let x := coordHyperplaneEmbed hd1 i0 c y
    have hx0 : x i0 = c := by
      change (Fin.cast (by omega) i0 : Fin ((d - 1) + 1)).insertNth (α := fun _ ↦ ℝ) c
        (fun j ↦ y j) (Fin.cast (by omega) i0) = c
      exact Fin.insertNth_apply_same _ _ _
    refine ⟨subset_closure (hface ⟨y, hy, rfl⟩), fun hxint ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxint
    rcases hxint with ⟨ε, hε, hball⟩
    let z : EuclideanSpaceDim d := x + (ε / 2) • EuclideanSpace.single i0 (1 : ℝ)
    have hz_ball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm,
        show z - x = (ε / 2) • EuclideanSpace.single i0 (1 : ℝ) by simp [z],
        norm_smul, norm_euclidean_single_one, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
      linarith
    have hz0 : z i0 ≤ c := hmax z (hball hz_ball)
    have hz0_eq : z i0 = c + ε / 2 := by
      change x i0 + (ε / 2) * (EuclideanSpace.single i0 (1 : ℝ)) i0 = c + ε / 2; simp [hx0]
    linarith
  have hbox_pos : 0 < (volume : Measure (EuclideanSpaceDim (d - 1))).real (closedBox a b) := by
    rw [volume_real_closedBox fun j ↦ (hab_lt j).le]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab_lt j)
  have hmeas_pos : 0 < Measure.euclideanHausdorffMeasure (d - 1) (frontier Ω) := by
    have hface_pos : 0 < Measure.euclideanHausdorffMeasure (d - 1)
        (coordHyperplaneEmbed hd1 i0 c '' closedBox a b) := by
      rw [(isometry_coordHyperplaneEmbed hd1 i0 c).euclideanHausdorffMeasure_image,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]
      exact (ENNReal.toReal_pos_iff.mp hbox_pos).1
    exact hface_pos.trans_le (measure_mono hsub)
  rw [boundaryArea_def, Measure.real]
  exact ENNReal.toReal_pos hmeas_pos.ne' hlt.ne

/-- Any bounded convex body containing an interior ball satisfies Assumption I. -/
private lemma satisfiesAssumptionI_of_convex_ball_subset {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpaceDim d)} (hconv : Convex ℝ Ω) (p₀ : EuclideanSpaceDim d)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) (hball : Metric.ball p₀ ρ ⊆ Ω)
    (hsub : Ω ⊆ Metric.ball p₀ D) :
    SatisfiesAssumptionI d Ω := by
  rw [satisfiesAssumptionI_iff]
  refine ⟨(ρ / (D + ρ)) ^ d, pow_pos (div_pos hρ (by linarith)) d, D + ρ, by linarith,
    fun r hr0 hrr0 x hx ↦ ?_⟩
  let t : ℝ := r / (D + ρ)
  have ht0 : 0 < t := div_pos hr0 (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr hrr0
  let q : EuclideanSpaceDim d := (1 - t) • x + t • p₀
  have hsub_inter : Metric.ball q (t * ρ) ⊆ Metric.ball x r ∩ Ω := by
    intro z hz
    rw [Metric.mem_ball] at hz
    let y : EuclideanSpaceDim d := p₀ + t⁻¹ • (z - q)
    have hy_ball : y ∈ Metric.ball p₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show y - p₀ = t⁻¹ • (z - q) by simp [y],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
      have hzq : ‖z - q‖ < t * ρ := by rwa [← dist_eq_norm]
      calc t⁻¹ * ‖z - q‖ < t⁻¹ * (t * ρ) := mul_lt_mul_of_pos_left hzq (inv_pos.mpr ht0)
        _ = ρ := by field_simp [ht0.ne']
    have hz_eq : z = (1 - t) • x + t • y := by
      dsimp only [y, q]; rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
    refine ⟨?_, hz_eq ▸ hconv hx (hball hy_ball) (by linarith) ht0.le (by ring)⟩
    rw [Metric.mem_ball, dist_eq_norm,
      show z - x = t • (y - x) by rw [hz_eq, sub_smul, one_smul]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hyx : ‖y - x‖ < D + ρ := by
      calc ‖y - x‖ = dist y x := (dist_eq_norm y x).symm
        _ ≤ dist y p₀ + dist p₀ x := dist_triangle y p₀ x
        _ = dist y p₀ + dist x p₀ := by rw [dist_comm p₀ x]
        _ < ρ + D := add_lt_add hy_ball (hsub hx)
        _ = D + ρ := add_comm _ _
    calc t * ‖y - x‖ < t * (D + ρ) := mul_lt_mul_of_pos_left hyx ht0
      _ = r := by dsimp [t]; field_simp [(by linarith : D + ρ ≠ 0)]
  rw [ballRegionVolume_def]
  have hfin : (volume : Measure (EuclideanSpaceDim d)) (Metric.ball x r ∩ Ω) < ∞ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top
  have hmono := measureReal_mono hsub_inter hfin.ne
  rw [volume_real_ball_eq_ballVolume hd q (mul_pos ht0 hρ).le] at hmono
  rw [ballVolume_eq_unitBallVolume_mul_pow] at hmono ⊢
  rw [show t * ρ = (ρ / (D + ρ)) * r by dsimp [t]; ring, mul_pow] at hmono
  linarith

/-- Closed and open balls have the same intersection volume with any subset $\Omega$. -/
theorem volume_real_closedBall_inter_eq_ball_inter {d : ℕ} (hd : 0 < d)
    (Ω : Set (EuclideanSpaceDim d)) (x : EuclideanSpaceDim d) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (EuclideanSpaceDim d)).real (Metric.closedBall x R ∩ Ω) =
      (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x R ∩ Ω) := by
  have hvol_eq : (volume : Measure (EuclideanSpaceDim d)) (Metric.closedBall x R) =
      volume (Metric.ball x R) :=
    (ENNReal.toReal_eq_toReal_iff' measure_closedBall_lt_top.ne measure_ball_lt_top.ne).mp
      ((volume_real_closedBall_eq_ballVolume hd x hR).trans
        (volume_real_ball_eq_ballVolume hd x hR).symm)
  have hdiff_zero : (volume : Measure (EuclideanSpaceDim d))
      (Metric.closedBall x R \ Metric.ball x R) = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, hvol_eq, tsub_self]
  have hle1 : (volume : Measure (EuclideanSpaceDim d)) (Metric.ball x R ∩ Ω) ≤
      volume (Metric.closedBall x R ∩ Ω) :=
    measure_mono (Set.inter_subset_inter_left Ω Metric.ball_subset_closedBall)
  have hle2 : (volume : Measure (EuclideanSpaceDim d)) (Metric.closedBall x R ∩ Ω) ≤
      volume (Metric.ball x R ∩ Ω) := by
    calc volume (Metric.closedBall x R ∩ Ω)
      ≤ volume ((Metric.ball x R ∩ Ω) ∪ (Metric.closedBall x R \ Metric.ball x R)) :=
        measure_mono fun y ⟨hyc, hyΩ⟩ ↦ by
          by_cases hyb : y ∈ Metric.ball x R <;> [exact Or.inl ⟨hyb, hyΩ⟩; exact Or.inr ⟨hyc, hyb⟩]
      _ ≤ volume (Metric.ball x R ∩ Ω) + volume (Metric.closedBall x R \ Metric.ball x R) :=
        measure_union_le _ _
      _ = volume (Metric.ball x R ∩ Ω) := by rw [hdiff_zero, add_zero]
  rw [Measure.real, Measure.real, le_antisymm hle2 hle1]

private lemma volume_real_ball_inter_le_of_null_axes {d : ℕ} (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpaceDim d)} (x' : EuclideanSpaceDim d) (R : ℝ)
    (hsub : Metric.ball x' R ∩ Ω ⊆
      (Metric.ball x' R ∩ W) ∪ {y : EuclideanSpaceDim d | y ⟨0, by omega⟩ = 0} ∪
        {y : EuclideanSpaceDim d | y ⟨1, by omega⟩ = 0}) :
    (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' R ∩ Ω) ≤
      (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' R ∩ W) := by
  have hle : (volume : Measure (EuclideanSpaceDim d)) (Metric.ball x' R ∩ Ω) ≤
      volume (Metric.ball x' R ∩ W) := by
    calc volume (Metric.ball x' R ∩ Ω)
      ≤ volume (((Metric.ball x' R ∩ W) ∪ {y : EuclideanSpaceDim d | y ⟨0, by omega⟩ = 0}) ∪
          {y : EuclideanSpaceDim d | y ⟨1, by omega⟩ = 0}) := measure_mono hsub
      _ ≤ volume ((Metric.ball x' R ∩ W) ∪ {y : EuclideanSpaceDim d | y ⟨0, by omega⟩ = 0}) +
          volume {y : EuclideanSpaceDim d | y ⟨1, by omega⟩ = 0} := measure_union_le _ _
      _ ≤ (volume (Metric.ball x' R ∩ W) + volume {y : EuclideanSpaceDim d | y ⟨0, by omega⟩ = 0}) +
          volume {y : EuclideanSpaceDim d | y ⟨1, by omega⟩ = 0} := by
        gcongr; exact measure_union_le _ _
      _ = volume (Metric.ball x' R ∩ W) := by
        rw [volume_coord_eq_zero ⟨0, by omega⟩, volume_coord_eq_zero ⟨1, by omega⟩,
          add_zero, add_zero]
  exact ENNReal.toReal_mono ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    hle

/-! ### Part 1: The Sharp Right-Triangular Prism `prismRegion d` -/

/-- The unit-volume sharp right-triangular prism in $\mathbb{R}^d$:
$0 \le x_0 \le 4$, $0 \le x_1 \le x_0 / 8$, and $0 \le x_i \le 1$ for $i \ge 2$. -/
def prismRegion (d : ℕ) : Set (EuclideanSpaceDim d) :=
  {x | (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ 4) ∧
       (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
         x ⟨1, h1⟩ ≤ x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 8) ∧
       (∀ i : Fin d, 2 ≤ i.1 → 0 ≤ x i ∧ x i ≤ 1)}

theorem mem_prismRegion_iff (d : ℕ) (x : EuclideanSpaceDim d) :
    x ∈ prismRegion d ↔
      (∀ h0 : 0 < d, 0 ≤ x ⟨0, h0⟩ ∧ x ⟨0, h0⟩ ≤ 4) ∧
      (∀ h1 : 1 < d, 0 ≤ x ⟨1, h1⟩ ∧
        x ⟨1, h1⟩ ≤ x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 8) ∧
      (∀ i : Fin d, 2 ≤ i.1 → 0 ≤ x i ∧ x i ≤ 1) := by rfl

private lemma prismRegion_eq_triangleBox (d : ℕ) :
    prismRegion d = triangleBox d 4 (1 / 8) (fun _ ↦ 0) (fun _ ↦ 1) := by
  ext x; rw [mem_prismRegion_iff]; simp only [triangleBox, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;>
    exact ⟨h0, fun h ↦ ⟨(h1 h).1, by linarith [(h1 h).2]⟩, h2⟩

theorem isClosed_prismRegion (d : ℕ) : IsClosed (prismRegion d) :=
  prismRegion_eq_triangleBox d ▸ isClosed_triangleBox d 4 (1 / 8) _ _

theorem isCompact_prismRegion (d : ℕ) : IsCompact (prismRegion d) := by
  refine isCompact_of_isClosed_coord_bounds (isClosed_prismRegion d) (by norm_num : (0 : ℝ) ≤ 4)
    fun x hx i ↦ ?_
  rw [mem_prismRegion_iff] at hx
  by_cases hi0 : i.1 = 0
  · have h0 : 0 < d := by omega
    rw [show i = ⟨0, h0⟩ from Fin.ext hi0]
    have ⟨hl, hu⟩ := hx.1 h0; rw [abs_of_nonneg hl]; exact hu
  · by_cases hi1 : i.1 = 1
    · have h1 : 1 < d := by omega
      rw [show i = ⟨1, h1⟩ from Fin.ext hi1]
      have ⟨hl, hu⟩ := hx.2.1 h1; have ⟨_, hu0⟩ := hx.1 (by omega)
      rw [abs_of_nonneg hl]; linarith
    · have ⟨hl, hu⟩ := hx.2.2 i (by omega); rw [abs_of_nonneg hl]; linarith

theorem convex_prismRegion (d : ℕ) : Convex ℝ (prismRegion d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_prismRegion_iff] at hx hy ⊢
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun i hi ↦ ?_⟩
  · have ⟨_, _⟩ := hx.1 h0; have ⟨_, _⟩ := hy.1 h0
    change 0 ≤ a * x ⟨0, h0⟩ + b * y ⟨0, h0⟩ ∧ a * x ⟨0, h0⟩ + b * y ⟨0, h0⟩ ≤ 4
    constructor <;> nlinarith
  · have ⟨_, _⟩ := hx.2.1 h1; have ⟨_, _⟩ := hy.2.1 h1
    change 0 ≤ a * x ⟨1, h1⟩ + b * y ⟨1, h1⟩ ∧
      a * x ⟨1, h1⟩ + b * y ⟨1, h1⟩ ≤
        (a * x ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ +
          b * y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩) / 8
    constructor <;> nlinarith
  · have ⟨_, _⟩ := hx.2.2 i hi; have ⟨_, _⟩ := hy.2.2 i hi
    change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
    constructor <;> nlinarith

theorem isSimplyConnected_prismRegion (d : ℕ) : IsSimplyConnected (prismRegion d) :=
  (convex_prismRegion d).isSimplyConnected
    ⟨0, (mem_prismRegion_iff d 0).mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

theorem volume_real_prismRegion {d : ℕ} (hd : 3 ≤ d) :
    (volume : Measure (EuclideanSpaceDim d)).real (prismRegion d) = 1 := by
  rw [prismRegion_eq_triangleBox, volume_real_triangleBox (by omega) (by norm_num) (by norm_num)
    _ _ (fun _ _ ↦ by norm_num)]
  norm_num

theorem boundaryArea_prismRegion_lt_top {d : ℕ} (hd : 3 ≤ d) :
    Measure.euclideanHausdorffMeasure (d - 1) (frontier (prismRegion d)) < ∞ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let ev := fun i : Fin d ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  let U : Set (EuclideanSpaceDim d) :=
    {x | (0 < x i0 ∧ x i0 < 4) ∧ (0 < x i1 ∧ x i1 < x i0 / 8) ∧
         (∀ i : Fin d, 2 ≤ i.1 → 0 < x i ∧ x i < 1)}
  have hU_open : IsOpen U := by
    have hU_eq : U =
        ({x : EuclideanSpaceDim d | (0 : ℝ) < x i0} ∩
          {x : EuclideanSpaceDim d | x i0 < (4 : ℝ)}) ∩
        (({x : EuclideanSpaceDim d | (0 : ℝ) < x i1} ∩
          {x : EuclideanSpaceDim d | x i1 < x i0 / 8}) ∩
          {x : EuclideanSpaceDim d | ∀ i : Fin d, 2 ≤ i.1 → 0 < x i ∧ x i < 1}) := by
      ext x; rfl
    rw [hU_eq]
    refine ((isOpen_lt continuous_const (ev i0)).inter (isOpen_lt (ev i0) continuous_const)).inter
      (((isOpen_lt continuous_const (ev i1)).inter
        (isOpen_lt (ev i1) ((ev i0).div_const 8))).inter ?_)
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ by
      rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun _ ↦ isOpen_Ioo.preimage (ev i)
  have hU_sub : U ⊆ prismRegion d := fun x ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, hrest⟩ ↦
    (mem_prismRegion_iff d x).mpr ⟨fun _ ↦ ⟨h0l.le, h0u.le⟩, fun _ ↦ ⟨h1l.le, h1u.le⟩,
      fun i hi ↦ ⟨(hrest i hi).1.le, (hrest i hi).2.le⟩⟩
  have hfront_sub : frontier (prismRegion d) ⊆
      (coordHyperplaneEmbed hd1 i0 4 '' closedBox (fun _ ↦ -5) (fun _ ↦ 5)) ∪
      (hypHyperplaneEmbed hd2 '' closedBox (fun _ ↦ -5) (fun _ ↦ 5)) ∪
      (⋃ k : Fin d, coordHyperplaneEmbed hd1 k 0 '' closedBox (fun _ ↦ -5) (fun _ ↦ 5)) ∪
      (⋃ k : Fin d, coordHyperplaneEmbed hd1 k 1 '' closedBox (fun _ ↦ -5) (fun _ ↦ 5)) := by
    intro x hx
    have hxP : x ∈ prismRegion d := by
      rw [frontier, (isClosed_prismRegion d).closure_eq] at hx; exact hx.1
    have hxnU : x ∉ U := fun h ↦ hx.2 (interior_maximal hU_sub hU_open h)
    rw [mem_prismRegion_iff] at hxP
    have hbound : ∀ i : Fin d, |x i| ≤ 5 := fun i ↦ by
      by_cases hi0 : i.1 = 0
      · rw [show i = i0 from Fin.ext hi0]; have ⟨hl, hu⟩ := hxP.1 (by omega)
        rw [abs_of_nonneg hl]; linarith
      · by_cases hi1 : i.1 = 1
        · rw [show i = i1 from Fin.ext hi1]
          have ⟨hl, hu⟩ := hxP.2.1 (by omega); have ⟨_, hu0⟩ := hxP.1 (by omega)
          rw [abs_of_nonneg hl]; linarith
        · have ⟨hl, hu⟩ := hxP.2.2 i (by omega); rw [abs_of_nonneg hl]; linarith
    have ⟨hx0l, hx0u⟩ := hxP.1 (by omega); have ⟨hx1l, hx1u⟩ := hxP.2.1 (by omega)
    by_cases h0eq : x i0 = 4
    · exact Or.inl (Or.inl (Or.inl (mem_range_coordHyperplaneEmbed hd1 i0 4 h0eq hbound)))
    · by_cases h1eq0 : x i1 = 0
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨i1, mem_range_coordHyperplaneEmbed hd1 i1 0 h1eq0 hbound⟩))
      · by_cases h1eq : x i1 = x i0 / 8
        · refine Or.inl (Or.inl (Or.inr ?_))
          let y : EuclideanSpaceDim (d - 1) := WithLp.toLp 2 fun j : Fin (d - 1) ↦
            if j.1 = 0 then (√65 / 8) * x i0 else x ⟨j.1 + 1, by omega⟩
          refine ⟨y, fun j ↦ ?_, ?_⟩
          · by_cases hj0 : j.1 = 0
            · simp only [y, hj0, ↓reduceIte]
              have hsqrt65 : √(65 : ℝ) ≤ 10 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              have hnn : 0 ≤ (√65 / 8) * x i0 := by positivity
              constructor <;> nlinarith
            · simp only [y, hj0, ↓reduceIte]; exact abs_le.mp (hbound ⟨j.1 + 1, by omega⟩)
          · ext i; have h65 : √(65 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
            by_cases hi0 : i.1 = 0
            · rw [show i = i0 from Fin.ext hi0]
              simp only [hypHyperplaneEmbed, y, ↓reduceIte, i0]; field_simp [h65]
            · by_cases hi1 : i.1 = 1
              · rw [show i = i1 from Fin.ext hi1]
                change (1 / √65) * ((√65 / 8) * x i0) = x i1; rw [h1eq]; field_simp [h65]
              · have hne : i.1 - 1 ≠ 0 := by omega
                simp only [hypHyperplaneEmbed, y, hi0, hi1, hne, ↓reduceIte]
                exact congrArg (fun idx : Fin d ↦ x idx) (Fin.ext (by dsimp; omega))
        · have hx0pos : 0 < x i0 := by
            rcases lt_or_eq_of_le hx0l with h | h
            · exact h
            · exfalso; apply h1eq0; linarith
          have hex : ∃ k : Fin d, 2 ≤ k.1 ∧ (x k = 0 ∨ x k = 1) := by
            by_contra hall; push Not at hall; apply hxnU
            refine ⟨⟨hx0pos, lt_of_le_of_ne hx0u h0eq⟩,
              ⟨lt_of_le_of_ne hx1l (Ne.symm h1eq0), lt_of_le_of_ne hx1u h1eq⟩, fun k hk ↦ ?_⟩
            have ⟨hkl, hku⟩ := hxP.2.2 k hk
            exact ⟨lt_of_le_of_ne hkl (Ne.symm (hall k hk).1), lt_of_le_of_ne hku (hall k hk).2⟩
          rcases hex with ⟨k, _, hk0 | hk1⟩
          · exact Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨k, mem_range_coordHyperplaneEmbed hd1 k 0 hk0 hbound⟩))
          · exact Or.inr (Set.mem_iUnion.mpr
              ⟨k, mem_range_coordHyperplaneEmbed hd1 k 1 hk1 hbound⟩)
  refine (measure_mono hfront_sub).trans_lt ?_
  have hlt2 : Measure.euclideanHausdorffMeasure (d - 1)
      (hypHyperplaneEmbed hd2 '' closedBox (fun _ ↦ -5) (fun _ ↦ 5)) < ∞ := by
    rw [(isometry_hypHyperplaneEmbed hd2).euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]
    exact volume_closedBox_lt_top _ _
  exact measure_union_lt_top
    (measure_union_lt_top
      (measure_union_lt_top (hausdorff_coordHyperplane_lt_top hd1 i0 4 5) hlt2)
      (hausdorff_iUnion_coordHyperplanes_lt_top hd1 0 5))
    (hausdorff_iUnion_coordHyperplanes_lt_top hd1 1 5)

theorem boundaryArea_prismRegion_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < boundaryArea d (prismRegion d) := by
  let a : Fin (d - 1) → ℝ := fun _ ↦ 0
  let b : Fin (d - 1) → ℝ := fun j ↦ if j.1 = 0 then 1 / 2 else 1
  refine boundaryArea_pos_of_top_face hd (boundaryArea_prismRegion_lt_top hd) 4
    (fun x hx ↦ ((mem_prismRegion_iff d x).mp hx).1 (by omega) |>.2) a b
    (fun j ↦ by by_cases h : j.1 = 0 <;> simp [a, b, h]) ?_
  rintro _ ⟨y, hy, rfl⟩
  let i0 : Fin d := ⟨0, by omega⟩
  have hx0 : coordHyperplaneEmbed (by omega) i0 4 y i0 = 4 := by
    change (Fin.cast (by omega) i0 : Fin ((d - 1) + 1)).insertNth (α := fun _ ↦ ℝ) 4
      (fun j ↦ y j) (Fin.cast (by omega) i0) = 4
    exact Fin.insertNth_apply_same _ _ _
  have hx_succ : ∀ j : Fin (d - 1),
      coordHyperplaneEmbed (by omega) i0 4 y ⟨j.1 + 1, by have := j.2; omega⟩ = y j := fun j ↦ by
    have hj := j.2
    change (Fin.cast (by omega) i0 : Fin ((d - 1) + 1)).insertNth (α := fun _ ↦ ℝ) 4
      (fun k ↦ y k) (Fin.cast (by omega) (⟨j.1 + 1, by omega⟩ : Fin d)) = y j
    have hcast : (Fin.cast (by omega) (⟨j.1 + 1, by omega⟩ : Fin d) : Fin ((d - 1) + 1)) =
        (Fin.cast (by omega) i0 : Fin ((d - 1) + 1)).succAbove j :=
      Fin.ext (by simp [Fin.succAbove, i0])
    rw [hcast, Fin.insertNth_apply_succAbove]
  rw [mem_prismRegion_iff]
  refine ⟨fun _ ↦ ⟨by linarith [hx0], by linarith [hx0]⟩, fun _ ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 := hx_succ ⟨0, by omega⟩; have hy0 := hy ⟨0, by omega⟩
    simp only [a, b, ↓reduceIte] at hy0
    change 0 ≤ coordHyperplaneEmbed (by omega) i0 4 y ⟨1, by omega⟩ ∧
      coordHyperplaneEmbed (by omega) i0 4 y ⟨1, by omega⟩ ≤
        coordHyperplaneEmbed (by omega) i0 4 y i0 / 8
    rw [h1, hx0]; constructor <;> linarith
  · have hi' : i = ⟨i.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi', hx_succ ⟨i.1 - 1, by omega⟩]
    simpa [a, b, show i.1 - 1 ≠ 0 by omega] using hy ⟨i.1 - 1, by omega⟩

theorem isUnitVolumeCompactRegion_prismRegion {d : ℕ} (hd : 3 ≤ d) :
    IsUnitVolumeCompactRegion d (prismRegion d) where
  isCompact := isCompact_prismRegion d
  volume_eq_one := volume_real_prismRegion hd
  boundaryArea_pos := boundaryArea_prismRegion_pos hd
  boundaryArea_lt_top := boundaryArea_prismRegion_lt_top hd

theorem satisfiesAssumptionI_prismRegion {d : ℕ} (hd : 3 ≤ d) :
    SatisfiesAssumptionI d (prismRegion d) := by
  let p₀ : EuclideanSpaceDim d := WithLp.toLp 2 fun i : Fin d ↦
    if i.1 = 0 then 2 else if i.1 = 1 then 1 / 8 else 1 / 2
  refine satisfiesAssumptionI_of_convex_ball_subset (by omega) (convex_prismRegion d) p₀
    (ρ := 1 / 16) (D := 4 * √(d : ℝ) + 1) (by norm_num) (by positivity) ?_ ?_
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcoord : ∀ i : Fin d, |y i - p₀ i| < 1 / 16 := fun i ↦
      (show |y i - p₀ i| ≤ ‖y - p₀‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - p₀) i).trans_lt hy
    rw [mem_prismRegion_iff]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun i hi ↦ ?_⟩
    · have h := abs_lt.mp (hcoord ⟨0, h0⟩)
      simp only [p₀, ↓reduceIte] at h; constructor <;> linarith
    · have h0' := abs_lt.mp (hcoord ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩)
      have h1' := abs_lt.mp (hcoord ⟨1, h1⟩)
      simp only [p₀, ↓reduceIte, show ¬(1 : ℕ) = 0 from by decide] at h0' h1'
      constructor <;> linarith
    · have h := abs_lt.mp (hcoord i)
      simp only [p₀, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, ↓reduceIte] at h
      constructor <;> linarith
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm]; rw [mem_prismRegion_iff] at hx
    have hle : ‖x - p₀‖ ≤ 4 * √(d : ℝ) := norm_le_of_coord_le (by norm_num) fun i ↦ by
      rw [PiLp.sub_apply]
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        have ⟨hl, hu⟩ := hx.1 (by omega); simp only [p₀, ↓reduceIte]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · by_cases hi1 : i.1 = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]
          have ⟨hl, hu⟩ := hx.2.1 (by omega); have ⟨_, hu0⟩ := hx.1 (by omega)
          simp only [p₀, show ¬(1 : ℕ) = 0 from by decide, ↓reduceIte]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have ⟨hl, hu⟩ := hx.2.2 i (by omega)
          simp only [p₀, hi0, hi1, ↓reduceIte]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-! ### Part 2: 12-Isometry Wedge Ball-Volume Upper Bound -/

/-- The open sharp wedge $\{y \in \mathbb{R}^d : 0 < y_0,\; 0 < y_1 < y_0 / 4\}$. -/
def sharpWedge (d : ℕ) : Set (EuclideanSpaceDim d) :=
  {y | ∀ h1 : 1 < d,
    0 < y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ ∧
    0 < y ⟨1, h1⟩ ∧
    y ⟨1, h1⟩ < y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 4}

theorem mem_sharpWedge_iff (d : ℕ) (y : EuclideanSpaceDim d) :
    y ∈ sharpWedge d ↔
      ∀ h1 : 1 < d,
        0 < y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ ∧
        0 < y ⟨1, h1⟩ ∧
        y ⟨1, h1⟩ < y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 4 := by rfl

private lemma isOpen_sharpWedge (d : ℕ) : IsOpen (sharpWedge d) := by
  let ev := fun i : Fin d ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  rw [show sharpWedge d = ⋂ h1 : 1 < d,
      {y : EuclideanSpaceDim d | 0 < y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩} ∩
      ({y : EuclideanSpaceDim d | 0 < y ⟨1, h1⟩} ∩
       {y : EuclideanSpaceDim d | y ⟨1, h1⟩ < y ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩ / 4}) by
    ext y; simp [sharpWedge]]
  exact isOpen_iInter_of_finite fun h1 ↦
    (isOpen_lt continuous_const (ev _)).inter
      ((isOpen_lt continuous_const (ev _)).inter (isOpen_lt (ev _) ((ev _).div_const 4)))

private noncomputable def signIso {d : ℕ} (hd : 2 ≤ d) (s₀ s₁ : Bool) :
    EuclideanSpaceDim d ≃ₗᵢ[ℝ] EuclideanSpaceDim d :=
  let a : ℝ := if s₀ then 1 else -1
  let e : ℝ := if s₁ then 1 else -1
  planeIso hd a 0 0 e (by cases s₀ <;> simp [a]) (by cases s₁ <;> simp [e]) (by ring)
    (by cases s₀ <;> simp [a]) (by cases s₁ <;> simp [e]) (by ring)

private noncomputable def sectorIso {d : ℕ} (hd : 2 ≤ d) (k : Fin 3) :
    EuclideanSpaceDim d ≃ₗᵢ[ℝ] EuclideanSpaceDim d :=
  match k with
  | ⟨0, _⟩ => planeIso hd 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => planeIso hd (4 / 5) (-3 / 5) (3 / 5) (4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | ⟨2, _⟩ => planeIso hd 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

private noncomputable def twelveIso {d : ℕ} (hd : 2 ≤ d) (idx : Fin 3 × Bool × Bool) :
    EuclideanSpaceDim d ≃ₗᵢ[ℝ] EuclideanSpaceDim d :=
  (sectorIso hd idx.1).trans (signIso hd idx.2.1 idx.2.2)

private lemma sectorIso_maps_pos {d : ℕ} (hd : 2 ≤ d) (k : Fin 3) {y : EuclideanSpaceDim d}
    (hy : y ∈ sharpWedge d) :
    0 < sectorIso hd k y ⟨0, by omega⟩ ∧ 0 < sectorIso hd k y ⟨1, by omega⟩ := by
  have ⟨hy0, hy1, hylt⟩ := (mem_sharpWedge_iff d y).mp hy (by omega)
  fin_cases k <;>
    (simp only [sectorIso, planeIso_apply_zero, planeIso_apply_one]; constructor <;> linarith)

private lemma pairwise_disjoint_twelveIso_sharpWedge {d : ℕ} (hd : 2 ≤ d) :
    Pairwise (fun i j : Fin 3 × Bool × Bool ↦
      Disjoint (twelveIso hd i '' sharpWedge d) (twelveIso hd j '' sharpWedge d)) := by
  intro ⟨k₁, s₁₀, s₁₁⟩ ⟨k₂, s₂₀, s₂₁⟩ hne
  rw [Set.disjoint_left]
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
  have h1pos := sectorIso_maps_pos hd k₁ hy₁
  have h2pos := sectorIso_maps_pos hd k₂ hy₂
  have h0eq : (twelveIso hd (k₁, s₁₀, s₁₁) y₁) ⟨0, by omega⟩ =
      (twelveIso hd (k₂, s₂₀, s₂₁) y₂) ⟨0, by omega⟩ := by rw [heq]
  have h1eq : (twelveIso hd (k₁, s₁₀, s₁₁) y₁) ⟨1, by omega⟩ =
      (twelveIso hd (k₂, s₂₀, s₂₁) y₂) ⟨1, by omega⟩ := by rw [heq]
  simp only [twelveIso, LinearIsometryEquiv.trans_apply, signIso, planeIso_apply_zero,
    planeIso_apply_one, zero_mul, add_zero, zero_add] at h0eq h1eq
  have hs0 : s₁₀ = s₂₀ := by
    cases s₁₀ <;> cases s₂₀ <;> first | rfl | (simp at h0eq; linarith [h1pos.1, h2pos.1])
  have hs1 : s₁₁ = s₂₁ := by
    cases s₁₁ <;> cases s₂₁ <;> first | rfl | (simp at h1eq; linarith [h1pos.2, h2pos.2])
  subst hs0; subst hs1
  have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
  have hsec_eq : sectorIso hd k₁ y₁ = sectorIso hd k₂ y₂ := (signIso hd s₁₀ s₁₁).injective heq.symm
  have hsec0 : (sectorIso hd k₁ y₁) ⟨0, by omega⟩ = (sectorIso hd k₂ y₂) ⟨0, by omega⟩ := by
    rw [hsec_eq]
  have hsec1 : (sectorIso hd k₁ y₁) ⟨1, by omega⟩ = (sectorIso hd k₂ y₂) ⟨1, by omega⟩ := by
    rw [hsec_eq]
  have ⟨ha0, ha1, halt⟩ := (mem_sharpWedge_iff d y₁).mp hy₁ (by omega)
  have ⟨hb0, hb1, hblt⟩ := (mem_sharpWedge_iff d y₂).mp hy₂ (by omega)
  fin_cases k₁ <;> fin_cases k₂ <;> first
    | exact hk rfl
    | (simp only [sectorIso, planeIso_apply_zero, planeIso_apply_one] at hsec0 hsec1; linarith)

private lemma volume_real_ball_inter_le_of_isometries {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    (U : ι → EuclideanSpaceDim d ≃ₗᵢ[ℝ] EuclideanSpaceDim d)
    {W : Set (EuclideanSpaceDim d)} (hW : IsOpen W)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i '' W) (U j '' W))
    {R : ℝ} (hR : 0 < R) (x' : EuclideanSpaceDim d) (hfix : ∀ i, U i x' = x') :
    (Fintype.card ι : ℝ) *
      (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' R ∩ W) ≤
      ballVolume d R := by
  let S : ι → Set (EuclideanSpaceDim d) := fun i ↦ U i '' (Metric.ball x' R ∩ W)
  have hS_sub : ∀ i, S i ⊆ Metric.ball x' R := fun i z ⟨y, ⟨hyb, _⟩, hyz⟩ ↦ by
    rw [← hyz, Metric.mem_ball, ← hfix i, (U i).isometry.dist_eq]; exact hyb
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    ((U i).toHomeomorph.isOpenMap _ (isOpen_ball.inter hW)).measurableSet
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset ι) S := fun i _ j _ hij ↦
    (hdisj hij).mono (Set.image_mono Set.inter_subset_right) (Set.image_mono Set.inter_subset_right)
  have hS_vol : ∀ i, (volume : Measure (EuclideanSpaceDim d)) (S i) =
      volume (Metric.ball x' R ∩ W) := fun i ↦ by
    have hpre : S i = (U i).symm ⁻¹' (Metric.ball x' R ∩ W) := by
      ext z; simp only [S, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa using hy, fun hz ↦ ⟨(U i).symm z, hz, by simp⟩⟩
    rw [hpre, (U i).symm.measurePreserving.measure_preimage
      (isOpen_ball.inter hW).measurableSet.nullMeasurableSet]
  have hsum_le :
      (Fintype.card ι : ℝ≥0∞) *
        (volume : Measure (EuclideanSpaceDim d)) (Metric.ball x' R ∩ W) ≤
        volume (Metric.ball x' R) := by
    calc (Fintype.card ι : ℝ≥0∞) * volume (Metric.ball x' R ∩ W)
      = ∑ i : ι, volume (S i) := by simp [hS_vol]
      _ = volume (⋃ i ∈ (Finset.univ : Finset ι), S i) := by
        rw [measure_biUnion_finset hS_disj fun i _ ↦ hS_meas i]
      _ ≤ volume (Metric.ball x' R) := measure_mono (Set.iUnion₂_subset fun i _ ↦ hS_sub i)
  have htoReal := ENNReal.toReal_mono measure_ball_lt_top.ne hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real, ← Measure.real,
    volume_real_ball_eq_ballVolume hd x' hR.le] at htoReal
  exact htoReal

/-- **12-Isometry Wedge Ball-Volume Upper Bound**: for any point `x'` on the $(d-2)$-dimensional
sharp edge $\{x_0 = x_1 = 0\}$ of `prismRegion d` and any $R > 0$,
$|B(x', R) \cap \Omega_{\mathrm{prism}}| \le V_d(R) / 12$. -/
theorem volume_real_ball_inter_prismRegion_le {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x' : EuclideanSpaceDim d) (hx0 : x' ⟨0, by omega⟩ = 0) (hx1 : x' ⟨1, by omega⟩ = 0) :
    (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' R ∩ prismRegion d) ≤
      ballVolume d R / 12 := by
  have hfix : ∀ idx : Fin 3 × Bool × Bool, twelveIso (by omega) idx x' = x' := fun ⟨k, s₀, s₁⟩ ↦ by
    ext i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
      fin_cases k <;>
        simp [twelveIso, signIso, sectorIso, planeIso_apply_zero, planeIso_apply_one, hx0, hx1]
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]
        fin_cases k <;>
          simp [twelveIso, signIso, sectorIso, planeIso_apply_zero, planeIso_apply_one, hx0, hx1]
      · have hi2 : 2 ≤ i.1 := by omega
        fin_cases k <;>
          simp [twelveIso, signIso, sectorIso, planeIso_apply_ge_two _ _ _ _ _ _ _ _ _ _ _ _ i hi2]
  have h12 := volume_real_ball_inter_le_of_isometries (by omega) (twelveIso (by omega))
    (isOpen_sharpWedge d) (pairwise_disjoint_twelveIso_sharpWedge (by omega)) hR x' hfix
  have hcard : (Fintype.card (Fin 3 × Bool × Bool) : ℝ) = 12 := by norm_num
  rw [hcard] at h12
  have hreal_le := volume_real_ball_inter_le_of_null_axes (by omega) (Ω := prismRegion d)
    (W := sharpWedge d) x' R fun y ⟨hyb, hyP⟩ ↦ by
      rw [mem_prismRegion_iff] at hyP
      by_cases h0 : y ⟨0, by omega⟩ = 0
      · exact Or.inl (Or.inr h0)
      · by_cases h1 : y ⟨1, by omega⟩ = 0
        · exact Or.inr h1
        · refine Or.inl (Or.inl ⟨hyb, (mem_sharpWedge_iff d y).mpr fun _ ↦ ?_⟩)
          have hy0pos : 0 < y ⟨0, by omega⟩ := lt_of_le_of_ne (hyP.1 (by omega)).1 (Ne.symm h0)
          have hy1pos : 0 < y ⟨1, by omega⟩ := lt_of_le_of_ne (hyP.2.1 (by omega)).1 (Ne.symm h1)
          have hy1u : y ⟨1, by omega⟩ ≤ y ⟨0, by omega⟩ / 8 := (hyP.2.1 (by omega)).2
          exact ⟨hy0pos, hy1pos, by linarith⟩
  linarith

/-! ### Part 3: Canonical Unit Hypercube `unitCubeRegion d` -/

/-- The canonical unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCubeRegion (d : ℕ) : Set (EuclideanSpaceDim d) :=
  {x | ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1}

theorem mem_unitCubeRegion_iff (d : ℕ) (x : EuclideanSpaceDim d) :
    x ∈ unitCubeRegion d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by rfl

private lemma unitCubeRegion_eq_closedBox (d : ℕ) :
    unitCubeRegion d = closedBox (fun _ : Fin d ↦ 0) (fun _ : Fin d ↦ 1) := rfl

theorem isClosed_unitCubeRegion (d : ℕ) : IsClosed (unitCubeRegion d) :=
  unitCubeRegion_eq_closedBox d ▸ isClosed_closedBox _ _

theorem isCompact_unitCubeRegion (d : ℕ) : IsCompact (unitCubeRegion d) :=
  isCompact_of_isClosed_coord_bounds (isClosed_unitCubeRegion d)
    (by norm_num : (0 : ℝ) ≤ 1) fun x hx i ↦ by
      have ⟨hl, hu⟩ := (mem_unitCubeRegion_iff d x).mp hx i; rw [abs_of_nonneg hl]; exact hu

theorem convex_unitCubeRegion (d : ℕ) : Convex ℝ (unitCubeRegion d) := by
  intro x hx y hy a b ha hb hab i
  have ⟨_, _⟩ := (mem_unitCubeRegion_iff d x).mp hx i
  have ⟨_, _⟩ := (mem_unitCubeRegion_iff d y).mp hy i
  change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
  constructor <;> nlinarith

theorem isSimplyConnected_unitCubeRegion (d : ℕ) : IsSimplyConnected (unitCubeRegion d) :=
  (convex_unitCubeRegion d).isSimplyConnected ⟨0, fun _ ↦ by simp⟩

theorem volume_real_unitCubeRegion (d : ℕ) :
    (volume : Measure (EuclideanSpaceDim d)).real (unitCubeRegion d) = 1 := by
  rw [unitCubeRegion_eq_closedBox, volume_real_closedBox (fun _ ↦ by norm_num)]; simp

theorem boundaryArea_unitCubeRegion_lt_top {d : ℕ} (hd : 3 ≤ d) :
    Measure.euclideanHausdorffMeasure (d - 1) (frontier (unitCubeRegion d)) < ∞ := by
  have hd1 : 1 ≤ d := by omega
  let U : Set (EuclideanSpaceDim d) := {x | ∀ i : Fin d, 0 < x i ∧ x i < 1}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, (fun x : EuclideanSpaceDim d ↦ x i) ⁻¹' Set.Ioo 0 1 by
      ext x; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  have hU_sub : U ⊆ unitCubeRegion d := fun x hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩
  have hfront_sub : frontier (unitCubeRegion d) ⊆
      (⋃ k : Fin d, coordHyperplaneEmbed hd1 k 0 '' closedBox (fun _ ↦ -1) (fun _ ↦ 1)) ∪
      (⋃ k : Fin d, coordHyperplaneEmbed hd1 k 1 '' closedBox (fun _ ↦ -1) (fun _ ↦ 1)) := by
    intro x hx
    have hxC : x ∈ unitCubeRegion d := by
      rw [frontier, (isClosed_unitCubeRegion d).closure_eq] at hx; exact hx.1
    have hxnU : x ∉ U := fun h ↦ hx.2 (interior_maximal hU_sub hU_open h)
    have hbound : ∀ i : Fin d, |x i| ≤ 1 := fun i ↦ by
      have ⟨hl, hu⟩ := hxC i; rw [abs_of_nonneg hl]; exact hu
    have hex : ∃ k : Fin d, x k = 0 ∨ x k = 1 := by
      by_contra hall; push Not at hall; apply hxnU; intro k
      have ⟨hkl, hku⟩ := hxC k
      exact ⟨lt_of_le_of_ne hkl (Ne.symm (hall k).1), lt_of_le_of_ne hku (hall k).2⟩
    rcases hex with ⟨k, hk0 | hk1⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨k, mem_range_coordHyperplaneEmbed hd1 k 0 hk0 hbound⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k, mem_range_coordHyperplaneEmbed hd1 k 1 hk1 hbound⟩)
  exact (measure_mono hfront_sub).trans_lt
    (measure_union_lt_top (hausdorff_iUnion_coordHyperplanes_lt_top hd1 0 1)
      (hausdorff_iUnion_coordHyperplanes_lt_top hd1 1 1))

theorem boundaryArea_unitCubeRegion_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < boundaryArea d (unitCubeRegion d) := by
  refine boundaryArea_pos_of_top_face hd (boundaryArea_unitCubeRegion_lt_top hd) 1
    (fun x hx ↦ (hx ⟨0, by omega⟩).2) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by norm_num) ?_
  rintro _ ⟨y, hy, rfl⟩ i
  let i0 : Fin d := ⟨0, by omega⟩
  by_cases hi0 : i = i0
  · rw [hi0]
    have hx0 : coordHyperplaneEmbed (by omega) i0 1 y i0 = 1 := by
      change (Fin.cast (by omega) i0 : Fin ((d - 1) + 1)).insertNth (α := fun _ ↦ ℝ) 1
        (fun j ↦ y j) (Fin.cast (by omega) i0) = 1
      exact Fin.insertNth_apply_same _ _ _
    rw [hx0]; exact ⟨by norm_num, le_rfl⟩
  · have hik : (Fin.cast (by omega) i : Fin ((d - 1) + 1)) ≠ Fin.cast (by omega) i0 :=
      fun h ↦ hi0 (Fin.ext (by simpa using congrArg Fin.val h))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik
    have hxi : coordHyperplaneEmbed (by omega) i0 1 y i = y j := by
      change (Fin.cast (by omega) i0 : Fin ((d - 1) + 1)).insertNth (α := fun _ ↦ ℝ) 1
        (fun k ↦ y k) (Fin.cast (by omega) i) = y j
      rw [← hj, Fin.insertNth_apply_succAbove]
    rw [hxi]; exact hy j

theorem isUnitVolumeCompactRegion_unitCubeRegion {d : ℕ} (hd : 3 ≤ d) :
    IsUnitVolumeCompactRegion d (unitCubeRegion d) where
  isCompact := isCompact_unitCubeRegion d
  volume_eq_one := volume_real_unitCubeRegion d
  boundaryArea_pos := boundaryArea_unitCubeRegion_pos hd
  boundaryArea_lt_top := boundaryArea_unitCubeRegion_lt_top hd

theorem satisfiesAssumptionI_unitCubeRegion {d : ℕ} (hd : 3 ≤ d) :
    SatisfiesAssumptionI d (unitCubeRegion d) := by
  let p₀ : EuclideanSpaceDim d := WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ)
  refine satisfiesAssumptionI_of_convex_ball_subset (by omega) (convex_unitCubeRegion d) p₀
    (ρ := 1 / 4) (D := √(d : ℝ) + 1) (by norm_num) (by positivity) ?_ ?_
  · intro y hy i
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h := abs_lt.mp
      ((show |y i - p₀ i| ≤ ‖y - p₀‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - p₀) i).trans_lt hy)
    simp only [p₀] at h; constructor <;> linarith
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖x - p₀‖ ≤ 1 * √(d : ℝ) := norm_le_of_coord_le (by norm_num) fun i ↦ by
      rw [PiLp.sub_apply]; have ⟨_, _⟩ := hx i; simp only [p₀]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- **4-Isometry Quadrant Ball-Volume Upper Bound**: for any point `x'` on the $(d-2)$-dimensional
edge $\{x_0 = x_1 = 0\}$ of `unitCubeRegion d` and any $R > 0$,
$|B(x', R) \cap [0,1]^d| \le V_d(R) / 4$. -/
theorem volume_real_ball_inter_unitCubeRegion_le {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x' : EuclideanSpaceDim d) (hx0 : x' ⟨0, by omega⟩ = 0) (hx1 : x' ⟨1, by omega⟩ = 0) :
    (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball x' R ∩ unitCubeRegion d) ≤
      ballVolume d R / 4 := by
  let Q : Set (EuclideanSpaceDim d) := {y | 0 < y ⟨0, by omega⟩ ∧ 0 < y ⟨1, by omega⟩}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _))
  let U : Bool × Bool → EuclideanSpaceDim d ≃ₗᵢ[ℝ] EuclideanSpaceDim d :=
    fun p ↦ signIso (by omega) p.1 p.2
  have hdisj : Pairwise fun i j : Bool × Bool ↦ Disjoint (U i '' Q) (U j '' Q) := by
    intro ⟨s₁₀, s₁₁⟩ ⟨s₂₀, s₂₁⟩ hne
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, ⟨hy₁0, hy₁1⟩, rfl⟩ ⟨y₂, ⟨hy₂0, hy₂1⟩, heq⟩
    have h0eq : (U (s₁₀, s₁₁) y₁) ⟨0, by omega⟩ = (U (s₂₀, s₂₁) y₂) ⟨0, by omega⟩ := by rw [heq]
    have h1eq : (U (s₁₀, s₁₁) y₁) ⟨1, by omega⟩ = (U (s₂₀, s₂₁) y₂) ⟨1, by omega⟩ := by rw [heq]
    simp only [U, signIso, planeIso_apply_zero, planeIso_apply_one, zero_mul, add_zero,
      zero_add] at h0eq h1eq
    have hs0 : s₁₀ = s₂₀ := by cases s₁₀ <;> cases s₂₀ <;> first | rfl | (simp at h0eq; linarith)
    have hs1 : s₁₁ = s₂₁ := by cases s₁₁ <;> cases s₂₁ <;> first | rfl | (simp at h1eq; linarith)
    exact hne (by subst hs0; subst hs1; rfl)
  have hfix : ∀ p : Bool × Bool, U p x' = x' := fun ⟨s₀, s₁⟩ ↦ by
    ext i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
      simp [U, signIso, planeIso_apply_zero, hx0, hx1]
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]
        simp [U, signIso, planeIso_apply_one, hx0, hx1]
      · simp [U, signIso, planeIso_apply_ge_two _ _ _ _ _ _ _ _ _ _ _ _ i (by omega)]
  have h4 := volume_real_ball_inter_le_of_isometries (by omega) U hQ_open hdisj hR x' hfix
  have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
  rw [hcard] at h4
  have hreal_le := volume_real_ball_inter_le_of_null_axes (by omega) (Ω := unitCubeRegion d)
    (W := Q) x' R fun y ⟨hyb, hyC⟩ ↦ by
      by_cases h0 : y ⟨0, by omega⟩ = 0
      · exact Or.inl (Or.inr h0)
      · by_cases h1 : y ⟨1, by omega⟩ = 0
        · exact Or.inr h1
        · exact Or.inl (Or.inl ⟨hyb, ⟨lt_of_le_of_ne (hyC ⟨0, by omega⟩).1 (Ne.symm h0),
            lt_of_le_of_ne (hyC ⟨1, by omega⟩).1 (Ne.symm h1)⟩⟩)
  linarith

end Papers.arxiv_2507_11879
