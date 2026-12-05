module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassima Ait Sadi, Rezki Chemlal,
   "Irrational eigenvalues of D-Dimensional Cellular automata", arXiv:2509.00933,
   https://arxiv.org/abs/2509.00933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Definitions for $D$-Dimensional Cellular Automata and Their Spectral Theory

This module defines the $D$-dimensional symbolic configuration space `(Fin d → ℤ) → A`,
lattice boxes, pattern cylinders, the Cantor-type ultrametric `caDist` (inducing the product
topology), cellular automata via `SymbolicDynamics.FullShift.slidingBlockCode`, blocking and
fully blocking patterns, equicontinuity, sensitivity, cyclic periodic systems `(ZMod p, +1)`
(using canonical `Dynamics.IsTopologicalSemiconj`, `Dynamics.IsTopologicalFactor`, and
`Homeomorph.IsTopologicalConjugacy` from `PaperLib.Topology.Homeomorph.Conjugacy`), uniform
Bernoulli measures `Measure.infinitePi`, topological and measurable Koopman eigenvalues, and
Gilman's 1D measurable equicontinuity classification (`arXiv:2509.00933`).

## Main declarations

* `Papers.arxiv_2509_00933.latticeNorm`, `symBox`, `rectBox`, `offsetBox`, `patternCylinder`:
  $\ell^\infty$-norm on `ℤ^d`, symmetric and rectangular boxes, and shifted pattern cylinders.
* `Papers.arxiv_2509_00933.caDist`, `caMetricSpace`: the symbolic metric
  `d(x, y) = 2^{-\min \{\|i\| : x_i \ne y_i\}}` compatible with the product topology.
* `Papers.arxiv_2509_00933.caOfLocalRule`, `IsCellularAutomaton`: $D$-dimensional cellular
  automata via `SymbolicDynamics.FullShift.slidingBlockCode`.
* `Papers.arxiv_2509_00933.IsEventuallyPeriodic`, `IsSpatiallyPeriodic`,
  `IsBlockingPattern`, `IsFullyBlockingPattern`, `equicontinuityPts`, `IsEquicontinuousCA`,
  `IsAlmostEquicontinuousCA`, `IsSensitiveCA`: dynamical, blocking, and topological notions.
* `Papers.arxiv_2509_00933.zmodSucc`: cyclic periodic system `(ZMod p, +1)`.
* `Papers.arxiv_2509_00933.uniformBernoulliMeasure`, `IsTopologicalEigenvalue`,
  `IsMeasurableEigenvalue`, `bernoulliEqClass`, `IsMuEquicontinuousPt`, `IsAlmostExpansive`,
  `GilmanClass`: measurable dynamics, Koopman eigenvalues, and Gilman's classification.

## Source correspondence

Corresponds to Section 2 (`Some_spectrale_properties_of_D_dimensional_CA.tex`, `arXiv:2509.00933`).

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_00933

section BoxesAndCylinders

variable {d : ℕ}

/-- The $\ell^\infty$ lattice norm $\|v\| = \max_{1 \le s \le d} |v_s|$ on $\mathbb{Z}^d$. -/
def latticeNorm (v : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun s ↦ (v s).natAbs

/-- Definitional unfolding of `latticeNorm`. -/
theorem latticeNorm_def (v : Fin d → ℤ) :
    latticeNorm v = Finset.univ.sup fun s ↦ (v s).natAbs := rfl

/-- Characterization of `latticeNorm v ≤ n` as coordinatewise bounds $|v_s| \le n$. -/
@[simp, grind =]
theorem latticeNorm_le_iff {v : Fin d → ℤ} {n : ℕ} :
    latticeNorm v ≤ n ↔ ∀ s : Fin d, (v s).natAbs ≤ n := by
  simp [latticeNorm, Finset.sup_le_iff]

/-- The lattice norm of the zero vector is `0`. -/
@[simp]
theorem latticeNorm_zero : latticeNorm (0 : Fin d → ℤ) = 0 := by
  simp [latticeNorm]

/-- The lattice norm is invariant under negation. -/
@[simp]
theorem latticeNorm_neg (v : Fin d → ℤ) : latticeNorm (-v) = latticeNorm v := by
  simp [latticeNorm, Int.natAbs_neg]

/-- Triangle inequality for `latticeNorm`. -/
theorem latticeNorm_add_le (u v : Fin d → ℤ) :
    latticeNorm (u + v) ≤ latticeNorm u + latticeNorm v := by
  rw [latticeNorm_le_iff]
  intro s
  exact (Int.natAbs_add_le (u s) (v s)).trans
    (add_le_add ((latticeNorm_le_iff.mp le_rfl) s) ((latticeNorm_le_iff.mp le_rfl) s))

/-- A vector in $\mathbb{Z}^d$ has zero `latticeNorm` iff it is `0`. -/
@[simp]
theorem latticeNorm_eq_zero_iff {v : Fin d → ℤ} : latticeNorm v = 0 ↔ v = 0 := by
  rw [← Nat.le_zero, latticeNorm_le_iff]
  simp [funext_iff]

/-- The symmetric lattice cube `[-n, n]^d ⊂ ℤ^d`. -/
def symBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Definitional unfolding of `symBox`. -/
theorem symBox_def (d n : ℕ) :
    symBox d n = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership in `symBox d n` coincides with `latticeNorm v ≤ n`. -/
@[simp, grind =]
theorem mem_symBox_iff {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ symBox d n ↔ latticeNorm v ≤ n := by
  simp only [symBox, Fintype.mem_piFinset, Finset.mem_Icc, latticeNorm_le_iff]
  refine forall_congr' fun s ↦ ?_
  omega

/-- Cardinality of `symBox d n` is `(2 * n + 1) ^ d`. -/
@[simp]
theorem card_symBox (d n : ℕ) : (symBox d n).card = (2 * n + 1) ^ d := by
  simp only [symBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-- Rectangular box $\prod_{s=1}^d [0, k_s) \subset \mathbb{Z}^d$. -/
def rectBox {d : ℕ} (k : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun s : Fin d ↦ Finset.Ico (0 : ℤ) (k s : ℤ)

/-- Definitional unfolding of `rectBox`. -/
theorem rectBox_def {d : ℕ} (k : Fin d → ℕ) :
    rectBox k = Fintype.piFinset fun s : Fin d ↦ Finset.Ico (0 : ℤ) (k s : ℤ) := rfl

/-- Membership in `rectBox k` is `0 ≤ v s < k s` for every coordinate `s`. -/
@[simp, grind =]
theorem mem_rectBox_iff {d : ℕ} {k : Fin d → ℕ} {v : Fin d → ℤ} :
    v ∈ rectBox k ↔ ∀ s : Fin d, 0 ≤ v s ∧ v s < (k s : ℤ) := by
  simp [rectBox]

/-- Cardinality of `rectBox k` is $\prod_{s=1}^d k_s$. -/
@[simp]
theorem card_rectBox {d : ℕ} (k : Fin d → ℕ) : (rectBox k).card = ∏ s : Fin d, k s := by
  simp only [rectBox, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- Offset rectangular box $\prod_{s=1}^d [p_s, p_s + r_s) \subset \mathbb{Z}^d$. -/
def offsetBox {d : ℕ} (p r : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun s : Fin d ↦ Finset.Ico (p s : ℤ) ((p s + r s : ℕ) : ℤ)

/-- Definitional unfolding of `offsetBox`. -/
theorem offsetBox_def {d : ℕ} (p r : Fin d → ℕ) :
    offsetBox p r =
      Fintype.piFinset fun s : Fin d ↦ Finset.Ico (p s : ℤ) ((p s + r s : ℕ) : ℤ) := rfl

/-- Membership in `offsetBox p r`. -/
@[simp, grind =]
theorem mem_offsetBox_iff {d : ℕ} {p r : Fin d → ℕ} {v : Fin d → ℤ} :
    v ∈ offsetBox p r ↔ ∀ s : Fin d, (p s : ℤ) ≤ v s ∧ v s < ((p s + r s : ℕ) : ℤ) := by
  simp [offsetBox]

/-- When `∀ s, p s + r s ≤ k s`, `offsetBox p r` is a subset of `rectBox k`. -/
theorem offsetBox_subset_rectBox {d : ℕ} {k p r : Fin d → ℕ} (h : ∀ s, p s + r s ≤ k s) :
    offsetBox p r ⊆ rectBox k := by
  intro v hv
  rw [mem_offsetBox_iff] at hv
  rw [mem_rectBox_iff]
  intro s
  have hps := hv s
  have hks : ((p s + r s : ℕ) : ℤ) ≤ (k s : ℤ) := Int.ofNat_le.mpr (h s)
  exact ⟨le_trans (Int.natCast_nonneg (p s)) hps.1, lt_of_lt_of_le hps.2 hks⟩

/-- The cylinder `[w]_i` of configurations matching pattern `w : rectBox k → A` at translate `i`.
-/
def patternCylinder {d : ℕ} {A : Type*} {k : Fin d → ℕ} (w : rectBox k → A)
    (i : Fin d → ℤ) : Set ((Fin d → ℤ) → A) :=
  {x | ∀ j : rectBox k, x (i + j.1) = w j}

/-- Definitional unfolding of `patternCylinder`. -/
theorem patternCylinder_def {d : ℕ} {A : Type*} {k : Fin d → ℕ} (w : rectBox k → A)
    (i : Fin d → ℤ) :
    patternCylinder w i = {x | ∀ j : rectBox k, x (i + j.1) = w j} := rfl

/-- Membership characterization for `patternCylinder`. -/
@[simp, grind =]
theorem mem_patternCylinder_iff {d : ℕ} {A : Type*} {k : Fin d → ℕ} {w : rectBox k → A}
    {i : Fin d → ℤ} {x : (Fin d → ℤ) → A} :
    x ∈ patternCylinder w i ↔ ∀ j : rectBox k, x (i + j.1) = w j := Iff.rfl

/-- Translation invariance of `patternCylinder` under `SymbolicDynamics.FullShift.shift`. -/
theorem shift_preimage_patternCylinder {d : ℕ} {A : Type*} {k : Fin d → ℕ}
    (w : rectBox k → A) (i t : Fin d → ℤ) :
    SymbolicDynamics.FullShift.shift t ⁻¹' patternCylinder w i =
      patternCylinder w (t + i) := by
  ext x
  simp only [Set.mem_preimage, mem_patternCylinder_iff, SymbolicDynamics.FullShift.shift_apply,
    add_assoc]

/-- Bridge between `patternCylinder w i` and `SymbolicDynamics.FullShift.cylinder`. -/
theorem patternCylinder_eq_cylinder {d : ℕ} {A : Type*} [Nonempty A] {k : Fin d → ℕ}
    (w : rectBox k → A) (i : Fin d → ℤ) :
    ∃ x₀ : (Fin d → ℤ) → A,
      patternCylinder w i =
        SymbolicDynamics.FullShift.cylinder ((rectBox k).map (addLeftEmbedding i)) x₀ := by
  classical
  let a₀ : A := Classical.arbitrary A
  let x₀ : (Fin d → ℤ) → A := fun v ↦
    if hv : v - i ∈ rectBox k then w ⟨v - i, hv⟩ else a₀
  refine ⟨x₀, ?_⟩
  ext x
  simp only [mem_patternCylinder_iff, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_map,
    addLeftEmbedding_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hx j hj
    simp only [x₀, add_sub_cancel_left, hj, ↓reduceDIte]
    exact hx ⟨j, hj⟩
  · intro hx ⟨j, hj⟩
    have hxj := hx j hj
    simp only [x₀, add_sub_cancel_left, hj, ↓reduceDIte] at hxj
    exact hxj

end BoxesAndCylinders

section MetricSpace

variable {d : ℕ} {A : Type*}

/-- Any two distinct configurations on $\mathbb{Z}^d$ differ at some site of finite lattice norm.
-/
theorem exists_latticeNorm_ne {x y : (Fin d → ℤ) → A} (hxy : x ≠ y) :
    ∃ n : ℕ, ∃ i : Fin d → ℤ, latticeNorm i = n ∧ x i ≠ y i := by
  classical
  by_contra! hall
  exact hxy (funext fun i ↦ hall (latticeNorm i) i rfl)

/-- Symbolic metric $d(x, y) = 2^{-\min \{\|i\| : x_i \ne y_i\}}$ on `ℤ^d → A`. -/
noncomputable def caDist (x y : (Fin d → ℤ) → A) : ℝ :=
  by
    classical
    exact if h : x = y then 0 else (2 : ℝ)⁻¹ ^ Nat.find (exists_latticeNorm_ne h)

/-- Definitional unfolding of `caDist`. -/
theorem caDist_def (x y : (Fin d → ℤ) → A) :
    caDist x y =
      by
        classical
        exact if h : x = y then 0 else (2 : ℝ)⁻¹ ^ Nat.find (exists_latticeNorm_ne h) := rfl

/-- `caDist x x = 0`. -/
@[simp]
theorem caDist_self (x : (Fin d → ℤ) → A) : caDist x x = 0 := by
  classical
  simp [caDist]

/-- `caDist x y ≥ 0`. -/
theorem caDist_nonneg (x y : (Fin d → ℤ) → A) : 0 ≤ caDist x y := by
  classical
  unfold caDist
  split_ifs <;> positivity

/-- Characterization `caDist x y = 0 ↔ x = y`. -/
@[simp]
theorem caDist_eq_zero_iff {x y : (Fin d → ℤ) → A} : caDist x y = 0 ↔ x = y := by
  classical
  unfold caDist
  split_ifs with h
  · simp [h]
  · refine ⟨fun hpow ↦ False.elim ?_, fun hxy ↦ (h hxy).elim⟩
    exact absurd hpow (pow_ne_zero _ (by norm_num))

/-- Key characterization: `caDist x y < (1 / 2) ^ n` iff `x` and `y` agree on `symBox d n`. -/
theorem caDist_lt_inv_two_pow_iff {x y : (Fin d → ℤ) → A} {n : ℕ} :
    caDist x y < (2 : ℝ)⁻¹ ^ n ↔ ∀ i : Fin d → ℤ, latticeNorm i ≤ n → x i = y i := by
  classical
  unfold caDist
  split_ifs with hxy
  · subst hxy
    simp
  · let m := Nat.find (exists_latticeNorm_ne hxy)
    change (2 : ℝ)⁻¹ ^ m < (2 : ℝ)⁻¹ ^ n ↔ _
    have hm_lt : (2 : ℝ)⁻¹ ^ m < (2 : ℝ)⁻¹ ^ n ↔ n < m :=
      pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)
    rw [hm_lt]
    constructor
    · intro hnm i hi
      by_contra hne
      have hm_le : m ≤ latticeNorm i := Nat.find_min' (exists_latticeNorm_ne hxy) ⟨i, rfl, hne⟩
      omega
    · intro heq
      obtain ⟨i, hi_norm, hi_ne⟩ := Nat.find_spec (exists_latticeNorm_ne hxy)
      by_contra hle
      exact hi_ne (heq i (hi_norm ▸ Nat.le_of_not_lt hle))

/-- Non-strict bound: `caDist x y ≤ (1 / 2) ^ n` iff `x` and `y` agree on `‖i‖ < n`. -/
theorem caDist_le_inv_two_pow_iff {x y : (Fin d → ℤ) → A} {n : ℕ} :
    caDist x y ≤ (2 : ℝ)⁻¹ ^ n ↔ ∀ i : Fin d → ℤ, latticeNorm i < n → x i = y i := by
  cases n with
  | zero =>
    simp only [pow_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, iff_true]
    classical
    unfold caDist
    split_ifs
    · norm_num
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  | succ k =>
    classical
    unfold caDist
    split_ifs with hxy
    · subst hxy
      simp
    · let m := Nat.find (exists_latticeNorm_ne hxy)
      change (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (k + 1) ↔ _
      rw [pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]
      constructor
      · intro hkm i hi
        by_contra hne
        have hm_le : m ≤ latticeNorm i := Nat.find_min' (exists_latticeNorm_ne hxy) ⟨i, rfl, hne⟩
        omega
      · intro heq
        obtain ⟨i, hi_norm, hi_ne⟩ := Nat.find_spec (exists_latticeNorm_ne hxy)
        by_contra hlt
        exact hi_ne (heq i (hi_norm ▸ Nat.lt_of_not_ge hlt))

/-- Symmetry of `caDist`. -/
theorem caDist_comm (x y : (Fin d → ℤ) → A) : caDist x y = caDist y x := by
  classical
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    unfold caDist
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
    congr 1
    apply le_antisymm
    · obtain ⟨i, hi_norm, hi_ne⟩ := Nat.find_spec (exists_latticeNorm_ne h')
      exact Nat.find_min' (exists_latticeNorm_ne h) ⟨i, hi_norm, hi_ne.symm⟩
    · obtain ⟨i, hi_norm, hi_ne⟩ := Nat.find_spec (exists_latticeNorm_ne h)
      exact Nat.find_min' (exists_latticeNorm_ne h') ⟨i, hi_norm, hi_ne.symm⟩

/-- Ultrametric inequality for `caDist`. -/
theorem caDist_le_max (x y z : (Fin d → ℤ) → A) :
    caDist x z ≤ max (caDist x y) (caDist y z) := by
  classical
  by_cases hxz : x = z
  · subst hxz
    simp [le_max_iff, caDist_nonneg]
  · by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · let mx := Nat.find (exists_latticeNorm_ne hxy)
        let my := Nat.find (exists_latticeNorm_ne hyz)
        let mz := Nat.find (exists_latticeNorm_ne hxz)
        have hmin_le : min mx my ≤ mz := by
          by_contra hlt
          have hlt' : mz < min mx my := Nat.lt_of_not_ge hlt
          obtain ⟨iz, hz_norm, hz_ne⟩ := Nat.find_spec (exists_latticeNorm_ne hxz)
          have h1 : x iz = y iz := by
            by_contra hne
            have hle : mx ≤ latticeNorm iz :=
              Nat.find_min' (exists_latticeNorm_ne hxy) ⟨iz, rfl, hne⟩
            omega
          have h2 : y iz = z iz := by
            by_contra hne
            have hle : my ≤ latticeNorm iz :=
              Nat.find_min' (exists_latticeNorm_ne hyz) ⟨iz, rfl, hne⟩
            omega
          exact hz_ne (h1.trans h2)
        have hpow : caDist x z ≤ (2 : ℝ)⁻¹ ^ min mx my := by
          unfold caDist
          rw [dite_eq_right_of_eq_false (eq_false hxz)]
          exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr hmin_le
        rcases le_total mx my with hle | hle
        · rw [min_eq_left hle] at hpow
          have hxy_eq : (2 : ℝ)⁻¹ ^ mx = caDist x y := by
            unfold caDist
            rw [dite_eq_right_of_eq_false (eq_false hxy)]
          exact hpow.trans (hxy_eq ▸ le_max_left _ _)
        · rw [min_eq_right hle] at hpow
          have hyz_eq : (2 : ℝ)⁻¹ ^ my = caDist y z := by
            unfold caDist
            rw [dite_eq_right_of_eq_false (eq_false hyz)]
          exact hpow.trans (hyz_eq ▸ le_max_right _ _)

/-- Triangle inequality for `caDist`. -/
theorem caDist_triangle (x y z : (Fin d → ℤ) → A) :
    caDist x z ≤ caDist x y + caDist y z :=
  (caDist_le_max x y z).trans (max_le (le_add_of_nonneg_right (caDist_nonneg y z))
    (le_add_of_nonneg_left (caDist_nonneg x y)))

/-- Compatibility of `caDist` with the product topology on `(Fin d → ℤ) → A` over discrete `A`. -/
theorem isOpen_iff_caDist [TopologicalSpace A] [DiscreteTopology A]
    (s : Set ((Fin d → ℤ) → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, caDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨I, U, hUo, hpi⟩ := isOpen_pi_iff.mp hs x hx
    let n : ℕ := I.sup latticeNorm
    refine ⟨(2 : ℝ)⁻¹ ^ n, pow_pos (by norm_num) n, fun y hy ↦ ?_⟩
    rw [caDist_lt_inv_two_pow_iff] at hy
    refine hpi fun i hi ↦ ?_
    have hi_le : latticeNorm i ≤ n := Finset.le_sup (f := latticeNorm) hi
    rw [← hy i hi_le]
    exact (hUo i hi).2
  · intro h
    refine isOpen_pi_iff.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hxε⟩ := h x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨symBox d n, fun i ↦ {x i}, fun i _ ↦ ⟨isOpen_discrete _, rfl⟩, fun y hy ↦ ?_⟩
    refine hxε y (lt_trans ?_ hn)
    rw [caDist_lt_inv_two_pow_iff]
    intro i hi
    exact (hy i (mem_symBox_iff.mpr hi)).symm

/-- Canonical `MetricSpace` on `(Fin d → ℤ) → A` induced by `caDist`, definitionally compatible
with the product topology when `A` has the discrete topology. -/
@[instance_reducible]
noncomputable def caMetricSpace (d : ℕ) (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace ((Fin d → ℤ) → A) :=
  MetricSpace.ofDistTopology caDist caDist_self caDist_comm caDist_triangle
    (isOpen_iff_caDist (d := d) (A := A))
    (fun _ _ h ↦ caDist_eq_zero_iff.mp h)

attribute [scoped instance] caMetricSpace

/-- `dist x y` agrees with `caDist x y` under `caMetricSpace`. -/
@[simp]
theorem dist_eq_caDist [TopologicalSpace A] [DiscreteTopology A] (x y : (Fin d → ℤ) → A) :
    dist x y = caDist x y := rfl

end MetricSpace

section CellularAutomataAndDynamics

variable {d : ℕ} {A : Type*}

/-- Cellular automaton on `(Fin d → ℤ) → A` determined by a radius `r` and local rule
`f : (symBox d r → A) → A`. -/
def caOfLocalRule (r : ℕ) (f : (symBox d r → A) → A) :
    ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A) :=
  SymbolicDynamics.FullShift.slidingBlockCode (symBox d r) f

/-- Definitional unfolding of `caOfLocalRule`. -/
theorem caOfLocalRule_def (r : ℕ) (f : (symBox d r → A) → A) :
    caOfLocalRule r f = SymbolicDynamics.FullShift.slidingBlockCode (symBox d r) f := rfl

/-- Pointwise evaluation of `caOfLocalRule r f x` at lattice site `m`. -/
@[simp, grind =]
theorem caOfLocalRule_apply (r : ℕ) (f : (symBox d r → A) → A)
    (x : (Fin d → ℤ) → A) (m : Fin d → ℤ) :
    caOfLocalRule r f x m = f fun u ↦ x (m + u.1) := rfl

/-- A self-map `F` on `(Fin d → ℤ) → A` is a **cellular automaton** if it is continuous and
commutes with all lattice shifts `SymbolicDynamics.FullShift.shift i`. -/
def IsCellularAutomaton [TopologicalSpace A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Prop :=
  Continuous F ∧
    ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x)

/-- Definitional unfolding of `IsCellularAutomaton`. -/
theorem isCellularAutomaton_def [TopologicalSpace A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsCellularAutomaton F =
      (Continuous F ∧
        ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
          F (SymbolicDynamics.FullShift.shift i x) =
            SymbolicDynamics.FullShift.shift i (F x)) := rfl

/-- Characterization of `IsCellularAutomaton`. -/
@[simp, grind =]
theorem isCellularAutomaton_iff [TopologicalSpace A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} :
    IsCellularAutomaton F ↔
      Continuous F ∧
        ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
          F (SymbolicDynamics.FullShift.shift i x) =
            SymbolicDynamics.FullShift.shift i (F x) := Iff.rfl

/-- A point `x` is **eventually periodic** for `F` if `F^[m] x` is periodic for some `p > 0`. -/
def IsEventuallyPeriodic {X : Type*} (F : X → X) (x : X) : Prop :=
  ∃ m p : ℕ, 0 < p ∧ Function.IsPeriodicPt F p (F^[m] x)

/-- Definitional unfolding of `IsEventuallyPeriodic`. -/
theorem isEventuallyPeriodic_def {X : Type*} (F : X → X) (x : X) :
    IsEventuallyPeriodic F x = ∃ m p : ℕ, 0 < p ∧ Function.IsPeriodicPt F p (F^[m] x) := rfl

/-- Characterization of `IsEventuallyPeriodic`. -/
@[simp, grind =]
theorem isEventuallyPeriodic_iff {X : Type*} {F : X → X} {x : X} :
    IsEventuallyPeriodic F x ↔ ∃ m p : ℕ, 0 < p ∧ ∀ i : ℕ, F^[m + i * p] x = F^[m] x := by
  refine ⟨fun ⟨m, p, hp, hper⟩ ↦ ⟨m, p, hp, fun i ↦ ?_⟩, fun ⟨m, p, hp, hall⟩ ↦ ⟨m, p, hp, ?_⟩⟩
  · rw [add_comm m (i * p), mul_comm i p, Function.iterate_add_apply]
    exact (hper.mul_const i).eq
  · change F^[p] (F^[m] x) = F^[m] x
    simpa [← Function.iterate_add_apply, add_comm] using hall 1

/-- A configuration `x : (Fin d → ℤ) → A` is **spatially periodic** if it has a positive period
along every coordinate axis. -/
def IsSpatiallyPeriodic (x : (Fin d → ℤ) → A) : Prop :=
  ∃ p : Fin d → ℕ, (∀ s : Fin d, 0 < p s) ∧
    ∀ s : Fin d, SymbolicDynamics.FullShift.shift (Pi.single s (p s : ℤ)) x = x

/-- Definitional unfolding of `IsSpatiallyPeriodic`. -/
theorem isSpatiallyPeriodic_def (x : (Fin d → ℤ) → A) :
    IsSpatiallyPeriodic x =
      ∃ p : Fin d → ℕ, (∀ s : Fin d, 0 < p s) ∧
        ∀ s : Fin d, SymbolicDynamics.FullShift.shift (Pi.single s (p s : ℤ)) x = x := rfl

/-- Characterization of `IsSpatiallyPeriodic`. -/
@[simp, grind =]
theorem isSpatiallyPeriodic_iff {x : (Fin d → ℤ) → A} :
    IsSpatiallyPeriodic x ↔
      ∃ p : Fin d → ℕ, (∀ s : Fin d, 0 < p s) ∧
        ∀ s : Fin d, SymbolicDynamics.FullShift.shift (Pi.single s (p s : ℤ)) x = x := Iff.rfl

/-- A pattern `w : rectBox k → A` is **`r`-blocking with offset `p`** for `F` if `p_s + r_s ≤ k_s`
for all `s` and all iterates `F^[n] x` on `offsetBox p r` agree across all `x ∈ [w]_0`. -/
def IsBlockingPattern (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (k r p : Fin d → ℕ) (w : rectBox k → A) : Prop :=
  (∀ s : Fin d, p s + r s ≤ k s) ∧
    ∀ x ∈ patternCylinder w 0, ∀ y ∈ patternCylinder w 0,
      ∀ (n : ℕ) (j : Fin d → ℤ), j ∈ offsetBox p r → F^[n] x j = F^[n] y j

/-- Definitional unfolding of `IsBlockingPattern`. -/
theorem isBlockingPattern_def (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (k r p : Fin d → ℕ) (w : rectBox k → A) :
    IsBlockingPattern F k r p w =
      ((∀ s : Fin d, p s + r s ≤ k s) ∧
        ∀ x ∈ patternCylinder w 0, ∀ y ∈ patternCylinder w 0,
          ∀ (n : ℕ) (j : Fin d → ℤ), j ∈ offsetBox p r → F^[n] x j = F^[n] y j) := rfl

/-- Characterization of `IsBlockingPattern`. -/
@[simp, grind =]
theorem isBlockingPattern_iff {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    {k r p : Fin d → ℕ} {w : rectBox k → A} :
    IsBlockingPattern F k r p w ↔
      (∀ s : Fin d, p s + r s ≤ k s) ∧
        ∀ x ∈ patternCylinder w 0, ∀ y ∈ patternCylinder w 0,
          ∀ (n : ℕ) (j : Fin d → ℤ), j ∈ offsetBox p r → F^[n] x j = F^[n] y j := Iff.rfl

/-- A pattern `w : rectBox k → A` is **fully `r`-blocking** (offset `0`) if `IsBlockingPattern`
holds with `p = 0`. When `r = k`, `w` blocks its entire support `rectBox k`. -/
def IsZeroOffsetBlockingPattern (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (k r : Fin d → ℕ) (w : rectBox k → A) : Prop :=
  IsBlockingPattern F k r 0 w

/-- Definitional unfolding of `IsZeroOffsetBlockingPattern`. -/
theorem isZeroOffsetBlockingPattern_def (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (k r : Fin d → ℕ) (w : rectBox k → A) :
    IsZeroOffsetBlockingPattern F k r w = IsBlockingPattern F k r 0 w := rfl

/-- Characterization of `IsZeroOffsetBlockingPattern`. -/
@[simp, grind =]
theorem isZeroOffsetBlockingPattern_iff {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    {k r : Fin d → ℕ} {w : rectBox k → A} :
    IsZeroOffsetBlockingPattern F k r w ↔ IsBlockingPattern F k r 0 w := Iff.rfl

/-- A pattern `w : rectBox k → A` is **fully blocking** on its full box `rectBox k` if it is
`k`-blocking with offset `0`. -/
def IsFullyBlockingPattern (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (k : Fin d → ℕ) (w : rectBox k → A) : Prop :=
  IsBlockingPattern F k k 0 w

/-- Definitional unfolding of `IsFullyBlockingPattern`. -/
theorem isFullyBlockingPattern_def (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (k : Fin d → ℕ) (w : rectBox k → A) :
    IsFullyBlockingPattern F k w = IsBlockingPattern F k k 0 w := rfl

/-- Characterization of `IsFullyBlockingPattern`. -/
@[simp, grind =]
theorem isFullyBlockingPattern_iff {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    {k : Fin d → ℕ} {w : rectBox k → A} :
    IsFullyBlockingPattern F k w ↔
      ∀ x ∈ patternCylinder w 0, ∀ y ∈ patternCylinder w 0,
        ∀ (n : ℕ) (j : Fin d → ℤ), j ∈ rectBox k → F^[n] x j = F^[n] y j := by
  have hbox : offsetBox (0 : Fin d → ℕ) k = rectBox k := by
    ext v
    simp [mem_offsetBox_iff, mem_rectBox_iff]
  simp [IsFullyBlockingPattern, isBlockingPattern_iff, hbox]

/-- The set of equicontinuity points of `F` on `(Fin d → ℤ) → A`. -/
def equicontinuityPts [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Set ((Fin d → ℤ) → A) :=
  {x | EquicontinuousAt (fun n : ℕ ↦ F^[n]) x}

/-- Definitional unfolding of `equicontinuityPts`. -/
theorem equicontinuityPts_def [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    equicontinuityPts F = {x | EquicontinuousAt (fun n : ℕ ↦ F^[n]) x} := rfl

/-- Metric characterization of `x ∈ equicontinuityPts F`. -/
@[simp, grind =]
theorem mem_equicontinuityPts_iff [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {x : (Fin d → ℤ) → A} :
    x ∈ equicontinuityPts F ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y, caDist x y < δ → ∀ n : ℕ, caDist (F^[n] x) (F^[n] y) < ε := by
  have h := Metric.equicontinuousAt_iff (F := fun n : ℕ ↦ F^[n]) (x₀ := x)
  simpa only [equicontinuityPts, Set.mem_ofPred_eq, dist_eq_caDist, caDist_comm _ x] using h

/-- `F` is **equicontinuous** if every configuration is an equicontinuity point. -/
def IsEquicontinuousCA [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Prop :=
  Equicontinuous (fun n : ℕ ↦ F^[n])

/-- `F` is equicontinuous iff `equicontinuityPts F = Set.univ`. -/
@[simp, grind =]
theorem isEquicontinuousCA_iff [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} :
    IsEquicontinuousCA F ↔ ∀ x, x ∈ equicontinuityPts F :=
  Iff.rfl

/-- `F` is **almost equicontinuous** if `equicontinuityPts F` contains a residual (dense $G_\delta$)
set. -/
def IsAlmostEquicontinuousCA [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Prop :=
  equicontinuityPts F ∈ residual ((Fin d → ℤ) → A)

/-- Characterization of `IsAlmostEquicontinuousCA` as containing a dense $G_\delta$ set. -/
@[simp, grind =]
theorem isAlmostEquicontinuousCA_iff [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} :
    IsAlmostEquicontinuousCA F ↔ ∃ t ⊆ equicontinuityPts F, IsGδ t ∧ Dense t :=
  mem_residual

/-- `F` is **sensitive to initial conditions** if some threshold `ε > 0` separates arbitrarily close
points along forward orbits around every point. -/
def IsSensitiveCA (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Prop :=
  ∃ ε > 0, ∀ x, ∀ δ > 0, ∃ y, caDist x y < δ ∧ ∃ n : ℕ, ε ≤ caDist (F^[n] x) (F^[n] y)

/-- Definitional unfolding of `IsSensitiveCA`. -/
theorem isSensitiveCA_def (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsSensitiveCA F =
      ∃ ε > 0, ∀ x, ∀ δ > 0, ∃ y, caDist x y < δ ∧ ∃ n : ℕ, ε ≤ caDist (F^[n] x) (F^[n] y) := rfl

end CellularAutomataAndDynamics

section FactorsAndSpectrum

/-- The cyclic shift `(x ↦ x + 1)` on `ZMod p`. -/
def zmodSucc (p : ℕ) (x : ZMod p) : ZMod p := x + 1

/-- Definitional unfolding of `zmodSucc`. -/
theorem zmodSucc_def (p : ℕ) (x : ZMod p) : zmodSucc p x = x + 1 := rfl

/-- Pointwise evaluation of `zmodSucc`. -/
@[simp, grind =]
theorem zmodSucc_apply (p : ℕ) (x : ZMod p) : zmodSucc p x = x + 1 := rfl

/-- The uniform probability measure on a finite nonempty discrete space `A`. -/
noncomputable def uniformAlphabetMeasure (A : Type*) [MeasurableSpace A] : Measure A :=
  ProbabilityTheory.uniformOn (Set.univ : Set A)

/-- `uniformAlphabetMeasure A` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformAlphabet (A : Type*) [Finite A] [Nonempty A]
    [MeasurableSpace A] : IsProbabilityMeasure (uniformAlphabetMeasure A) := by
  let _ := Fintype.ofFinite A
  exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- The uniform Bernoulli product measure $\mu = (\mathrm{unif}_A)^{\otimes \mathbb{Z}^d}$ on
`(Fin d → ℤ) → A`. -/
noncomputable def uniformBernoulliMeasure (d : ℕ) (A : Type*)
    [MeasurableSpace A] : Measure ((Fin d → ℤ) → A) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ uniformAlphabetMeasure A

/-- `uniformBernoulliMeasure d A` is a probability measure. -/
scoped instance instIsProbabilityMeasureUniformBernoulli (d : ℕ) (A : Type*) [Finite A]
    [Nonempty A] [MeasurableSpace A] : IsProbabilityMeasure (uniformBernoulliMeasure d A) := by
  let _ := instIsProbabilityMeasureUniformAlphabet A
  unfold uniformBernoulliMeasure
  infer_instance

/-- `α : ℝ` is a **topological eigenvalue** of `F : X → X` with eigenfunction `g : X → ℂ` if `g`
is continuous, nonzero at some point, and satisfies `g (F x) = e^{2π i α} g x` everywhere. -/
def IsTopologicalEigenvalue {X : Type*} [TopologicalSpace X] (F : X → X) (α : ℝ)
    (g : X → ℂ) : Prop :=
  Continuous g ∧ (∃ x : X, g x ≠ 0) ∧
    ∀ x : X, g (F x) = Complex.exp (2 * Real.pi * Complex.I * α) * g x

/-- Definitional unfolding of `IsTopologicalEigenvalue`. -/
theorem isTopologicalEigenvalue_def {X : Type*} [TopologicalSpace X] (F : X → X) (α : ℝ)
    (g : X → ℂ) :
    IsTopologicalEigenvalue F α g =
      (Continuous g ∧ (∃ x : X, g x ≠ 0) ∧
        ∀ x : X, g (F x) = Complex.exp (2 * Real.pi * Complex.I * α) * g x) := rfl

/-- Characterization of `IsTopologicalEigenvalue`. -/
@[simp, grind =]
theorem isTopologicalEigenvalue_iff {X : Type*} [TopologicalSpace X] {F : X → X} {α : ℝ}
    {g : X → ℂ} :
    IsTopologicalEigenvalue F α g ↔
      Continuous g ∧ (∃ x : X, g x ≠ 0) ∧
        ∀ x : X, g (F x) = Complex.exp (2 * Real.pi * Complex.I * α) * g x := Iff.rfl

/-- `α : ℝ` is a **measurable eigenvalue** of `F` with respect to `μ` and eigenfunction `g` iff
`g` is a `MeasureTheory.IsKoopmanEigenfunction` of `F` with eigenvalue `e^{2π i α}`. -/
def IsMeasurableEigenvalue {X : Type*} [MeasurableSpace X] (F : X → X) (μ : Measure X)
    (α : ℝ) (g : X → ℂ) : Prop :=
  MeasureTheory.IsKoopmanEigenfunction F μ (Complex.exp (2 * Real.pi * Complex.I * α)) g

/-- Definitional unfolding of `IsMeasurableEigenvalue`. -/
theorem isMeasurableEigenvalue_def {X : Type*} [MeasurableSpace X] (F : X → X) (μ : Measure X)
    (α : ℝ) (g : X → ℂ) :
    IsMeasurableEigenvalue F μ α g =
      MeasureTheory.IsKoopmanEigenfunction F μ (Complex.exp (2 * Real.pi * Complex.I * α)) g :=
  rfl

/-- Characterization of `IsMeasurableEigenvalue`. -/
@[simp, grind =]
theorem isMeasurableEigenvalue_iff {X : Type*} [MeasurableSpace X] {F : X → X} {μ : Measure X}
    {α : ℝ} {g : X → ℂ} :
    IsMeasurableEigenvalue F μ α g ↔
      AEStronglyMeasurable g μ ∧ ¬ (g =ᵐ[μ] 0) ∧
        (g ∘ F =ᵐ[μ] fun x ↦ Complex.exp (2 * Real.pi * Complex.I * α) * g x) := by
  rw [isMeasurableEigenvalue_def, MeasureTheory.isKoopmanEigenfunction_iff]

end FactorsAndSpectrum

section GilmanDefs

variable {A : Type*}

/-- Gilman's forward-trace equivalence class `B_{[a,b]}(x)` in `(Fin 1 → ℤ) → A`. -/
def bernoulliEqClass (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (a b : ℤ)
    (x : (Fin 1 → ℤ) → A) : Set ((Fin 1 → ℤ) → A) :=
  {y | ∀ n : ℕ, ∀ i : ℤ, a ≤ i → i ≤ b → F^[n] y (fun _ ↦ i) = F^[n] x (fun _ ↦ i)}

/-- Definitional unfolding of `bernoulliEqClass`. -/
theorem bernoulliEqClass_def (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (a b : ℤ)
    (x : (Fin 1 → ℤ) → A) :
    bernoulliEqClass F a b x =
      {y | ∀ n : ℕ, ∀ i : ℤ, a ≤ i → i ≤ b → F^[n] y (fun _ ↦ i) = F^[n] x (fun _ ↦ i)} := rfl

/-- Membership characterization for `bernoulliEqClass`. -/
@[simp, grind =]
theorem mem_bernoulliEqClass_iff {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} {a b : ℤ}
    {x y : (Fin 1 → ℤ) → A} :
    y ∈ bernoulliEqClass F a b x ↔
      ∀ n : ℕ, ∀ i : ℤ, a ≤ i → i ≤ b → F^[n] y (fun _ ↦ i) = F^[n] x (fun _ ↦ i) := Iff.rfl

/-- Symmetric radius-`n` cylinder `SymbolicDynamics.FullShift.cylinder (symBox 1 n) x` on
`(Fin 1 → ℤ) → A`. -/
def symCylinder1D (n : ℕ) (x : (Fin 1 → ℤ) → A) : Set ((Fin 1 → ℤ) → A) :=
  SymbolicDynamics.FullShift.cylinder (symBox 1 n) x

/-- Definitional unfolding of `symCylinder1D`. -/
theorem symCylinder1D_def (n : ℕ) (x : (Fin 1 → ℤ) → A) :
    symCylinder1D n x = SymbolicDynamics.FullShift.cylinder (symBox 1 n) x := rfl

/-- Membership characterization for `symCylinder1D`. -/
@[simp, grind =]
theorem mem_symCylinder1D_iff {n : ℕ} {x y : (Fin 1 → ℤ) → A} :
    y ∈ symCylinder1D n x ↔ ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → y (fun _ ↦ i) = x (fun _ ↦ i) := by
  simp only [symCylinder1D, SymbolicDynamics.FullShift.mem_cylinder, mem_symBox_iff,
    latticeNorm_le_iff]
  constructor
  · intro h i hlo hhi
    exact h (fun _ ↦ i) fun _ ↦ by omega
  · intro h v hv
    have hv0 := hv 0
    have hlo : -(n : ℤ) ≤ v 0 := by omega
    have hhi : v 0 ≤ n := by omega
    have hveq : v = fun _ ↦ v 0 := funext fun s ↦ by fin_cases s; rfl
    rw [hveq]
    exact h (v 0) hlo hhi

/-- A point `x` is **`μ`-equicontinuous** for `F` if for every `m > 0`,
`μ.real ([x_{[-n,n]}] ∩ B_{[-m,m]}(x)) / μ.real ([x_{[-n,n]}]) → 1` as `n → ∞`. -/
def IsMuEquicontinuousPt [MeasurableSpace A]
    (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (μ : Measure ((Fin 1 → ℤ) → A))
    (x : (Fin 1 → ℤ) → A) : Prop :=
  ∀ m : ℕ, 0 < m →
    Tendsto (fun n : ℕ ↦
        μ.real (symCylinder1D n x ∩ bernoulliEqClass F (-(m : ℤ)) m x) /
          μ.real (symCylinder1D n x))
      atTop (𝓝 1)

/-- Definitional unfolding of `IsMuEquicontinuousPt`. -/
theorem isMuEquicontinuousPt_def [MeasurableSpace A]
    (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (μ : Measure ((Fin 1 → ℤ) → A))
    (x : (Fin 1 → ℤ) → A) :
    IsMuEquicontinuousPt F μ x =
      ∀ m : ℕ, 0 < m →
        Tendsto (fun n : ℕ ↦
            μ.real (symCylinder1D n x ∩ bernoulliEqClass F (-(m : ℤ)) m x) /
              μ.real (symCylinder1D n x))
          atTop (𝓝 1) := rfl

/-- `F` is **almost expansive** with respect to `μ` if there exists `m > 0` such that
`μ (B_{[-m,m]}(x)) = 0` for all `x`. -/
def IsAlmostExpansive [MeasurableSpace A]
    (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (μ : Measure ((Fin 1 → ℤ) → A)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ x, μ (bernoulliEqClass F (-(m : ℤ)) m x) = 0

/-- Definitional unfolding of `IsAlmostExpansive`. -/
theorem isAlmostExpansive_def [MeasurableSpace A]
    (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (μ : Measure ((Fin 1 → ℤ) → A)) :
    IsAlmostExpansive F μ =
      ∃ m : ℕ, 0 < m ∧ ∀ x, μ (bernoulliEqClass F (-(m : ℤ)) m x) = 0 := rfl

/-- Gilman's three classes `𝒜`, `ℬ`, `𝒞` for one-dimensional cellular automata. -/
inductive GilmanClass : Type
  | classA
  | classB
  | classC
  deriving DecidableEq

/-- Membership of `(F, μ)` in Gilman's class `c`. -/
def InGilmanClass [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) (μ : Measure ((Fin 1 → ℤ) → A)) :
    GilmanClass → Prop
  | .classA => (equicontinuityPts F).Nonempty
  | .classB => (equicontinuityPts F) = ∅ ∧ ∃ x, IsMuEquicontinuousPt F μ x
  | .classC => IsAlmostExpansive F μ

/-- Characterization of `InGilmanClass F μ .classA`. -/
@[simp, grind =]
theorem inGilmanClass_classA_iff [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} {μ : Measure ((Fin 1 → ℤ) → A)} :
    InGilmanClass F μ .classA ↔ (equicontinuityPts F).Nonempty := Iff.rfl

/-- Characterization of `InGilmanClass F μ .classB`. -/
@[simp, grind =]
theorem inGilmanClass_classB_iff [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} {μ : Measure ((Fin 1 → ℤ) → A)} :
    InGilmanClass F μ .classB ↔ (equicontinuityPts F) = ∅ ∧ ∃ x, IsMuEquicontinuousPt F μ x :=
  Iff.rfl

/-- Characterization of `InGilmanClass F μ .classC`. -/
@[simp, grind =]
theorem inGilmanClass_classC_iff [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} {μ : Measure ((Fin 1 → ℤ) → A)} :
    InGilmanClass F μ .classC ↔ IsAlmostExpansive F μ := Iff.rfl

end GilmanDefs

end Papers.arxiv_2509_00933
