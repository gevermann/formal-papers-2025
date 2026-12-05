module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.CubicSplineKernel

/-!
# Practical 2D Domain, Cutoff Indices, and 9-Cell Linked-List Implementation (Section 4.1)

Formalization in Lean with standard axioms of Section 4.1 of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*:
rectangular domain $\Omega = [0, L_x] \times [0, L_y]$, boundaries $\Gamma_1, \Gamma_2$,
extended domain $\widetilde{\Omega} = [-h, L_x + h] \times [0, L_y]$, transverse periodicity,
cutoff indices $(m_k^0, m_k^1, m_k^2)$, finite-sum `(eq_numTest_u)`, and the 9-cell linked list.

## Main declarations

* `secondCoord`, `omegaRect`, `leftBoundary`, `rightBoundary`, `extendedOmegaRect`,
  `IsTransversePeriodic`, `cutoffIndexLeft`, `cutoffIndexRight`, `cutoffIndexExtRight`,
  `eulerPos_firstCoord_step_ge`, `cutoff_bounds_of_eulerPos`.
* `fullyDiscrApproxWith_eq_numTest_sum`, `fullyDiscrApproxWith_cubicSpline_eq_numTest_sum`,
  `fullyDiscrApprox_cubicSpline_eq_numTest_sum`, `linkedCell`, `nineNeighborCells`,
  `nineNeighborCells_card`, `linkedCell_mem_nineNeighborCells_of_mem_closedBall`,
  `fullyDiscrApproxWith_eq_linkedCell_sum`, `fullyDiscrApproxWith_eq_linkedCell_pair_sum`.

## Source correspondence & errata

Formalizes Section 4.1 (`arXiv:2511.08774v1`). See `CubicSplineKernel.lean` and
`DiscreteScheme.lean` for prior errata; none for the cutoff-index, finite-sum, and 9-cell results.
-/

public section
noncomputable section
open Metric Set

namespace Papers.arxiv_2511_08774
open TauCeti

/-! ### 1. 2D Rectangular Domain and Transverse Periodicity -/
section DomainAndPeriodicity

/-- Extract the second coordinate `x₂` of a point `x ∈ CoordinateSpace 2`. -/
def secondCoord (x : CoordinateSpace 2) : ℝ := x ⟨1, by norm_num⟩
@[grind =] lemma secondCoord_apply (x : CoordinateSpace 2) :
    secondCoord x = x ⟨1, by norm_num⟩ := by unfold secondCoord; rfl
lemma secondCoord_def :
    secondCoord = fun x : CoordinateSpace 2 ↦ x ⟨1, by norm_num⟩ := by unfold secondCoord; rfl

lemma secondCoord_toCoord (s : ℝ) (ξ : CoordinateSpace 1) :
    secondCoord (toCoord (by norm_num : 2 ≤ 2) s ξ) = ξ ⟨0, by norm_num⟩ := by
  rw [secondCoord_apply, ← tailCoord_apply (by norm_num : 2 ≤ 2) _ ⟨0, by norm_num⟩,
    tailCoord_toCoord (by norm_num : 2 ≤ 2)]

private lemma abs_firstCoord_sub_le_norm (x y : CoordinateSpace 2) :
    |firstCoord x - firstCoord y| ≤ ‖x - y‖ := by
  rw [firstCoord_apply (by norm_num : 2 ≤ 2), firstCoord_apply (by norm_num : 2 ≤ 2),
    ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (x - y) ⟨0, by norm_num⟩

private lemma abs_secondCoord_sub_le_norm (x y : CoordinateSpace 2) :
    |secondCoord x - secondCoord y| ≤ ‖x - y‖ := by
  rw [secondCoord_apply, secondCoord_apply, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (x - y) ⟨1, by norm_num⟩

/-- Computational rectangular domain $\Omega = [0, L_x] \times [0, L_y]$. -/
def omegaRect (Lx Ly : ℝ) : Set (CoordinateSpace 2) :=
  {x | firstCoord x ∈ Icc 0 Lx ∧ secondCoord x ∈ Icc 0 Ly}
lemma omegaRect_def (Lx Ly : ℝ) :
    omegaRect Lx Ly = {x | firstCoord x ∈ Icc 0 Lx ∧ secondCoord x ∈ Icc 0 Ly} := by
  unfold omegaRect; rfl
@[simp, grind =] lemma mem_omegaRect_iff {Lx Ly : ℝ} {x : CoordinateSpace 2} :
    x ∈ omegaRect Lx Ly ↔ firstCoord x ∈ Icc 0 Lx ∧ secondCoord x ∈ Icc 0 Ly := by
  unfold omegaRect; rfl

/-- Incoming boundary $\Gamma_1 = \{0\} \times [0, L_y]$. -/
def leftBoundary (Ly : ℝ) : Set (CoordinateSpace 2) :=
  {x | firstCoord x = 0 ∧ secondCoord x ∈ Icc 0 Ly}
lemma leftBoundary_def (Ly : ℝ) :
    leftBoundary Ly = {x | firstCoord x = 0 ∧ secondCoord x ∈ Icc 0 Ly} := by
  unfold leftBoundary; rfl
@[simp, grind =] lemma mem_leftBoundary_iff {Ly : ℝ} {x : CoordinateSpace 2} :
    x ∈ leftBoundary Ly ↔ firstCoord x = 0 ∧ secondCoord x ∈ Icc 0 Ly := by
  unfold leftBoundary; rfl

/-- Outgoing boundary $\Gamma_2 = \{L_x\} \times [0, L_y]$. -/
def rightBoundary (Lx Ly : ℝ) : Set (CoordinateSpace 2) :=
  {x | firstCoord x = Lx ∧ secondCoord x ∈ Icc 0 Ly}
lemma rightBoundary_def (Lx Ly : ℝ) :
    rightBoundary Lx Ly = {x | firstCoord x = Lx ∧ secondCoord x ∈ Icc 0 Ly} := by
  unfold rightBoundary; rfl
@[simp, grind =] lemma mem_rightBoundary_iff {Lx Ly : ℝ} {x : CoordinateSpace 2} :
    x ∈ rightBoundary Lx Ly ↔ firstCoord x = Lx ∧ secondCoord x ∈ Icc 0 Ly := by
  unfold rightBoundary; rfl

/-- Extended computational domain $\widetilde{\Omega} = [-h, L_x + h] \times [0, L_y]$. -/
def extendedOmegaRect (Lx Ly h : ℝ) : Set (CoordinateSpace 2) :=
  {x | firstCoord x ∈ Icc (-h) (Lx + h) ∧ secondCoord x ∈ Icc 0 Ly}
lemma extendedOmegaRect_def (Lx Ly h : ℝ) :
    extendedOmegaRect Lx Ly h =
      {x | firstCoord x ∈ Icc (-h) (Lx + h) ∧ secondCoord x ∈ Icc 0 Ly} := by
  unfold extendedOmegaRect; rfl
@[simp, grind =] lemma mem_extendedOmegaRect_iff {Lx Ly h : ℝ} {x : CoordinateSpace 2} :
    x ∈ extendedOmegaRect Lx Ly h ↔
      firstCoord x ∈ Icc (-h) (Lx + h) ∧ secondCoord x ∈ Icc 0 Ly := by
  unfold extendedOmegaRect; rfl

lemma leftBoundary_subset_omegaRect {Lx Ly : ℝ} (hLx : 0 ≤ Lx) :
    leftBoundary Ly ⊆ omegaRect Lx Ly := fun _ hx ↦ by
  rw [mem_leftBoundary_iff] at hx; rw [mem_omegaRect_iff]
  exact ⟨⟨hx.1.ge, hx.1.le.trans hLx⟩, hx.2⟩

lemma rightBoundary_subset_omegaRect {Lx Ly : ℝ} (hLx : 0 ≤ Lx) :
    rightBoundary Lx Ly ⊆ omegaRect Lx Ly := fun _ hx ↦ by
  rw [mem_rightBoundary_iff] at hx; rw [mem_omegaRect_iff]
  exact ⟨⟨hx.1.ge.trans' hLx, hx.1.le⟩, hx.2⟩

lemma omegaRect_subset_extendedOmegaRect {Lx Ly h : ℝ} (hh : 0 ≤ h) :
    omegaRect Lx Ly ⊆ extendedOmegaRect Lx Ly h := fun _ hx ↦ by
  rw [mem_omegaRect_iff] at hx; rw [mem_extendedOmegaRect_iff]
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩

/-- Transverse $L_y$-periodicity: $u(x_1, x_2 + L_y) = u(x_1, x_2)$ for all $x \in \mathbb{R}^2$. -/
def IsTransversePeriodic (Ly : ℝ) (u : CoordinateSpace 2 → ℝ) : Prop :=
  ∀ x : CoordinateSpace 2,
    u (x + toCoord (by norm_num : 2 ≤ 2) 0 (WithLp.toLp 2 (fun _ ↦ Ly))) = u x
lemma isTransversePeriodic_def (Ly : ℝ) (u : CoordinateSpace 2 → ℝ) :
    IsTransversePeriodic Ly u ↔
      ∀ x : CoordinateSpace 2,
        u (x + toCoord (by norm_num : 2 ≤ 2) 0 (WithLp.toLp 2 (fun _ ↦ Ly))) = u x := by
  unfold IsTransversePeriodic; rfl
@[simp, grind =] lemma isTransversePeriodic_iff (Ly : ℝ) (u : CoordinateSpace 2 → ℝ) :
    IsTransversePeriodic Ly u ↔
      ∀ x : CoordinateSpace 2,
        u (x + toCoord (by norm_num : 2 ≤ 2) 0 (WithLp.toLp 2 (fun _ ↦ Ly))) = u x := by
  unfold IsTransversePeriodic; rfl
lemma IsTransversePeriodic.apply {Ly : ℝ} {u : CoordinateSpace 2 → ℝ}
    (hu : IsTransversePeriodic Ly u) (x : CoordinateSpace 2) :
    u (x + toCoord (by norm_num : 2 ≤ 2) 0 (WithLp.toLp 2 (fun _ ↦ Ly))) = u x :=
  (isTransversePeriodic_iff Ly u).mp hu x

end DomainAndPeriodicity

/-! ### 2. Discrete Cutoff Indices `m_k^0`, `m_k^1`, `m_k^2` -/
section CutoffIndices

/-- Left cutoff index $m_k^0 = \max\{j \le -1 : (x_k^j)_1 < -h\} + 1$. -/
def cutoffIndexLeft (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (h : ℝ) : ℤ :=
  sSup {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h} + 1
lemma cutoffIndexLeft_def (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (h : ℝ) :
    cutoffIndexLeft xPart k h = sSup {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h} + 1 := by
  unfold cutoffIndexLeft; rfl
@[simp, grind =] lemma cutoffIndexLeft_apply (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (h : ℝ) :
    cutoffIndexLeft xPart k h = sSup {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h} + 1 := by
  unfold cutoffIndexLeft; rfl

/-- Right domain cutoff index $m_k^1 = \min\{j \ge 1 : (x_k^j)_1 > L_x\} - 1$. -/
def cutoffIndexRight (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (Lx : ℝ) : ℤ :=
  sInf {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)} - 1
lemma cutoffIndexRight_def (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (Lx : ℝ) :
    cutoffIndexRight xPart k Lx = sInf {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)} - 1 := by
  unfold cutoffIndexRight; rfl
@[simp, grind =] lemma cutoffIndexRight_apply (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (Lx : ℝ) :
    cutoffIndexRight xPart k Lx = sInf {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)} - 1 := by
  unfold cutoffIndexRight; rfl

/-- Extended right cutoff index $m_k^2 = \min\{j \ge 1 : (x_k^j)_1 > L_x + h\} - 1$. -/
def cutoffIndexExtRight (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (Lx h : ℝ) : ℤ :=
  sInf {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)} - 1
lemma cutoffIndexExtRight_def (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (Lx h : ℝ) :
    cutoffIndexExtRight xPart k Lx h =
      sInf {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)} - 1 := by
  unfold cutoffIndexExtRight; rfl
@[simp, grind =] lemma cutoffIndexExtRight_apply (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (Lx h : ℝ) :
    cutoffIndexExtRight xPart k Lx h =
      sInf {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)} - 1 := by
  unfold cutoffIndexExtRight; rfl

private lemma bddAbove_cutoffLeftSet (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (h : ℝ) :
    BddAbove {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h} := ⟨-1, fun _ hj ↦ hj.1⟩

private lemma bddBelow_cutoffRightSet (xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2)
    (k : Fin 1 → ℤ) (L : ℝ) :
    BddBelow {j : ℤ | 1 ≤ j ∧ L < firstCoord (xPart k j)} := ⟨1, fun _ hj ↦ hj.1⟩

private lemma rightCutoff_nonneg {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {L : ℝ} (hne : {j : ℤ | 1 ≤ j ∧ L < firstCoord (xPart k j)}.Nonempty) :
    0 ≤ sInf {j : ℤ | 1 ≤ j ∧ L < firstCoord (xPart k j)} - 1 := by
  have hle : 1 ≤ sInf {j : ℤ | 1 ≤ j ∧ L < firstCoord (xPart k j)} := le_csInf hne fun _ hj ↦ hj.1
  omega

private lemma firstCoord_le_of_le_rightCutoff {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {L : ℝ} {j : ℤ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ sInf {i : ℤ | 1 ≤ i ∧ L < firstCoord (xPart k i)} - 1) :
    firstCoord (xPart k j) ≤ L := by
  have hnot := notMem_of_lt_csInf (by omega : j < sInf _) (bddBelow_cutoffRightSet xPart k L)
  simp only [mem_ofPred_eq, not_and, not_lt] at hnot; exact hnot hj1

private lemma lt_firstCoord_of_rightCutoff_lt {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {L : ℝ} (hne : {j : ℤ | 1 ≤ j ∧ L < firstCoord (xPart k j)}.Nonempty)
    (hmono : Monotone (fun j ↦ firstCoord (xPart k j)))
    {j : ℤ} (hj : sInf {i : ℤ | 1 ≤ i ∧ L < firstCoord (xPart k i)} - 1 < j) :
    L < firstCoord (xPart k j) :=
  (Int.csInf_mem hne (bddBelow_cutoffRightSet xPart k L)).2.trans_le (hmono (by omega))

lemma cutoffIndexLeft_le_zero {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {h : ℝ} (hne : {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h}.Nonempty) :
    cutoffIndexLeft xPart k h ≤ 0 := by
  rw [cutoffIndexLeft_apply]
  have hle := csSup_le hne fun _ (hj : _ ≤ -1 ∧ _) ↦ hj.1; omega

lemma neg_le_firstCoord_of_cutoffIndexLeft_le {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {h : ℝ} {j : ℤ} (hj0 : cutoffIndexLeft xPart k h ≤ j) (hj1 : j ≤ -1) :
    -h ≤ firstCoord (xPart k j) := by
  rw [cutoffIndexLeft_apply] at hj0
  have hnot := notMem_of_csSup_lt (by omega : sSup _ < j) (bddAbove_cutoffLeftSet xPart k h)
  simp only [mem_ofPred_eq, not_and, not_lt] at hnot; exact hnot hj1

lemma firstCoord_lt_neg_of_lt_cutoffIndexLeft {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {h : ℝ} (hne : {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h}.Nonempty)
    (hmono : Monotone (fun j ↦ firstCoord (xPart k j)))
    {j : ℤ} (hj : j < cutoffIndexLeft xPart k h) : firstCoord (xPart k j) < -h := by
  rw [cutoffIndexLeft_apply] at hj
  exact (hmono (by omega)).trans_lt (Int.csSup_mem hne (bddAbove_cutoffLeftSet xPart k h)).2

lemma cutoffIndexRight_nonneg {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx : ℝ} (hne : {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)}.Nonempty) :
    0 ≤ cutoffIndexRight xPart k Lx := by rw [cutoffIndexRight_apply]; exact rightCutoff_nonneg hne

lemma cutoffIndexExtRight_nonneg {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx h : ℝ}
    (hne : {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)}.Nonempty) :
    0 ≤ cutoffIndexExtRight xPart k Lx h := by
  rw [cutoffIndexExtRight_apply]; exact rightCutoff_nonneg hne

lemma cutoffIndexRight_le_cutoffIndexExtRight {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx h : ℝ} (hh : 0 ≤ h)
    (hne : {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)}.Nonempty) :
    cutoffIndexRight xPart k Lx ≤ cutoffIndexExtRight xPart k Lx h := by
  rw [cutoffIndexRight_apply, cutoffIndexExtRight_apply]
  refine Int.sub_le_sub_right (csInf_le_csInf (bddBelow_cutoffRightSet xPart k Lx) hne ?_) 1
  exact fun _ hj ↦ ⟨hj.1, lt_of_le_of_lt (by linarith) hj.2⟩

lemma firstCoord_le_of_le_cutoffIndexRight {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx : ℝ} {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ cutoffIndexRight xPart k Lx) :
    firstCoord (xPart k j) ≤ Lx :=
  firstCoord_le_of_le_rightCutoff hj1 (by rwa [← cutoffIndexRight_apply])

lemma firstCoord_le_of_le_cutoffIndexExtRight {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx h : ℝ} {j : ℤ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ cutoffIndexExtRight xPart k Lx h) :
    firstCoord (xPart k j) ≤ Lx + h :=
  firstCoord_le_of_le_rightCutoff hj1 (by rwa [← cutoffIndexExtRight_apply])

lemma lt_firstCoord_of_cutoffIndexRight_lt {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx : ℝ} (hne : {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)}.Nonempty)
    (hmono : Monotone (fun j ↦ firstCoord (xPart k j)))
    {j : ℤ} (hj : cutoffIndexRight xPart k Lx < j) : Lx < firstCoord (xPart k j) :=
  lt_firstCoord_of_rightCutoff_lt hne hmono (by rwa [← cutoffIndexRight_apply])

lemma lt_firstCoord_of_cutoffIndexExtRight_lt {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2}
    {k : Fin 1 → ℤ} {Lx h : ℝ}
    (hne : {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)}.Nonempty)
    (hmono : Monotone (fun j ↦ firstCoord (xPart k j)))
    {j : ℤ} (hj : cutoffIndexExtRight xPart k Lx h < j) : Lx + h < firstCoord (xPart k j) :=
  lt_firstCoord_of_rightCutoff_lt hne hmono (by rwa [← cutoffIndexExtRight_apply])

lemma eulerPos_firstCoord_step_ge {a : CoordinateSpace 2 → CoordinateSpace 2}
    {α Δs : ℝ} (hΔ : 0 ≤ Δs) (ha : ∀ y, α ≤ firstCoord (a y))
    (ε : ℝ) (k : Fin 1 → ℤ) (j : ℤ) :
    α * Δs ≤ firstCoord (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k (j + 1)) -
      firstCoord (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k j) := by
  rcases le_or_gt 0 j with hj0 | hj0
  · rw [eulerPos_add_one_of_nonneg (by norm_num : 2 ≤ 2) a ε Δs k hj0]
    simp only [firstCoord_apply (by norm_num : 2 ≤ 2), PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, add_sub_cancel_left]
    have h1 := mul_le_mul_of_nonneg_right (ha (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k j)) hΔ
    rw [firstCoord_apply (by norm_num : 2 ≤ 2)] at h1; linarith
  · have hstep := eulerPos_sub_one_of_nonpos (by norm_num : 2 ≤ 2) a ε Δs k (by omega : j + 1 ≤ 0)
    rw [show j + 1 - 1 = j by ring] at hstep; rw [hstep]
    simp only [firstCoord_apply (by norm_num : 2 ≤ 2), PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, sub_sub_cancel]
    have h1 := mul_le_mul_of_nonneg_right
      (ha (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k (j + 1))) hΔ
    rw [firstCoord_apply (by norm_num : 2 ≤ 2)] at h1; linarith

lemma eulerPos_firstCoord_monotone {a : CoordinateSpace 2 → CoordinateSpace 2}
    {α Δs : ℝ} (hα : 0 ≤ α) (hΔ : 0 ≤ Δs) (ha : ∀ y, α ≤ firstCoord (a y))
    (ε : ℝ) (k : Fin 1 → ℤ) :
    Monotone (fun j ↦ firstCoord (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k j)) := by
  intro j₁ j₂ hj; obtain ⟨n, rfl⟩ := Int.exists_add_of_le hj; clear hj
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    linarith [eulerPos_firstCoord_step_ge hΔ ha ε k (j₁ + m), mul_nonneg hα hΔ]

private lemma eulerPos_firstCoord_ge_of_nat {a : CoordinateSpace 2 → CoordinateSpace 2}
    {α Δs : ℝ} (hΔ : 0 ≤ Δs) (ha : ∀ y, α ≤ firstCoord (a y))
    (ε : ℝ) (k : Fin 1 → ℤ) (n : ℕ) :
    (n : ℝ) * (α * Δs) ≤ firstCoord (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, eulerPos_zero, firstCoord_toCoord, le_refl]
  | succ m ih =>
    have hstep := eulerPos_firstCoord_step_ge hΔ ha ε k m; push_cast at hstep ⊢; linarith

private lemma eulerPos_firstCoord_le_of_neg_nat {a : CoordinateSpace 2 → CoordinateSpace 2}
    {α Δs : ℝ} (hΔ : 0 ≤ Δs) (ha : ∀ y, α ≤ firstCoord (a y))
    (ε : ℝ) (k : Fin 1 → ℤ) (n : ℕ) :
    firstCoord (eulerPos (by norm_num : 2 ≤ 2) a ε Δs k (-(n : ℤ))) ≤ -((n : ℝ) * (α * Δs)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul, eulerPos_zero, firstCoord_toCoord, le_refl]
  | succ m ih =>
    have hstep := eulerPos_firstCoord_step_ge hΔ ha ε k (-((m : ℤ) + 1))
    rw [show (-((m : ℤ) + 1) + 1) = -(m : ℤ) by ring] at hstep; push_cast at hstep ⊢; linarith

lemma cutoff_bounds_of_eulerPos {a : CoordinateSpace 2 → CoordinateSpace 2}
    {α Δs : ℝ} (hα : 0 < α) (hΔ : 0 < Δs) (ha : ∀ y, α ≤ firstCoord (a y))
    (ε Lx h : ℝ) (k : Fin 1 → ℤ) :
    let xPart := eulerPos (by norm_num : 2 ≤ 2) a ε Δs
    ({j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h}.Nonempty ∧
      BddAbove {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h}) ∧
    ({j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)}.Nonempty ∧
      BddBelow {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)}) ∧
    ({j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)}.Nonempty ∧
      BddBelow {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)}) ∧
    ∃ M₁ M₂ : ℤ,
      M₁ ≤ cutoffIndexLeft xPart k h ∧ cutoffIndexLeft xPart k h ≤ 0 ∧
      0 ≤ cutoffIndexExtRight xPart k Lx h ∧ cutoffIndexExtRight xPart k Lx h ≤ M₂ := by
  intro xPart
  have hstep : 0 < α * Δs := mul_pos hα hΔ
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max 1 (h / (α * Δs)))
  have hn₁_ge : 1 ≤ n₁ := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn₁).le
  have hn₁_mul : h < (n₁ : ℝ) * (α * Δs) :=
    (div_lt_iff₀ hstep).mp ((le_max_right _ _).trans_lt hn₁)
  have hmem_l : -(n₁ : ℤ) ∈ {j : ℤ | j ≤ -1 ∧ firstCoord (xPart k j) < -h} :=
    ⟨by omega, (eulerPos_firstCoord_le_of_neg_nat hΔ.le ha ε k n₁).trans_lt (by linarith)⟩
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (max 1 (max Lx (Lx + h) / (α * Δs)))
  have hn₂_ge : 1 ≤ n₂ := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn₂).le
  have hn₂_mul : max Lx (Lx + h) < (n₂ : ℝ) * (α * Δs) :=
    (div_lt_iff₀ hstep).mp ((le_max_right _ _).trans_lt hn₂)
  have hmem_r1 : (n₂ : ℤ) ∈ {j : ℤ | 1 ≤ j ∧ Lx < firstCoord (xPart k j)} :=
    ⟨by omega, ((le_max_left _ _).trans_lt hn₂_mul).trans_le
      (eulerPos_firstCoord_ge_of_nat hΔ.le ha ε k n₂)⟩
  have hmem_r2 : (n₂ : ℤ) ∈ {j : ℤ | 1 ≤ j ∧ Lx + h < firstCoord (xPart k j)} :=
    ⟨by omega, ((le_max_right _ _).trans_lt hn₂_mul).trans_le
      (eulerPos_firstCoord_ge_of_nat hΔ.le ha ε k n₂)⟩
  refine ⟨⟨⟨_, hmem_l⟩, bddAbove_cutoffLeftSet xPart k h⟩,
    ⟨⟨_, hmem_r1⟩, bddBelow_cutoffRightSet xPart k Lx⟩,
    ⟨⟨_, hmem_r2⟩, bddBelow_cutoffRightSet xPart k (Lx + h)⟩,
    -(n₁ : ℤ) + 1, (n₂ : ℤ) - 1, ?_, cutoffIndexLeft_le_zero ⟨_, hmem_l⟩,
    cutoffIndexExtRight_nonneg ⟨_, hmem_r2⟩, ?_⟩
  · rw [cutoffIndexLeft_apply]
    exact Int.add_le_add_right (le_csSup (bddAbove_cutoffLeftSet xPart k h) hmem_l) 1
  · rw [cutoffIndexExtRight_apply]
    exact Int.sub_le_sub_right (csInf_le (bddBelow_cutoffRightSet xPart k (Lx + h)) hmem_r2) 1

end CutoffIndices

/-! ### 3. Finite-Sum Representation `(eq_numTest_u)` -/
section FiniteSumFormula

private lemma notMem_closedBall_of_firstCoord_lt {x y : CoordinateSpace 2}
    {Lx Ly h : ℝ} (hx : x ∈ omegaRect Lx Ly) (hy : firstCoord y < -h) : y ∉ closedBall x h := by
  rw [mem_omegaRect_iff] at hx; rw [mem_closedBall_iff_norm, not_le]
  calc h < firstCoord x - firstCoord y := by linarith [hx.1.1]
    _ ≤ |firstCoord x - firstCoord y| := le_abs_self _
    _ = |firstCoord y - firstCoord x| := abs_sub_comm _ _
    _ ≤ ‖y - x‖ := abs_firstCoord_sub_le_norm y x

private lemma notMem_closedBall_of_lt_firstCoord {x y : CoordinateSpace 2}
    {Lx Ly h : ℝ} (hx : x ∈ omegaRect Lx Ly) (hy : Lx + h < firstCoord y) :
    y ∉ closedBall x h := by
  rw [mem_omegaRect_iff] at hx; rw [mem_closedBall_iff_norm, not_le]
  calc h < firstCoord y - firstCoord x := by linarith [hx.1.2]
    _ ≤ |firstCoord y - firstCoord x| := le_abs_self _
    _ ≤ ‖y - x‖ := abs_firstCoord_sub_le_norm y x

/-- **Finite-sum formula `(eq_numTest_u)`** for `fullyDiscrApproxWith` on $\Omega = [0, L_x] \times
[0, L_y]$ using the left and extended-right cutoff indices `m_k^0` and `m_k^2`. -/
theorem fullyDiscrApproxWith_eq_numTest_sum {ζ : ℝ → ℝ} (hζ : IsRadialKernel 2 ζ)
    {Lx Ly ℓ h Δs : ℝ} (hh : 0 < h)
    {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2} {rhoPart : (Fin 1 → ℤ) → ℤ → ℝ}
    {K : Finset (Fin 1 → ℤ)} {x : CoordinateSpace 2} (hx : x ∈ omegaRect Lx Ly)
    (hlow : ∀ k ∈ K, lowerTimeIndex ℓ Δs ≤ cutoffIndexLeft xPart k h)
    (hleft : ∀ k ∈ K, ∀ j : ℤ, j < cutoffIndexLeft xPart k h → firstCoord (xPart k j) < -h)
    (hright : ∀ k ∈ K, ∀ j : ℤ, cutoffIndexExtRight xPart k Lx h < j →
      Lx + h < firstCoord (xPart k j))
    (htrans : ∀ k : Fin 1 → ℤ, k ∉ K → ∀ j : ℤ, lowerTimeIndex ℓ Δs ≤ j →
      xPart k j ∉ closedBall x h) :
    fullyDiscrApproxWith 2 ζ ℓ h Δs xPart rhoPart x =
      ∑ k ∈ K, ∑ j ∈ Finset.Icc (cutoffIndexLeft xPart k h) (cutoffIndexExtRight xPart k Lx h),
        rhoPart k j * scaledKernel 2 ζ h (x - xPart k j) := by
  let J : Finset ℤ :=
    K.biUnion fun k ↦ Finset.Icc (cutoffIndexLeft xPart k h) (cutoffIndexExtRight xPart k Lx h)
  have hJ_low : ∀ j ∈ J, lowerTimeIndex ℓ Δs ≤ j := fun j hj ↦ by
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
    exact (hlow k hk).trans (Finset.mem_Icc.mp hjk).1
  have hsupp : ∀ j : ℤ, ∀ k : Fin 1 → ℤ, lowerTimeIndex ℓ Δs ≤ j →
      xPart k j ∈ closedBall x h → j ∈ J ∧ k ∈ K := fun j k hj hmem ↦ by
    have hk : k ∈ K := by by_contra hk_not; exact htrans k hk_not j hj hmem
    refine ⟨Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, hk⟩
    · by_contra hlt
      exact notMem_closedBall_of_firstCoord_lt hx (hleft k hk j (not_le.mp hlt)) hmem
    · by_contra hlt
      exact notMem_closedBall_of_lt_firstCoord hx (hright k hk j (not_le.mp hlt)) hmem
  rw [fullyDiscrApproxWith_eq_sum_of_finite hζ hh hJ_low hsupp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; symm
  refine Finset.sum_subset (Finset.subset_biUnion_of_mem
    (fun k ↦ Finset.Icc (cutoffIndexLeft xPart k h) (cutoffIndexExtRight xPart k Lx h)) hk) ?_
  intro j _ hj_not
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj_not
  have hnot_ball : xPart k j ∉ closedBall x h := hj_not.elim
    (fun hlt ↦ notMem_closedBall_of_firstCoord_lt hx (hleft k hk j hlt))
    (fun hgt ↦ notMem_closedBall_of_lt_firstCoord hx (hright k hk j hgt))
  rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hnot_ball
  rw [scaledKernel_eq_zero_of_lt_norm hζ hh hnot_ball, mul_zero]

/-- Specialization of `(eq_numTest_u)` to the repaired cubic spline kernel `cubicSplineKernel`. -/
theorem fullyDiscrApproxWith_cubicSpline_eq_numTest_sum
    {Lx Ly ℓ h Δs : ℝ} (hh : 0 < h)
    {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2} {rhoPart : (Fin 1 → ℤ) → ℤ → ℝ}
    {K : Finset (Fin 1 → ℤ)} {x : CoordinateSpace 2} (hx : x ∈ omegaRect Lx Ly)
    (hlow : ∀ k ∈ K, lowerTimeIndex ℓ Δs ≤ cutoffIndexLeft xPart k h)
    (hleft : ∀ k ∈ K, ∀ j : ℤ, j < cutoffIndexLeft xPart k h → firstCoord (xPart k j) < -h)
    (hright : ∀ k ∈ K, ∀ j : ℤ, cutoffIndexExtRight xPart k Lx h < j →
      Lx + h < firstCoord (xPart k j))
    (htrans : ∀ k : Fin 1 → ℤ, k ∉ K → ∀ j : ℤ, lowerTimeIndex ℓ Δs ≤ j →
      xPart k j ∉ closedBall x h) :
    fullyDiscrApproxWith 2 cubicSplineBase ℓ h Δs xPart rhoPart x =
      ∑ k ∈ K, ∑ j ∈ Finset.Icc (cutoffIndexLeft xPart k h) (cutoffIndexExtRight xPart k Lx h),
        rhoPart k j * cubicSplineKernel h (x - xPart k j) := by
  simpa only [cubicSplineKernel_apply] using
    fullyDiscrApproxWith_eq_numTest_sum isRadialKernel_cubicSplineBase hh hx
      hlow hleft hright htrans

/-- Specialization of `(eq_numTest_u)` to `fullyDiscrApprox` with `cubicSplineKernel` under
uniform positive streamwise drift `α ≤ a₁`. -/
theorem fullyDiscrApprox_cubicSpline_eq_numTest_sum
    {a : CoordinateSpace 2 → CoordinateSpace 2} {g : CoordinateSpace 1 → ℝ}
    {S a₀ : CoordinateSpace 2 → ℝ} {α Lx Ly ℓ h ε Δs : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hΔ : 0 < Δs) (ha : ∀ y, α ≤ firstCoord (a y))
    {K : Finset (Fin 1 → ℤ)} {x : CoordinateSpace 2} (hx : x ∈ omegaRect Lx Ly)
    (hlow : ∀ k ∈ K, lowerTimeIndex ℓ Δs ≤ cutoffIndexLeft (eulerPos (by norm_num) a ε Δs) k h)
    (htrans : ∀ k : Fin 1 → ℤ, k ∉ K → ∀ j : ℤ, lowerTimeIndex ℓ Δs ≤ j →
      eulerPos (by norm_num : 2 ≤ 2) a ε Δs k j ∉ closedBall x h) :
    fullyDiscrApprox (by norm_num : 2 ≤ 2) a g S a₀ cubicSplineBase ℓ h ε Δs x =
      ∑ k ∈ K, ∑ j ∈ Finset.Icc (cutoffIndexLeft (eulerPos (by norm_num) a ε Δs) k h)
          (cutoffIndexExtRight (eulerPos (by norm_num) a ε Δs) k Lx h),
        eulerRho (by norm_num : 2 ≤ 2) a g S a₀ ε Δs k j *
          cubicSplineKernel h (x - eulerPos (by norm_num : 2 ≤ 2) a ε Δs k j) := by
  rw [fullyDiscrApprox_def]
  refine fullyDiscrApproxWith_cubicSpline_eq_numTest_sum hh hx hlow ?_ ?_ htrans
  · exact fun k _ j hj ↦ firstCoord_lt_neg_of_lt_cutoffIndexLeft
      (cutoff_bounds_of_eulerPos hα hΔ ha ε Lx h k).1.1
      (eulerPos_firstCoord_monotone hα.le hΔ.le ha ε k) hj
  · exact fun k _ j hj ↦ lt_firstCoord_of_cutoffIndexExtRight_lt
      (cutoff_bounds_of_eulerPos hα hΔ ha ε Lx h k).2.2.1.1
      (eulerPos_firstCoord_monotone hα.le hΔ.le ha ε k) hj

end FiniteSumFormula

/-! ### 4. 9-Cell Linked-List Spatial Neighbor Grid -/
section LinkedListGrid

/-- Spatial grid cell `(⌊x₁ / h⌋, ⌊x₂ / h⌋)` of side length `h` containing `x ∈ ℝ²`. -/
def linkedCell (h : ℝ) (x : CoordinateSpace 2) : ℤ × ℤ :=
  (⌊firstCoord x / h⌋, ⌊secondCoord x / h⌋)
lemma linkedCell_def (h : ℝ) (x : CoordinateSpace 2) :
    linkedCell h x = (⌊firstCoord x / h⌋, ⌊secondCoord x / h⌋) := by unfold linkedCell; rfl
@[simp, grind =] lemma linkedCell_apply (h : ℝ) (x : CoordinateSpace 2) :
    linkedCell h x = (⌊firstCoord x / h⌋, ⌊secondCoord x / h⌋) := by unfold linkedCell; rfl

/-- The `3 × 3` neighborhood `{c₁ - 1, c₁, c₁ + 1} × {c₂ - 1, c₂, c₂ + 1}` around cell `c`. -/
def nineNeighborCells (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - 1) (c.1 + 1) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 1)
lemma nineNeighborCells_def (c : ℤ × ℤ) :
    nineNeighborCells c = Finset.Icc (c.1 - 1) (c.1 + 1) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 1) := by
  unfold nineNeighborCells; rfl
@[simp, grind =] lemma mem_nineNeighborCells_iff {c d : ℤ × ℤ} :
    d ∈ nineNeighborCells c ↔ c.1 - 1 ≤ d.1 ∧ d.1 ≤ c.1 + 1 ∧
      c.2 - 1 ≤ d.2 ∧ d.2 ≤ c.2 + 1 := by
  rw [nineNeighborCells_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, and_assoc]

theorem nineNeighborCells_card (c : ℤ × ℤ) : (nineNeighborCells c).card = 9 := by
  rw [nineNeighborCells_def, Finset.card_product, Int.card_Icc, Int.card_Icc,
    show (c.1 + 1 + 1 - (c.1 - 1)).toNat = 3 by omega,
    show (c.2 + 1 + 1 - (c.2 - 1)).toNat = 3 by omega]

private lemma floor_div_mem_Icc_of_abs_sub_le {a b h : ℝ} (hh : 0 < h) (hab : |b - a| ≤ h) :
    ⌊a / h⌋ - 1 ≤ ⌊b / h⌋ ∧ ⌊b / h⌋ ≤ ⌊a / h⌋ + 1 := by
  have hlo : a / h - 1 ≤ b / h := by
    rw [sub_le_iff_le_add, div_le_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
    linarith [(abs_le.mp hab).1]
  have hhi : b / h ≤ a / h + 1 := by
    rw [div_le_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
    linarith [(abs_le.mp hab).2]
  refine ⟨Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (a / h)]), ?_⟩
  have hlt : (⌊b / h⌋ : ℝ) < ((⌊a / h⌋ + 2 : ℤ) : ℝ) := by
    have hfloor := Int.lt_floor_add_one (a / h); push_cast; linarith [Int.floor_le (b / h)]
  have hlt_int : ⌊b / h⌋ < ⌊a / h⌋ + 2 := by exact_mod_cast hlt
  omega

/-- Any particle `y ∈ closedBall x h` lies in one of the nine neighbor cells of `x`. -/
theorem linkedCell_mem_nineNeighborCells_of_mem_closedBall {h : ℝ} (hh : 0 < h)
    {x y : CoordinateSpace 2} (hy : y ∈ closedBall x h) :
    linkedCell h y ∈ nineNeighborCells (linkedCell h x) := by
  rw [mem_closedBall_iff_norm] at hy
  rw [mem_nineNeighborCells_iff, linkedCell_apply, linkedCell_apply]
  have h1 := floor_div_mem_Icc_of_abs_sub_le hh ((abs_firstCoord_sub_le_norm y x).trans hy)
  have h2 := floor_div_mem_Icc_of_abs_sub_le hh ((abs_secondCoord_sub_le_norm y x).trans hy)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **9-cell linked-list reduction**: filtering each trajectory's index range `Icc m_k^0 m_k^2`
to particles whose cell belongs to `nineNeighborCells (linkedCell h x)` preserves
`fullyDiscrApproxWith`. -/
theorem fullyDiscrApproxWith_eq_linkedCell_sum {ζ : ℝ → ℝ} (hζ : IsRadialKernel 2 ζ)
    {Lx Ly ℓ h Δs : ℝ} (hh : 0 < h)
    {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2} {rhoPart : (Fin 1 → ℤ) → ℤ → ℝ}
    {K : Finset (Fin 1 → ℤ)} {x : CoordinateSpace 2} (hx : x ∈ omegaRect Lx Ly)
    (hlow : ∀ k ∈ K, lowerTimeIndex ℓ Δs ≤ cutoffIndexLeft xPart k h)
    (hleft : ∀ k ∈ K, ∀ j : ℤ, j < cutoffIndexLeft xPart k h → firstCoord (xPart k j) < -h)
    (hright : ∀ k ∈ K, ∀ j : ℤ, cutoffIndexExtRight xPart k Lx h < j →
      Lx + h < firstCoord (xPart k j))
    (htrans : ∀ k : Fin 1 → ℤ, k ∉ K → ∀ j : ℤ, lowerTimeIndex ℓ Δs ≤ j →
      xPart k j ∉ closedBall x h) :
    fullyDiscrApproxWith 2 ζ ℓ h Δs xPart rhoPart x =
      ∑ k ∈ K,
        ∑ j ∈ (Finset.Icc (cutoffIndexLeft xPart k h) (cutoffIndexExtRight xPart k Lx h)).filter
            (fun j ↦ linkedCell h (xPart k j) ∈ nineNeighborCells (linkedCell h x)),
          rhoPart k j * scaledKernel 2 ζ h (x - xPart k j) := by
  rw [fullyDiscrApproxWith_eq_numTest_sum hζ hh hx hlow hleft hright htrans]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_not ↦ ?_
  rw [Finset.mem_filter] at hj_not
  have hnot_ball : xPart k j ∉ closedBall x h := fun hmem ↦
    hj_not ⟨hj, linkedCell_mem_nineNeighborCells_of_mem_closedBall hh hmem⟩
  rw [mem_closedBall_iff_norm, not_le, norm_sub_rev] at hnot_ball
  rw [scaledKernel_eq_zero_of_lt_norm hζ hh hnot_ball, mul_zero]

/-- Pair-filtered 9-cell linked-list reduction over `(k, j)` in the particle array. -/
theorem fullyDiscrApproxWith_eq_linkedCell_pair_sum {ζ : ℝ → ℝ} (hζ : IsRadialKernel 2 ζ)
    {Lx Ly ℓ h Δs : ℝ} (hh : 0 < h)
    {xPart : (Fin 1 → ℤ) → ℤ → CoordinateSpace 2} {rhoPart : (Fin 1 → ℤ) → ℤ → ℝ}
    {K : Finset (Fin 1 → ℤ)} {x : CoordinateSpace 2} (hx : x ∈ omegaRect Lx Ly)
    (hlow : ∀ k ∈ K, lowerTimeIndex ℓ Δs ≤ cutoffIndexLeft xPart k h)
    (hleft : ∀ k ∈ K, ∀ j : ℤ, j < cutoffIndexLeft xPart k h → firstCoord (xPart k j) < -h)
    (hright : ∀ k ∈ K, ∀ j : ℤ, cutoffIndexExtRight xPart k Lx h < j →
      Lx + h < firstCoord (xPart k j))
    (htrans : ∀ k : Fin 1 → ℤ, k ∉ K → ∀ j : ℤ, lowerTimeIndex ℓ Δs ≤ j →
      xPart k j ∉ closedBall x h) :
    let particles : Finset ((Fin 1 → ℤ) × ℤ) :=
      K.biUnion fun k ↦
        (Finset.Icc (cutoffIndexLeft xPart k h) (cutoffIndexExtRight xPart k Lx h)).image
          (fun j ↦ (k, j))
    fullyDiscrApproxWith 2 ζ ℓ h Δs xPart rhoPart x =
      ∑ p ∈ particles.filter (fun p ↦
          linkedCell h (xPart p.1 p.2) ∈ nineNeighborCells (linkedCell h x)),
        rhoPart p.1 p.2 * scaledKernel 2 ζ h (x - xPart p.1 p.2) := by
  intro particles
  rw [fullyDiscrApproxWith_eq_linkedCell_sum hζ hh hx hlow hleft hright htrans]
  dsimp only [particles]
  rw [Finset.filter_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.filter_image, Finset.sum_image]
    intro a _ b _ hab; exact (Prod.ext_iff.mp hab).2
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨_, _, hj₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1
    obtain ⟨_, _, hj₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1
    exact hne (congrArg Prod.fst (hj₁.trans hj₂.symm))

end LinkedListGrid
end Papers.arxiv_2511_08774
