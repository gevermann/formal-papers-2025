module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2509_13259.Defs

/-!
# Particle Grouping Geometry and Groupwise Moment Preservation

This module formalizes the rectangular-box particle grouping geometry and global moment-preservation
additivity from Section 3.3 of `arXiv:2509.13259v1`.

In Section 3.3, stochastic particles lie in the simulation ball $B(0, v_R) \subset \mathbb{R}^3$,
which is covered by the bounding cube $[-v_R, v_R]^3$ of volume $(2 v_R)^3$. Partitioning the
bounding cube into $n_{\mathrm{groups}}$ equal-volume rectangular boxes yields the cube-to-ball
volume factor $(2 v_R)^3 / (\frac{4\pi}{3} v_R^3) = 6 / \pi$ in `\eqref{eq:NumberofGroups}`.
Choosing integer subdivision counts via iterated floors produces at most $n_{\mathrm{groups}}$
boxes, each of volume $(2 v_R)^3 / (m_x m_y m_z)$. Partitioning a global ensemble into finitely
many groups, replacing each group satisfying $N_{\mathrm{group}} > N_{\mathrm{red}}$ by a
moment-preserving reduced group and keeping smaller groups ($N_{\mathrm{group}} \le
N_{\mathrm{red}}$) unreduced preserves all moments up to order $K$, preserves strict weight
positivity globally, and strictly reduces total particle count whenever at least one group exceeds
$N_{\mathrm{red}}$.

## Main declarations

- `boundingCube`, `closedBall_subset_boundingCube`, `boundingCubeVolume_eq_cubeVolume`:
  bounding cube $[-v_R, v_R]^3 \subset \mathbb{R}^3$, covering of `Metric.closedBall 0 vR`, and
  Lebesgue volume $(2 v_R)^3$.
- `cubeVolume`, `simulationBallVolume`, `cubeVolume_div_simulationBallVolume`,
  `targetNumberOfGroups`, `targetNumberOfGroups_eq_volume_ratio`: bounding cube volume $(2 v_R)^3$,
  closed simulation ball volume $\frac{4}{3}\pi v_R^3$, ratio $6 / \pi$, and group-count formula
  $n_{\mathrm{groups}} = \frac{6}{\pi} \frac{N_{\mathrm{orig}}}{N_{\mathrm{group}}}$.
- `rectBoxGridCount`, `rectBoxGridCount_le`, `rectBoxVolume_eq`: integer floor subdivision count
  $\lfloor g^{1/3} \rfloor^2 \lfloor g / \lfloor g^{1/3} \rfloor^2 \rfloor \le g$ (`lines
  1089–1091`) and equal-box volume identity $\Delta v_x \Delta v_y \Delta v_z = V_{\mathrm{cube}} /
  (m_x m_y m_z)$.
- `particleMoment_sigma`, `preservesMomentsUpTo_grouped`: global moment additivity over a finite
  partition of particle groups.
- `ThresholdGroupIdx`, `thresholdGroupVel`, `thresholdGroupWeight`,
  `preservesMomentsUpTo_grouped_threshold`, `card_sigma_thresholdGroupIdx_le`,
  `card_sigma_thresholdGroupIdx_lt`: Section 3.3 thresholded groupwise reduction (`line 1097`)
  preserving moments up to order $K$, positive weights, and reducing global particle count.

## Source correspondence

- `arXiv:2509.13259v1`, Section 3.3 (`MainArticle.tex`, lines 1072–1115, Eq.
  `\eqref{eq:NumberofGroups}`).

## Implementation notes

- In `MainArticle.tex`, lines 1088–1092, the prose refers to $\Delta v_{i,j}$ and $\Delta v_k$ as
  "side lengths" of the rectangular boxes while writing the dimensionless integer floor formulas
  $\mathrm{floor}(n_{\mathrm{groups}}^{1/3})$ and
  $\mathrm{floor}(n_{\mathrm{groups}} / (\Delta v_i \Delta v_j))$. Those floor expressions give the
  integer subdivision counts along each coordinate axis (`rectBoxGridCount_le`), while the physical
  side length of each box along an axis subdivided into $m$ equal intervals on $[-v_R, v_R]$ is
  $2 v_R / m$ (`rectBoxVolume_eq`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13259

open MeasureTheory

/-! ### 1. Bounding cube vs. simulation ball volume ratio -/

/-- Closed axis-aligned bounding cube $[-v_R, v_R]^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def boundingCube (vR : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∀ i : Fin 3, v i ∈ Set.Icc (-vR) vR}

lemma boundingCube_def (vR : ℝ) :
    boundingCube vR = {v | ∀ i : Fin 3, v i ∈ Set.Icc (-vR) vR} := by rfl

@[simp, grind =]
lemma mem_boundingCube_iff {vR : ℝ} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ boundingCube vR ↔ ∀ i : Fin 3, -vR ≤ v i ∧ v i ≤ vR := by rfl

/-- The closed Euclidean simulation ball `Metric.closedBall 0 vR` is contained in the bounding cube
`[-vR, vR]^3`. -/
theorem closedBall_subset_boundingCube (vR : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR ⊆ boundingCube vR := by
  intro v hv i
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hcoord : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  exact abs_le.mp (hcoord.trans hv)

/-- Algebraic volume $(2 v_R)^3$ of the bounding cube $[-v_R, v_R]^3 \subset \mathbb{R}^3$. -/
def cubeVolume (vR : ℝ) : ℝ :=
  (2 * vR) ^ 3

lemma cubeVolume_def (vR : ℝ) : cubeVolume vR = (2 * vR) ^ 3 := by rfl

/-- For $0 \le v_R$, the Lebesgue measure of `boundingCube vR` in `EuclideanSpace ℝ (Fin 3)` equals
`cubeVolume vR = (2 * vR)^3`. -/
theorem boundingCubeVolume_eq_cubeVolume {vR : ℝ} (hvR : 0 ≤ vR) :
    (volume (boundingCube vR)).toReal = cubeVolume vR := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hmeas : MeasurableSet (boundingCube vR) := by
    have h2 : boundingCube vR =
        ⋂ i : Fin 3, (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) ⁻¹' Set.Icc (-vR) vR := by
      ext v; simp [boundingCube]
    rw [h2]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹' boundingCube vR =
      Set.Icc (fun _ : Fin 3 ↦ -vR) (fun _ : Fin 3 ↦ vR) := by
    ext x; simp [boundingCube, Pi.le_def, forall_and]
  rw [hpre, Real.volume_Icc_pi, Fin.prod_univ_three]
  have hlen : vR - -vR = 2 * vR := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity), cubeVolume_def]
  ring

/-- Real Lebesgue volume of the closed Euclidean simulation ball `Metric.closedBall 0 vR` in
`EuclideanSpace ℝ (Fin 3)`. -/
def simulationBallVolume (vR : ℝ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR)).toReal

lemma simulationBallVolume_def (vR : ℝ) :
    simulationBallVolume vR =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) vR)).toReal := by rfl

/-- Exact formula $\frac{4}{3} \pi v_R^3$ for the Lebesgue volume of the 3D closed simulation ball
for $0 \le v_R$. -/
theorem simulationBallVolume_eq {vR : ℝ} (hvR : 0 ≤ vR) :
    simulationBallVolume vR = 4 / 3 * Real.pi * vR ^ 3 := by
  rw [simulationBallVolume_def, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow hvR, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- For $v_R > 0$, the ratio of the bounding cube volume $(2 v_R)^3$ to the simulation ball volume
$\frac{4}{3}\pi v_R^3$ equals $6 / \pi$. -/
theorem cubeVolume_div_simulationBallVolume {vR : ℝ} (hvR : 0 < vR) :
    cubeVolume vR / simulationBallVolume vR = 6 / Real.pi := by
  rw [cubeVolume_def, simulationBallVolume_eq hvR.le]
  have hvne : vR ≠ 0 := hvR.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Target number of rectangular groups $n_{\mathrm{groups}} = \frac{6}{\pi}
\frac{N_{\mathrm{orig}}}{N_{\mathrm{group}}}$ covering the bounding cube when particles uniformly
populate the simulation ball. -/
def targetNumberOfGroups (Norig Ngroup : ℝ) : ℝ :=
  6 / Real.pi * (Norig / Ngroup)

lemma targetNumberOfGroups_def (Norig Ngroup : ℝ) :
    targetNumberOfGroups Norig Ngroup = 6 / Real.pi * (Norig / Ngroup) := by rfl

/-- For any simulation-ball radius $v_R > 0$, `targetNumberOfGroups Norig Ngroup` equals the
cube-to-ball volume ratio `(cubeVolume vR / simulationBallVolume vR)` multiplied by
`Norig / Ngroup`. -/
theorem targetNumberOfGroups_eq_volume_ratio {vR : ℝ} (hvR : 0 < vR) (Norig Ngroup : ℝ) :
    targetNumberOfGroups Norig Ngroup =
      (cubeVolume vR / simulationBallVolume vR) * (Norig / Ngroup) := by
  rw [targetNumberOfGroups_def, cubeVolume_div_simulationBallVolume hvR]

/-- Integer subdivision count $\lfloor g^{1/3} \rfloor^2 \cdot \lfloor g / \lfloor g^{1/3}
\rfloor^2 \rfloor$ of the rectangular grid covering $[-v_R, v_R]^3$. -/
def rectBoxGridCount (g : ℝ) : ℕ :=
  let n1 := Nat.floor (g ^ ((1 : ℝ) / 3))
  n1 ^ 2 * Nat.floor (g / (n1 : ℝ) ^ 2)

lemma rectBoxGridCount_def (g : ℝ) :
    rectBoxGridCount g =
      let n1 := Nat.floor (g ^ ((1 : ℝ) / 3))
      n1 ^ 2 * Nat.floor (g / (n1 : ℝ) ^ 2) := by rfl

/-- The total number of equal-volume subdivisions produced by `rectBoxGridCount g` never exceeds
`g` (for $g \ge 0$). -/
theorem rectBoxGridCount_le {g : ℝ} (hg : 0 ≤ g) :
    (rectBoxGridCount g : ℝ) ≤ g := by
  rw [rectBoxGridCount_def]
  set n1 : ℕ := Nat.floor (g ^ ((1 : ℝ) / 3))
  by_cases hn : n1 = 0
  · simp [hn, hg]
  · have hn_pos : (0 : ℝ) < (n1 : ℝ) ^ 2 := by
      have : 0 < n1 := Nat.pos_of_ne_zero hn
      positivity
    have hfl : (Nat.floor (g / (n1 : ℝ) ^ 2) : ℝ) ≤ g / (n1 : ℝ) ^ 2 :=
      Nat.floor_le (div_nonneg hg hn_pos.le)
    push_cast
    calc
      (n1 : ℝ) ^ 2 * (Nat.floor (g / (n1 : ℝ) ^ 2) : ℝ)
        ≤ (n1 : ℝ) ^ 2 * (g / (n1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hfl hn_pos.le
      _ = g := mul_div_cancel₀ g hn_pos.ne'

/-- Subdividing $[-v_R, v_R]^3$ into $m_x, m_y, m_z > 0$ equal intervals along the three axes gives
physical box side lengths $\Delta v_a = 2 v_R / m_a$ whose volume product $\Delta v_x \Delta v_y
\Delta v_z$ equals `cubeVolume vR / (mx * my * mz)`. -/
theorem rectBoxVolume_eq (vR : ℝ) {mx my mz : ℕ} (hx : 0 < mx) (hy : 0 < my) (hz : 0 < mz) :
    (2 * vR / (mx : ℝ)) * (2 * vR / (my : ℝ)) * (2 * vR / (mz : ℝ)) =
      cubeVolume vR / ((mx : ℝ) * (my : ℝ) * (mz : ℝ)) := by
  have hx' : (mx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (my : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz' : (mz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  rw [cubeVolume_def]
  field_simp

/-! ### 2. Groupwise partition additivity and thresholded reduction -/

/-- Moments of an ensemble partitioned across finite groups `g : G` with particle indices `ι g`
equal the sum of the individual group moments. -/
theorem particleMoment_sigma {G : Type*} [Fintype G] {ι : G → Type*} [∀ g, Fintype (ι g)]
    {d : ℕ} (v : (g : G) → ι g → EuclideanSpace ℝ (Fin d)) (w : (g : G) → ι g → ℝ)
    (k : Fin d → ℕ) :
    particleMoment (fun p : Sigma ι ↦ v p.1 p.2) (fun p : Sigma ι ↦ w p.1 p.2) k =
      ∑ g : G, particleMoment (v g) (w g) k := by
  simp [particleMoment_def, Fintype.sum_sigma]

/-- Applying an order-$\le K$ moment-preserving reduction independently to each group of a finite
partition preserves all global moments up to order $K$, and preserves positivity if every reduced
group has positive weights. -/
theorem preservesMomentsUpTo_grouped {G : Type*} [Fintype G]
    {ι₁ ι₂ : G → Type*} [∀ g, Fintype (ι₁ g)] [∀ g, Fintype (ι₂ g)] {d K : ℕ}
    (vOrig : (g : G) → ι₁ g → EuclideanSpace ℝ (Fin d)) (wOrig : (g : G) → ι₁ g → ℝ)
    (vRed : (g : G) → ι₂ g → EuclideanSpace ℝ (Fin d)) (wRed : (g : G) → ι₂ g → ℝ)
    (hgroup : ∀ g : G, PreservesMomentsUpTo K (vOrig g) (wOrig g) (vRed g) (wRed g))
    (hw : ∀ g j, 0 < wRed g j) :
    (∀ p : Sigma ι₂, 0 < wRed p.1 p.2) ∧
      PreservesMomentsUpTo K
        (fun p : Sigma ι₁ ↦ vOrig p.1 p.2) (fun p : Sigma ι₁ ↦ wOrig p.1 p.2)
        (fun p : Sigma ι₂ ↦ vRed p.1 p.2) (fun p : Sigma ι₂ ↦ wRed p.1 p.2) := by
  refine ⟨fun p ↦ hw p.1 p.2, ?_⟩
  rw [preservesMomentsUpTo_iff]
  intro k hk
  rw [particleMoment_sigma, particleMoment_sigma]
  exact Finset.sum_congr rfl fun g _ ↦ preservesMomentsUpTo_iff.mp (hgroup g) k hk

/-- Particle index type of group `g` after thresholded reduction: selects `ιRed g` when
`Nred < Fintype.card (ιOrig g)` and retains `ιOrig g` when `Fintype.card (ιOrig g) ≤ Nred`. -/
abbrev ThresholdGroupIdx {G : Type*} (ιOrig ιRed : G → Type*) [∀ g, Fintype (ιOrig g)]
    (Nred : ℕ) (g : G) : Type _ :=
  { _j : ιRed g // Nred < Fintype.card (ιOrig g) } ⊕
    { _j : ιOrig g // ¬ Nred < Fintype.card (ιOrig g) }

/-- Velocities of group `g` under thresholded reduction. -/
def thresholdGroupVel {G : Type*} {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)] {d : ℕ}
    (Nred : ℕ)
    (vOrig : (g : G) → ιOrig g → EuclideanSpace ℝ (Fin d))
    (vRed : (g : G) → ιRed g → EuclideanSpace ℝ (Fin d))
    (g : G) : ThresholdGroupIdx ιOrig ιRed Nred g → EuclideanSpace ℝ (Fin d)
  | Sum.inl j => vRed g j.1
  | Sum.inr j => vOrig g j.1

/-- Weights of group `g` under thresholded reduction. -/
def thresholdGroupWeight {G : Type*} {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)]
    (Nred : ℕ)
    (wOrig : (g : G) → ιOrig g → ℝ)
    (wRed : (g : G) → ιRed g → ℝ)
    (g : G) : ThresholdGroupIdx ιOrig ιRed Nred g → ℝ
  | Sum.inl j => wRed g j.1
  | Sum.inr j => wOrig g j.1

private def thresholdGroupEquivOfGt {G : Type*} {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)]
    {Nred : ℕ} {g : G} (hg : Nred < Fintype.card (ιOrig g)) :
    ThresholdGroupIdx ιOrig ιRed Nred g ≃ ιRed g where
  toFun
    | Sum.inl j => j.1
    | Sum.inr j => False.elim (j.2 hg)
  invFun j := Sum.inl ⟨j, hg⟩
  left_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, h⟩ => False.elim (h hg)
  right_inv _ := rfl

private def thresholdGroupEquivOfLe {G : Type*} {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)]
    {Nred : ℕ} {g : G} (hg : ¬ Nred < Fintype.card (ιOrig g)) :
    ThresholdGroupIdx ιOrig ιRed Nred g ≃ ιOrig g where
  toFun
    | Sum.inl j => False.elim (hg j.2)
    | Sum.inr j => j.1
  invFun j := Sum.inr ⟨j, hg⟩
  left_inv
    | Sum.inl ⟨_, h⟩ => False.elim (hg h)
    | Sum.inr ⟨_, _⟩ => rfl
  right_inv _ := rfl

/-- Exact per-group particle count after thresholded reduction. -/
theorem card_thresholdGroupIdx {G : Type*} (ιOrig ιRed : G → Type*)
    [∀ g, Fintype (ιOrig g)] [∀ g, Fintype (ιRed g)] (Nred : ℕ) (g : G) :
    Fintype.card (ThresholdGroupIdx ιOrig ιRed Nred g) =
      if Nred < Fintype.card (ιOrig g) then Fintype.card (ιRed g) else Fintype.card (ιOrig g) := by
  by_cases hg : Nred < Fintype.card (ιOrig g)
  · simp only [hg, ↓reduceIte]
    exact Fintype.card_congr (thresholdGroupEquivOfGt hg)
  · simp only [hg, ↓reduceIte]
    exact Fintype.card_congr (thresholdGroupEquivOfLe hg)

/-- Under thresholded groupwise reduction, groups with `Fintype.card (ιOrig g) > Nred` are replaced
by reduced groups `(vRed g, wRed g)` preserving moments up to order $K$, while smaller groups
(`Fintype.card (ιOrig g) ≤ Nred`) retain their original particles and weights unchanged; the
combined global ensemble preserves all moments up to order $K$ and maintains strictly positive
weights. -/
theorem preservesMomentsUpTo_grouped_threshold {G : Type*} [Fintype G]
    {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)] [∀ g, Fintype (ιRed g)]
    {d K : ℕ} (Nred : ℕ)
    (vOrig : (g : G) → ιOrig g → EuclideanSpace ℝ (Fin d)) (wOrig : (g : G) → ιOrig g → ℝ)
    (vRed : (g : G) → ιRed g → EuclideanSpace ℝ (Fin d)) (wRed : (g : G) → ιRed g → ℝ)
    (hred : ∀ g : G, Nred < Fintype.card (ιOrig g) →
      PreservesMomentsUpTo K (vOrig g) (wOrig g) (vRed g) (wRed g))
    (hwOrig : ∀ g j, 0 < wOrig g j)
    (hwRed : ∀ g, Nred < Fintype.card (ιOrig g) → ∀ j, 0 < wRed g j) :
    (∀ p : Sigma (ThresholdGroupIdx ιOrig ιRed Nred),
      0 < thresholdGroupWeight Nred wOrig wRed p.1 p.2) ∧
      PreservesMomentsUpTo K
        (fun p : Sigma ιOrig ↦ vOrig p.1 p.2) (fun p : Sigma ιOrig ↦ wOrig p.1 p.2)
        (fun p : Sigma (ThresholdGroupIdx ιOrig ιRed Nred) ↦
          thresholdGroupVel Nred vOrig vRed p.1 p.2)
        (fun p : Sigma (ThresholdGroupIdx ιOrig ιRed Nred) ↦
          thresholdGroupWeight Nred wOrig wRed p.1 p.2) := by
  refine preservesMomentsUpTo_grouped (K := K) vOrig wOrig
    (thresholdGroupVel Nred vOrig vRed) (thresholdGroupWeight Nred wOrig wRed)
    (fun g ↦ ?_) (fun g j ↦ ?_)
  · by_cases hg : Nred < Fintype.card (ιOrig g)
    · let e := thresholdGroupEquivOfGt (ιRed := ιRed) hg
      have hv : thresholdGroupVel Nred vOrig vRed g = vRed g ∘ e := by
        ext x a; rcases x with ⟨_, _⟩ | ⟨_, h⟩; · rfl
        · exact False.elim (h hg)
      have hw : thresholdGroupWeight Nred wOrig wRed g = wRed g ∘ e := by
        ext x; rcases x with ⟨_, _⟩ | ⟨_, h⟩; · rfl
        · exact False.elim (h hg)
      rw [preservesMomentsUpTo_iff, hv, hw]
      intro k hk
      rw [particleMoment_congr_equiv e]
      exact preservesMomentsUpTo_iff.mp (hred g hg) k hk
    · let e := thresholdGroupEquivOfLe (ιRed := ιRed) hg
      have hv : thresholdGroupVel Nred vOrig vRed g = vOrig g ∘ e := by
        ext x a; rcases x with ⟨_, h⟩ | ⟨_, _⟩; · exact False.elim (hg h)
        · rfl
      have hw : thresholdGroupWeight Nred wOrig wRed g = wOrig g ∘ e := by
        ext x; rcases x with ⟨_, h⟩ | ⟨_, _⟩; · exact False.elim (hg h)
        · rfl
      rw [preservesMomentsUpTo_iff, hv, hw]
      intro k _
      exact particleMoment_congr_equiv e (vOrig g) (wOrig g) k
  · rcases j with ⟨j, hg⟩ | ⟨j, _⟩
    · exact hwRed g hg j
    · exact hwOrig g j

/-- When every reduced group has at most `Nred` particles, thresholded groupwise reduction never
increases the total global particle count. -/
theorem card_sigma_thresholdGroupIdx_le {G : Type*} [Fintype G]
    {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)] [∀ g, Fintype (ιRed g)]
    (Nred : ℕ)
    (hcard : ∀ g : G, Nred < Fintype.card (ιOrig g) → Fintype.card (ιRed g) ≤ Nred) :
    Fintype.card (Sigma (ThresholdGroupIdx ιOrig ιRed Nred)) ≤ Fintype.card (Sigma ιOrig) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [card_thresholdGroupIdx]
  split_ifs with hg
  · exact (hcard g hg).trans hg.le
  · exact le_rfl

/-- Whenever every reduced group has at most `Nred` particles and at least one group strictly
exceeds `Nred` original particles, thresholded groupwise reduction strictly reduces the total
global particle count. -/
theorem card_sigma_thresholdGroupIdx_lt {G : Type*} [Fintype G]
    {ιOrig ιRed : G → Type*} [∀ g, Fintype (ιOrig g)] [∀ g, Fintype (ιRed g)]
    (Nred : ℕ)
    (hcard : ∀ g : G, Nred < Fintype.card (ιOrig g) → Fintype.card (ιRed g) ≤ Nred)
    (hex : ∃ g : G, Nred < Fintype.card (ιOrig g)) :
    Fintype.card (Sigma (ThresholdGroupIdx ιOrig ιRed Nred)) < Fintype.card (Sigma ιOrig) := by
  obtain ⟨g₀, hg₀⟩ := hex
  rw [Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_lt_sum (fun g _ ↦ ?_) ⟨g₀, Finset.mem_univ g₀, ?_⟩
  · rw [card_thresholdGroupIdx]
    split_ifs with hg
    · exact (hcard g hg).trans hg.le
    · exact le_rfl
  · rw [card_thresholdGroupIdx]; simp only [hg₀, ↓reduceIte]
    exact (hcard g₀ hg₀).trans_lt hg₀

end Papers.arxiv_2509_13259

end

end
