module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Andre, Venky P. Krishnan, Clifford
   Nolan, "Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear
   Trajectories", arXiv:2503.11323, https://arxiv.org/abs/2503.11323v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ProlateSpheroidal
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Multistatic 3D SAR Forward Model, Phase Derivatives, and Collinear Ring Symmetry

Formalizes Sections 1 and 2 (acquisition geometry, collinear ring artefacts, Born phase, forward and
backprojection oscillatory integrals, and exact Fréchet derivatives) of Daniel Andre,
Venkateswaran P. Krishnan, and Clifford Nolan, *Artefact Analysis of Multistatic Three-Dimensional
SAR Imaging with Two Linear Trajectories* (`arXiv:2503.11323v1`,
`JMIV.tex`):

1. **Wave-speed reflectivity, two-line acquisition geometry, and collinear ring artefacts**:
   squared-slowness reflectivity `reflectivity` (`JMIV.tex` eq. (2.5)), horizontal linear
   transmitter and receiver trajectories `txTrajectoryAt`, `rxTrajectoryAt`, `txTrajectory`,
   `perpTxTrajectory`, and `rxTrajectory` (`JMIV.tex` eqs. (2.1)–(2.2), §4), open acquisition
   manifold `acquisitionManifold` (`JMIV.tex` eq. (2.6)), and the Section 1 collinear cylindrical
   symmetry theorems (`collinearRing_bistatic_invariance`, `collinearRing_distinct_lower_halfSpace`)
   proving that collinear trajectories generate a continuum ring of indistinguishable scatterers
   even within the lower half-space.
2. **Born phase function, oscillatory-integral forward operator, and formal $L^2$ adjoint**:
   bistatic travel-distance sum `bistaticRangeAt` / `bistaticRange`, Born high-frequency phase
   `bornPhase` (`JMIV.tex` eq. `\label{Born}` and §4), oscillatory-integral forward scattering
   operator `forwardModel` (`JMIV.tex` eq. `\label{fm}`), backprojection adjoint `adjointModel`,
   and Fubini $L^2$-duality (`integral_forwardModel_mul_conj_eq`).
3. **Exact Fréchet derivatives and non-degeneracy of the Born phase**: exact derivatives of
   `bornPhase` with respect to frequency $\nu$, acquisition coordinates $(s, r, t)$, and scatterer
   position $x$, together with Hörmander phase non-degeneracy (`bornPhase_nondegenerate`).

## Main declarations

* `Papers.arxiv_2503_11323.reflectivity`, `Papers.arxiv_2503_11323.txTrajectoryAt`,
  `Papers.arxiv_2503_11323.rxTrajectoryAt`, `Papers.arxiv_2503_11323.txTrajectory`,
  `Papers.arxiv_2503_11323.perpTxTrajectory`, `Papers.arxiv_2503_11323.rxTrajectory`.
* `Papers.arxiv_2503_11323.collinearRingPoint`,
  `Papers.arxiv_2503_11323.collinearRing_bistatic_invariance`,
  `Papers.arxiv_2503_11323.collinearRing_distinct_lower_halfSpace`.
* `Papers.arxiv_2503_11323.acquisitionSet`, `Papers.arxiv_2503_11323.acquisitionManifold`,
  `Papers.arxiv_2503_11323.bistaticRangeAt`, `Papers.arxiv_2503_11323.bistaticRange`,
  `Papers.arxiv_2503_11323.bornPhase`, `Papers.arxiv_2503_11323.forwardModel`,
  `Papers.arxiv_2503_11323.adjointModel`,
  `Papers.arxiv_2503_11323.integral_forwardModel_mul_conj_eq`.
* `Papers.arxiv_2503_11323.bornDataGradVec`, `Papers.arxiv_2503_11323.bornSpaceCovec`,
  `Papers.arxiv_2503_11323.hasDerivAt_bornPhase_omega`,
  `Papers.arxiv_2503_11323.hasFDerivAt_bornPhase_data`,
  `Papers.arxiv_2503_11323.hasFDerivAt_bornPhase_space`,
  `Papers.arxiv_2503_11323.fderiv_bornPhase_data`,
  `Papers.arxiv_2503_11323.neg_fderiv_bornPhase_space`,
  `Papers.arxiv_2503_11323.bornPhase_nondegenerate`.

## Source correspondence

* `JMIV.tex` (`arXiv:2503.11323v1`):
  - §1 (lines 302–308): `reflectivity`, `collinearRingPoint`, `collinearRing_bistatic_invariance`,
    `collinearRing_distinct_lower_halfSpace`.
  - §2 (lines 324–359), `\label{Born}`: `perpTxTrajectory`, `rxTrajectory`,
    `acquisitionManifold`, `bornPhase`, `forwardModel`, `adjointModel`,
    `integral_forwardModel_mul_conj_eq`, `fderiv_bornPhase_data`, `neg_fderiv_bornPhase_space`,
    `bornPhase_nondegenerate`.
  - §4 (lines 725–742): `txTrajectory`, `bornPhase` for general $\delta = \cot \beta$.

## Formalization Notes

None in Sections 1–2.
-/

public section

namespace Papers.arxiv_2503_11323

open EuclideanGeometry MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

/-! ### 1. Reflectivity, two-line trajectories, and collinear cylindrical ring artefacts -/

/-- Reflectivity function $V(x) = c_0^{-2} - c(x)^{-2}$ measuring the squared-slowness deviation of
the local wave speed $c(x)$ from background speed $c_0$. -/
noncomputable def reflectivity (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / c₀ ^ 2 - 1 / c x ^ 2

/-- Definitional unfolding of `reflectivity`. -/
theorem reflectivity_def (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflectivity c₀ c x = 1 / c₀ ^ 2 - 1 / c x ^ 2 := by rfl

@[simp, grind =]
theorem reflectivity_apply (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflectivity c₀ c x = 1 / c₀ ^ 2 - 1 / c x ^ 2 := by rfl

/-- For positive speeds $c_0 > 0$ and $c(x) > 0$, `reflectivity c₀ c x = 0` iff $c(x) = c_0$. -/
theorem reflectivity_eq_zero_iff {c₀ : ℝ} {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hc₀ : 0 < c₀) (hcx : 0 < c x) :
    reflectivity c₀ c x = 0 ↔ c x = c₀ := by
  rw [reflectivity_def, sub_eq_zero, one_div, one_div, inv_inj, sq_eq_sq₀ hc₀.le hcx.le, eq_comm]

/-- Horizontal linear transmitter trajectory $\gamma_1(s) = (2 s \delta, 2 s, h)$ at altitude $h$
with slope parameter $\delta = \cot \beta$. -/
noncomputable def txTrajectoryAt (δ h s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 (2 * s * δ) (2 * s) h

/-- Horizontal linear receiver trajectory $\gamma_2(r) = (2 r, 0, h)$ at altitude $h$. -/
noncomputable def rxTrajectoryAt (h r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 (2 * r) 0 h

/-- Altitude-zero transmitter trajectory $\gamma_1(s) = (2 s \delta, 2 s, 0)$. -/
noncomputable def txTrajectory (δ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  txTrajectoryAt δ 0 s

/-- Altitude-zero perpendicular transmitter trajectory $\gamma_1(s) = (0, 2 s, 0)$ ($\delta = 0$).
-/
noncomputable def perpTxTrajectory (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  txTrajectory 0 s

/-- Altitude-zero receiver trajectory $\gamma_2(r) = (2 r, 0, 0)$. -/
noncomputable def rxTrajectory (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rxTrajectoryAt 0 r

theorem txTrajectoryAt_def (δ h s : ℝ) :
    txTrajectoryAt δ h s = euclid3 (2 * s * δ) (2 * s) h := by rfl

theorem rxTrajectoryAt_def (h r : ℝ) : rxTrajectoryAt h r = euclid3 (2 * r) 0 h := by rfl

theorem txTrajectory_def (δ s : ℝ) : txTrajectory δ s = euclid3 (2 * s * δ) (2 * s) 0 := by rfl

theorem perpTxTrajectory_def (s : ℝ) : perpTxTrajectory s = euclid3 0 (2 * s) 0 := by
  rw [perpTxTrajectory, txTrajectory_def]; simp

theorem rxTrajectory_def (r : ℝ) : rxTrajectory r = euclid3 (2 * r) 0 0 := by rfl

@[simp, grind =] theorem txTrajectoryAt_apply_zero (δ h s : ℝ) :
    txTrajectoryAt δ h s 0 = 2 * s * δ := by rfl
@[simp, grind =] theorem txTrajectoryAt_apply_one (δ h s : ℝ) :
    txTrajectoryAt δ h s 1 = 2 * s := by rfl
@[simp, grind =] theorem txTrajectoryAt_apply_two (δ h s : ℝ) :
    txTrajectoryAt δ h s 2 = h := by rfl
@[simp, grind =] theorem txTrajectoryAt_zero_height (δ s : ℝ) :
    txTrajectoryAt δ 0 s = txTrajectory δ s := by rfl

@[simp, grind =] theorem rxTrajectoryAt_apply_zero (h r : ℝ) :
    rxTrajectoryAt h r 0 = 2 * r := by rfl
@[simp, grind =] theorem rxTrajectoryAt_apply_one (h r : ℝ) :
    rxTrajectoryAt h r 1 = 0 := by rfl
@[simp, grind =] theorem rxTrajectoryAt_apply_two (h r : ℝ) :
    rxTrajectoryAt h r 2 = h := by rfl
@[simp, grind =] theorem rxTrajectoryAt_zero_height (r : ℝ) :
    rxTrajectoryAt 0 r = rxTrajectory r := by rfl

@[simp, grind =] theorem txTrajectory_apply_zero (δ s : ℝ) :
    txTrajectory δ s 0 = 2 * s * δ := by rfl
@[simp, grind =] theorem txTrajectory_apply_one (δ s : ℝ) :
    txTrajectory δ s 1 = 2 * s := by rfl
@[simp, grind =] theorem txTrajectory_apply_two (δ s : ℝ) :
    txTrajectory δ s 2 = 0 := by rfl

@[simp, grind =] theorem perpTxTrajectory_apply_zero (s : ℝ) : perpTxTrajectory s 0 = 0 := by
  simp [perpTxTrajectory]
@[simp, grind =] theorem perpTxTrajectory_apply_one (s : ℝ) :
    perpTxTrajectory s 1 = 2 * s := by rfl
@[simp, grind =] theorem perpTxTrajectory_apply_two (s : ℝ) :
    perpTxTrajectory s 2 = 0 := by rfl

@[simp, grind =] theorem rxTrajectory_apply_zero (r : ℝ) : rxTrajectory r 0 = 2 * r := by rfl
@[simp, grind =] theorem rxTrajectory_apply_one (r : ℝ) : rxTrajectory r 1 = 0 := by rfl
@[simp, grind =] theorem rxTrajectory_apply_two (r : ℝ) : rxTrajectory r 2 = 0 := by rfl

@[simp, grind =]
theorem txTrajectory_zero_slope (s : ℝ) : txTrajectory 0 s = perpTxTrajectory s := by rfl

/-- Vertical shift reduces altitude-$h$ transmitter distances to altitude-$0$ distances. -/
theorem dist_txTrajectoryAt_eq_dist_txTrajectory (δ h s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (txTrajectoryAt δ h s) = dist (x - euclid3 0 0 h) (txTrajectory δ s) := by
  rw [dist_eq_sqrt_three, dist_eq_sqrt_three]; simp

/-- Vertical shift reduces altitude-$h$ receiver distances to altitude-$0$ distances. -/
theorem dist_rxTrajectoryAt_eq_dist_rxTrajectory (h r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (rxTrajectoryAt h r) = dist (x - euclid3 0 0 h) (rxTrajectory r) := by
  rw [dist_eq_sqrt_three, dist_eq_sqrt_three]; simp

/-- Point $(x_1, R \cos \psi, h + R \sin \psi)$ on the circle of radius $R$ orthogonal to a
collinear antenna axis $\{(u, 0, h) : u \in \mathbb{R}\}$. -/
noncomputable def collinearRingPoint (x₁ h R ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 x₁ (R * Real.cos ψ) (h + R * Real.sin ψ)

theorem collinearRingPoint_def (x₁ h R ψ : ℝ) :
    collinearRingPoint x₁ h R ψ = euclid3 x₁ (R * Real.cos ψ) (h + R * Real.sin ψ) := by rfl

@[simp, grind =] theorem collinearRingPoint_apply_zero (x₁ h R ψ : ℝ) :
    collinearRingPoint x₁ h R ψ 0 = x₁ := by rfl
@[simp, grind =] theorem collinearRingPoint_apply_one (x₁ h R ψ : ℝ) :
    collinearRingPoint x₁ h R ψ 1 = R * Real.cos ψ := by rfl
@[simp, grind =] theorem collinearRingPoint_apply_two (x₁ h R ψ : ℝ) :
    collinearRingPoint x₁ h R ψ 2 = h + R * Real.sin ψ := by rfl

/-- Section 1 collinear cylindrical symmetry: when transmitters $(2s, 0, h)$ and receivers
$(2r, 0, h)$ are collinear ($\beta \in \{0, \pi\}$), every point on the circle
`collinearRingPoint x₁ h R ψ` has $\psi$-independent distances $\sqrt{(x_1 - 2u)^2 + R^2}$ to every
source and receiver position, generating a full ring of indistinguishable scatterers. -/
theorem collinearRing_bistatic_invariance (x₁ h R ψ s r : ℝ) :
    dist (collinearRingPoint x₁ h R ψ) (rxTrajectoryAt h s) = √((x₁ - 2 * s) ^ 2 + R ^ 2) ∧
      dist (collinearRingPoint x₁ h R ψ) (rxTrajectoryAt h r) = √((x₁ - 2 * r) ^ 2 + R ^ 2) := by
  have hdist : ∀ u : ℝ,
      dist (collinearRingPoint x₁ h R ψ) (rxTrajectoryAt h u) = √((x₁ - 2 * u) ^ 2 + R ^ 2) := by
    intro u
    rw [dist_eq_sqrt_three]
    simp only [collinearRingPoint_apply_zero, collinearRingPoint_apply_one,
      collinearRingPoint_apply_two, rxTrajectoryAt_apply_zero, rxTrajectoryAt_apply_one,
      rxTrajectoryAt_apply_two, sub_zero, add_sub_cancel_left]
    congr 1
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq ψ
  exact ⟨hdist s, hdist r⟩

/-- Even after restricting to the open lower half-space $\{z_3 < h\}$ below the transceiver plane,
any off-axis scatterer ($R > 0$) under collinear acquisition admits a continuum of distinct artefact
points in $\{z_3 < h\}$ sharing identical bistatic data for all $(s, r)$. -/
theorem collinearRing_distinct_lower_halfSpace {x₁ h R ψ₁ ψ₂ : ℝ} (hR : 0 < R)
    (hψ₁ : ψ₁ ∈ Ioo Real.pi (2 * Real.pi)) (hψ₂ : ψ₂ ∈ Ioo Real.pi (2 * Real.pi))
    (hne : ψ₁ ≠ ψ₂) :
    collinearRingPoint x₁ h R ψ₁ 2 < h ∧
      collinearRingPoint x₁ h R ψ₂ 2 < h ∧
      collinearRingPoint x₁ h R ψ₁ ≠ collinearRingPoint x₁ h R ψ₂ ∧
      ∀ s r : ℝ,
        dist (collinearRingPoint x₁ h R ψ₁) (rxTrajectoryAt h s) +
            dist (collinearRingPoint x₁ h R ψ₁) (rxTrajectoryAt h r) =
          dist (collinearRingPoint x₁ h R ψ₂) (rxTrajectoryAt h s) +
            dist (collinearRingPoint x₁ h R ψ₂) (rxTrajectoryAt h r) := by
  have hsin_neg : ∀ ψ ∈ Ioo Real.pi (2 * Real.pi), Real.sin ψ < 0 := by
    intro ψ hψ
    have hpos : 0 < Real.sin (2 * Real.pi - ψ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.2]) (by linarith [hψ.1])
    rw [Real.sin_two_pi_sub] at hpos
    linarith
  have hsin₁ := hsin_neg ψ₁ hψ₁
  have hsin₂ := hsin_neg ψ₂ hψ₂
  refine ⟨by simp; nlinarith, by simp; nlinarith, ?_, fun s r ↦ ?_⟩
  · intro heq
    have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) heq
    simp only [collinearRingPoint_apply_one] at hc1
    have hcos : Real.cos ψ₁ = Real.cos ψ₂ := mul_left_cancel₀ hR.ne' hc1
    have h1 : 2 * Real.pi - ψ₁ ∈ Icc 0 Real.pi := ⟨by linarith [hψ₁.2], by linarith [hψ₁.1]⟩
    have h2 : 2 * Real.pi - ψ₂ ∈ Icc 0 Real.pi := ⟨by linarith [hψ₂.2], by linarith [hψ₂.1]⟩
    have hinj := Real.injOn_cos h1 h2 (by rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos])
    exact hne (by linarith)
  · rw [(collinearRing_bistatic_invariance x₁ h R ψ₁ s r).1,
      (collinearRing_bistatic_invariance x₁ h R ψ₁ s r).2,
      (collinearRing_bistatic_invariance x₁ h R ψ₂ s r).1,
      (collinearRing_bistatic_invariance x₁ h R ψ₂ s r).2]

/-! ### 2. Acquisition manifold, Born phase, forward operator $F$, and formal adjoint $F^*$ -/

/-- Open acquisition box $\mathcal{M} = (s_{\min}, s_{\max}) \times (r_{\min}, r_{\max}) \times
(0, T)$ in `EuclideanSpace ℝ (Fin 3)`. -/
def acquisitionSet (sMin sMax rMin rMax T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { m | m 0 ∈ Ioo sMin sMax ∧ m 1 ∈ Ioo rMin rMax ∧ m 2 ∈ Ioo 0 T }

theorem acquisitionSet_def (sMin sMax rMin rMax T : ℝ) :
    acquisitionSet sMin sMax rMin rMax T =
      { m | m 0 ∈ Ioo sMin sMax ∧ m 1 ∈ Ioo rMin rMax ∧ m 2 ∈ Ioo 0 T } := by rfl

@[simp, grind =]
theorem mem_acquisitionSet_iff {sMin sMax rMin rMax T : ℝ} {m : EuclideanSpace ℝ (Fin 3)} :
    m ∈ acquisitionSet sMin sMax rMin rMax T ↔
      m 0 ∈ Ioo sMin sMax ∧ m 1 ∈ Ioo rMin rMax ∧ m 2 ∈ Ioo 0 T := by rfl

/-- `acquisitionSet` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_acquisitionSet (sMin sMax rMin rMax T : ℝ) :
    IsOpen (acquisitionSet sMin sMax rMin rMax T) := by
  have h0 : Continuous fun m : EuclideanSpace ℝ (Fin 3) ↦ m 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have h1 : Continuous fun m : EuclideanSpace ℝ (Fin 3) ↦ m 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have h2 : Continuous fun m : EuclideanSpace ℝ (Fin 3) ↦ m 2 :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  exact (isOpen_Ioo.preimage h0).inter ((isOpen_Ioo.preimage h1).inter (isOpen_Ioo.preimage h2))

/-- `acquisitionSet` is measurable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_acquisitionSet (sMin sMax rMin rMax T : ℝ) :
    MeasurableSet (acquisitionSet sMin sMax rMin rMax T) :=
  (isOpen_acquisitionSet sMin sMax rMin rMax T).measurableSet

/-- Open smooth acquisition manifold $\mathcal{M} \subseteq \mathbb{R}^3$. -/
def acquisitionManifold (sMin sMax rMin rMax T : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨acquisitionSet sMin sMax rMin rMax T, isOpen_acquisitionSet sMin sMax rMin rMax T⟩

@[simp, grind =]
theorem coe_acquisitionManifold (sMin sMax rMin rMax T : ℝ) :
    (acquisitionManifold sMin sMax rMin rMax T : Set (EuclideanSpace ℝ (Fin 3))) =
      acquisitionSet sMin sMax rMin rMax T := by rfl

@[simp, grind =]
theorem mem_acquisitionManifold_iff {sMin sMax rMin rMax T : ℝ} {m : EuclideanSpace ℝ (Fin 3)} :
    m ∈ acquisitionManifold sMin sMax rMin rMax T ↔
      m 0 ∈ Ioo sMin sMax ∧ m 1 ∈ Ioo rMin rMax ∧ m 2 ∈ Ioo 0 T := by rfl

/-- Bistatic travel distance $|x - \gamma_1(s)| + |x - \gamma_2(r)|$ at transceiver altitude $h$. -/
noncomputable def bistaticRangeAt (δ h s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dist x (txTrajectoryAt δ h s) + dist x (rxTrajectoryAt h r)

/-- Bistatic travel distance $|x - \gamma_1(s)| + |x - \gamma_2(r)|$ at altitude $0$. -/
noncomputable def bistaticRange (δ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bistaticRangeAt δ 0 s r x

theorem bistaticRangeAt_def (δ h s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRangeAt δ h s r x =
      dist x (txTrajectoryAt δ h s) + dist x (rxTrajectoryAt h r) := by rfl

theorem bistaticRange_def (δ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRange δ s r x = dist x (txTrajectory δ s) + dist x (rxTrajectory r) := by rfl

@[simp, grind =]
theorem bistaticRangeAt_zero_height (δ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRangeAt δ 0 s r x = bistaticRange δ s r x := by rfl

/-- Bistatic range is invariant under reflection across the transceiver plane $\{x_3 = h\}$. -/
@[simp, grind =]
theorem bistaticRangeAt_reflectHorizontalPlane (δ h s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRangeAt δ h s r (reflectHorizontalPlane h x) = bistaticRangeAt δ h s r x := by
  simp only [bistaticRangeAt_def,
    dist_reflectHorizontalPlane_of_two_eq (txTrajectoryAt_apply_two δ h s),
    dist_reflectHorizontalPlane_of_two_eq (rxTrajectoryAt_apply_two h r)]

/-- Altitude-$0$ bistatic range is invariant under `reflectZ`. -/
@[simp, grind =]
theorem bistaticRange_reflectZ (δ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRange δ s r (reflectZ x) = bistaticRange δ s r x :=
  bistaticRangeAt_reflectHorizontalPlane δ 0 s r x

/-- Vertical shift reduces `bistaticRangeAt δ h s r x` to `bistaticRange δ s r (x - (0, 0, h))`. -/
theorem bistaticRangeAt_eq_bistaticRange_sub (δ h s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRangeAt δ h s r x = bistaticRange δ s r (x - euclid3 0 0 h) := by
  rw [bistaticRangeAt_def, bistaticRange_def, dist_txTrajectoryAt_eq_dist_txTrajectory,
    dist_rxTrajectoryAt_eq_dist_rxTrajectory]

/-- High-frequency Born phase $\Phi(s, r, t, x, \nu) = \nu (t - (|x - \gamma_1(s)| +
|x - \gamma_2(r)|) / c_0)$. -/
noncomputable def bornPhase (δ c₀ s r t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) : ℝ :=
  ν * (t - bistaticRange δ s r x / c₀)

theorem bornPhase_def (δ c₀ s r t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornPhase δ c₀ s r t x ν = ν * (t - bistaticRange δ s r x / c₀) := by rfl

@[simp, grind =]
theorem bornPhase_reflectZ (δ c₀ s r t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornPhase δ c₀ s r t (reflectZ x) ν = bornPhase δ c₀ s r t x ν := by
  simp [bornPhase_def]

/-- Forward oscillatory-integral scattering operator
$(F V)(m) = \int_{\mathbb{R}^3} \int_{\mathbb{R}} e^{\mathrm{i} \Phi(m, x, \nu)} a(m, x, \nu)
V(x)\, \mathrm{d}\nu\, \mathrm{d}x$ for $m = (s, r, t)$. -/
noncomputable def forwardModel (δ c₀ : ℝ)
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (V : EuclideanSpace ℝ (Fin 3) → ℂ) (m : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x, ∫ ν, Complex.exp (Complex.I * bornPhase δ c₀ (m 0) (m 1) (m 2) x ν) * a m x ν * V x

theorem forwardModel_def (δ c₀ : ℝ)
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (V : EuclideanSpace ℝ (Fin 3) → ℂ) (m : EuclideanSpace ℝ (Fin 3)) :
    forwardModel δ c₀ a V m =
      ∫ x, ∫ ν, Complex.exp (Complex.I * bornPhase δ c₀ (m 0) (m 1) (m 2) x ν) * a m x ν * V x :=
  by rfl

/-- Formal $L^2(\mathcal{M})$ backprojection adjoint operator
$(F^* w)(x) = \int_{\mathcal{M}} \int_{\mathbb{R}} e^{-\mathrm{i} \Phi(m, x, \nu)}
\overline{a(m, x, \nu)} w(m)\, \mathrm{d}\nu\, \mathrm{d}m$. -/
noncomputable def adjointModel (δ c₀ : ℝ) (M : Set (EuclideanSpace ℝ (Fin 3)))
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (w : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ m in M, ∫ ν,
    Complex.exp (-Complex.I * bornPhase δ c₀ (m 0) (m 1) (m 2) x ν) *
      starRingEnd ℂ (a m x ν) * w m

theorem adjointModel_def (δ c₀ : ℝ) (M : Set (EuclideanSpace ℝ (Fin 3)))
    (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (w : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    adjointModel δ c₀ M a w x =
      ∫ m in M, ∫ ν,
        Complex.exp (-Complex.I * bornPhase δ c₀ (m 0) (m 1) (m 2) x ν) *
          starRingEnd ℂ (a m x ν) * w m := by rfl

/-- Formal $L^2$ duality $\int_{\mathcal{M}} (F V)(m)\,\overline{w(m)}\,\mathrm{d}m =
\int_{\mathbb{R}^3} V(x)\,\overline{(F^* w)(x)}\,\mathrm{d}x$ for jointly integrable oscillatory
integrands. -/
theorem integral_forwardModel_mul_conj_eq {δ c₀ : ℝ} {M : Set (EuclideanSpace ℝ (Fin 3))}
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ}
    {V w : EuclideanSpace ℝ (Fin 3) → ℂ}
    (h_fubini : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ∫ ν : ℝ, Complex.exp (Complex.I * bornPhase δ c₀ (p.1 0) (p.1 1) (p.1 2) p.2 ν) *
        a p.1 p.2 ν * V p.2 * starRingEnd ℂ (w p.1)) ((volume.restrict M).prod volume)) :
    ∫ m in M, forwardModel δ c₀ a V m * starRingEnd ℂ (w m) =
      ∫ x, V x * starRingEnd ℂ (adjointModel δ c₀ M a w x) := by
  have hm_eq : ∀ m : EuclideanSpace ℝ (Fin 3),
      forwardModel δ c₀ a V m * starRingEnd ℂ (w m) =
        ∫ x, ∫ ν, Complex.exp (Complex.I * bornPhase δ c₀ (m 0) (m 1) (m 2) x ν) *
          a m x ν * V x * starRingEnd ℂ (w m) := by
    intro m
    rw [forwardModel_def, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_mul_const _ _).symm)
  simp_rw [hm_eq]
  rw [MeasureTheory.integral_integral_swap h_fubini]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [adjointModel_def, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ν ↦ ?_)
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj,
    map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  ring

/-! ### 3. Exact Fréchet derivatives of the Born phase function -/

/-- Frequency derivative $\partial_\nu \Phi(s, r, t, x, \nu) = t - (|x - \gamma_1(s)| +
|x - \gamma_2(r)|) / c_0$. -/
theorem hasDerivAt_bornPhase_omega (δ c₀ s r t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    HasDerivAt (fun ν' ↦ bornPhase δ c₀ s r t x ν') (t - bistaticRange δ s r x / c₀) ν := by
  simpa [bornPhase_def, one_mul] using
    (hasDerivAt_id ν).mul_const (t - bistaticRange δ s r x / c₀)

@[simp, grind =]
theorem deriv_bornPhase_omega (δ c₀ s r t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    deriv (fun ν' ↦ bornPhase δ c₀ s r t x ν') ν = t - bistaticRange δ s r x / c₀ :=
  (hasDerivAt_bornPhase_omega δ c₀ s r t x ν).deriv

/-- Stationary-phase condition $\partial_\nu \Phi = 0 \iff t = (|x - \gamma_1(s)| +
|x - \gamma_2(r)|) / c_0$. -/
theorem deriv_bornPhase_omega_eq_zero_iff (δ c₀ s r t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ν : ℝ) :
    deriv (fun ν' ↦ bornPhase δ c₀ s r t x ν') ν = 0 ↔ t = bistaticRange δ s r x / c₀ := by
  rw [deriv_bornPhase_omega, sub_eq_zero]

/-- Explicit Riesz gradient vector of $\Phi(s, r, t, x, \nu)$ in the acquisition coordinates
$m = (s, r, t) \in \mathbb{R}^3$. -/
noncomputable def bornDataGradVec (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  euclid3
    (2 * ν / c₀ * (δ * (x 0 - 2 * s * δ) + (x 1 - 2 * s)) / dist x (txTrajectory δ s))
    (2 * ν / c₀ * (x 0 - 2 * r) / dist x (rxTrajectory r))
    ν

theorem bornDataGradVec_def (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornDataGradVec δ c₀ s r x ν =
      euclid3
        (2 * ν / c₀ * (δ * (x 0 - 2 * s * δ) + (x 1 - 2 * s)) / dist x (txTrajectory δ s))
        (2 * ν / c₀ * (x 0 - 2 * r) / dist x (rxTrajectory r))
        ν := by rfl

@[simp, grind =]
theorem bornDataGradVec_apply_zero (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornDataGradVec δ c₀ s r x ν 0 =
      2 * ν / c₀ * (δ * (x 0 - 2 * s * δ) + (x 1 - 2 * s)) / dist x (txTrajectory δ s) := by rfl

@[simp, grind =]
theorem bornDataGradVec_apply_one (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornDataGradVec δ c₀ s r x ν 1 =
      2 * ν / c₀ * (x 0 - 2 * r) / dist x (rxTrajectory r) := by rfl

@[simp, grind =]
theorem bornDataGradVec_apply_two (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornDataGradVec δ c₀ s r x ν 2 = ν := by rfl

@[simp, grind =]
theorem bornDataGradVec_reflectZ (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornDataGradVec δ c₀ s r (reflectZ x) ν = bornDataGradVec δ c₀ s r x ν := by
  rw [ext_iff_three]
  simp [dist_reflectZ_of_two_eq_zero (txTrajectory_apply_two δ s),
    dist_reflectZ_of_two_eq_zero (rxTrajectory_apply_two r)]

@[simp, grind =]
theorem innerSL_bornDataGradVec_e3 (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    innerSL ℝ (bornDataGradVec δ c₀ s r x ν) (euclid3 0 0 1) = ν := by
  rw [innerSL_apply_apply, inner_eq_three]
  simp

/-- Explicit Riesz vector for the negated spatial differential $-\partial_x \Phi(s, r, t, x, \nu)$.
-/
noncomputable def bornSpaceCovec (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (ν / c₀) • ((dist x (txTrajectory δ s))⁻¹ • (x - txTrajectory δ s) +
    (dist x (rxTrajectory r))⁻¹ • (x - rxTrajectory r))

theorem bornSpaceCovec_def (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornSpaceCovec δ c₀ s r x ν =
      (ν / c₀) • ((dist x (txTrajectory δ s))⁻¹ • (x - txTrajectory δ s) +
        (dist x (rxTrajectory r))⁻¹ • (x - rxTrajectory r)) := by rfl

/-- `reflectZ` acts equivariantly on `bornSpaceCovec`. -/
theorem bornSpaceCovec_reflectZ (δ c₀ s r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    bornSpaceCovec δ c₀ s r (reflectZ x) ν = reflectZ (bornSpaceCovec δ c₀ s r x ν) := by
  rw [bornSpaceCovec_def, bornSpaceCovec_def,
    dist_reflectZ_of_two_eq_zero (txTrajectory_apply_two δ s),
    dist_reflectZ_of_two_eq_zero (rxTrajectory_apply_two r), ext_iff_three]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, reflectZ_apply_zero,
    reflectZ_apply_one, reflectZ_apply_two, txTrajectory_apply_two, rxTrajectory_apply_two,
    sub_zero, true_and]
  ring

private lemma hasFDerivAt_dist_const {x p : EuclideanSpace ℝ (Fin 3)} (hxp : x ≠ p) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ dist y p)
      ((dist x p)⁻¹ • innerSL ℝ (x - p)) x := by
  have hsub : x - p ≠ 0 := sub_ne_zero.mpr hxp
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖)
      (‖x - p‖⁻¹ • innerSL ℝ (x - p)) (x - p) :=
    TauCeti.hasFDerivAt_norm_of_ne hsub
  have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - p)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).sub_const p
  have hcomp := (hnorm.comp x haff).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ dist_eq_norm y p)
  simpa only [ContinuousLinearMap.comp_id, dist_eq_norm] using hcomp

private lemma hasFDerivAt_coord (i : Fin 3) (m : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) m :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_txTrajectory_coord0 (δ : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ txTrajectory δ (q 0))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0)) m := by
  have hlin : (fun q : EuclideanSpace ℝ (Fin 3) ↦ txTrajectory δ (q 0)) =
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0)) := by
    ext q i
    fin_cases i
    · simp; ring
    · simp; ring
    · simp
  rw [hlin]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0)).hasFDerivAt

private lemma hasFDerivAt_rxTrajectory_coord1 (m : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ rxTrajectory (q 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0)) m := by
  have hlin : (fun q : EuclideanSpace ℝ (Fin 3) ↦ rxTrajectory (q 1)) =
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0)) := by
    ext q i
    fin_cases i
    · simp; ring
    · simp
    · simp
  rw [hlin]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0)).hasFDerivAt

/-- Exact Fréchet derivative of `bornPhase` with respect to $m = (s, r, t)$ away from the
transmitter and receiver lines. -/
theorem hasFDerivAt_bornPhase_data {δ c₀ : ℝ} {m x : EuclideanSpace ℝ (Fin 3)} (ν : ℝ)
    (htx : x ≠ txTrajectory δ (m 0)) (hrx : x ≠ rxTrajectory (m 1)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ (q 0) (q 1) (q 2) x ν)
      (innerSL ℝ (bornDataGradVec δ c₀ (m 0) (m 1) x ν)) m := by
  have hd_tx : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ dist x (txTrajectory δ (q 0)))
      (((dist (txTrajectory δ (m 0)) x)⁻¹ • innerSL ℝ (txTrajectory δ (m 0) - x)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0))) m :=
    ((hasFDerivAt_dist_const htx.symm).comp m
      (hasFDerivAt_txTrajectory_coord0 δ m)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ dist_comm x (txTrajectory δ (q 0)))
  have hd_rx : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ dist x (rxTrajectory (q 1)))
      (((dist (rxTrajectory (m 1)) x)⁻¹ • innerSL ℝ (rxTrajectory (m 1) - x)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0))) m :=
    ((hasFDerivAt_dist_const hrx.symm).comp m
      (hasFDerivAt_rxTrajectory_coord1 m)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ dist_comm x (rxTrajectory (q 1)))
  have hsum : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ bistaticRange δ (q 0) (q 1) x / c₀)
      (c₀⁻¹ • ((((dist (txTrajectory δ (m 0)) x)⁻¹ • innerSL ℝ (txTrajectory δ (m 0) - x)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0))) +
        (((dist (rxTrajectory (m 1)) x)⁻¹ • innerSL ℝ (rxTrajectory (m 1) - x)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0))))) m :=
    ((hd_tx.add hd_rx).const_mul c₀⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [bistaticRange_def, div_eq_inv_mul])
  have hraw : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ (q 0) (q 1) (q 2) x ν)
      (ν • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) -
        c₀⁻¹ • ((((dist (txTrajectory δ (m 0)) x)⁻¹ • innerSL ℝ (txTrajectory δ (m 0) - x)).comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0))) +
          (((dist (rxTrajectory (m 1)) x)⁻¹ • innerSL ℝ (rxTrajectory (m 1) - x)).comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0)))))) m :=
    (((hasFDerivAt_coord 2 m).sub hsum).const_mul ν).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [bornPhase_def])
  have hf_eq :
      innerSL ℝ (bornDataGradVec δ c₀ (m 0) (m 1) x ν) =
        ν • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) -
          c₀⁻¹ • ((((dist (txTrajectory δ (m 0)) x)⁻¹ • innerSL ℝ (txTrajectory δ (m 0) - x)).comp
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (euclid3 (2 * δ) 2 0))) +
            (((dist (rxTrajectory (m 1)) x)⁻¹ • innerSL ℝ (rxTrajectory (m 1) - x)).comp
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (euclid3 2 0 0))))) := by
    ext v
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply,
      innerSL_apply_apply, inner_eq_three, bornDataGradVec_apply_zero, bornDataGradVec_apply_one,
      bornDataGradVec_apply_two, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, txTrajectory_apply_zero, txTrajectory_apply_one,
      txTrajectory_apply_two, rxTrajectory_apply_zero, rxTrajectory_apply_one,
      rxTrajectory_apply_two, smul_eq_mul,
      dist_comm (txTrajectory δ (m 0)) x, dist_comm (rxTrajectory (m 1)) x]
    ring
  rwa [hf_eq]

/-- Exact Fréchet derivative of `bornPhase` with respect to $x \in \mathbb{R}^3$ away from the
transmitter and receiver positions. -/
theorem hasFDerivAt_bornPhase_space {δ c₀ s r t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (ν : ℝ)
    (htx : x ≠ txTrajectory δ s) (hrx : x ≠ rxTrajectory r) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ s r t y ν)
      (-innerSL ℝ (bornSpaceCovec δ c₀ s r x ν)) x := by
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ bistaticRange δ s r y / c₀)
      (c₀⁻¹ • ((dist x (txTrajectory δ s))⁻¹ • innerSL ℝ (x - txTrajectory δ s) +
        (dist x (rxTrajectory r))⁻¹ • innerSL ℝ (x - rxTrajectory r))) x :=
    (((hasFDerivAt_dist_const htx).add (hasFDerivAt_dist_const hrx)).const_mul
      c₀⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [bistaticRange_def, div_eq_inv_mul])
  have hraw : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ s r t y ν)
      (ν • (0 - c₀⁻¹ • ((dist x (txTrajectory δ s))⁻¹ • innerSL ℝ (x - txTrajectory δ s) +
        (dist x (rxTrajectory r))⁻¹ • innerSL ℝ (x - rxTrajectory r)))) x :=
    (((hasFDerivAt_const t x).sub hsum).const_mul ν).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [bornPhase_def])
  have hf_eq :
      -innerSL ℝ (bornSpaceCovec δ c₀ s r x ν) =
        ν • (0 - c₀⁻¹ • ((dist x (txTrajectory δ s))⁻¹ • innerSL ℝ (x - txTrajectory δ s) +
          (dist x (rxTrajectory r))⁻¹ • innerSL ℝ (x - rxTrajectory r))) := by
    ext v
    simp only [bornSpaceCovec_def, map_smul, map_add, neg_apply, smul_apply, sub_apply, add_apply,
      zero_apply, smul_eq_mul]
    ring
  rwa [hf_eq]

/-- Closed-form acquisition-space Fréchet derivative `fderiv ℝ` of `bornPhase`. -/
theorem fderiv_bornPhase_data {δ c₀ : ℝ} {m x : EuclideanSpace ℝ (Fin 3)} (ν : ℝ)
    (htx : x ≠ txTrajectory δ (m 0)) (hrx : x ≠ rxTrajectory (m 1)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ (q 0) (q 1) (q 2) x ν) m =
      innerSL ℝ (bornDataGradVec δ c₀ (m 0) (m 1) x ν) :=
  (hasFDerivAt_bornPhase_data ν htx hrx).fderiv

/-- Closed-form negated spatial Fréchet derivative `-fderiv ℝ` of `bornPhase`. -/
theorem neg_fderiv_bornPhase_space {δ c₀ s r t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (ν : ℝ)
    (htx : x ≠ txTrajectory δ s) (hrx : x ≠ rxTrajectory r) :
    -fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ s r t y ν) x =
      innerSL ℝ (bornSpaceCovec δ c₀ s r x ν) := by
  rw [(hasFDerivAt_bornPhase_space ν htx hrx).fderiv, neg_neg]

/-- Non-degeneracy of the Born phase: the differential of $\partial_\nu \Phi(m, x, \nu)$ in $m$
evaluates to $1 \ne 0$ along $(0, 0, 1)$, so $d_{m, x}(\partial_\nu \Phi) \ne 0$ everywhere away
from the antenna lines. -/
theorem bornPhase_nondegenerate {δ c₀ : ℝ} {m x : EuclideanSpace ℝ (Fin 3)} (ν : ℝ)
    (htx : x ≠ txTrajectory δ (m 0)) (hrx : x ≠ rxTrajectory (m 1)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦
      deriv (fun ν' ↦ bornPhase δ c₀ (q 0) (q 1) (q 2) x ν') ν) m ≠ 0 := by
  have h_eq : (fun q : EuclideanSpace ℝ (Fin 3) ↦
      deriv (fun ν' ↦ bornPhase δ c₀ (q 0) (q 1) (q 2) x ν') ν) =
      fun q ↦ bornPhase δ c₀ (q 0) (q 1) (q 2) x 1 := by
    ext q; simp [bornPhase_def]
  rw [h_eq, fderiv_bornPhase_data 1 htx hrx]
  intro hzero
  have hval := DFunLike.congr_fun hzero (euclid3 0 0 1)
  rw [innerSL_bornDataGradVec_e3] at hval
  exact one_ne_zero hval

end Papers.arxiv_2503_11323
