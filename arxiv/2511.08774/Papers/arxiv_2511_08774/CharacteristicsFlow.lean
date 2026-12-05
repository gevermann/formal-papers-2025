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

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Characteristic Flow Geometry, Maximal Domains, and Invariance

Formalization in Lean with standard axioms of the coordinate-splitting setup, incoming-flow
boundary condition, maximal characteristic flow, positive invariance of the upper half-space, and
global non-intersection of characteristics for stationary transport equations on
$\mathbb{R}^d_+ = (0, +\infty) \times \mathbb{R}^{d-1}$ ($d \ge 2$).

## Main declarations

* **Coordinate splitting & domains**:
  `Papers.arxiv_2511_08774.coordEquiv`, `Papers.arxiv_2511_08774.toCoord`,
  `Papers.arxiv_2511_08774.firstCoord`, `Papers.arxiv_2511_08774.tailCoord`,
  `Papers.arxiv_2511_08774.splitCoord`, `Papers.arxiv_2511_08774.upperHalfSpace`,
  `Papers.arxiv_2511_08774.closedUpperHalfSpace`, `Papers.arxiv_2511_08774.halfSpaceStrip`,
  `Papers.arxiv_2511_08774.omegaTube`, `Papers.arxiv_2511_08774.HasIncomingBound`.
* **Maximal characteristic flow**:
  `Papers.arxiv_2511_08774.charDomain`, `Papers.arxiv_2511_08774.charInterval`,
  `Papers.arxiv_2511_08774.charFlow`, `Papers.arxiv_2511_08774.isOpen_charDomain`,
  `Papers.arxiv_2511_08774.contDiffOn_charFlow`,
  `Papers.arxiv_2511_08774.firstCoord_charFlow_pos_of_pos`,
  `Papers.arxiv_2511_08774.firstCoord_charFlow_neg_of_neg`,
  `Papers.arxiv_2511_08774.injOn_charFlow`.

## Source correspondence

Formalizes the coordinate conventions, incoming boundary condition, maximal characteristic flow,
positive invariance of $\mathbb{R}^d_+$, and non-intersection of distinct characteristics from
Section 2 of R. Bailo, J. Binard, P. Degond, P. Noble,
*A Particle method for stationary transport equations*.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 1. Coordinate-Splitting Setup and Half-Space Domains -/

section CoordinateSetup

variable {d : ℕ}

/-- Reindexing linear isometry between `CoordinateSpace (d - 1 + 1)` and `CoordinateSpace d`. -/
def reindexCoord (hd : 2 ≤ d) :
    CoordinateSpace (d - 1 + 1) ≃ₗᵢ[ℝ] CoordinateSpace d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : d - 1 + 1 = d))

/-- Canonical continuous linear equivalence identifying `ℝ × CoordinateSpace (d - 1)` with
`CoordinateSpace d` for `2 ≤ d`. -/
def coordEquiv (hd : 2 ≤ d) : (ℝ × CoordinateSpace (d - 1)) ≃L[ℝ] CoordinateSpace d :=
  (EuclideanSpace.consEquivL ℝ (d - 1)).trans (reindexCoord hd).toContinuousLinearEquiv

/-- Assemble `(s, ξ) ∈ ℝ × CoordinateSpace (d - 1)` into a point of `CoordinateSpace d`. -/
def toCoord (hd : 2 ≤ d) (s : ℝ) (ξ : CoordinateSpace (d - 1)) : CoordinateSpace d :=
  coordEquiv hd (s, ξ)

/-- Extract the first coordinate `x₁` of a point `x ∈ CoordinateSpace d`. -/
def firstCoord (x : CoordinateSpace d) : ℝ :=
  if h : 0 < d then x ⟨0, h⟩ else 0

/-- Extract the transverse coordinate `ξ = (x₂, …, x_d) ∈ CoordinateSpace (d - 1)` of a point
`x ∈ CoordinateSpace d`. -/
def tailCoord (x : CoordinateSpace d) : CoordinateSpace (d - 1) :=
  WithLp.toLp 2 (fun i : Fin (d - 1) ↦ if h : i.1 + 1 < d then x ⟨i.1 + 1, h⟩ else 0)

/-- Split `x ∈ CoordinateSpace d` into `(x₁, ξ) ∈ ℝ × CoordinateSpace (d - 1)`. -/
def splitCoord (hd : 2 ≤ d) (x : CoordinateSpace d) : ℝ × CoordinateSpace (d - 1) :=
  (coordEquiv hd).symm x

lemma toCoord_def (hd : 2 ≤ d) (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    toCoord hd s ξ = coordEquiv hd (s, ξ) := rfl

lemma splitCoord_def (hd : 2 ≤ d) (x : CoordinateSpace d) :
    splitCoord hd x = (coordEquiv hd).symm x := rfl

@[grind =]
lemma firstCoord_apply (hd : 2 ≤ d) (x : CoordinateSpace d) :
    firstCoord x = x ⟨0, by omega⟩ :=
  dite_eq_left (by omega)

@[simp, grind =]
lemma tailCoord_apply (hd : 2 ≤ d) (x : CoordinateSpace d) (i : Fin (d - 1)) :
    tailCoord x i = x ⟨i.1 + 1, by omega⟩ := by
  simp [tailCoord, dite_eq_left (by omega : i.1 + 1 < d)]

@[simp, grind =]
lemma firstCoord_toCoord (hd : 2 ≤ d) (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    firstCoord (toCoord hd s ξ) = s := by
  rw [firstCoord_apply hd, toCoord_def, coordEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, reindexCoord,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, finCongr_symm]
  exact EuclideanSpace.consEquivL_apply_zero (s, ξ)

@[simp, grind =]
lemma tailCoord_toCoord (hd : 2 ≤ d) (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    tailCoord (toCoord hd s ξ) = ξ := by
  ext i
  rw [tailCoord_apply hd, toCoord_def, coordEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, reindexCoord,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, finCongr_symm]
  exact EuclideanSpace.consEquivL_apply_succ (s, ξ) i

@[simp, grind =]
lemma splitCoord_toCoord (hd : 2 ≤ d) (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    splitCoord hd (toCoord hd s ξ) = (s, ξ) :=
  (coordEquiv hd).symm_apply_apply (s, ξ)

@[simp, grind =]
lemma toCoord_splitCoord (hd : 2 ≤ d) (x : CoordinateSpace d) :
    toCoord hd (splitCoord hd x).1 (splitCoord hd x).2 = x :=
  (coordEquiv hd).apply_symm_apply x

@[grind =]
lemma splitCoord_eq (hd : 2 ≤ d) (x : CoordinateSpace d) :
    splitCoord hd x = (firstCoord x, tailCoord x) := by
  apply (coordEquiv hd).injective
  rw [show coordEquiv hd (splitCoord hd x) = x from (coordEquiv hd).apply_symm_apply x]
  ext ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hL : coordEquiv hd (firstCoord x, tailCoord x) ⟨0, hk⟩ =
        firstCoord (toCoord hd (firstCoord x) (tailCoord x)) :=
      (firstCoord_apply hd (toCoord hd (firstCoord x) (tailCoord x))).symm
    rw [hL, firstCoord_toCoord hd, firstCoord_apply hd]
  · let i : Fin (d - 1) := ⟨k - 1, by omega⟩
    have hi : (⟨k, hk⟩ : Fin d) = ⟨i.1 + 1, by omega⟩ := by ext; simp [i]; omega
    have hL : coordEquiv hd (firstCoord x, tailCoord x) ⟨i.1 + 1, by omega⟩ =
        tailCoord (toCoord hd (firstCoord x) (tailCoord x)) i := by
      rw [tailCoord_apply hd, toCoord_def]
    rw [hi, hL, tailCoord_toCoord hd, tailCoord_apply hd]

@[simp, grind =]
lemma toCoord_firstCoord_tailCoord (hd : 2 ≤ d) (x : CoordinateSpace d) :
    toCoord hd (firstCoord x) (tailCoord x) = x := by
  simpa [splitCoord_eq hd x] using toCoord_splitCoord hd x

lemma toCoord_injective (hd : 2 ≤ d) :
    Function.Injective (Function.uncurry (toCoord hd)) :=
  (coordEquiv hd).injective

lemma norm_sub_toCoord_zero_tailCoord (hd : 2 ≤ d) (x : CoordinateSpace d) :
    ‖x - toCoord hd 0 (tailCoord x)‖ = |firstCoord x| := by
  have hdiff : x - toCoord hd 0 (tailCoord x) =
      (firstCoord x) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) := by
    ext ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : toCoord hd 0 (tailCoord x) ⟨0, hk⟩ = 0 := by
        simpa [firstCoord_apply hd] using firstCoord_toCoord hd 0 (tailCoord x)
      simp [firstCoord_apply hd, h0]
    · let i : Fin (d - 1) := ⟨k - 1, by omega⟩
      have hi : (⟨k, hk⟩ : Fin d) = ⟨i.1 + 1, by omega⟩ := by ext; simp [i]; omega
      have hne : (⟨k, hk⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff, hk0]
      have h1 : toCoord hd 0 (tailCoord x) ⟨i.1 + 1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := by
        rw [← tailCoord_apply hd _ i, tailCoord_toCoord hd, tailCoord_apply hd]
      rw [PiLp.sub_apply, hi, h1, sub_self, PiLp.smul_apply, smul_eq_mul, ← hi,
        PiLp.single_apply, ite_eq_right (fun h ↦ hne h), mul_zero]
  rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Splitting off the first coordinate via `coordEquiv hd` preserves Lebesgue volume. -/
lemma measurePreserving_coordEquiv (hd : 2 ≤ d) :
    MeasurePreserving (coordEquiv hd) volume volume :=
  (reindexCoord hd).measurePreserving.comp (EuclideanSpace.measurePreserving_consEquivL (d - 1))

/-- The inverse coordinate splitting `splitCoord hd` preserves Lebesgue volume. -/
lemma measurePreserving_coordEquiv_symm (hd : 2 ≤ d) :
    MeasurePreserving (coordEquiv hd).symm volume volume :=
  (measurePreserving_coordEquiv hd).symm (coordEquiv hd).toHomeomorph.toMeasurableEquiv

@[fun_prop]
lemma continuous_firstCoord (hd : 2 ≤ d) : Continuous (firstCoord (d := d)) := by
  have heq : (firstCoord (d := d)) = fun x ↦ x ⟨0, by omega⟩ := funext (firstCoord_apply hd)
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)).continuous

@[fun_prop]
lemma continuous_tailCoord (hd : 2 ≤ d) : Continuous (tailCoord (d := d)) := by
  have heq : (tailCoord (d := d)) = fun x ↦ (splitCoord hd x).2 := by
    funext x; rw [splitCoord_eq hd x]
  rw [heq]
  exact continuous_snd.comp (coordEquiv hd).symm.continuous

lemma contDiff_firstCoord (hd : 2 ≤ d) {n : ℕ∞ω} :
    ContDiff ℝ n (firstCoord (d := d)) := by
  let L : CoordinateSpace d →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
  have heq : (firstCoord (d := d)) = L := funext (firstCoord_apply hd)
  rw [heq]
  exact L.contDiff

lemma contDiff_toCoord (hd : 2 ≤ d) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : ℝ × CoordinateSpace (d - 1) ↦ toCoord hd p.1 p.2) :=
  (coordEquiv hd).contDiff

/-- Open upper half-space $\mathbb{R}^d_+ = (0, +\infty) \times \mathbb{R}^{d-1}$. -/
def upperHalfSpace (d : ℕ) : Set (CoordinateSpace d) := {x | 0 < firstCoord x}

/-- Closed upper half-space $\overline{\mathbb{R}^d_+} = [0, +\infty) \times \mathbb{R}^{d-1}$. -/
def closedUpperHalfSpace (d : ℕ) : Set (CoordinateSpace d) := {x | 0 ≤ firstCoord x}

/-- Extended half-space strip $U_L = (-L, +\infty) \times \mathbb{R}^{d-1}$. -/
def halfSpaceStrip (d : ℕ) (L : ℝ) : Set (CoordinateSpace d) := {x | -L < firstCoord x}

/-- Characteristic tube $\Omega_\ell = (-\ell, +\infty) \times \mathbb{R}^{d-1}$. -/
def omegaTube (d : ℕ) (ℓ : ℝ) : Set (ℝ × CoordinateSpace (d - 1)) := Ioi (-ℓ) ×ˢ univ

lemma omegaTube_def (d : ℕ) (ℓ : ℝ) : omegaTube d ℓ = Ioi (-ℓ) ×ˢ univ := rfl

@[simp, grind =] lemma mem_upperHalfSpace_iff {x : CoordinateSpace d} :
    x ∈ upperHalfSpace d ↔ 0 < firstCoord x := Iff.rfl

@[simp, grind =] lemma mem_closedUpperHalfSpace_iff {x : CoordinateSpace d} :
    x ∈ closedUpperHalfSpace d ↔ 0 ≤ firstCoord x := Iff.rfl

@[simp, grind =] lemma mem_halfSpaceStrip_iff {L : ℝ} {x : CoordinateSpace d} :
    x ∈ halfSpaceStrip d L ↔ -L < firstCoord x := Iff.rfl

@[simp, grind =] lemma mem_omegaTube_iff {ℓ : ℝ} {p : ℝ × CoordinateSpace (d - 1)} :
    p ∈ omegaTube d ℓ ↔ -ℓ < p.1 := by simp [omegaTube]

lemma isOpen_upperHalfSpace (hd : 2 ≤ d) : IsOpen (upperHalfSpace d) :=
  isOpen_lt continuous_const (continuous_firstCoord hd)

lemma isClosed_closedUpperHalfSpace (hd : 2 ≤ d) : IsClosed (closedUpperHalfSpace d) :=
  isClosed_le continuous_const (continuous_firstCoord hd)

lemma isOpen_halfSpaceStrip (hd : 2 ≤ d) (L : ℝ) : IsOpen (halfSpaceStrip d L) :=
  isOpen_lt continuous_const (continuous_firstCoord hd)

lemma isOpen_omegaTube (ℓ : ℝ) : IsOpen (omegaTube d ℓ) := isOpen_Ioi.prod isOpen_univ

lemma upperHalfSpace_subset_closedUpperHalfSpace :
    upperHalfSpace d ⊆ closedUpperHalfSpace d := fun _ hx ↦ le_of_lt (mem_upperHalfSpace_iff.mp hx)

lemma closedUpperHalfSpace_subset_halfSpaceStrip {L : ℝ} (hL : 0 < L) :
    closedUpperHalfSpace d ⊆ halfSpaceStrip d L :=
  fun _ hx ↦ lt_of_lt_of_le (neg_lt_zero.mpr hL) (mem_closedUpperHalfSpace_iff.mp hx)

end CoordinateSetup

/-! ### 2. Incoming-Flow Boundary Condition -/

section IncomingBound

/-- Incoming-flow boundary condition on $\{0\} \times \mathbb{R}^{d-1}$:
$0 < \alpha \le a_1(0, \xi)$ and $\|a(0, \xi)\| \le \beta$ for all $\xi \in \mathbb{R}^{d-1}$. -/
def HasIncomingBound {d : ℕ} (hd : 2 ≤ d)
    (a : CoordinateSpace d → CoordinateSpace d) (α β : ℝ) : Prop :=
  0 < α ∧ ∀ ξ : CoordinateSpace (d - 1),
    α ≤ firstCoord (a (toCoord hd 0 ξ)) ∧ ‖a (toCoord hd 0 ξ)‖ ≤ β

lemma hasIncomingBound_def {d : ℕ} (hd : 2 ≤ d)
    (a : CoordinateSpace d → CoordinateSpace d) (α β : ℝ) :
    HasIncomingBound hd a α β ↔
      0 < α ∧ ∀ ξ : CoordinateSpace (d - 1),
        α ≤ firstCoord (a (toCoord hd 0 ξ)) ∧ ‖a (toCoord hd 0 ξ)‖ ≤ β :=
  Iff.rfl

@[simp, grind =]
lemma hasIncomingBound_iff {d : ℕ} (hd : 2 ≤ d)
    (a : CoordinateSpace d → CoordinateSpace d) (α β : ℝ) :
    HasIncomingBound hd a α β ↔
      0 < α ∧ ∀ ξ : CoordinateSpace (d - 1),
        α ≤ firstCoord (a (toCoord hd 0 ξ)) ∧ ‖a (toCoord hd 0 ξ)‖ ≤ β :=
  Iff.rfl

namespace HasIncomingBound

variable {d : ℕ} {hd : 2 ≤ d} {a : CoordinateSpace d → CoordinateSpace d} {α β : ℝ}

lemma pos_alpha (h : HasIncomingBound hd a α β) : 0 < α := h.1

lemma alpha_le_firstCoord (h : HasIncomingBound hd a α β) (ξ : CoordinateSpace (d - 1)) :
    α ≤ firstCoord (a (toCoord hd 0 ξ)) := (h.2 ξ).1

lemma norm_le (h : HasIncomingBound hd a α β) (ξ : CoordinateSpace (d - 1)) :
    ‖a (toCoord hd 0 ξ)‖ ≤ β := (h.2 ξ).2

lemma firstCoord_pos (h : HasIncomingBound hd a α β) (ξ : CoordinateSpace (d - 1)) :
    0 < firstCoord (a (toCoord hd 0 ξ)) := lt_of_lt_of_le h.pos_alpha (h.alpha_le_firstCoord ξ)

lemma alpha_le_beta (h : HasIncomingBound hd a α β) : α ≤ β := by
  have h1 := h.alpha_le_firstCoord 0
  have h2 : firstCoord (a (toCoord hd 0 0)) ≤ ‖a (toCoord hd 0 0)‖ := by
    rw [firstCoord_apply hd]
    exact (le_abs_self _).trans (PiLp.norm_apply_le (a (toCoord hd 0 0)) ⟨0, by omega⟩)
  exact h1.trans (h2.trans (h.norm_le 0))

lemma pos_beta (h : HasIncomingBound hd a α β) : 0 < β :=
  lt_of_lt_of_le h.pos_alpha h.alpha_le_beta

end HasIncomingBound

end IncomingBound

/-! ### 3. Maximal Characteristic Flow $\Phi : \Omega \to \mathbb{R}^d$ -/

section MaximalCharacteristicFlow

variable {d : ℕ}

/-- Maximal characteristic domain $\Omega \subseteq \mathbb{R} \times \mathbb{R}^{d-1}$ of the
autonomous ODE $x'(s) = a(x(s))$ with initial condition $x(0) = (0, \xi)$ inside $U$. -/
def charDomain (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) :
    Set (ℝ × CoordinateSpace (d - 1)) :=
  {p | ∃ γ : ℝ → CoordinateSpace d, ∃ t₁ t₂ : ℝ,
    (0 : ℝ) ∈ Ioo t₁ t₂ ∧ p.1 ∈ Ioo t₁ t₂ ∧ γ 0 = toCoord hd 0 p.2 ∧
      ∀ s ∈ Ioo t₁ t₂, γ s ∈ U ∧ HasDerivAt γ (a (γ s)) s}

/-- Maximal characteristic existence interval $(T_{\min}(\xi), T_{\max}(\xi))$ at transverse
point $\xi \in \mathbb{R}^{d-1}$. -/
def charInterval (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ξ : CoordinateSpace (d - 1)) : Set ℝ :=
  {s | (s, ξ) ∈ charDomain hd U a}

/-- Maximal characteristic flow $\Phi(s, \xi) = x_\xi(s)$ on `charDomain hd U a`, taking the
boundary value `(0, ξ)` outside `charDomain hd U a`. -/
def charFlow (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (p : ℝ × CoordinateSpace (d - 1)) :
    CoordinateSpace d :=
  let _ := Classical.dec (p ∈ charDomain hd U a)
  if hp : p ∈ charDomain hd U a then hp.choose p.1 else toCoord hd 0 p.2

@[simp, grind =]
lemma mem_charInterval_iff {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {ξ : CoordinateSpace (d - 1)} {s : ℝ} :
    s ∈ charInterval hd U a ξ ↔ (s, ξ) ∈ charDomain hd U a := Iff.rfl

lemma toCoord_zero_mem_of_mem_charDomain {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {p : ℝ × CoordinateSpace (d - 1)}
    (hp : p ∈ charDomain hd U a) : toCoord hd 0 p.2 ∈ U := by
  obtain ⟨γ, t₁, t₂, h0, _, hγ0, hγ⟩ := hp
  simpa only [hγ0] using (hγ 0 h0).1

/-- Open-submanifold vector field associated with `a` on `⟨U, hU⟩`. -/
def charOpenVec {d : ℕ} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    (a : CoordinateSpace d → CoordinateSpace d) :
    (x : (⟨U, hU⟩ : Opens (CoordinateSpace d))) → TangentSpace 𝓘(ℝ, CoordinateSpace d) x :=
  fun x ↦ a x.1

/-- `charOpenVec` is `C^n` on the open submanifold `⟨U, hU⟩` whenever `a ∈ C^n(U)`. -/
lemma contMDiff_charOpenVec {d : ℕ} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {n : ℕ∞ω} (ha : ContDiffOn ℝ n a U) :
    let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
    ContMDiff 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace d).tangent n
      (fun x : M ↦ (⟨x, charOpenVec hU a x⟩ : TangentBundle 𝓘(ℝ, CoordinateSpace d) M)) := by
  intro M x
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have ha_at : ContDiffAt ℝ n a (x : CoordinateSpace d) := ha.contDiffAt (hU.mem_nhds x.2)
  have hcoord :
      (fun y : M ↦ (trivializationAt (CoordinateSpace d)
        (TangentSpace 𝓘(ℝ, CoordinateSpace d) : M → Type _) x ⟨y, charOpenVec hU a y⟩).2) =ᶠ[𝓝 x]
      (fun y : M ↦ a (y : CoordinateSpace d)) := by
    filter_upwards [(trivializationAt (CoordinateSpace d)
        (TangentSpace 𝓘(ℝ, CoordinateSpace d) : M → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt (CoordinateSpace d) _ x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, CoordinateSpace d)) (U := M) x] with y hy hsymm
    let tr := trivializationAt (CoordinateSpace d)
      (TangentSpace 𝓘(ℝ, CoordinateSpace d) : M → Type _) x
    have hproj :
        (tr ⟨y, charOpenVec hU a y⟩).2 = tr.continuousLinearMapAt ℝ y (charOpenVec hU a y) :=
      (tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (charOpenVec hU a y)).symm
    rw [hproj]
    let z : CoordinateSpace d := tr.continuousLinearMapAt ℝ y (charOpenVec hU a y)
    have hz1 : tr.symmL ℝ y z = charOpenVec hU a y :=
      tr.symmL_continuousLinearMapAt hy (charOpenVec hU a y)
    have hz2 := hsymm z
    rw [hz1] at hz2
    have hmodel : (trivializationAt (CoordinateSpace d)
        (TangentSpace 𝓘(ℝ, CoordinateSpace d) : CoordinateSpace d → Type _)
          (x : CoordinateSpace d)).symmL ℝ (y : CoordinateSpace d) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      exact DFunLike.congr_fun
        (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, CoordinateSpace d))
          (x : CoordinateSpace d) (y : CoordinateSpace d) (y : CoordinateSpace d)) z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  exact (ha_at.contMDiffAt.comp x
    (contMDiff_subtype_val (I := 𝓘(ℝ, CoordinateSpace d)) (U := M) x)).congr_of_eventuallyEq
    hcoord

lemma hasDerivAt_val_of_isMIntegralCurveOn {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {S : Set ℝ} (hS : IsOpen S)
    {γM : ℝ → (⟨U, hU⟩ : Opens (CoordinateSpace d))}
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, CoordinateSpace d)) γM (charOpenVec hU a) S)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun r ↦ (γM r : CoordinateSpace d)) (a (γM t : CoordinateSpace d)) t := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, CoordinateSpace d)) (Subtype.val ∘ γM)
      (fun x : CoordinateSpace d ↦ (a x : TangentSpace 𝓘(ℝ, CoordinateSpace d) x)) S :=
    hγ.map_of_mfderiv_eq (f := (Subtype.val : M → CoordinateSpace d))
      (fun r _ ↦ (contMDiff_subtype_val (I := 𝓘(ℝ, CoordinateSpace d)) (U := M)).mdifferentiableAt
        one_ne_zero)
      (fun r _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, CoordinateSpace d))
          (γM r) (a (γM r : CoordinateSpace d)))
  exact ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht).hasDerivAt
    (hS.mem_nhds ht)

private lemma isMIntegralCurveOn_lift {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {S : Set ℝ} {γ : ℝ → CoordinateSpace d}
    (hmem : ∀ t ∈ S, γ t ∈ U) (hderiv : ∀ t ∈ S, HasDerivWithinAt γ (a (γ t)) S t)
    {x₀ : CoordinateSpace d} (hx₀ : x₀ ∈ U) [DecidablePred (· ∈ U)] :
    let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
    let γM : ℝ → M := fun t ↦ if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, CoordinateSpace d)) γM (charOpenVec hU a) S := by
  intro M γM t ht
  have hγM_val : ∀ r ∈ S, (γM r : CoordinateSpace d) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  have hγt : (γM t : CoordinateSpace d) = γ t := hγM_val t ht
  have hcont : ContinuousWithinAt γM S t :=
    tendsto_subtype_rng.mpr ((hderiv t ht).continuousWithinAt.congr hγM_val hγt)
  refine ⟨hcont, ?_⟩
  have hchart_eq : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CoordinateSpace d) t γM =ᶠ[𝓝[S] t] γ := by
    have hsrc : ∀ᶠ r in 𝓝[S] t, γM r ∈ (chartAt (CoordinateSpace d) (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds (CoordinateSpace d) (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r _ hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CoordinateSpace d) t γM t = γ t := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγt
  have hderiv_self :
      HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (a (γM t : CoordinateSpace d))) S t := by
    rw [hγt, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hderiv t ht).hasFDerivWithinAt
  have hderiv_chart := hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

private lemma eqOn_of_isPreconnected_hasDerivWithinAt {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U) {S : Set ℝ}
    (hS : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S) {γ₁ γ₂ : ℝ → CoordinateSpace d}
    (hγ₁ : ∀ t ∈ S, γ₁ t ∈ U ∧ HasDerivWithinAt γ₁ (a (γ₁ t)) S t)
    (hγ₂ : ∀ t ∈ S, γ₂ t ∈ U ∧ HasDerivWithinAt γ₂ (a (γ₂ t)) S t)
    (h0 : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ S := by
  classical
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM : ContMDiff 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace d).tangent 1
      (fun x : M ↦ (⟨x, charOpenVec hU a x⟩ : TangentBundle 𝓘(ℝ, CoordinateSpace d) M)) :=
    contMDiff_charOpenVec hU (by exact_mod_cast ha)
  have hx₀ : γ₁ t₀ ∈ U := (hγ₁ t₀ ht₀).1
  let γ₁M : ℝ → M := fun t ↦ if h : γ₁ t ∈ U then ⟨γ₁ t, h⟩ else ⟨γ₁ t₀, hx₀⟩
  let γ₂M : ℝ → M := fun t ↦ if h : γ₂ t ∈ U then ⟨γ₂ t, h⟩ else ⟨γ₁ t₀, hx₀⟩
  have h1 := isMIntegralCurveOn_lift hU (fun t ht ↦ (hγ₁ t ht).1) (fun t ht ↦ (hγ₁ t ht).2) hx₀
  have h2 := isMIntegralCurveOn_lift hU (fun t ht ↦ (hγ₂ t ht).1) (fun t ht ↦ (hγ₂ t ht).2) hx₀
  have h0M : γ₁M t₀ = γ₂M t₀ := Subtype.ext <| by
    dsimp only [γ₁M, γ₂M]; rw [dite_eq_left hx₀, dite_eq_left (h0 ▸ hx₀)]; exact h0
  have heqM := IsMIntegralCurveOn.eqOn_of_isPreconnected
    (I := 𝓘(ℝ, CoordinateSpace d)) h1 h2 hS ht₀
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, CoordinateSpace d)))
    (fun _ _ ↦ hvM.contMDiffAt) h0M
  intro t ht
  have hval := congrArg Subtype.val (heqM ht)
  dsimp only [γ₁M, γ₂M] at hval
  rwa [dite_eq_left (hγ₁ t ht).1, dite_eq_left (hγ₂ t ht).1] at hval

lemma mem_charDomain_iff_mem_flowDomain {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (_ha : ContDiffOn ℝ 1 a U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hx0 : toCoord hd 0 ξ ∈ U) :
    (s, ξ) ∈ charDomain hd U a ↔
      (s, (⟨toCoord hd 0 ξ, hx0⟩ : (⟨U, hU⟩ : Opens (CoordinateSpace d)))) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
          (charOpenVec hU a) := by
  classical
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let x₀M : M := ⟨toCoord hd 0 ξ, hx0⟩
  rw [TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
  constructor
  · rintro ⟨γ, t₁, t₂, h0, hs, hγ0, hγ⟩
    let γM : ℝ → M := fun t ↦ if h : γ t ∈ U then ⟨γ t, h⟩ else x₀M
    have hγM :
        IsMIntegralCurveOn (I := 𝓘(ℝ, CoordinateSpace d)) γM (charOpenVec hU a) (Ioo t₁ t₂) :=
      isMIntegralCurveOn_lift hU (fun t ht ↦ (hγ t ht).1)
        (fun t ht ↦ (hγ t ht).2.hasDerivWithinAt) hx0
    have hγM0 : γM 0 = x₀M := Subtype.ext <| by
      dsimp only [γM, x₀M]; rw [dite_eq_left (hγ0 ▸ hx0)]; exact hγ0
    exact hγM.subset_maximalIntegralCurveInterval h0 hγM0 hs
  · intro hs
    obtain ⟨γM, t₁, t₂, hγM, hγM0, h0, hts, -⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hs
    exact ⟨fun t ↦ (γM t).1, t₁, t₂, h0, hts, congrArg Subtype.val hγM0, fun t ht ↦
      ⟨(γM t).2, hasDerivAt_val_of_isMIntegralCurveOn hU isOpen_Ioo hγM ht⟩⟩

lemma charFlow_eq_flowOf_val {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    (s : ℝ) {ξ : CoordinateSpace (d - 1)} (hx0 : toCoord hd 0 ξ ∈ U) :
    charFlow hd U a (s, ξ) =
      (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
        (charOpenVec hU a) s ⟨toCoord hd 0 ξ, hx0⟩).1 := by
  classical
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  let x₀M : M := ⟨toCoord hd 0 ξ, hx0⟩
  by_cases hp : (s, ξ) ∈ charDomain hd U a
  · obtain ⟨t₁, t₂, h0, hs, hγ0, hγ_ode⟩ := hp.choose_spec
    have h1 : charFlow hd U a (s, ξ) = hp.choose s := by simp [charFlow, hp]
    have hvM : ContMDiff 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace d).tangent 1
        (fun x : M ↦ (⟨x, charOpenVec hU a x⟩ : TangentBundle 𝓘(ℝ, CoordinateSpace d) M)) :=
      contMDiff_charOpenVec hU (by exact_mod_cast ha)
    have hdom_open : IsOpen {t | (t, x₀M) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} := by
      simpa [TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)] using
        (isOpen_maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (v := charOpenVec hU a) (x := x₀M))
    have h2 : ∀ t ∈ Ioo t₁ t₂,
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) t x₀M :
          CoordinateSpace d) ∈ U ∧
        HasDerivWithinAt
          (fun r ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
            (charOpenVec hU a) r x₀M : CoordinateSpace d))
          (a (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
            (charOpenVec hU a) t x₀M : CoordinateSpace d))
          (Ioo t₁ t₂) t :=
      fun t ht ↦ ⟨(TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) t x₀M).2,
        (hasDerivAt_val_of_isMIntegralCurveOn hU hdom_open
          (TauCeti.isMIntegralCurveOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM x₀M)
          ((mem_charDomain_iff_mem_flowDomain hU ha hx0).mp
            ⟨hp.choose, t₁, t₂, h0, ht, hγ0, hγ_ode⟩)).hasDerivWithinAt⟩
    have h0eq : (hp.choose : ℝ → CoordinateSpace d) 0 =
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) 0 x₀M :
          CoordinateSpace d) := by
      rw [hγ0, TauCeti.flowOf_zero (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
    exact h1.trans (eqOn_of_isPreconnected_hasDerivWithinAt hU ha isPreconnected_Ioo h0
      (fun t ht ↦ ⟨(hγ_ode t ht).1, (hγ_ode t ht).2.hasDerivWithinAt⟩) h2 h0eq hs)
  · have hnot : s ∉ maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) x₀M := by
      simpa [TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)] using
        fun h ↦ hp ((mem_charDomain_iff_mem_flowDomain hU ha hx0).mpr h)
    simp [charFlow, hp, maximalIntegralCurve_eq_of_not_mem (I := 𝓘(ℝ, CoordinateSpace d)) hnot,
      x₀M]

lemma isOpen_charDomain (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U) :
    IsOpen (charDomain hd U a) := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hflow_open := TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
    (contMDiff_charOpenVec hU (by exact_mod_cast ha))
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hpU := toCoord_zero_mem_of_mem_charDomain hp
  let U₀ : Set (CoordinateSpace (d - 1)) := {ξ | toCoord hd 0 ξ ∈ U}
  have hU₀ : IsOpen U₀ := hU.preimage
    ((contDiff_toCoord hd (n := 1)).continuous.comp
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
  let g : ℝ × U₀ → ℝ × M := fun q ↦ (q.1, ⟨toCoord hd 0 q.2.1, q.2.2⟩)
  have hg_cont : Continuous g := continuous_fst.prodMk <| Continuous.subtype_mk
    ((contDiff_toCoord hd (n := 1)).continuous.comp
      ((continuous_const (y := (0 : ℝ))).prodMk (continuous_subtype_val.comp continuous_snd))) _
  let emb : ℝ × U₀ → ℝ × CoordinateSpace (d - 1) := fun q ↦ (q.1, q.2.1)
  have himg_open : IsOpen (emb ''
      (g ⁻¹' TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a))) :=
    (IsOpenEmbedding.id.prodMap hU₀.isOpenEmbedding_subtypeVal).isOpenMap _
      (hflow_open.preimage hg_cont)
  refine mem_nhds_iff.mpr ⟨emb ''
      (g ⁻¹' TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)),
      ?_, himg_open, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (mem_charDomain_iff_mem_flowDomain hU ha q.2.2).mpr hq
  · exact ⟨(p.1, ⟨p.2, hpU⟩), (mem_charDomain_iff_mem_flowDomain hU ha hpU).mp hp, rfl⟩

lemma isOpen_charInterval (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    (ξ : CoordinateSpace (d - 1)) : IsOpen (charInterval hd U a ξ) :=
  (isOpen_charDomain hd hU ha).preimage (continuous_id.prodMk continuous_const)

lemma ordConnected_charInterval (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    (ξ : CoordinateSpace (d - 1)) : (charInterval hd U a ξ).OrdConnected := by
  by_cases hx0 : toCoord hd 0 ξ ∈ U
  · have heq : charInterval hd U a ξ =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
          (M := (⟨U, hU⟩ : Opens _)) (charOpenVec hU a) ⟨toCoord hd 0 ξ, hx0⟩ := by
      ext s
      rw [mem_charInterval_iff, mem_charDomain_iff_mem_flowDomain hU ha hx0,
        TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))]
    rw [heq]; exact ordConnected_maximalIntegralCurveInterval
  · have hempty : charInterval hd U a ξ = ∅ := by
      ext s; simp only [mem_charInterval_iff, mem_empty_iff_false, iff_false]
      exact fun hs ↦ hx0 (toCoord_zero_mem_of_mem_charDomain hs)
    rw [hempty]; exact ordConnected_empty

lemma isPreconnected_charInterval (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    (ξ : CoordinateSpace (d - 1)) : IsPreconnected (charInterval hd U a ξ) :=
  (ordConnected_charInterval hd hU ha ξ).isPreconnected

lemma zero_mem_charDomain (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {ξ : CoordinateSpace (d - 1)} (hx0 : toCoord hd 0 ξ ∈ U) :
    ((0 : ℝ), ξ) ∈ charDomain hd U a := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  exact (mem_charDomain_iff_mem_flowDomain hU ha hx0).mpr
    (TauCeti.mem_flowDomain_zero (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (contMDiff_charOpenVec hU (by exact_mod_cast ha)) ⟨toCoord hd 0 ξ, hx0⟩)

lemma zero_mem_charInterval (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {ξ : CoordinateSpace (d - 1)} (hx0 : toCoord hd 0 ξ ∈ U) :
    (0 : ℝ) ∈ charInterval hd U a ξ := zero_mem_charDomain hd hU ha hx0

@[simp]
lemma charFlow_zero {hd : 2 ≤ d} (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ξ : CoordinateSpace (d - 1)) :
    charFlow hd U a (0, ξ) = toCoord hd 0 ξ := by
  classical
  by_cases h0 : ((0 : ℝ), ξ) ∈ charDomain hd U a
  · obtain ⟨_, _, _, _, hγ0, _⟩ := h0.choose_spec
    simp only [charFlow, dite_eq_left h0]; exact hγ0
  · simp [charFlow, h0]

lemma charFlow_mem {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {p : ℝ × CoordinateSpace (d - 1)} (hp : p ∈ charDomain hd U a) :
    charFlow hd U a p ∈ U := by
  have hx0 := toCoord_zero_mem_of_mem_charDomain hp
  rw [show p = (p.1, p.2) from rfl, charFlow_eq_flowOf_val hU ha p.1 hx0]
  exact (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
    (charOpenVec hU a) p.1 ⟨toCoord hd 0 p.2, hx0⟩).2

lemma hasDerivAt_charFlow {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    HasDerivAt (fun τ ↦ charFlow hd U a (τ, ξ)) (a (charFlow hd U a (s, ξ))) s := by
  have hx0 := toCoord_zero_mem_of_mem_charDomain hs
  have heq : (fun τ ↦ charFlow hd U a (τ, ξ)) =
      fun τ ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
        (charOpenVec hU a) τ ⟨toCoord hd 0 ξ, hx0⟩).1 :=
    funext fun τ ↦ charFlow_eq_flowOf_val hU ha τ hx0
  rw [heq, charFlow_eq_flowOf_val hU ha s hx0]
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha : ContDiffOn ℝ 1 a U)
  exact hasDerivAt_val_of_isMIntegralCurveOn hU
    ((TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM).preimage
      (continuous_id.prodMk continuous_const))
    (TauCeti.isMIntegralCurveOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM
      ⟨toCoord hd 0 ξ, hx0⟩)
    ((mem_charDomain_iff_mem_flowDomain hU ha hx0).mp hs)

/-- Any ODE solution `γ` on an open interval `(t₁, t₂)` containing `0` with `γ 0 = (0, ξ)` stays
in `charInterval` and agrees with `charFlow`. -/
lemma charFlow_eq_of_hasDerivAt (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {ξ : CoordinateSpace (d - 1)} {γ : ℝ → CoordinateSpace d} {t₁ t₂ : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo t₁ t₂) (hγ0 : γ 0 = toCoord hd 0 ξ)
    (hγ : ∀ s ∈ Ioo t₁ t₂, γ s ∈ U ∧ HasDerivAt γ (a (γ s)) s) :
    Ioo t₁ t₂ ⊆ charInterval hd U a ξ ∧ EqOn (fun s ↦ charFlow hd U a (s, ξ)) γ (Ioo t₁ t₂) := by
  have hsub : Ioo t₁ t₂ ⊆ charInterval hd U a ξ := fun s hs ↦ ⟨γ, t₁, t₂, h0, hs, hγ0, hγ⟩
  refine ⟨hsub, eqOn_of_isPreconnected_hasDerivWithinAt hU ha isPreconnected_Ioo h0 ?_ ?_ ?_⟩
  · exact fun s hs ↦ ⟨charFlow_mem hU ha (hsub hs),
      (hasDerivAt_charFlow hU ha (hsub hs)).hasDerivWithinAt⟩
  · exact fun s hs ↦ ⟨(hγ s hs).1, (hγ s hs).2.hasDerivWithinAt⟩
  · simp [charFlow_zero, hγ0]

/-- General uniqueness on any preconnected parameter set `S` containing `0` (including closed or
half-open intervals). -/
lemma charFlow_eqOn_of_isPreconnected {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {ξ : CoordinateSpace (d - 1)} {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hS_sub : S ⊆ charInterval hd U a ξ) {γ : ℝ → CoordinateSpace d}
    (hγ0 : γ 0 = toCoord hd 0 ξ)
    (hγ : ∀ s ∈ S, γ s ∈ U ∧ HasDerivWithinAt γ (a (γ s)) S s) :
    EqOn (fun s ↦ charFlow hd U a (s, ξ)) γ S :=
  eqOn_of_isPreconnected_hasDerivWithinAt hU ha hS h0
    (fun s hs ↦ ⟨charFlow_mem hU ha (hS_sub hs),
      (hasDerivAt_charFlow hU ha (hS_sub hs)).hasDerivWithinAt⟩)
    hγ (by simp [charFlow_zero, hγ0])

/-- Regularity of the maximal characteristic flow: if `a ∈ C^{m+1}(U)` for `m : ℕ∞`, then
`Φ ∈ C^{m+1}(Ω)`. -/
lemma contDiffOn_charFlow (hd : 2 ≤ d) {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞}
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U) :
    ContDiffOn ℝ (m + 1 : ℕ∞) (charFlow hd U a) (charDomain hd U a) := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) (m + 1 : ℕ∞) M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hflow_md := TauCeti.contMDiffOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
    (le_add_self : (1 : ℕ∞) ≤ m + 1) (contMDiff_charOpenVec hU (by exact_mod_cast ha))
  intro p hp
  have hpU := toCoord_zero_mem_of_mem_charDomain hp
  let U₀ : Set (CoordinateSpace (d - 1)) := {ξ | toCoord hd 0 ξ ∈ U}
  have hU₀ : IsOpen U₀ := hU.preimage
    ((contDiff_toCoord hd (n := 1)).continuous.comp
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
  let openProd : Opens (ℝ × CoordinateSpace (d - 1)) := ⟨univ ×ˢ U₀, isOpen_univ.prod hU₀⟩
  let g : openProd → ℝ × M := fun q ↦ (q.1.1, ⟨toCoord hd 0 q.1.2, q.2.2⟩)
  have hg_md : ContMDiff 𝓘(ℝ, ℝ × CoordinateSpace (d - 1))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace d)) (m + 1 : ℕ∞) g := by
    refine (contDiff_fst.contMDiff.comp contMDiff_subtype_val).prodMk ?_
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff M _).mp ?_
    exact (((contDiff_toCoord hd).of_le le_top).comp
      (contDiff_const.prodMk contDiff_snd)).contMDiff.comp contMDiff_subtype_val
  let pOpen : openProd := ⟨p, mem_univ _, hpU⟩
  have hcomp_open : ContMDiffAt 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)) 𝓘(ℝ, CoordinateSpace d)
      (m + 1 : ℕ∞)
      (fun q : openProd ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) q.1.1 ⟨toCoord hd 0 q.1.2, q.2.2⟩).1) pOpen :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, CoordinateSpace d)) (U := M)).contMDiffAt.comp _
      ((hflow_md.contMDiffAt ((TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (contMDiff_charOpenVec hU (by exact_mod_cast ha1))).mem_nhds
        ((mem_charDomain_iff_mem_flowDomain hU ha1 hpU).mp hp))).comp pOpen (hg_md pOpen))
  have hext_cd : ContDiffAt ℝ (m + 1 : ℕ∞)
      (Subtype.val.extend (fun q : openProd ↦
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) q.1.1
          ⟨toCoord hd 0 q.1.2, q.2.2⟩).1) (fun _ ↦ 0)) p :=
    contMDiffAt_iff_contDiffAt.mp (hcomp_open.extend_subtypeVal (fun _ ↦ 0))
  refine (hext_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_univ.prod hU₀).mem_nhds ⟨mem_univ _, hpU⟩] with q hq
  have hq_open : (⟨q, mem_univ _, hq.2⟩ : openProd).1 = q := rfl
  rw [← hq_open, Subtype.val_injective.extend_apply]
  exact charFlow_eq_flowOf_val hU ha1 q.1 hq.2

private lemma gt_of_ordConnected_hasDerivAt_barrier_pos {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hf0 : 0 ≤ f t₀)
    (hderiv : ∀ t ∈ I, t₀ ≤ t → f t = 0 → ∃ d > 0, HasDerivAt f d t)
    {t : ℝ} (ht : t ∈ I) (htt₀ : t₀ < t) : 0 < f t := by
  by_contra hle; rw [not_lt] at hle
  have hIcc : Icc t₀ t ⊆ I := hI.out ht₀ ht
  let A : Set ℝ := {s ∈ Ioc t₀ t | f s ≤ 0}
  have hAne : A.Nonempty := ⟨t, ⟨htt₀, le_rfl⟩, hle⟩
  have hAbdd : BddBelow A := ⟨t₀, fun _ hs ↦ hs.1.1.le⟩
  let t₁ := sInf A
  have ht₁_le : t₁ ≤ t := csInf_le hAbdd ⟨⟨htt₀, le_rfl⟩, hle⟩
  have ht₀_le_t₁ : t₀ ≤ t₁ := le_csInf hAne fun _ hs ↦ hs.1.1.le
  have hle_of_cl : ∀ {r : ℝ}, r ∈ Icc t₀ t → r ∈ closure A → f r ≤ 0 := fun {r} hr hr_cl ↦ by
    have : (𝓝[A] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr_cl
    exact le_of_tendsto (((hf.mono hIcc).continuousWithinAt hr).tendsto.mono_left
      (nhdsWithin_mono r fun s (hs : s ∈ A) ↦ ⟨hs.1.1.le, hs.1.2⟩))
      (eventually_nhdsWithin_of_forall fun _ (hs : _ ∈ A) ↦ hs.2)
  have ht₁_gt : t₀ < t₁ := by
    by_contra ht₁_eq
    have heq : t₁ = t₀ := le_antisymm (not_lt.mp ht₁_eq) ht₀_le_t₁
    have hf0_eq : f t₀ = 0 := le_antisymm
      (hle_of_cl (left_mem_Icc.mpr htt₀.le) (heq ▸ csInf_mem_closure hAne hAbdd)) hf0
    obtain ⟨d₀, hd₀, hfd₀⟩ := hderiv t₀ ht₀ le_rfl hf0_eq
    have hgt : ∀ᶠ s in 𝓝[>] t₀, 0 < slope f t₀ s :=
      ((hasDerivAt_iff_tendsto_slope.mp hfd₀).mono_left
        (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).eventually (lt_mem_nhds hd₀)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hgt
    obtain ⟨s, hsA, hs_lt⟩ := (csInf_lt_iff hAbdd hAne).mp
      (heq ▸ (lt_min (by linarith : t₀ < t₀ + ε) htt₀))
    have hpos : 0 < slope f t₀ s := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hsA.1.1, lt_of_lt_of_le hs_lt (min_le_left _ _)], hsA.1.1⟩
    rw [slope_def_field, hf0_eq, sub_zero] at hpos
    have hpos_num := (div_pos_iff.mp hpos).resolve_right
      (fun h ↦ absurd (sub_pos.mpr hsA.1.1) h.2.not_gt)
    linarith [hpos_num, hsA.2]
  have hf_t₁_le : f t₁ ≤ 0 := hle_of_cl ⟨ht₀_le_t₁, ht₁_le⟩ (csInf_mem_closure hAne hAbdd)
  have hf_t₁_ge : 0 ≤ f t₁ := ge_of_tendsto
    (((hf.mono hIcc).continuousWithinAt ⟨ht₀_le_t₁, ht₁_le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr <| Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_gt) fun s hs ↦
        ⟨hs.1.le, hs.2.le.trans ht₁_le⟩))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_gt) fun s hs ↦ by
      by_contra hneg; rw [not_le] at hneg
      exact (csInf_le hAbdd ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, hneg.le⟩).not_gt hs.2)
  obtain ⟨d₁, hd₁, hfd₁⟩ := hderiv t₁ (hIcc ⟨ht₀_le_t₁, ht₁_le⟩) ht₀_le_t₁
    (le_antisymm hf_t₁_le hf_t₁_ge)
  have hslope_le : ∀ᶠ s in 𝓝[<] t₁, slope f t₁ s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht₁_gt] with s hs
    have hs_pos : 0 < f s := by
      by_contra hnp; rw [not_lt] at hnp
      exact (csInf_le hAbdd ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, hnp⟩).not_gt hs.2
    rw [slope_def_field, le_antisymm hf_t₁_le hf_t₁_ge, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_neg.mpr hs.2).le
  have hd₁_le : d₁ ≤ 0 := le_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hfd₁).mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h))
    hslope_le
  linarith

private lemma lt_of_ordConnected_hasDerivAt_barrier_neg {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hf0 : f t₀ ≤ 0)
    (hderiv : ∀ t ∈ I, t ≤ t₀ → f t = 0 → ∃ d > 0, HasDerivAt f d t)
    {t : ℝ} (ht : t ∈ I) (htt₀ : t < t₀) : f t < 0 := by
  let g : ℝ → ℝ := fun r ↦ -f (-r)
  let I' : Set ℝ := Neg.neg ⁻¹' I
  have hI' : I'.OrdConnected :=
    ⟨fun _ ha _ hb _ hu ↦ hI.out hb ha ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩⟩
  have hg : ContinuousOn g I' :=
    continuous_neg.continuousOn.comp (hf.comp continuous_neg.continuousOn fun _ h ↦ h)
      (fun _ _ ↦ mem_univ _)
  have ht₀' : -t₀ ∈ I' := by simpa [I'] using ht₀
  have ht' : -t ∈ I' := by simpa [I'] using ht
  have hg_pos := gt_of_ordConnected_hasDerivAt_barrier_pos hI' hg ht₀' (by simp [g, hf0])
    (fun r hr hrt hr0 ↦ by
      have h' : f (-r) = 0 := by simpa [g] using hr0
      obtain ⟨d₁, hd₁, hfd₁⟩ := hderiv (-r) hr (by linarith) h'
      refine ⟨d₁, hd₁, ?_⟩
      have hc := (hfd₁.comp r (hasDerivAt_id r).neg).neg
      have hfun : (-(f ∘ fun x : ℝ ↦ -x)) = g := rfl
      rw [hfun] at hc
      exact hc.congr_deriv (by ring))
    ht' (by linarith)
  simpa [g] using hg_pos

private lemma firstCoord_charFlow_deriv_at_zero {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) (ξ : CoordinateSpace (d - 1)) :
    ContinuousOn (fun τ ↦ firstCoord (charFlow hd U a (τ, ξ))) (charInterval hd U a ξ) ∧
    ∀ τ ∈ charInterval hd U a ξ, firstCoord (charFlow hd U a (τ, ξ)) = 0 →
      ∃ d₁ > 0, HasDerivAt (fun r ↦ firstCoord (charFlow hd U a (r, ξ))) d₁ τ := by
  refine ⟨fun τ hτ ↦ (continuous_firstCoord hd).continuousAt.comp_continuousWithinAt
      (hasDerivAt_charFlow hU ha hτ).continuousAt.continuousWithinAt, fun τ hτ hfτ ↦ ?_⟩
  have hγ := ((contDiff_firstCoord hd (n := 1)).differentiable one_ne_zero).differentiableAt
    |>.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_charFlow hU ha hτ)
  have hpt : charFlow hd U a (τ, ξ) = toCoord hd 0 (tailCoord (charFlow hd U a (τ, ξ))) := by
    have heq := toCoord_firstCoord_tailCoord hd (charFlow hd U a (τ, ξ))
    rw [hfτ] at heq; exact heq.symm
  refine ⟨firstCoord (a (charFlow hd U a (τ, ξ))), hpt ▸ hinc.firstCoord_pos _, ?_⟩
  have hL : fderiv ℝ (firstCoord (d := d)) (charFlow hd U a (τ, ξ)) =
      EuclideanSpace.proj ⟨0, by omega⟩ := by
    let L : CoordinateSpace d →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, by omega⟩
    have : (firstCoord (d := d)) = L := funext (firstCoord_apply hd)
    rw [this, L.fderiv]
  rw [hL] at hγ
  dsimp only [Function.comp_def] at hγ
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) ⟨0, by omega⟩ (a (charFlow hd U a (τ, ξ))) =
      a (charFlow hd U a (τ, ξ)) ⟨0, by omega⟩ := rfl
  rw [hproj] at hγ
  simpa only [firstCoord_apply hd] using hγ

/-- Positive invariance of `upperHalfSpace d` along forward characteristics under
`HasIncomingBound`. -/
lemma firstCoord_charFlow_pos_of_pos {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) (hs_pos : 0 < s) :
    0 < firstCoord (charFlow hd U a (s, ξ)) :=
  have ⟨hcont, hderiv⟩ := firstCoord_charFlow_deriv_at_zero hU ha hinc ξ
  gt_of_ordConnected_hasDerivAt_barrier_pos (ordConnected_charInterval hd hU ha ξ) hcont
    (zero_mem_charInterval hd hU ha (toCoord_zero_mem_of_mem_charDomain hs))
    (by simp [firstCoord_toCoord hd]) (fun τ hτ _ hτ0 ↦ hderiv τ hτ hτ0) hs hs_pos

/-- Backward characteristics stay strictly in `{x | firstCoord x < 0}` under
`HasIncomingBound`. -/
lemma firstCoord_charFlow_neg_of_neg {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) (hs_neg : s < 0) :
    firstCoord (charFlow hd U a (s, ξ)) < 0 :=
  have ⟨hcont, hderiv⟩ := firstCoord_charFlow_deriv_at_zero hU ha hinc ξ
  lt_of_ordConnected_hasDerivAt_barrier_neg (ordConnected_charInterval hd hU ha ξ) hcont
    (zero_mem_charInterval hd hU ha (toCoord_zero_mem_of_mem_charDomain hs))
    (by simp [firstCoord_toCoord hd]) (fun τ hτ _ hτ0 ↦ hderiv τ hτ hτ0) hs hs_neg

lemma firstCoord_charFlow_nonneg_of_nonneg {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) (hs_nn : 0 ≤ s) :
    0 ≤ firstCoord (charFlow hd U a (s, ξ)) := by
  rcases eq_or_lt_of_le hs_nn with rfl | hpos
  · simp [firstCoord_toCoord hd]
  · exact (firstCoord_charFlow_pos_of_pos hU ha hinc hs hpos).le

/-- Distinct characteristics do not intersect (`charFlow` is globally injective on `charDomain`)
under `HasIncomingBound`. -/
theorem injOn_charFlow {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) :
    InjOn (charFlow hd U a) (charDomain hd U a) := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  rintro ⟨s₁, ξ₁⟩ h₁ ⟨s₂, ξ₂⟩ h₂ heq
  have hx₁ := toCoord_zero_mem_of_mem_charDomain h₁
  have hx₂ := toCoord_zero_mem_of_mem_charDomain h₂
  let x₁M : M := ⟨toCoord hd 0 ξ₁, hx₁⟩
  let x₂M : M := ⟨toCoord hd 0 ξ₂, hx₂⟩
  have hf₁ : (s₁, x₁M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (charOpenVec hU a) :=
    (mem_charDomain_iff_mem_flowDomain hU ha hx₁).mp h₁
  have hf₂ : (s₂, x₂M) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (charOpenVec hU a) :=
    (mem_charDomain_iff_mem_flowDomain hU ha hx₂).mp h₂
  have hflow_eq :
      TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) s₁ x₁M =
      TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) s₂ x₂M := by
    apply Subtype.ext
    rw [← charFlow_eq_flowOf_val hU ha s₁ hx₁, ← charFlow_eq_flowOf_val hU ha s₂ hx₂]
    exact heq
  have hneg₂ :=
    TauCeti.neg_mem_flowDomain_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hf₂
  rw [← hflow_eq] at hneg₂
  obtain ⟨hdiff_mem, hdiff_val⟩ :=
    TauCeti.flowOf_add (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hf₁ hneg₂
  have hdiff_dom : (s₁ - s₂, ξ₁) ∈ charDomain hd U a := by
    rw [mem_charDomain_iff_mem_flowDomain hU ha hx₁]
    simpa [sub_eq_add_neg] using hdiff_mem
  have hdiff_char : charFlow hd U a (s₁ - s₂, ξ₁) = toCoord hd 0 ξ₂ := by
    rw [charFlow_eq_flowOf_val hU ha (s₁ - s₂) hx₁, sub_eq_add_neg, ← hdiff_val, hflow_eq,
      TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hf₂]
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have h0 : firstCoord (charFlow hd U a (s₁ - s₂, ξ₁)) = 0 := by
      rw [hdiff_char, firstCoord_toCoord hd]
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
    · exact (firstCoord_charFlow_neg_of_neg hU ha hinc hdiff_dom hlt).ne h0
    · exact (firstCoord_charFlow_pos_of_pos hU ha hinc hdiff_dom hgt).ne' h0
  subst hs_eq
  have hx_eq : x₁M = x₂M := by
    calc x₁M = TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) (-s₁)
            (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
              (charOpenVec hU a) s₁ x₁M) :=
          (TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hf₁).symm
      _ = TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) (-s₁)
            (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
              (charOpenVec hU a) s₁ x₂M) := by
          rw [hflow_eq]
      _ = x₂M := TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hf₂
  have hξ_eq : ξ₁ = ξ₂ := by
    have := congrArg (tailCoord ∘ Subtype.val) hx_eq
    simpa [x₁M, x₂M, tailCoord_toCoord hd] using this
  simp [hξ_eq]

end MaximalCharacteristicFlow

end Papers.arxiv_2511_08774
