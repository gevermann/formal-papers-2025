module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxing Du, Xifeng Su, "Anti-integrable
   limits for generalized Frenkel-Kontorova models on almost-periodic media", arXiv:2501.12142v1,
   https://arxiv.org/abs/2501.12142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12142/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1: Invariant Operators

This module formalizes Section 2.1 ("Invariant operators") of Jianxing Du and Xifeng Su,
"Anti-integrable limits for generalized Frenkel-Kontorova models on almost-periodic media"
(`arXiv:2501.12142v1`), under standard Lean axioms.

We develop the configuration space $\mathcal{C} = (\mathbb{Z}^s \to \mathbb{R}^d)$ endowed with the
extended supremum metric $d(u, v) = \sup_{i \in \mathbb{Z}^s} \|u_i - v_i\|$, horizontal lattice
shifts $S^k$, vertical state-space translations $T^c$, horizontal/vertical invariance of operators
$\Delta : \mathcal{C} \to \mathcal{C}$, constancy of invariant operators on group homomorphisms
$\rho \in \mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$, closed balls and Lipschitz continuity on
subsets of $\mathcal{C}$, and the one-dimensional long-range cubic Frenkel–Kontorova operator.

## Main declarations

- `Papers.arxiv_2501_12142.LatticeSite`, `Papers.arxiv_2501_12142.StateVec`,
  `Papers.arxiv_2501_12142.Config`: lattice sites $\mathbb{Z}^s$, Euclidean state vectors
  $\mathbb{R}^d$, and configurations $\mathcal{C} = (\mathbb{Z}^s \to \mathbb{R}^d)$.
- `Papers.arxiv_2501_12142.configEDist`, `Papers.arxiv_2501_12142.configDist`: extended
  supremum metric and its real-valued counterpart on configurations, with full metric API.
- `Papers.arxiv_2501_12142.shiftOp`, `Papers.arxiv_2501_12142.transOp`: horizontal lattice shift
  operators $S^k$ and vertical translation operators $T^c$.
- `Papers.arxiv_2501_12142.IsHorizontallyInvariant`,
  `Papers.arxiv_2501_12142.IsVerticallyInvariant`, `Papers.arxiv_2501_12142.IsInvariantOp`,
  `Papers.arxiv_2501_12142.invariantOp_apply_hom_eq`,
  `Papers.arxiv_2501_12142.invariantOpOnHom`: invariant operators and constancy on
  $\mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$.
- `Papers.arxiv_2501_12142.opClosedBall`, `Papers.arxiv_2501_12142.IsOpLipschitzOn`,
  `Papers.arxiv_2501_12142.norm_sub_le_mul_configDist_of_isOpLipschitzOn`: closed balls and
  Lipschitz continuous operators on subsets of configurations.
- `Papers.arxiv_2501_12142.longRangeCubicOp`,
  `Papers.arxiv_2501_12142.isInvariantOp_longRangeCubicOp`,
  `Papers.arxiv_2501_12142.longRangeCubicLipConst`,
  `Papers.arxiv_2501_12142.summable_longRangeCubicLipConst`,
  `Papers.arxiv_2501_12142.isOpLipschitzOn_longRangeCubicOp`,
  `Papers.arxiv_2501_12142.erratum_longRangeCubic_counterexample`,
  `Papers.arxiv_2501_12142.not_isOpLipschitzOn_longRangeCubicOp_wrong`: the long-range cubic
  Frenkel–Kontorova operator, invariance, repaired Lipschitz constant on closed balls, and an
  explicit counterexample to the unsigned-index formula in the source example.

## Source correspondence

- Section 2.1 (`Invariant operators`, `anti_integrable_limit5Su.tex`):
  - Configuration space and extended metric: `Config`, `configEDist`, `configDist`.
  - Shift and translation operators $S^k, T^c$: `shiftOp`, `transOp`.
  - Invariant operator definition: `IsHorizontallyInvariant`, `IsVerticallyInvariant`,
    `IsInvariantOp`.
  - Constancy on $\mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$ and restriction
    $\Delta|_{\mathrm{Hom}}$: `invariantOp_apply_hom_eq`, `invariantOpOnHom`.
  - Lipschitz continuous operators on subsets and closed balls: `opClosedBall`, `IsOpLipschitzOn`.
  - Long-range Frenkel–Kontorova example: `longRangeCubicOp`, `isInvariantOp_longRangeCubicOp`,
    `longRangeCubicLipConst`, `isOpLipschitzOn_longRangeCubicOp`.

## Formalization Notes

- In the long-range cubic Frenkel–Kontorova example of Section 2.1, the intermediate bound
  $\|u_i - u_{i+k}\| \le k|\rho| + 2R$ and the resulting Lipschitz constant
  $\sum_{k \in \mathbb{Z}} 6(k|\rho| + 2R)^2 / 2^{|k|}$ omit the absolute value around $k$ in
  $k|\rho|$. For $k < 0$ and $|\rho| > 0$, $k|\rho| + 2R$ can be smaller than $\|u_i - u_{i+k}\|$,
  and for $\rho(i) = 2i$, $R = 1$, the unsigned-index formula evaluates to $360$ while failing
  the Lipschitz inequality on the unit closed ball around $\rho$. Replacing $k$ by $|k|$ in
  `longRangeCubicLipConst` yields a valid Lipschitz constant (`isOpLipschitzOn_longRangeCubicOp`),
  and `erratum_longRangeCubic_counterexample` constructs an explicit counterexample to the
  unsigned-index formula.
-/

@[expose] public section

namespace Papers.arxiv_2501_12142

open scoped ENNReal

section ConfigurationSpace

/-- Lattice site index in $\mathbb{Z}^s$. -/
abbrev LatticeSite (s : ℕ) := Fin s → ℤ

/-- State vector in $\mathbb{R}^d$ equipped with the standard Euclidean norm. -/
abbrev StateVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Configuration space $\mathcal{C} = (\mathbb{Z}^s \to \mathbb{R}^d)$. -/
abbrev Config (s d : ℕ) := LatticeSite s → StateVec d

/-- Extended supremum metric $d(u, v) = \sup_{i \in \mathbb{Z}^s} \|u_i - v_i\|$ on
configurations. -/
noncomputable def configEDist {s d : ℕ} (u v : Config s d) : ℝ≥0∞ :=
  ⨆ i : LatticeSite s, edist (u i) (v i)

/-- Real-valued supremum distance between configurations, defaulting to `0` when the extended
distance is infinite. -/
noncomputable def configDist {s d : ℕ} (u v : Config s d) : ℝ :=
  (configEDist u v).toReal

/-- Definitional unfolding of `configEDist`. -/
theorem configEDist_def {s d : ℕ} (u v : Config s d) :
    configEDist u v = ⨆ i : LatticeSite s, edist (u i) (v i) :=
  rfl

/-- Definitional unfolding of `configDist`. -/
theorem configDist_def {s d : ℕ} (u v : Config s d) :
    configDist u v = (configEDist u v).toReal :=
  rfl

/-- The extended configuration distance from a configuration to itself is zero. -/
@[simp, grind =]
theorem configEDist_self {s d : ℕ} (u : Config s d) : configEDist u u = 0 := by
  simp [configEDist]

/-- Symmetry of the extended configuration metric. -/
theorem configEDist_comm {s d : ℕ} (u v : Config s d) :
    configEDist u v = configEDist v u := by
  simp only [configEDist, edist_comm]

/-- Triangle inequality for the extended configuration metric. -/
theorem configEDist_triangle {s d : ℕ} (u v w : Config s d) :
    configEDist u w ≤ configEDist u v + configEDist v w := by
  refine iSup_le fun i ↦ ?_
  exact (edist_triangle (u i) (v i) (w i)).trans
    (add_le_add (le_iSup (fun j ↦ edist (u j) (v j)) i)
      (le_iSup (fun j ↦ edist (v j) (w j)) i))

/-- Two configurations have zero extended distance if and only if they are equal. -/
@[simp, grind =]
theorem configEDist_eq_zero {s d : ℕ} {u v : Config s d} :
    configEDist u v = 0 ↔ u = v := by
  simp [configEDist, funext_iff]

/-- Pointwise extended distance is bounded above by the configuration extended distance. -/
theorem edist_apply_le_configEDist {s d : ℕ} (u v : Config s d) (i : LatticeSite s) :
    edist (u i) (v i) ≤ configEDist u v :=
  le_iSup (fun j ↦ edist (u j) (v j)) i

/-- Characterization of finite extended-distance bounds in terms of pointwise Euclidean norms. -/
theorem configEDist_le_ofReal_iff {s d : ℕ} {u v : Config s d} {R : ℝ} (hR : 0 ≤ R) :
    configEDist u v ≤ ENNReal.ofReal R ↔ ∀ i, ‖u i - v i‖ ≤ R := by
  simp only [configEDist, iSup_le_iff, edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hR]

/-- Pointwise Euclidean norm of the difference is bounded by `configDist` when the extended
distance is finite. -/
theorem norm_sub_le_configDist_of_ne_top {s d : ℕ} {u v : Config s d}
    (h : configEDist u v ≠ ⊤) (i : LatticeSite s) :
    ‖u i - v i‖ ≤ configDist u v := by
  have hi : edist (u i) (v i) ≤ configEDist u v := edist_apply_le_configEDist u v i
  rw [edist_dist, dist_eq_norm] at hi
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp hi

/-- Uniform pointwise norm bound implies the corresponding `configDist` bound. -/
theorem configDist_le_of_le {s d : ℕ} {u v : Config s d} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, ‖u i - v i‖ ≤ R) : configDist u v ≤ R :=
  ENNReal.toReal_le_of_le_ofReal hR ((configEDist_le_ofReal_iff hR).mpr h)

/-- Embedding `configDist` back into `ℝ≥0∞` recovers `configEDist` when finite. -/
theorem configEDist_ofReal_configDist {s d : ℕ} {u v : Config s d}
    (h : configEDist u v ≠ ⊤) : ENNReal.ofReal (configDist u v) = configEDist u v :=
  ENNReal.ofReal_toReal h

end ConfigurationSpace

section InvariantOperators

/-- Horizontal shift operator $S^k$ on configurations, defined by $(S^k u)_i = u_{i+k}$. -/
def shiftOp {s d : ℕ} (k : LatticeSite s) (u : Config s d) : Config s d :=
  fun i ↦ u (i + k)

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply {s d : ℕ} (k : LatticeSite s) (u : Config s d) (i : LatticeSite s) :
    shiftOp k u i = u (i + k) :=
  rfl

/-- Shifting by `0` is the identity on configurations. -/
@[simp, grind =]
theorem shiftOp_zero {s d : ℕ} (u : Config s d) : shiftOp 0 u = u := by
  ext i
  simp

/-- Composition of horizontal shift operators adds their shift vectors. -/
theorem shiftOp_add {s d : ℕ} (k₁ k₂ : LatticeSite s) (u : Config s d) :
    shiftOp (k₁ + k₂) u = shiftOp k₁ (shiftOp k₂ u) := by
  ext i
  simp [add_assoc]

/-- Horizontal shifts preserve the extended configuration metric. -/
@[simp, grind =]
theorem configEDist_shiftOp {s d : ℕ} (k : LatticeSite s) (u v : Config s d) :
    configEDist (shiftOp k u) (shiftOp k v) = configEDist u v := by
  simp only [configEDist, shiftOp_apply]
  exact (Equiv.addRight k).iSup_comp (g := fun i ↦ edist (u i) (v i))

/-- Vertical translation operator $T^c$ on configurations, defined by $(T^c u)_i = u_i + c$. -/
def transOp {s d : ℕ} (c : StateVec d) (u : Config s d) : Config s d :=
  fun i ↦ u i + c

/-- Pointwise evaluation of `transOp`. -/
@[simp, grind =]
theorem transOp_apply {s d : ℕ} (c : StateVec d) (u : Config s d) (i : LatticeSite s) :
    transOp c u i = u i + c :=
  rfl

/-- Vertical translation by `0` is the identity on configurations. -/
@[simp, grind =]
theorem transOp_zero {s d : ℕ} (u : Config s d) : transOp 0 u = u := by
  ext i
  simp

/-- Composition of vertical translation operators adds their translation vectors. -/
theorem transOp_add {s d : ℕ} (c₁ c₂ : StateVec d) (u : Config s d) :
    transOp (c₁ + c₂) u = transOp c₁ (transOp c₂ u) := by
  ext i
  simp [add_comm c₁ c₂, add_assoc]

/-- Vertical translations preserve the extended configuration metric. -/
@[simp, grind =]
theorem configEDist_transOp {s d : ℕ} (c : StateVec d) (u v : Config s d) :
    configEDist (transOp c u) (transOp c v) = configEDist u v := by
  simp only [configEDist, transOp_apply, edist_add_right]

/-- An operator $\Delta : \mathcal{C} \to \mathcal{C}$ is horizontally invariant if it commutes
with all lattice shifts $S^k$. -/
def IsHorizontallyInvariant {s d : ℕ} (Δ : Config s d → Config s d) : Prop :=
  ∀ k u, Δ (shiftOp k u) = shiftOp k (Δ u)

/-- Definitional unfolding of `IsHorizontallyInvariant`. -/
theorem isHorizontallyInvariant_def {s d : ℕ} (Δ : Config s d → Config s d) :
    IsHorizontallyInvariant Δ ↔ ∀ k u, Δ (shiftOp k u) = shiftOp k (Δ u) :=
  Iff.rfl

/-- Characterization of `IsHorizontallyInvariant`. -/
@[simp, grind =]
theorem isHorizontallyInvariant_iff {s d : ℕ} (Δ : Config s d → Config s d) :
    IsHorizontallyInvariant Δ ↔ ∀ k u, Δ (shiftOp k u) = shiftOp k (Δ u) :=
  Iff.rfl

/-- An operator $\Delta : \mathcal{C} \to \mathcal{C}$ is vertically invariant if it is invariant
under all state-space translations $T^c$. -/
def IsVerticallyInvariant {s d : ℕ} (Δ : Config s d → Config s d) : Prop :=
  ∀ c u, Δ (transOp c u) = Δ u

/-- Definitional unfolding of `IsVerticallyInvariant`. -/
theorem isVerticallyInvariant_def {s d : ℕ} (Δ : Config s d → Config s d) :
    IsVerticallyInvariant Δ ↔ ∀ c u, Δ (transOp c u) = Δ u :=
  Iff.rfl

/-- Characterization of `IsVerticallyInvariant`. -/
@[simp, grind =]
theorem isVerticallyInvariant_iff {s d : ℕ} (Δ : Config s d → Config s d) :
    IsVerticallyInvariant Δ ↔ ∀ c u, Δ (transOp c u) = Δ u :=
  Iff.rfl

/-- An operator $\Delta : \mathcal{C} \to \mathcal{C}$ is invariant if it is both horizontally
and vertically invariant. -/
def IsInvariantOp {s d : ℕ} (Δ : Config s d → Config s d) : Prop :=
  IsHorizontallyInvariant Δ ∧ IsVerticallyInvariant Δ

/-- Definitional unfolding of `IsInvariantOp`. -/
theorem isInvariantOp_def {s d : ℕ} (Δ : Config s d → Config s d) :
    IsInvariantOp Δ ↔ IsHorizontallyInvariant Δ ∧ IsVerticallyInvariant Δ :=
  Iff.rfl

/-- Characterization of `IsInvariantOp`. -/
theorem isInvariantOp_iff {s d : ℕ} (Δ : Config s d → Config s d) :
    IsInvariantOp Δ ↔ IsHorizontallyInvariant Δ ∧ IsVerticallyInvariant Δ :=
  Iff.rfl

/-- If $\Delta$ is an invariant operator, then for every homomorphism
$\rho \in \mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$, the configuration $\Delta(\rho)$ is constant,
satisfying $\Delta(\rho)_k = \Delta(\rho)_0$ for all $k \in \mathbb{Z}^s$. -/
theorem invariantOp_apply_hom_eq {s d : ℕ} {Δ : Config s d → Config s d}
    (hΔ : IsInvariantOp Δ) (ρ : LatticeSite s →+ StateVec d) (k : LatticeSite s) :
    Δ (⇑ρ) k = Δ (⇑ρ) 0 := by
  have hshift_trans : shiftOp k (⇑ρ) = transOp (ρ k) (⇑ρ) := by
    ext i
    simp [map_add]
  have hcomm : shiftOp k (Δ (⇑ρ)) = Δ (⇑ρ) := by
    rw [← hΔ.1 k (⇑ρ), hshift_trans, hΔ.2 (ρ k) (⇑ρ)]
  have h0 := congrArg (fun f ↦ f 0) hcomm
  simpa using h0

/-- Restriction of an operator $\Delta$ to $\mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$, sending
$\rho$ to $\Delta(\rho)_0$. -/
def invariantOpOnHom {s d : ℕ} (Δ : Config s d → Config s d)
    (ρ : LatticeSite s →+ StateVec d) : StateVec d :=
  Δ (⇑ρ) 0

/-- Evaluation of `invariantOpOnHom`. -/
@[simp, grind =]
theorem invariantOpOnHom_apply {s d : ℕ} (Δ : Config s d → Config s d)
    (ρ : LatticeSite s →+ StateVec d) :
    invariantOpOnHom Δ ρ = Δ (⇑ρ) 0 :=
  rfl

end InvariantOperators

section LipschitzOperators

/-- Closed ball $\{u \in \mathcal{C} \mid d(u, \rho) \le R\}$ in configuration space. -/
def opClosedBall {s d : ℕ} (ρ : Config s d) (R : ℝ) : Set (Config s d) :=
  {u | configEDist u ρ ≤ ENNReal.ofReal R}

/-- Membership characterization for `opClosedBall`. -/
@[simp, grind =]
theorem mem_opClosedBall_iff {s d : ℕ} {u ρ : Config s d} {R : ℝ} :
    u ∈ opClosedBall ρ R ↔ configEDist u ρ ≤ ENNReal.ofReal R :=
  Iff.rfl

/-- Pointwise norm characterization of membership in `opClosedBall` for `0 ≤ R`. -/
theorem mem_opClosedBall_iff_norm {s d : ℕ} {u ρ : Config s d} {R : ℝ} (hR : 0 ≤ R) :
    u ∈ opClosedBall ρ R ↔ ∀ i, ‖u i - ρ i‖ ≤ R :=
  configEDist_le_ofReal_iff hR

/-- Two configurations in the same `opClosedBall` have finite extended distance. -/
theorem configEDist_ne_top_of_mem_opClosedBall {s d : ℕ} {u v ρ : Config s d} {R : ℝ}
    (hu : u ∈ opClosedBall ρ R) (hv : v ∈ opClosedBall ρ R) :
    configEDist u v ≠ ⊤ := by
  have hle : configEDist u v ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
    refine (configEDist_triangle u ρ v).trans ?_
    rw [configEDist_comm ρ v]
    exact add_le_add hu hv
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    hle

/-- An operator $\Delta : \mathcal{C} \to \mathcal{C}$ is Lipschitz continuous with constant
$K \ge 0$ on a subset $C' \subseteq \mathcal{C}$ if $d(\Delta u, \Delta v) \le K d(u, v)$ for all
$u, v \in C'$. -/
def IsOpLipschitzOn {s d : ℕ} (Δ : Config s d → Config s d)
    (C' : Set (Config s d)) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ u ∈ C', ∀ v ∈ C', configEDist (Δ u) (Δ v) ≤ ENNReal.ofReal K * configEDist u v

/-- Definitional unfolding of `IsOpLipschitzOn`. -/
theorem isOpLipschitzOn_def {s d : ℕ} (Δ : Config s d → Config s d)
    (C' : Set (Config s d)) (K : ℝ) :
    IsOpLipschitzOn Δ C' K ↔
      0 ≤ K ∧ ∀ u ∈ C', ∀ v ∈ C', configEDist (Δ u) (Δ v) ≤ ENNReal.ofReal K * configEDist u v :=
  Iff.rfl

/-- Characterization of `IsOpLipschitzOn`. -/
@[simp, grind =]
theorem isOpLipschitzOn_iff {s d : ℕ} (Δ : Config s d → Config s d)
    (C' : Set (Config s d)) (K : ℝ) :
    IsOpLipschitzOn Δ C' K ↔
      0 ≤ K ∧ ∀ u ∈ C', ∀ v ∈ C', configEDist (Δ u) (Δ v) ≤ ENNReal.ofReal K * configEDist u v :=
  Iff.rfl

/-- Pointwise Euclidean Lipschitz bound deduced from `IsOpLipschitzOn` when `configEDist u v` is
finite. -/
theorem norm_sub_le_mul_configDist_of_isOpLipschitzOn {s d : ℕ} {Δ : Config s d → Config s d}
    {C' : Set (Config s d)} {K : ℝ} (hΔ : IsOpLipschitzOn Δ C' K) {u v : Config s d}
    (hu : u ∈ C') (hv : v ∈ C') (huv : configEDist u v ≠ ⊤) (i : LatticeSite s) :
    ‖Δ u i - Δ v i‖ ≤ K * configDist u v := by
  have hmul_ne_top : ENNReal.ofReal K * configEDist u v ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top huv
  have hlip := hΔ.2 u hu v hv
  have hΔ_ne_top : configEDist (Δ u) (Δ v) ≠ ⊤ := ne_top_of_le_ne_top hmul_ne_top hlip
  have h1 : ‖Δ u i - Δ v i‖ ≤ configDist (Δ u) (Δ v) :=
    norm_sub_le_configDist_of_ne_top hΔ_ne_top i
  have h2 : configDist (Δ u) (Δ v) ≤ (ENNReal.ofReal K * configEDist u v).toReal :=
    ENNReal.toReal_mono hmul_ne_top hlip
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΔ.1] at h2
  exact h1.trans h2

/-- Monotonicity of `IsOpLipschitzOn` under subset inclusion and larger Lipschitz constants. -/
theorem isOpLipschitzOn_mono {s d : ℕ} {Δ : Config s d → Config s d}
    {C' C'' : Set (Config s d)} {K K' : ℝ} (hΔ : IsOpLipschitzOn Δ C' K)
    (hC : C'' ⊆ C') (hK : K ≤ K') : IsOpLipschitzOn Δ C'' K' := by
  refine ⟨hΔ.1.trans hK, fun u hu v hv ↦ ?_⟩
  calc
    configEDist (Δ u) (Δ v) ≤ ENNReal.ofReal K * configEDist u v := hΔ.2 u (hC hu) v (hC hv)
    _ ≤ ENNReal.ofReal K' * configEDist u v := by gcongr

end LipschitzOperators

section LongRangeCubic

/-- One-dimensional long-range cubic Frenkel–Kontorova operator
$\Delta(u)_i = \sum_{k \in \mathbb{Z}} 2^{-|k|} (u_i - u_{i+k})^3$. -/
noncomputable def longRangeCubicOp (u : Config 1 1) : Config 1 1 :=
  fun i ↦ WithLp.toLp 2 fun j ↦
    ∑' k : ℤ, (2 : ℝ) ^ (-|k|) * (u i j - u (fun m ↦ i m + k) j) ^ 3

/-- Pointwise evaluation of `longRangeCubicOp`. -/
@[simp, grind =]
theorem longRangeCubicOp_apply (u : Config 1 1) (i : LatticeSite 1) (j : Fin 1) :
    longRangeCubicOp u i j =
      ∑' k : ℤ, (2 : ℝ) ^ (-|k|) * (u i j - u (fun m ↦ i m + k) j) ^ 3 :=
  rfl

private lemma config_one_one_ext {u v : Config 1 1} (h : ∀ i, u i 0 = v i 0) : u = v := by
  ext i j
  fin_cases j
  exact h i

private lemma stateVec_one_norm_eq (x : StateVec 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma zpow_two_neg_abs_eq_inv_pow_natAbs (k : ℤ) :
    (2 : ℝ) ^ (-|k|) = (1 / 2 : ℝ) ^ k.natAbs := by
  have habs : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
  rw [habs, zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma zpow_two_abs_eq_pow_natAbs (k : ℤ) :
    (2 : ℝ) ^ |k| = (2 : ℝ) ^ k.natAbs := by
  have habs : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
  rw [habs, zpow_natCast]

private lemma summable_zpow_neg_abs_mul_linear_pow (a b : ℝ) (p : ℕ) :
    Summable fun k : ℤ ↦ (2 : ℝ) ^ (-|k|) * ((|k| : ℝ) * a + b) ^ p := by
  have hnat : Summable fun n : ℕ ↦ (2 : ℝ) ^ (-|(n : ℤ)|) * ((|(n : ℤ)| : ℝ) * a + b) ^ p := by
    have hpoly :
        (fun n : ℕ ↦ (2 : ℝ) ^ (-|(n : ℤ)|) * ((|(n : ℤ)| : ℝ) * a + b) ^ p) =
          fun n : ℕ ↦ ∑ m ∈ Finset.range (p + 1),
            ((n : ℝ) ^ m * (1 / 2 : ℝ) ^ n) * (a ^ m * b ^ (p - m) * (p.choose m : ℝ)) := by
      ext n
      rw [zpow_two_neg_abs_eq_inv_pow_natAbs, Int.natAbs_natCast, Int.cast_natCast, Nat.abs_cast,
        add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hpoly]
    refine summable_sum fun m _ ↦ ?_
    have hm := summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    exact hm.mul_right _
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  simpa using hnat

/-- The long-range cubic Frenkel–Kontorova operator is an invariant operator. -/
theorem isInvariantOp_longRangeCubicOp : IsInvariantOp longRangeCubicOp := by
  refine ⟨fun k₀ u ↦ config_one_one_ext fun i ↦ ?_, fun c u ↦ config_one_one_ext fun i ↦ ?_⟩
  · simp only [longRangeCubicOp_apply, shiftOp_apply]
    refine tsum_congr fun k ↦ ?_
    have hidx : (fun m ↦ i m + k) + k₀ = fun m ↦ (i + k₀) m + k := by
      ext m
      simp [add_assoc, add_comm k (k₀ m)]
    rw [hidx]
  · simp only [longRangeCubicOp_apply, transOp_apply, PiLp.add_apply, add_sub_add_right_eq_sub]

/-- Repaired Lipschitz constant $K(\rho, R) = \sum_{k \in \mathbb{Z}}
\frac{6(|k|\|\rho(1)\| + 2R)^2}{2^{|k|}}$ for `longRangeCubicOp` on `opClosedBall (⇑ρ) R`. -/
noncomputable def longRangeCubicLipConst (ρ : LatticeSite 1 →+ StateVec 1) (R : ℝ) : ℝ :=
  ∑' k : ℤ, 6 * ((|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R) ^ 2 / (2 : ℝ) ^ |k|

/-- Definitional unfolding of `longRangeCubicLipConst`. -/
theorem longRangeCubicLipConst_def (ρ : LatticeSite 1 →+ StateVec 1) (R : ℝ) :
    longRangeCubicLipConst ρ R =
      ∑' k : ℤ, 6 * ((|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R) ^ 2 / (2 : ℝ) ^ |k| :=
  rfl

/-- Summability of the series defining `longRangeCubicLipConst`. -/
theorem summable_longRangeCubicLipConst (ρ : LatticeSite 1 →+ StateVec 1) (R : ℝ) :
    Summable fun k : ℤ ↦ 6 * ((|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R) ^ 2 / (2 : ℝ) ^ |k| := by
  have h := (summable_zpow_neg_abs_mul_linear_pow ‖ρ (fun _ ↦ 1)‖ (2 * R) 2).mul_left 6
  refine h.congr fun k ↦ ?_
  rw [zpow_neg, div_eq_mul_inv]
  ring

/-- Nonnegativity of `longRangeCubicLipConst`. -/
theorem longRangeCubicLipConst_nonneg (ρ : LatticeSite 1 →+ StateVec 1) (R : ℝ) :
    0 ≤ longRangeCubicLipConst ρ R := by
  refine tsum_nonneg fun k ↦ ?_
  positivity

private lemma abs_sub_shift_le_of_mem_opClosedBall {u : Config 1 1}
    {ρ : LatticeSite 1 →+ StateVec 1} {R : ℝ} (hR : 0 ≤ R) (hu : u ∈ opClosedBall (⇑ρ) R)
    (i : LatticeSite 1) (k : ℤ) :
    |u i 0 - u (fun m ↦ i m + k) 0| ≤ (|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R := by
  have hnorm : ∀ j, |u j 0 - ρ j 0| ≤ R := by
    intro j
    simpa [stateVec_one_norm_eq] using (mem_opClosedBall_iff_norm hR).mp hu j
  let e₁ : LatticeSite 1 := fun _ ↦ 1
  have hshift_eq : (fun m ↦ i m + k) = i + k • e₁ := by
    ext m
    simp [e₁]
  have hρ_diff : ρ i 0 - ρ (fun m ↦ i m + k) 0 = -(k : ℝ) * ρ e₁ 0 := by
    rw [hshift_eq, map_add, map_zsmul]
    simp [zsmul_eq_mul]
  have hρ_abs : |ρ i 0 - ρ (fun m ↦ i m + k) 0| = (|k| : ℝ) * ‖ρ e₁‖ := by
    rw [hρ_diff, abs_mul, abs_neg, ← Int.cast_abs, stateVec_one_norm_eq]
  have hsplit : u i 0 - u (fun m ↦ i m + k) 0 =
      (u i 0 - ρ i 0) + (ρ i 0 - ρ (fun m ↦ i m + k) 0) -
        (u (fun m ↦ i m + k) 0 - ρ (fun m ↦ i m + k) 0) := by
    ring
  calc
    |u i 0 - u (fun m ↦ i m + k) 0|
      ≤ |(u i 0 - ρ i 0) + (ρ i 0 - ρ (fun m ↦ i m + k) 0)| +
          |u (fun m ↦ i m + k) 0 - ρ (fun m ↦ i m + k) 0| := by
        rw [hsplit]
        exact abs_sub _ _
    _ ≤ (|u i 0 - ρ i 0| + |ρ i 0 - ρ (fun m ↦ i m + k) 0|) +
          |u (fun m ↦ i m + k) 0 - ρ (fun m ↦ i m + k) 0| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (R + (|k| : ℝ) * ‖ρ e₁‖) + R := by
        rw [hρ_abs]
        gcongr
        · exact hnorm i
        · exact hnorm (fun m ↦ i m + k)
    _ = (|k| : ℝ) * ‖ρ e₁‖ + 2 * R := by ring

/-- Summability of the series defining `longRangeCubicOp u i j` for configurations in
`opClosedBall (⇑ρ) R`. -/
theorem summable_longRangeCubicOp_of_mem_opClosedBall {u : Config 1 1}
    {ρ : LatticeSite 1 →+ StateVec 1} {R : ℝ} (hR : 0 ≤ R) (hu : u ∈ opClosedBall (⇑ρ) R)
    (i : LatticeSite 1) (j : Fin 1) :
    Summable fun k : ℤ ↦ (2 : ℝ) ^ (-|k|) * (u i j - u (fun m ↦ i m + k) j) ^ 3 := by
  fin_cases j
  refine Summable.of_norm_bounded
    (summable_zpow_neg_abs_mul_linear_pow ‖ρ (fun _ ↦ 1)‖ (2 * R) 3) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-|k|)),
    abs_pow]
  gcongr
  exact abs_sub_shift_le_of_mem_opClosedBall hR hu i k

/-- `longRangeCubicOp` is Lipschitz continuous on `opClosedBall (⇑ρ) R` with constant
`longRangeCubicLipConst ρ R` whenever `0 ≤ R`. -/
theorem isOpLipschitzOn_longRangeCubicOp (ρ : LatticeSite 1 →+ StateVec 1) {R : ℝ} (hR : 0 ≤ R) :
    IsOpLipschitzOn longRangeCubicOp (opClosedBall (⇑ρ) R) (longRangeCubicLipConst ρ R) := by
  refine ⟨longRangeCubicLipConst_nonneg ρ R, fun u hu v hv ↦ ?_⟩
  have huv_ne_top : configEDist u v ≠ ⊤ := configEDist_ne_top_of_mem_opClosedBall hu hv
  set D : ℝ := configDist u v
  have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_bound : ∀ j : LatticeSite 1, |u j 0 - v j 0| ≤ D := by
    intro j
    simpa [D, stateVec_one_norm_eq] using norm_sub_le_configDist_of_ne_top huv_ne_top j
  have hK_nonneg : 0 ≤ longRangeCubicLipConst ρ R := longRangeCubicLipConst_nonneg ρ R
  have h_edist : configEDist (longRangeCubicOp u) (longRangeCubicOp v) ≤
      ENNReal.ofReal (longRangeCubicLipConst ρ R * D) := by
    refine (configEDist_le_ofReal_iff (mul_nonneg hK_nonneg hD_nonneg)).mpr fun i ↦ ?_
    rw [stateVec_one_norm_eq]
    simp only [PiLp.sub_apply, longRangeCubicOp_apply]
    have hu_sum := summable_longRangeCubicOp_of_mem_opClosedBall hR hu i 0
    have hv_sum := summable_longRangeCubicOp_of_mem_opClosedBall hR hv i 0
    rw [← hu_sum.tsum_sub hv_sum]
    have hmaj_sum : Summable fun k : ℤ ↦
        (6 * ((|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R) ^ 2 / (2 : ℝ) ^ |k|) * D :=
      (summable_longRangeCubicLipConst ρ R).mul_right D
    have hterm_le : ∀ k : ℤ,
        ‖(2 : ℝ) ^ (-|k|) * (u i 0 - u (fun m ↦ i m + k) 0) ^ 3 -
            (2 : ℝ) ^ (-|k|) * (v i 0 - v (fun m ↦ i m + k) 0) ^ 3‖ ≤
          (6 * ((|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R) ^ 2 / (2 : ℝ) ^ |k|) * D := by
      intro k
      set A : ℝ := u i 0 - u (fun m ↦ i m + k) 0
      set B : ℝ := v i 0 - v (fun m ↦ i m + k) 0
      set M : ℝ := (|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R
      have hA_le : |A| ≤ M := abs_sub_shift_le_of_mem_opClosedBall hR hu i k
      have hB_le : |B| ≤ M := abs_sub_shift_le_of_mem_opClosedBall hR hv i k
      have hAB_le : |A - B| ≤ 2 * D := by
        have hdiff : A - B = (u i 0 - v i 0) - (u (fun m ↦ i m + k) 0 - v (fun m ↦ i m + k) 0) := by
          simp only [A, B]
          ring
        rw [hdiff]
        calc
          |(u i 0 - v i 0) - (u (fun m ↦ i m + k) 0 - v (fun m ↦ i m + k) 0)|
            ≤ |u i 0 - v i 0| + |u (fun m ↦ i m + k) 0 - v (fun m ↦ i m + k) 0| := abs_sub _ _
          _ ≤ D + D := add_le_add (hD_bound i) (hD_bound (fun m ↦ i m + k))
          _ = 2 * D := by ring
      have hcube : |A ^ 3 - B ^ 3| ≤ 6 * M ^ 2 * D := by
        have hfac : A ^ 3 - B ^ 3 = (A - B) * (A ^ 2 + A * B + B ^ 2) := by ring
        have hquad : |A ^ 2 + A * B + B ^ 2| ≤ 3 * M ^ 2 := by
          calc
            |A ^ 2 + A * B + B ^ 2|
              ≤ |A ^ 2 + A * B| + |B ^ 2| := abs_add_le _ _
            _ ≤ (|A ^ 2| + |A * B|) + |B ^ 2| := by gcongr; exact abs_add_le _ _
            _ = |A| ^ 2 + |A| * |B| + |B| ^ 2 := by simp [abs_mul, abs_pow]
            _ ≤ M ^ 2 + M * M + M ^ 2 := by gcongr
            _ = 3 * M ^ 2 := by ring
        rw [hfac, abs_mul]
        calc
          |A - B| * |A ^ 2 + A * B + B ^ 2|
            ≤ (2 * D) * (3 * M ^ 2) := by gcongr
          _ = 6 * M ^ 2 * D := by ring
      rw [← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-|k|))]
      calc
        (2 : ℝ) ^ (-|k|) * |A ^ 3 - B ^ 3|
          ≤ (2 : ℝ) ^ (-|k|) * (6 * M ^ 2 * D) := by gcongr
        _ = (6 * M ^ 2 / (2 : ℝ) ^ |k|) * D := by
          rw [zpow_neg, div_eq_mul_inv]
          ring
    calc
      |∑' k : ℤ, ((2 : ℝ) ^ (-|k|) * (u i 0 - u (fun m ↦ i m + k) 0) ^ 3 -
          (2 : ℝ) ^ (-|k|) * (v i 0 - v (fun m ↦ i m + k) 0) ^ 3)|
        ≤ ∑' k : ℤ, ‖(2 : ℝ) ^ (-|k|) * (u i 0 - u (fun m ↦ i m + k) 0) ^ 3 -
            (2 : ℝ) ^ (-|k|) * (v i 0 - v (fun m ↦ i m + k) 0) ^ 3‖ :=
          norm_tsum_le_tsum_norm (hu_sum.sub hv_sum).norm
      _ ≤ ∑' k : ℤ, (6 * ((|k| : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * R) ^ 2 / (2 : ℝ) ^ |k|) * D :=
          (hu_sum.sub hv_sum).norm.tsum_le_tsum hterm_le hmaj_sum
      _ = longRangeCubicLipConst ρ R * D := tsum_mul_right
  refine h_edist.trans_eq ?_
  rw [ENNReal.ofReal_mul hK_nonneg, configEDist_ofReal_configDist huv_ne_top]

private def erratumRho : LatticeSite 1 →+ StateVec 1 where
  toFun i := WithLp.toLp 2 fun _ ↦ 2 * (i 0 : ℝ)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [mul_add]

private noncomputable def erratumU : Config 1 1 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦
    2 * (i 0 : ℝ) + if i 0 = 0 then (0 : ℝ) else if 0 < i 0 then 1 else -9 / 10

private noncomputable def erratumU' : Config 1 1 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦
    2 * (i 0 : ℝ) + if i 0 = 0 then (1 / 10 : ℝ) else if 0 < i 0 then 9 / 10 else -1

private lemma erratumU_zero : erratumU 0 0 = 0 := by
  simp [erratumU]

private lemma erratumU'_zero : erratumU' 0 0 = 1 / 10 := by
  simp [erratumU']

private lemma erratumU_pos {k : ℤ} (hk : 0 < k) :
    erratumU (fun _ ↦ k) 0 = 2 * (k : ℝ) + 1 := by
  have hne : k ≠ 0 := hk.ne'
  simp [erratumU, hne, hk]

private lemma erratumU_neg {k : ℤ} (hk : k < 0) :
    erratumU (fun _ ↦ k) 0 = 2 * (k : ℝ) - 9 / 10 := by
  have hne : k ≠ 0 := hk.ne
  have hnotlt : ¬(0 < k) := not_lt_of_gt hk
  simp [erratumU, hne, hnotlt]
  ring

private lemma erratumU'_pos {k : ℤ} (hk : 0 < k) :
    erratumU' (fun _ ↦ k) 0 = 2 * (k : ℝ) + 9 / 10 := by
  have hne : k ≠ 0 := hk.ne'
  simp [erratumU', hne, hk]

private lemma erratumU'_neg {k : ℤ} (hk : k < 0) :
    erratumU' (fun _ ↦ k) 0 = 2 * (k : ℝ) - 1 := by
  have hne : k ≠ 0 := hk.ne
  have hnotlt : ¬(0 < k) := not_lt_of_gt hk
  simp [erratumU', hne, hnotlt]
  ring

private lemma erratum_wrongLipConst_eq :
    (∑' k : ℤ, 6 * ((k : ℝ) * ‖erratumRho (fun _ ↦ 1)‖ + 2 * (1 : ℝ)) ^ 2 / (2 : ℝ) ^ |k|) =
      360 := by
  have hρ_norm : ‖erratumRho (fun _ ↦ 1)‖ = 2 := by
    rw [stateVec_one_norm_eq]
    simp [erratumRho]
  simp_rw [hρ_norm]
  set f : ℤ → ℝ := fun k ↦ 6 * ((k : ℝ) * 2 + 2 * 1) ^ 2 / (2 : ℝ) ^ |k|
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs0 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have hs1 : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one hr using 1
    norm_num
  have hs2 : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    convert hasSum_sq_mul_geometric_of_norm_lt_one hr using 1
    norm_num
  have hpos : HasSum (fun n : ℕ ↦ f n) 288 := by
    have hcomb : HasSum (fun n : ℕ ↦
        24 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
          (1 / 2 : ℝ) ^ n)) 288 := by
      convert (hs2.add (hs1.mul_left 2)).add hs0 |>.mul_left 24 using 1
      norm_num
    refine hcomb.congr_fun fun n ↦ ?_
    dsimp only [f]
    rw [zpow_two_abs_eq_pow_natAbs, Int.natAbs_natCast, Int.cast_natCast, div_eq_mul_inv,
      ← inv_pow, ← one_div]
    ring
  have hneg : HasSum (fun n : ℕ ↦ f (-n)) 96 := by
    have hcomb : HasSum (fun n : ℕ ↦
        24 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n - 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
          (1 / 2 : ℝ) ^ n)) 96 := by
      convert (hs2.sub (hs1.mul_left 2)).add hs0 |>.mul_left 24 using 1
      norm_num
    refine hcomb.congr_fun fun n ↦ ?_
    dsimp only [f]
    rw [zpow_two_abs_eq_pow_natAbs, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg,
      Int.cast_natCast, div_eq_mul_inv, ← inv_pow, ← one_div]
    ring
  rw [hpos.summable.tsum_of_nat_of_neg hneg.summable, hpos.tsum_eq, hneg.tsum_eq]
  have hf0 : f 0 = 24 := by
    simp only [f]
    norm_num
  linarith

private lemma erratumU_mem_ball : erratumU ∈ opClosedBall (⇑erratumRho) 1 := by
  refine (mem_opClosedBall_iff_norm (by norm_num)).mpr fun i ↦ ?_
  rw [stateVec_one_norm_eq]
  simp only [PiLp.sub_apply, erratumU, erratumRho]
  change |(2 * (i 0 : ℝ) + _) - 2 * (i 0 : ℝ)| ≤ 1
  rw [add_sub_cancel_left]
  split_ifs <;> norm_num

private lemma erratumU'_mem_ball : erratumU' ∈ opClosedBall (⇑erratumRho) 1 := by
  refine (mem_opClosedBall_iff_norm (by norm_num)).mpr fun i ↦ ?_
  rw [stateVec_one_norm_eq]
  simp only [PiLp.sub_apply, erratumU', erratumRho]
  change |(2 * (i 0 : ℝ) + _) - 2 * (i 0 : ℝ)| ≤ 1
  rw [add_sub_cancel_left]
  split_ifs <;> norm_num

private lemma configEDist_erratumU_erratumU' :
    configEDist erratumU erratumU' = ENNReal.ofReal (1 / 10) := by
  have hpt : ∀ i : LatticeSite 1, edist (erratumU i) (erratumU' i) = ENNReal.ofReal (1 / 10) := by
    intro i
    rw [edist_dist, dist_eq_norm, stateVec_one_norm_eq]
    simp only [PiLp.sub_apply]
    have hnorm : |erratumU i 0 - erratumU' i 0| = 1 / 10 := by
      simp only [erratumU, erratumU', WithLp.ofLp_toLp]
      split_ifs <;> norm_num
    rw [hnorm]
  simp only [configEDist, hpt, iSup_const]

private lemma erratum_op_diff_gt :
    360 * (1 / 10 : ℝ) < ‖longRangeCubicOp erratumU' 0 - longRangeCubicOp erratumU 0‖ := by
  rw [stateVec_one_norm_eq]
  simp only [PiLp.sub_apply, longRangeCubicOp_apply]
  have hu_sum := summable_longRangeCubicOp_of_mem_opClosedBall (by norm_num) erratumU_mem_ball 0 0
  have hu'_sum := summable_longRangeCubicOp_of_mem_opClosedBall (by norm_num) erratumU'_mem_ball 0 0
  rw [← hu'_sum.tsum_sub hu_sum]
  set g : ℤ → ℝ := fun k ↦
    (2 : ℝ) ^ (-|k|) * (erratumU' 0 0 - erratumU' (fun m ↦ (0 : LatticeSite 1) m + k) 0) ^ 3 -
      (2 : ℝ) ^ (-|k|) * (erratumU 0 0 - erratumU (fun m ↦ (0 : LatticeSite 1) m + k) 0) ^ 3
  have hshift_fn : ∀ k : ℤ, (fun m : Fin 1 ↦ (0 : LatticeSite 1) m + k) = fun _ ↦ k := by
    intro k
    ext m
    simp
  have hg_pos_nat : ∀ n : ℕ,
      g ((n + 1 : ℕ) : ℤ) =
        (1 / 2 : ℝ) ^ (n + 1) *
          ((2 * (n : ℝ) + 3) ^ 3 - (2 * (n : ℝ) + 14 / 5) ^ 3) := by
    intro n
    have hlt : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    dsimp only [g]
    rw [hshift_fn, erratumU'_zero, erratumU_zero, erratumU'_pos hlt, erratumU_pos hlt,
      zpow_two_neg_abs_eq_inv_pow_natAbs, Int.natAbs_natCast]
    push_cast
    ring
  have hg_neg_nat : ∀ n : ℕ,
      g (-((n + 1 : ℕ) : ℤ)) =
        (1 / 2 : ℝ) ^ (n + 1) *
          ((2 * (n : ℝ) + 31 / 10) ^ 3 - (2 * (n : ℝ) + 29 / 10) ^ 3) := by
    intro n
    have hlt : -((n + 1 : ℕ) : ℤ) < 0 := by omega
    dsimp only [g]
    rw [hshift_fn, erratumU'_zero, erratumU_zero, erratumU'_neg hlt, erratumU_neg hlt,
      zpow_two_neg_abs_eq_inv_pow_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    push_cast
    ring
  have hg_nonneg : ∀ k : ℤ, 0 ≤ g k := by
    intro k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
      rw [hg_neg_nat n]
      have hdiff : (2 * (n : ℝ) + 31 / 10) ^ 3 - (2 * (n : ℝ) + 29 / 10) ^ 3 =
          3 / 5 * (2 * (n : ℝ) + 3) ^ 2 + 1 / 500 := by ring
      rw [hdiff]
      positivity
    · have h0 : (fun m : Fin 1 ↦ (0 : LatticeSite 1) m + (0 : ℤ)) = 0 := by ext m; simp
      dsimp only [g]
      rw [h0]
      simp
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
      rw [hg_pos_nat n]
      have hdiff : (2 * (n : ℝ) + 3) ^ 3 - (2 * (n : ℝ) + 14 / 5) ^ 3 =
          3 / 5 * (2 * (n : ℝ) + 29 / 10) ^ 2 + 1 / 500 := by ring
      rw [hdiff]
      positivity
  let fPos : ℕ → ℤ := fun n ↦ ((n + 1 : ℕ) : ℤ)
  let fNeg : ℕ → ℤ := fun n ↦ -((n + 1 : ℕ) : ℤ)
  let S : Finset ℤ := (Finset.range 8).image fPos ∪ (Finset.range 8).image fNeg
  have hdisj : Disjoint ((Finset.range 8).image fPos) ((Finset.range 8).image fNeg) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range, fPos, fNeg] at hx1 hx2
    omega
  have hS_eq : ∑ k ∈ S, g k =
      (∑ n ∈ Finset.range 8,
        (1 / 2 : ℝ) ^ (n + 1) * ((2 * (n : ℝ) + 3) ^ 3 - (2 * (n : ℝ) + 14 / 5) ^ 3)) +
      (∑ n ∈ Finset.range 8,
        (1 / 2 : ℝ) ^ (n + 1) * ((2 * (n : ℝ) + 31 / 10) ^ 3 - (2 * (n : ℝ) + 29 / 10) ^ 3)) := by
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ hab ↦ by dsimp only [fPos] at hab; omega),
      Finset.sum_image (fun a _ b _ hab ↦ by dsimp only [fNeg] at hab; omega)]
    congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ hg_pos_nat n
    · exact Finset.sum_congr rfl fun n _ ↦ hg_neg_nat n
  have hS_num : (36 : ℝ) < ∑ k ∈ S, g k := by
    rw [hS_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have htsum_gt : (36 : ℝ) < ∑' k : ℤ, g k :=
    hS_num.trans_le ((hu'_sum.sub hu_sum).sum_le_tsum S (fun k _ ↦ hg_nonneg k))
  have htsum_nonneg : 0 ≤ ∑' k : ℤ, g k := by linarith
  rw [abs_of_nonneg htsum_nonneg]
  linarith

/-- Counterexample to the unsigned-index Lipschitz bound formula in the long-range cubic
Frenkel–Kontorova example: for $\rho(i) = 2i$ and $R = 1$, replacing $|k|$ by $k$ in
`longRangeCubicLipConst` yields $360$, whereas explicit configurations $u, u'$ in the closed ball
of radius $1$ around $\rho$ satisfy $d(u, u') = 1/10$ and
$\|\Delta(u')_0 - \Delta(u)_0\| > 360 \cdot (1/10)$. -/
theorem erratum_longRangeCubic_counterexample :
    ∃ (ρ : LatticeSite 1 →+ StateVec 1) (u u' : Config 1 1),
      let K_wrong : ℝ :=
        ∑' k : ℤ, 6 * ((k : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * (1 : ℝ)) ^ 2 / (2 : ℝ) ^ |k|
      K_wrong ≤ 360 ∧
        u ∈ opClosedBall (⇑ρ) 1 ∧
        u' ∈ opClosedBall (⇑ρ) 1 ∧
        configEDist u u' = ENNReal.ofReal (1 / 10) ∧
        360 * (1 / 10 : ℝ) < ‖longRangeCubicOp u' 0 - longRangeCubicOp u 0‖ :=
  ⟨erratumRho, erratumU, erratumU', erratum_wrongLipConst_eq.le, erratumU_mem_ball,
    erratumU'_mem_ball, configEDist_erratumU_erratumU', erratum_op_diff_gt⟩

/-- The unsigned-index constant from the source example fails `IsOpLipschitzOn` on the unit
closed ball around $\rho(i) = 2i$. -/
theorem not_isOpLipschitzOn_longRangeCubicOp_wrong :
    ∃ ρ : LatticeSite 1 →+ StateVec 1,
      let K_wrong : ℝ :=
        ∑' k : ℤ, 6 * ((k : ℝ) * ‖ρ (fun _ ↦ 1)‖ + 2 * (1 : ℝ)) ^ 2 / (2 : ℝ) ^ |k|
      ¬ IsOpLipschitzOn longRangeCubicOp (opClosedBall (⇑ρ) 1) K_wrong := by
  obtain ⟨ρ, u, u', hK, hu, hu', hdist, hlt⟩ := erratum_longRangeCubic_counterexample
  refine ⟨ρ, fun hlip ↦ ?_⟩
  have huv_ne_top : configEDist u' u ≠ ⊤ := by
    rw [configEDist_comm, hdist]
    exact ENNReal.ofReal_ne_top
  have hle := norm_sub_le_mul_configDist_of_isOpLipschitzOn hlip hu' hu huv_ne_top 0
  have hdist_val : configDist u' u = 1 / 10 := by
    rw [configDist_def, configEDist_comm, hdist, ENNReal.toReal_ofReal (by norm_num)]
  rw [hdist_val] at hle
  linarith

end LongRangeCubic

end Papers.arxiv_2501_12142
