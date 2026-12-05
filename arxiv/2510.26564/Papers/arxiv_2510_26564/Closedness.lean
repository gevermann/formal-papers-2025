module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka, "On the closedness
   of ergodic measures in a characteristic class", arXiv:2510.26564v1,
   https://arxiv.org/abs/2510.26564, DOI: https://doi.org/10.4064/cm9572-4-2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.AddCircle
public import Papers.arxiv_2510_26564.Defs

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Papers.arxiv_2510_26564.JoiningTheorem

/-!
# Closedness of Generic Points and Ergodic Measures in a Characteristic Class

This module formalizes the topological closedness corollaries and joint intended-domain witnesses
for *On the Closedness of Ergodic Measures in a Characteristic Class* by Sejal Babel and
Martha Łącka (`arXiv:2510.26564v1`, Section 3):

1. **Besicovitch closedness of quasi-generic and generic points for a characteristic class**:
   for any characteristic class `C` (`IsCharacteristicClass C`), any compact metric Borel dynamical
   system `(X, T)` with continuous `T`, and any horizon sequence `n : ℕ → ℕ`,
   `quasiGenericCharacteristicPoints C n T` is sequentially closed under
   `Dynamics.orbitBesicovitchDistAlong n T` and topologically closed in
   `BesicovitchOrbitSpaceAlong n T`. Specializing along `id` yields sequential closedness of
   `genericCharacteristicPoints C T` under `Dynamics.orbitBesicovitchDist T` and topological
   closedness in `BesicovitchOrbitSpace T`.
2. **Joining-metric ($\bar{\rho}$) closedness of ergodic measures in a characteristic class**:
   `ergodicCharacteristicMeasures C T` is sequentially closed inside
   `Dynamics.invariantProbMeasures T` under `MeasureTheory.joiningDist T` and topologically closed
   in `JoiningMetricSpace T`.
3. **Joint intended-domain non-vacuity and strict class separation**:
   on the compact metric manifold-with-boundary cylinder `Set.Icc (0 : ℝ) 1 × UnitAddCircle`,
   `exists_intendedDomain_characteristicClass_closedness_witness` constructs an explicit
   skew-rotation homeomorphism `T`, a strictly increasing positive odd rigidity sequence `q`, a
   pairwise distinct sequence of atomless `T`-ergodic `IsRigidAlong q` probability measures
   converging non-stationarily in `joiningDist` to an atomless limit in the same class, associated
   generic points converging non-stationarily in `orbitBesicovitchDist`, a `T`-ergodic measure
   outside `characteristicMeasures (IsRigidAlong q) T`, and a non-ergodic measure inside
   `characteristicMeasures (IsRigidAlong q) T`.

## Main declarations (in namespace `Papers.«arxiv-2510.26564»`)

- `mem_quasiGenericCharacteristicPoints_of_tendsto_orbitBesicovitchDistAlong_zero`,
  `isClosed_quasiGenericCharacteristicPoints`.
- `mem_genericCharacteristicPoints_of_tendsto_orbitBesicovitchDist_zero`,
  `isClosed_genericCharacteristicPoints`.
- `mem_ergodicCharacteristicMeasures_of_tendsto_joiningDist_zero`,
  `isClosed_ergodicCharacteristicMeasures`.
- `exists_intendedDomain_characteristicClass_closedness_witness`.

## Source correspondence (in namespace `Papers.«arxiv-2510.26564»`)

Corresponds to `main.tex`:

- Unlabelled corollary following `\label{joining_thm}` (`main.tex`, lines 367–373):
  `mem_quasiGenericCharacteristicPoints_of_tendsto_orbitBesicovitchDistAlong_zero`,
  `isClosed_quasiGenericCharacteristicPoints`,
  `mem_genericCharacteristicPoints_of_tendsto_orbitBesicovitchDist_zero`,
  `isClosed_genericCharacteristicPoints`.
- `\label{Cor:Characteristic_rho_bar}`:
  `mem_ergodicCharacteristicMeasures_of_tendsto_joiningDist_zero`,
  `isClosed_ergodicCharacteristicMeasures`.

## Formalization notes

In the unlabelled corollary following `\label{joining_thm}`
(`main.tex`, lines 367–373), the statement opens with
"Let $\mathbf{n} \subset \mathbb{N}$ be an increasing sequence" before concluding that
$\mathrm{Gen}(\mathscr{C})$ is closed with respect to $D_B$, even
though neither $\mathrm{Gen}(\mathscr{C})$ nor $D_B$ depends on $\mathbf{n}$. Rather than placing a
vacuous unused sequence binder on the $D_B$-closedness theorem, we formalize both the subsequence
closedness of `quasiGenericCharacteristicPoints C n T` with respect to $D_B^{\mathbf{n}}$
(for arbitrary `n : ℕ → ℕ`) and the standard $D_B$-closedness of
`genericCharacteristicPoints C T` with zero extraneous binders.
-/

public section

universe u

namespace Papers.arxiv_2510_26564

open Filter Function MeasurableSpace MeasureTheory Dynamics Set
open scoped ENNReal symmDiff Topology

/-! ### 1. Besicovitch closedness of quasi-generic and generic characteristic points -/

/-- **Sequential $D_B^{\mathbf{n}}$-closedness of quasi-generic points for a characteristic class.**
Let `T : X → X` be continuous on a compact metric Borel space `X`, let `C` be a characteristic
class, and let `n : ℕ → ℕ` be any horizon sequence. If every `x_seq m` belongs to
`quasiGenericCharacteristicPoints C n T` and `orbitBesicovitchDistAlong n T (x_seq m) x → 0` as
`m → ∞`, then `x ∈ quasiGenericCharacteristicPoints C n T`. -/
theorem mem_quasiGenericCharacteristicPoints_of_tendsto_orbitBesicovitchDistAlong_zero
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    [IsCharacteristicClass C] {n : ℕ → ℕ} {T : X → X} (hT : Continuous T)
    {x_seq : ℕ → X} {x : X}
    (hx_seq : ∀ m, x_seq m ∈ quasiGenericCharacteristicPoints C n T)
    (hconv : Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0)) :
    x ∈ quasiGenericCharacteristicPoints C n T := by
  have hex : ∀ m, ∃ μ ∈ characteristicMeasures C T, IsQuasiGenericPoint n T (x_seq m) μ :=
    fun m ↦ mem_quasiGenericCharacteristicPoints_iff.mp (hx_seq m)
  choose μ_seq hμ_seq hqg using hex
  have hμ_inv : ∀ m, μ_seq m ∈ invariantProbMeasures T :=
    fun m ↦ (mem_characteristicMeasures_iff.mp (hμ_seq m)).1
  rcases exists_indexedJoining_isMeasureFactor_of_tendsto_orbitBesicovitchDistAlong_zero
      hT hμ_inv hqg hconv with ⟨μ, hμ_inv0, hx_qg, ⟨ν, hν, hfac⟩, -⟩
  exact mem_quasiGenericCharacteristicPoints_iff.mpr
    ⟨μ, mem_characteristicMeasures_of_indexedJoining_and_isMeasureFactor hμ_seq hμ_inv0 hν hfac,
      hx_qg⟩

/-- **Topological closedness of `quasiGenericCharacteristicPoints` in
`BesicovitchOrbitSpaceAlong`.**
For any characteristic class `C`, horizon sequence `n : ℕ → ℕ`, and continuous map `T : X → X` on
a compact metric Borel space `X`, the set of orbits in `BesicovitchOrbitSpaceAlong n T` whose
underlying point lies in `quasiGenericCharacteristicPoints C n T` is closed. -/
theorem isClosed_quasiGenericCharacteristicPoints
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    [IsCharacteristicClass C] (n : ℕ → ℕ) {T : X → X} (hT : Continuous T) :
    IsClosed {x : BesicovitchOrbitSpaceAlong n T |
      x.ofOrbit ∈ quasiGenericCharacteristicPoints C n T} := by
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  exact mem_quasiGenericCharacteristicPoints_of_tendsto_orbitBesicovitchDistAlong_zero hT hu
    (BesicovitchOrbitSpaceAlong.tendsto_nhds_iff.mp hx)

/-- **Sequential $D_B$-closedness of generic points for a characteristic class.**
Let `T : X → X` be continuous on a compact metric Borel space `X` and let `C` be a characteristic
class. If every `x_seq m` belongs to `genericCharacteristicPoints C T` and
`orbitBesicovitchDist T (x_seq m) x → 0` as `m → ∞`, then `x ∈ genericCharacteristicPoints C T`. -/
theorem mem_genericCharacteristicPoints_of_tendsto_orbitBesicovitchDist_zero
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    [IsCharacteristicClass C] {T : X → X} (hT : Continuous T)
    {x_seq : ℕ → X} {x : X}
    (hx_seq : ∀ m, x_seq m ∈ genericCharacteristicPoints C T)
    (hconv : Tendsto (fun m ↦ orbitBesicovitchDist T (x_seq m) x) atTop (𝓝 0)) :
    x ∈ genericCharacteristicPoints C T := by
  rw [← quasiGenericCharacteristicPoints_id]
  refine mem_quasiGenericCharacteristicPoints_of_tendsto_orbitBesicovitchDistAlong_zero hT
    (fun m ↦ ?_) (hconv.congr fun m ↦ (orbitBesicovitchDistAlong_id T (x_seq m) x).symm)
  rw [quasiGenericCharacteristicPoints_id]
  exact hx_seq m

/-- **Topological closedness of `genericCharacteristicPoints` in `BesicovitchOrbitSpace`.**
For any characteristic class `C` and continuous map `T : X → X` on a compact metric Borel space
`X`, the set of orbits in `BesicovitchOrbitSpace T` whose underlying point lies in
`genericCharacteristicPoints C T` is closed. -/
theorem isClosed_genericCharacteristicPoints
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    [IsCharacteristicClass C] {T : X → X} (hT : Continuous T) :
    IsClosed {x : BesicovitchOrbitSpace T | x.ofOrbit ∈ genericCharacteristicPoints C T} := by
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  exact mem_genericCharacteristicPoints_of_tendsto_orbitBesicovitchDist_zero hT hu
    (BesicovitchOrbitSpace.tendsto_nhds_iff.mp hx)

/-! ### 2. Joining-metric ($\bar{\rho}$) closedness of ergodic characteristic measures -/

/-- **Sequential $\bar{\rho}$-closedness of ergodic measures in a characteristic class.**
Let `T : X → X` be continuous on a compact metric Borel space `X` and let `C` be a characteristic
class. If every `μ_seq m` belongs to `ergodicCharacteristicMeasures C T`,
`μ ∈ invariantProbMeasures T`, and `joiningDist T (μ_seq m) μ → 0` as `m → ∞`, then
`μ ∈ ergodicCharacteristicMeasures C T`. -/
theorem mem_ergodicCharacteristicMeasures_of_tendsto_joiningDist_zero
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    [IsCharacteristicClass C] {T : X → X} (hT : Continuous T)
    {μ_seq : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ_seq : ∀ m, μ_seq m ∈ ergodicCharacteristicMeasures C T)
    (hμ : μ ∈ invariantProbMeasures T)
    (hconv : Tendsto (fun m ↦ joiningDist T (μ_seq m : Measure X) (μ : Measure X))
      atTop (𝓝 0)) :
    μ ∈ ergodicCharacteristicMeasures C T := by
  have hμ_erg_seq : ∀ m, μ_seq m ∈ ergodicProbMeasures T :=
    fun m ↦ (mem_ergodicCharacteristicMeasures_iff.mp (hμ_seq m)).1
  have hμ_inv_seq : ∀ m, μ_seq m ∈ invariantProbMeasures T :=
    fun m ↦ ergodicProbMeasures_subset_invariantProbMeasures T (hμ_erg_seq m)
  rcases exists_quasiGenericPoint_of_tendsto_joiningDist_zero
      hT hμ_erg_seq hμ hconv with ⟨x_seq, x, n, -, -, hqg_seq, hconv_B⟩
  rcases exists_quasiGeneric_weakStar_and_ergodic_of_tendsto_orbitBesicovitchDistAlong_zero
      hT hμ_inv_seq hqg_seq (hconv_B.congr fun m ↦ orbitBesicovitchDistAlong_comm n T _ _) with
    ⟨μ₁, -, hqg_x₁, hweak₁, hμ₁_erg⟩
  have hweak : Tendsto μ_seq atTop (𝓝 μ) :=
    tendsto_probabilityMeasure_of_tendsto_joiningDist_zero hμ_inv_seq hμ hconv
  have hμ_eq₁ : μ = μ₁ := tendsto_nhds_unique hweak hweak₁
  subst hμ_eq₁
  rcases exists_indexedJoining_isMeasureFactor_of_tendsto_orbitBesicovitchDistAlong_zero
      hT hμ_inv_seq hqg_seq hconv_B with ⟨μ', -, hqg_x', ⟨ν, hν, hfac⟩, -⟩
  have hμ_eq' : μ = μ' := hqg_x₁.unique hqg_x'
  subst hμ_eq'
  exact mem_ergodicCharacteristicMeasures_of_indexedJoining_and_isMeasureFactor
    hμ_seq (hμ₁_erg hμ_erg_seq) hν hfac

/-- **Topological closedness of `ergodicCharacteristicMeasures` in `JoiningMetricSpace`.**
For any characteristic class `C` and continuous self-map `T : C(X, X)` on a compact metric Borel
space `X`, the set of invariant probability measures in `JoiningMetricSpace T` belonging to
`ergodicCharacteristicMeasures C T` is closed with respect to the $\bar{\rho}$ metric topology. -/
theorem isClosed_ergodicCharacteristicMeasures
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    [IsCharacteristicClass C] (T : C(X, X)) :
    IsClosed {μ : JoiningMetricSpace T |
      μ.val ∈ ergodicCharacteristicMeasures C T} := by
  refine IsSeqClosed.isClosed fun u μ hu hμ ↦ ?_
  exact mem_ergodicCharacteristicMeasures_of_tendsto_joiningDist_zero T.continuous
    hu μ.mem_invariant (JoiningMetricSpace.tendsto_nhds_iff.mp hμ)

/-! ### 3. Joint intended-domain non-vacuity and class separation on `Icc 0 1 × UnitAddCircle` -/

section IntendedDomainWitness

private noncomputable def sqrtTwoRotAngle : UnitAddCircle :=
  ((Real.sqrt 2 : ℝ) : UnitAddCircle)

private lemma isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private lemma volume_singleton_unitAddCircle (z : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {z} = 0 := by
  refine measure_mono_null (fun w hw ↦ ?_) (by
    rw [AddCircle.volume_closedBall 1 (x := z) 0, mul_zero, min_eq_right zero_le_one,
      ENNReal.ofReal_zero])
  rw [mem_singleton_iff.mp hw]
  exact Metric.mem_closedBall_self le_rfl

private lemma ergodic_add_sqrtTwoRotAngle :
    Ergodic (sqrtTwoRotAngle + ·) (volume : Measure UnitAddCircle) := by
  have hirr : Irrational (Real.sqrt 2 / (1 : ℝ)) := by simpa using irrational_sqrt_two
  have hdense : DenseRange (· • sqrtTwoRotAngle : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  exact AddCircle.ergodic_add_left.mpr (AddCircle.denseRange_zsmul_iff.mp hdense)

private lemma iterate_add_left_apply (a : UnitAddCircle) (m : ℕ) (z : UnitAddCircle) :
    (a + ·)^[m] z = m • a + z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← add_assoc, add_comm a (m • a), ← succ_nsmul]

private lemma exists_odd_mul_sqrtTwoRotAngle_dist_lt (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, N < m ∧ dist ((2 * m + 1) • sqrtTwoRotAngle) (0 : UnitAddCircle) < ε := by
  let a := sqrtTwoRotAngle
  let b : UnitAddCircle := ((2 * Real.sqrt 2 : ℝ) : UnitAddCircle)
  have hb_eq : b = 2 • a := by
    change (((2 * Real.sqrt 2 : ℝ) : UnitAddCircle)) = 2 • ((Real.sqrt 2 : ℝ) : UnitAddCircle)
    rw [two_mul, QuotientAddGroup.mk_add, two_nsmul]
  have hirr2 : Irrational ((2 * Real.sqrt 2) / (1 : ℝ)) := by
    rintro ⟨r, hr⟩
    refine irrational_sqrt_two ⟨r / 2, ?_⟩
    push_cast
    linarith
  have hdense : DenseRange (· • b : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr2
  obtain ⟨z, hz⟩ : ∃ z : ℤ, dist (z • b) (-a) < ε / 2 := by
    rcases Metric.mem_closure_iff.mp (hdense (-a)) (ε / 2) (half_pos hε) with
      ⟨y, ⟨z, rfl⟩, hy⟩
    exact ⟨z, dist_comm (-a) (z • b) ▸ hy⟩
  let u : ℕ → UnitAddCircle := fun j ↦ j • b
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun j : ℕ ↦ mem_univ (u j))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 4) (by positivity)
  let k₁ : ℕ := K
  let k₂ : ℕ := φ k₁ + N + z.natAbs + K + 1
  have hk₁ : K ≤ k₁ := le_rfl
  have hk₂ : K ≤ k₂ := by omega
  have hk₁_lt_k₂ : k₁ < k₂ := by omega
  have hφ_gt : φ k₁ + N + z.natAbs < φ k₂ :=
    lt_of_lt_of_le (by omega : φ k₁ + N + z.natAbs < k₂) (hφ_mono.id_le k₂)
  let r : ℕ := φ k₂ - φ k₁
  have hr_add : r + φ k₁ = φ k₂ := Nat.sub_add_cancel (hφ_mono hk₁_lt_k₂).le
  have hr_gt : N + z.natAbs < r := by omega
  have hr_dist : dist (r • b) 0 < ε / 2 := by
    have hsub : r • b = u (φ k₂) - u (φ k₁) := by
      dsimp [u]
      rw [← hr_add, add_nsmul, add_sub_cancel_right]
    rw [dist_zero_right, hsub, ← dist_eq_norm]
    calc
      dist (u (φ k₂)) (u (φ k₁)) ≤ dist (u (φ k₂)) w + dist w (u (φ k₁)) :=
        dist_triangle _ w _
      _ = dist (u (φ k₂)) w + dist (u (φ k₁)) w := by rw [dist_comm w]
      _ < ε / 4 + ε / 4 := add_lt_add (hK k₂ hk₂) (hK k₁ hk₁)
      _ = ε / 2 := by ring
  have hm_nonneg : (0 : ℤ) ≤ (r : ℤ) + z := by omega
  let m : ℕ := ((r : ℤ) + z).toNat
  have hm_cast : (m : ℤ) = (r : ℤ) + z := Int.toNat_of_nonneg hm_nonneg
  have hm_gt : N < m := by omega
  refine ⟨m, hm_gt, ?_⟩
  have hcomb : (2 * m + 1) • a = r • b + (z • b + a) := by
    calc
      (2 * m + 1) • a = (2 * m) • a + a := by rw [add_nsmul, one_nsmul]
      _ = m • (2 • a) + a := by rw [mul_nsmul]
      _ = (m : ℤ) • b + a := by rw [← hb_eq, natCast_zsmul]
      _ = ((r : ℤ) + z) • b + a := by rw [hm_cast]
      _ = r • b + (z • b + a) := by rw [add_zsmul, natCast_zsmul, add_assoc]
  rw [dist_zero_right, hcomb]
  calc
    ‖r • b + (z • b + a)‖ ≤ ‖r • b‖ + ‖z • b + a‖ := norm_add_le _ _
    _ = dist (r • b) 0 + dist (z • b) (-a) := by
      rw [dist_zero_right, dist_eq_norm, sub_neg_eq_add]
    _ < ε / 2 + ε / 2 := add_lt_add hr_dist hz
    _ = ε := add_halves ε

private lemma exists_odd_rigidity_seq_sqrtTwoRotAngle :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ k, 1 ≤ q k) ∧ (∀ k, ∃ m, q k = 2 * m + 1) ∧
      Tendsto (fun k ↦ q k • sqrtTwoRotAngle) atTop (𝓝 (0 : UnitAddCircle)) := by
  have hstep : ∀ (N k : ℕ), ∃ m : ℕ,
      N < m ∧ dist ((2 * m + 1) • sqrtTwoRotAngle) 0 < 1 / ((k : ℝ) + 1) :=
    fun N k ↦ exists_odd_mul_sqrtTwoRotAngle_dist_lt N (by positivity)
  let mSeq : ℕ → ℕ := fun k ↦
    Nat.rec (Classical.choose (hstep 0 0))
      (fun j prev ↦ Classical.choose (hstep prev (j + 1))) k
  have hm_mono : StrictMono mSeq :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (mSeq k) (k + 1))).1
  have hm_dist : ∀ k : ℕ,
      dist ((2 * mSeq k + 1) • sqrtTwoRotAngle) 0 < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero =>
      dsimp [mSeq]
      exact (Classical.choose_spec (hstep 0 0)).2
    | succ j =>
      change dist ((2 * Classical.choose (hstep (mSeq j) (j + 1)) + 1) • sqrtTwoRotAngle) 0 < _
      convert (Classical.choose_spec (hstep (mSeq j) (j + 1))).2 using 2
  let q : ℕ → ℕ := fun k ↦ 2 * mSeq k + 1
  have hq_mono : StrictMono q := fun i j hij ↦ by
    have := hm_mono hij
    dsimp [q]
    omega
  have h1_div : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hq_tendsto : Tendsto (fun k ↦ q k • sqrtTwoRotAngle) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hm_dist k).le) h1_div
  exact ⟨q, hq_mono, fun k ↦ by dsimp [q]; omega, fun k ↦ ⟨mSeq k, rfl⟩, hq_tendsto⟩

private lemma union_symmDiff_union_subset_aux {Ω : Type*} (A₁ A₂ B₁ B₂ : Set Ω) :
    (A₁ ∪ A₂) ∆ (B₁ ∪ B₂) ⊆ (A₁ ∆ B₁) ∪ (A₂ ∆ B₂) := by
  rintro x (⟨hxA | hxA, hxB⟩ | ⟨hxB | hxB, hxA⟩)
  · exact Or.inl (Or.inl ⟨hxA, fun h ↦ hxB (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨hxA, fun h ↦ hxB (Or.inr h)⟩)
  · exact Or.inl (Or.inr ⟨hxB, fun h ↦ hxA (Or.inl h)⟩)
  · exact Or.inr (Or.inr ⟨hxB, fun h ↦ hxA (Or.inr h)⟩)

private lemma tendsto_symmDiff_open_of_frontier_null {q : ℕ → ℕ}
    (hq : Tendsto (fun k ↦ q k • sqrtTwoRotAngle) atTop (𝓝 (0 : UnitAddCircle)))
    {U : Set UnitAddCircle} (hU_open : IsOpen U)
    (hU_fr : (volume : Measure UnitAddCircle) (frontier U) = 0) :
    Tendsto (fun k ↦ (volume : Measure UnitAddCircle).real
      (((sqrtTwoRotAngle + ·)^[q k] ⁻¹' U) ∆ U)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  let R : UnitAddCircle → UnitAddCircle := (sqrtTwoRotAngle + ·)
  have hR_cont : Continuous R := continuous_const_add sqrtTwoRotAngle
  let f : ℕ → UnitAddCircle → ℝ := fun k ↦ ((R^[q k] ⁻¹' U) ∆ U).indicator 1
  have hmeas_symm : ∀ k, MeasurableSet ((R^[q k] ⁻¹' U) ∆ U) := fun k ↦
    ((hR_cont.iterate (q k)).measurable hU_open.measurableSet).symmDiff hU_open.measurableSet
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) (volume : Measure UnitAddCircle) := fun k ↦
    (measurable_const.indicator (hmeas_symm k)).aestronglyMeasurable
  have hf_bdd : ∀ k, ∀ᵐ z ∂(volume : Measure UnitAddCircle), ‖f k z‖ ≤ (1 : ℝ) := fun k ↦
    Eventually.of_forall fun z ↦ by
      dsimp [f]
      by_cases hz : z ∈ (R^[q k] ⁻¹' U) ∆ U <;> simp [hz]
  have hf_lim : ∀ᵐ z ∂(volume : Measure UnitAddCircle),
      Tendsto (fun k ↦ f k z) atTop (𝓝 (0 : ℝ)) := by
    have hae_not_fr : ∀ᵐ z ∂(volume : Measure UnitAddCircle), z ∉ frontier U :=
      ae_iff.mpr (by simpa using hU_fr)
    filter_upwards [hae_not_fr] with z hz_fr
    have hz_rot : Tendsto (fun k ↦ R^[q k] z) atTop (𝓝 z) := by
      have h0z : Tendsto (fun k ↦ q k • sqrtTwoRotAngle + z) atTop (𝓝 (0 + z)) :=
        hq.add tendsto_const_nhds
      rw [zero_add] at h0z
      exact h0z.congr fun k ↦ (iterate_add_left_apply sqrtTwoRotAngle (q k) z).symm
    refine tendsto_const_nhds.congr' ?_
    by_cases hzU : z ∈ U
    · filter_upwards [hz_rot.eventually (hU_open.mem_nhds hzU)] with k hk
      have hkU : R^[q k] z ∈ U := hk
      have hnot : z ∉ (R^[q k] ⁻¹' U) ∆ U := by simp [mem_symmDiff, hkU, hzU]
      simp [f, hnot]
    · have hz_cl : z ∉ closure U := fun hcl ↦
        hz_fr ⟨hcl, fun hint ↦ hzU (interior_subset hint)⟩
      filter_upwards [hz_rot.eventually (isClosed_closure.isOpen_compl.mem_nhds hz_cl)] with k hk
      have hkU : R^[q k] z ∉ U := fun hU ↦ hk (subset_closure hU)
      have hnot : z ∉ (R^[q k] ⁻¹' U) ∆ U := by simp [mem_symmDiff, hkU, hzU]
      simp [f, hnot]
  have hint_lim := tendsto_integral_of_dominated_convergence
    (fun _ : UnitAddCircle ↦ (1 : ℝ)) hf_meas (integrable_const (1 : ℝ)) hf_bdd hf_lim
  rw [integral_zero] at hint_lim
  refine hint_lim.congr fun k ↦ ?_
  dsimp [f]
  rw [integral_indicator_one (hmeas_symm k)]

private lemma isRigidAlong_add_sqrtTwoRotAngle {q : ℕ → ℕ}
    (hq : Tendsto (fun k ↦ q k • sqrtTwoRotAngle) atTop (𝓝 (0 : UnitAddCircle))) :
    IsRigidAlong q (sqrtTwoRotAngle + ·) (volume : Measure UnitAddCircle) := by
  let lam : Measure UnitAddCircle := volume
  have : IsProbabilityMeasure lam := isProbabilityMeasure_volume_unitAddCircle
  let R : UnitAddCircle → UnitAddCircle := (sqrtTwoRotAngle + ·)
  have hR_mp : MeasurePreserving R lam lam := measurePreserving_add_left lam sqrtTwoRotAngle
  obtain ⟨β, -, hβ_basis, hβ_gen, hβ_fr⟩ :=
    exists_countable_isTopologicalBasis_measure_frontier_eq_zero (fun _ : Unit ↦ lam)
  let ℛ : Set (Set UnitAddCircle) :=
    {E | MeasurableSet E ∧ Tendsto (fun k ↦ lam.real ((R^[q k] ⁻¹' E) ∆ E)) atTop (𝓝 0)}
  have hℛ_alg : IsSetAlgebra ℛ := by
    refine ⟨⟨MeasurableSet.empty, by simp⟩, ?_, ?_⟩
    · rintro E ⟨hE_meas, hE_lim⟩
      refine ⟨hE_meas.compl, hE_lim.congr fun k ↦ ?_⟩
      have hcompl : (R^[q k] ⁻¹' Eᶜ) ∆ Eᶜ = (R^[q k] ⁻¹' E) ∆ E := by
        ext z
        by_cases h1 : R^[q k] z ∈ E <;> by_cases h2 : z ∈ E <;> simp [mem_symmDiff, h1, h2]
      rw [hcompl]
    · rintro E₁ E₂ ⟨hE₁_meas, hE₁_lim⟩ ⟨hE₂_meas, hE₂_lim⟩
      refine ⟨hE₁_meas.union hE₂_meas, ?_⟩
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
        (by simpa using hE₁_lim.add hE₂_lim)
      rw [preimage_union]
      exact (measureReal_mono (union_symmDiff_union_subset_aux _ _ _ _)).trans
        (measureReal_union_le _ _)
  have hβ_sub : β ⊆ ℛ := fun B hB ↦
    ⟨(hβ_basis.isOpen hB).measurableSet,
      tendsto_symmDiff_open_of_frontier_null hq (hβ_basis.isOpen hB) (hβ_fr B hB ())⟩
  have hgen : (inferInstance : MeasurableSpace UnitAddCircle) =
      MeasurableSpace.generateFrom ℛ :=
    le_antisymm
      (hβ_gen.symm.trans_le (MeasurableSpace.generateFrom_mono hβ_sub))
      (MeasurableSpace.generateFrom_le fun _ hE ↦ hE.1)
  have hcov : ∃ D : Set (Set UnitAddCircle), D.Countable ∧ D ⊆ ℛ ∧ lam (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hℛ_alg.univ_mem, by simp⟩
  refine isRigidAlong_iff.mpr ⟨hR_mp, fun A hA ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨B, hBℛ, hBA⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hℛ_alg.isSetRing hcov hgen hA
      (ENNReal.ofReal_pos.mpr hε3)
  have hBA_real : lam.real (B ∆ A) < ε / 3 := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top lam _) ENNReal.ofReal_ne_top).mpr hBA).trans_eq
      (ENNReal.toReal_ofReal hε3.le)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hBℛ.2 (ε / 3) hε3
  refine ⟨K, fun k hk ↦ ?_⟩
  have hBk := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hBk ⊢
  have htri₁ : lam.real ((R^[q k] ⁻¹' A) ∆ A) ≤
      lam.real ((R^[q k] ⁻¹' A) ∆ (R^[q k] ⁻¹' B)) + lam.real ((R^[q k] ⁻¹' B) ∆ A) := by
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top lam _) (measure_ne_top lam _)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top lam _, measure_ne_top lam _⟩)
        (measure_symmDiff_le (R^[q k] ⁻¹' A) (R^[q k] ⁻¹' B) A)
  have htri₂ : lam.real ((R^[q k] ⁻¹' B) ∆ A) ≤
      lam.real ((R^[q k] ⁻¹' B) ∆ B) + lam.real (B ∆ A) := by
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top lam _) (measure_ne_top lam _)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top lam _, measure_ne_top lam _⟩)
        (measure_symmDiff_le (R^[q k] ⁻¹' B) B A)
  have hinv_symm : lam.real ((R^[q k] ⁻¹' A) ∆ (R^[q k] ⁻¹' B)) = lam.real (B ∆ A) := by
    rw [← preimage_symmDiff, symmDiff_comm A B]
    simp only [measureReal_def,
      (hR_mp.iterate (q k)).measure_preimage (hBℛ.1.symmDiff hA).nullMeasurableSet]
  linarith

private noncomputable def skewRamp (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 0 (2 * (t : ℝ) - 1)

private lemma continuous_skewRamp : Continuous skewRamp :=
  continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private noncomputable def skewAngle (t : Set.Icc (0 : ℝ) 1) : UnitAddCircle :=
  (((1 - skewRamp t) * Real.sqrt 2 + skewRamp t * (2⁻¹ : ℝ) : ℝ) : UnitAddCircle)

private lemma continuous_skewAngle : Continuous skewAngle :=
  (AddCircle.continuous_mk' 1).comp
    (((continuous_const.sub continuous_skewRamp).mul continuous_const).add
      (continuous_skewRamp.mul continuous_const))

private lemma skewAngle_of_le_half {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ≤ 2⁻¹) :
    skewAngle t = sqrtTwoRotAngle := by
  have hramp : skewRamp t = 0 := max_eq_left (by linarith)
  simp [skewAngle, hramp, sqrtTwoRotAngle]

private lemma skewAngle_one :
    skewAngle ⟨1, zero_le_one, le_rfl⟩ = ((2⁻¹ : ℝ) : UnitAddCircle) := by
  have hramp : skewRamp (1 : Set.Icc (0 : ℝ) 1) = 1 := by
    change max (0 : ℝ) (2 * 1 - 1) = 1
    norm_num
  dsimp [skewAngle]
  rw [hramp]
  norm_num

private noncomputable def cylinderSkewHomeomorph :
    (Set.Icc (0 : ℝ) 1 × UnitAddCircle) ≃ₜ (Set.Icc (0 : ℝ) 1 × UnitAddCircle) where
  toFun p := (p.1, skewAngle p.1 + p.2)
  invFun p := (p.1, -skewAngle p.1 + p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_skewAngle.comp continuous_fst).add continuous_snd)
  continuous_invFun :=
    continuous_fst.prodMk ((continuous_skewAngle.comp continuous_fst).neg.add continuous_snd)

private def cylinderFiberIncl (t : Set.Icc (0 : ℝ) 1) :
    UnitAddCircle → Set.Icc (0 : ℝ) 1 × UnitAddCircle :=
  fun z ↦ (t, z)

private lemma continuous_cylinderFiberIncl (t : Set.Icc (0 : ℝ) 1) :
    Continuous (cylinderFiberIncl t) :=
  continuous_const.prodMk continuous_id

private noncomputable def cylinderFiberProbMeasure (t : Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) :=
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  ⟨(volume : Measure UnitAddCircle).map (cylinderFiberIncl t),
    (Measure.isProbabilityMeasure_map_iff
      (continuous_cylinderFiberIncl t).measurable.aemeasurable).mpr inferInstance⟩

private lemma cylinderFiberProbMeasure_singleton (t : Set.Icc (0 : ℝ) 1)
    (p : Set.Icc (0 : ℝ) 1 × UnitAddCircle) :
    (cylinderFiberProbMeasure t : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle)) {p} = 0 := by
  change ((volume : Measure UnitAddCircle).map (cylinderFiberIncl t)) {p} = 0
  rw [Measure.map_apply (continuous_cylinderFiberIncl t).measurable (measurableSet_singleton p)]
  exact measure_mono_null (fun z hz ↦ (Prod.ext_iff.mp hz).2) (volume_singleton_unitAddCircle p.2)

private lemma injective_cylinderFiberProbMeasure :
    Function.Injective cylinderFiberProbMeasure := by
  intro t₁ t₂ h
  by_contra hne
  have hmeas : MeasurableSet ({t₁} ×ˢ (Set.univ : Set UnitAddCircle)) :=
    (measurableSet_singleton t₁).prod MeasurableSet.univ
  have heval := congrArg
    (fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) ↦
      (μ : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle)) ({t₁} ×ˢ Set.univ)) h
  change ((volume : Measure UnitAddCircle).map (cylinderFiberIncl t₁)) ({t₁} ×ˢ Set.univ) =
    ((volume : Measure UnitAddCircle).map (cylinderFiberIncl t₂)) ({t₁} ×ˢ Set.univ) at heval
  rw [Measure.map_apply (continuous_cylinderFiberIncl t₁).measurable hmeas,
    Measure.map_apply (continuous_cylinderFiberIncl t₂).measurable hmeas] at heval
  have hpre₁ : cylinderFiberIncl t₁ ⁻¹' ({t₁} ×ˢ Set.univ) = Set.univ := by
    ext z
    simp [cylinderFiberIncl]
  have hpre₂ : cylinderFiberIncl t₂ ⁻¹' ({t₁} ×ˢ Set.univ) = ∅ := by
    ext z
    simp [cylinderFiberIncl, Ne.symm hne]
  rw [hpre₁, hpre₂, UnitAddCircle.measure_univ, measure_empty] at heval
  exact one_ne_zero heval

private lemma mem_ergodicCharacteristicMeasures_cylinderFiber {q : ℕ → ℕ}
    (hq : Tendsto (fun k ↦ q k • sqrtTwoRotAngle) atTop (𝓝 (0 : UnitAddCircle)))
    {t : Set.Icc (0 : ℝ) 1} (ht : (t : ℝ) ≤ 2⁻¹) :
    cylinderFiberProbMeasure t ∈
      ergodicCharacteristicMeasures (IsRigidAlong q) cylinderSkewHomeomorph := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    isProbabilityMeasure_volume_unitAddCircle
  have hsemi : cylinderFiberIncl t ∘ (sqrtTwoRotAngle + ·) =
      ⇑cylinderSkewHomeomorph ∘ cylinderFiberIncl t := by
    funext z
    ext
    · rfl
    · simp [cylinderFiberIncl, cylinderSkewHomeomorph, skewAngle_of_le_half ht]
  have hfac : IsMeasureFactor (sqrtTwoRotAngle + ·) (volume : Measure UnitAddCircle)
      cylinderSkewHomeomorph (cylinderFiberProbMeasure t : Measure _) :=
    isMeasureFactor_iff.mpr
      ⟨cylinderFiberIncl t, ⟨(continuous_cylinderFiberIncl t).measurable, rfl⟩,
        EventuallyEq.of_eq hsemi⟩
  have hT_erg : Ergodic cylinderSkewHomeomorph (cylinderFiberProbMeasure t : Measure _) :=
    hfac.ergodic ergodic_add_sqrtTwoRotAngle cylinderSkewHomeomorph.continuous.measurable
  have hrig : IsRigidAlong q cylinderSkewHomeomorph (cylinderFiberProbMeasure t : Measure _) :=
    (isRigidAlong_add_sqrtTwoRotAngle hq).of_isMeasureFactor hT_erg.toMeasurePreserving hfac
  exact mem_ergodicCharacteristicMeasures_iff.mpr ⟨mem_ergodicProbMeasures_iff.mpr hT_erg, hrig⟩

private lemma joiningDist_cylinderFiber_le_dist {t₁ t₂ : Set.Icc (0 : ℝ) 1}
    (ht₁ : (t₁ : ℝ) ≤ 2⁻¹) (ht₂ : (t₂ : ℝ) ≤ 2⁻¹) :
    joiningDist cylinderSkewHomeomorph
        (cylinderFiberProbMeasure t₁ : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))
        (cylinderFiberProbMeasure t₂ : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle)) ≤
      dist t₁ t₂ := by
  let lam : Measure UnitAddCircle := volume
  have : IsProbabilityMeasure lam := isProbabilityMeasure_volume_unitAddCircle
  let δ : UnitAddCircle →
      (Set.Icc (0 : ℝ) 1 × UnitAddCircle) × (Set.Icc (0 : ℝ) 1 × UnitAddCircle) :=
    fun z ↦ (cylinderFiberIncl t₁ z, cylinderFiberIncl t₂ z)
  have hδ_cont : Continuous δ :=
    (continuous_cylinderFiberIncl t₁).prodMk (continuous_cylinderFiberIncl t₂)
  let ρ := lam.map δ
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hδ_cont.measurable.aemeasurable).mpr inferInstance
  have hρ_fst : ρ.map Prod.fst = (cylinderFiberProbMeasure t₁ : Measure _) := by
    change (lam.map δ).map Prod.fst = lam.map (cylinderFiberIncl t₁)
    rw [Measure.map_map measurable_fst hδ_cont.measurable]
    rfl
  have hρ_snd : ρ.map Prod.snd = (cylinderFiberProbMeasure t₂ : Measure _) := by
    change (lam.map δ).map Prod.snd = lam.map (cylinderFiberIncl t₂)
    rw [Measure.map_map measurable_snd hδ_cont.measurable]
    rfl
  have hδ_semi : Prod.map ⇑cylinderSkewHomeomorph ⇑cylinderSkewHomeomorph ∘ δ =
      δ ∘ (sqrtTwoRotAngle + ·) := by
    funext z
    simp [δ, cylinderFiberIncl, cylinderSkewHomeomorph, skewAngle_of_le_half ht₁,
      skewAngle_of_le_half ht₂]
  have hρ_inv : ρ.map (Prod.map cylinderSkewHomeomorph cylinderSkewHomeomorph) = ρ := by
    change (lam.map δ).map (Prod.map cylinderSkewHomeomorph cylinderSkewHomeomorph) = lam.map δ
    rw [Measure.map_map
      (cylinderSkewHomeomorph.continuous.measurable.prodMap
        cylinderSkewHomeomorph.continuous.measurable) hδ_cont.measurable,
      hδ_semi, ← Measure.map_map hδ_cont.measurable (measurable_const_add sqrtTwoRotAngle),
      (measurePreserving_add_left lam sqrtTwoRotAngle).map_eq]
  have hρ_join : IsJoining cylinderSkewHomeomorph cylinderSkewHomeomorph
      (cylinderFiberProbMeasure t₁ : Measure _) (cylinderFiberProbMeasure t₂ : Measure _) ρ :=
    isJoining_iff.mpr ⟨hρ_prob, hρ_fst, hρ_snd, hρ_inv⟩
  refine (joiningDist_le_of_isJoining hρ_join).trans_eq ?_
  rw [integral_map hδ_cont.measurable.aemeasurable continuous_dist.aestronglyMeasurable]
  have hpt : ∀ z : UnitAddCircle, dist (δ z).1 (δ z).2 = dist t₁ t₂ := fun z ↦ by
    simp [δ, cylinderFiberIncl, Prod.dist_eq, dist_nonneg]
  simp_rw [hpt]
  simp [lam]

private lemma bool_not_iterate_odd {m : ℕ} (b : Bool) :
    Bool.not^[2 * m + 1] b = !b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, show 2 * m + 2 + 1 = (2 * m + 1) + 2 by omega,
      add_comm (2 * m + 1) 2, Function.iterate_add_apply, ih]
    cases b <;> rfl

private lemma exists_ergodic_not_mem_characteristicMeasures_cylinder {q : ℕ → ℕ}
    (hq_odd : ∀ k, ∃ m, q k = 2 * m + 1) :
    ∃ μ_out ∈ ergodicProbMeasures cylinderSkewHomeomorph,
      μ_out ∉ characteristicMeasures (IsRigidAlong q) cylinderSkewHomeomorph := by
  classical
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let h : UnitAddCircle := ((2⁻¹ : ℝ) : UnitAddCircle)
  have hh_ne : h ≠ 0 := by
    intro hh0
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := (2⁻¹ : ℝ))
      ⟨by norm_num, by norm_num⟩).mp hh0
    norm_num at this
  have hh_add : h + h = 0 := by
    change ((2⁻¹ : ℝ) : UnitAddCircle) + ((2⁻¹ : ℝ) : UnitAddCircle) = 0
    rw [← QuotientAddGroup.mk_add]
    norm_num [AddCircle.coe_period]
  let j : Bool → Set.Icc (0 : ℝ) 1 × UnitAddCircle :=
    fun b ↦ (t₁, if b then h else 0)
  have hj_meas : Measurable j := measurable_of_finite j
  let μ_out : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) :=
    ⟨uniformBoolMeasure.map j,
      (Measure.isProbabilityMeasure_map_iff hj_meas.aemeasurable).mpr inferInstance⟩
  have ht₁_angle : skewAngle t₁ = h := skewAngle_one
  have hj_semi : j ∘ Bool.not = ⇑cylinderSkewHomeomorph ∘ j := by
    funext b
    cases b
    · simp [j, cylinderSkewHomeomorph, ht₁_angle]
    · simp [j, cylinderSkewHomeomorph, ht₁_angle, hh_add]
  have hfac_fwd : IsMeasureFactor Bool.not uniformBoolMeasure cylinderSkewHomeomorph
      (μ_out : Measure _) :=
    isMeasureFactor_iff.mpr ⟨j, ⟨hj_meas, rfl⟩, EventuallyEq.of_eq hj_semi⟩
  have hμ_erg : μ_out ∈ ergodicProbMeasures cylinderSkewHomeomorph :=
    mem_ergodicProbMeasures_iff.mpr <|
      hfac_fwd.ergodic ergodic_not_uniformBoolMeasure cylinderSkewHomeomorph.continuous.measurable
  refine ⟨μ_out, hμ_erg, fun hmem ↦ ?_⟩
  let π_b : Set.Icc (0 : ℝ) 1 × UnitAddCircle → Bool :=
    Set.piecewise {(t₁, h)} (fun _ ↦ true) (fun _ ↦ false)
  have hπ_meas : Measurable π_b :=
    Measurable.piecewise (isClosed_singleton (x := (t₁, h))).measurableSet
      measurable_const measurable_const
  have hπ_j : π_b ∘ j = id := by
    funext b
    cases b
    · simp [π_b, Set.piecewise, j, hh_ne.symm]
    · simp [π_b, Set.piecewise, j]
  have hπ_mp : MeasurePreserving π_b (μ_out : Measure _) uniformBoolMeasure := by
    refine ⟨hπ_meas, ?_⟩
    change (uniformBoolMeasure.map j).map π_b = uniformBoolMeasure
    rw [Measure.map_map hπ_meas hj_meas, hπ_j, Measure.map_id]
  have hrange_compl_null : (μ_out : Measure _) (Set.range j)ᶜ = 0 := by
    have hmeas_compl : MeasurableSet (Set.range j)ᶜ :=
      (Set.finite_range j).isClosed.measurableSet.compl
    change (uniformBoolMeasure.map j) (Set.range j)ᶜ = 0
    rw [Measure.map_apply hj_meas hmeas_compl]
    have hpre : j ⁻¹' (Set.range j)ᶜ = ∅ := by
      ext b
      exact ⟨fun hb ↦ hb ⟨b, rfl⟩, False.elim⟩
    rw [hpre, measure_empty]
  have hπ_ae : π_b ∘ ⇑cylinderSkewHomeomorph =ᵐ[(μ_out : Measure _)] Bool.not ∘ π_b := by
    refine ae_iff.mpr (measure_mono_null ?_ hrange_compl_null)
    rintro p hp ⟨b, rfl⟩
    apply hp
    change π_b (cylinderSkewHomeomorph (j b)) = !(π_b (j b))
    have h1 := congrFun hj_semi b
    dsimp at h1
    rw [← h1, show π_b (j (!b)) = (π_b ∘ j) (!b) from rfl,
      show π_b (j b) = (π_b ∘ j) b from rfl, hπ_j]
    rfl
  have hfac_back : IsMeasureFactor cylinderSkewHomeomorph (μ_out : Measure _)
      Bool.not uniformBoolMeasure :=
    isMeasureFactor_iff.mpr ⟨π_b, hπ_mp, hπ_ae⟩
  have hrig_bool : IsRigidAlong q Bool.not uniformBoolMeasure :=
    (mem_characteristicMeasures_iff.mp hmem).2.of_isMeasureFactor
      measurePreserving_not_uniformBoolMeasure hfac_back
  have hlim := (isRigidAlong_iff.mp hrig_bool).2 {true} (measurableSet_singleton true)
  have hconst : ∀ k : ℕ,
      uniformBoolMeasure.real ((Bool.not^[q k] ⁻¹' ({true} : Set Bool)) ∆ {true}) = 1 := by
    intro k
    obtain ⟨m, hm⟩ := hq_odd k
    have huniv : (Bool.not^[q k] ⁻¹' ({true} : Set Bool)) ∆ {true} = Set.univ := by
      ext b
      rw [hm]
      simp only [mem_symmDiff, mem_preimage, bool_not_iterate_odd]
      cases b <;> simp
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) hlim
  norm_num at h10

private lemma exists_characteristicMeasure_not_ergodic_cylinder {q : ℕ → ℕ}
    {t₀ t₁ : Set.Icc (0 : ℝ) 1} (hne : t₀ ≠ t₁)
    (h₀ : cylinderFiberProbMeasure t₀ ∈
      ergodicCharacteristicMeasures (IsRigidAlong q) cylinderSkewHomeomorph)
    (h₁ : cylinderFiberProbMeasure t₁ ∈
      ergodicCharacteristicMeasures (IsRigidAlong q) cylinderSkewHomeomorph) :
    ∃ μ_mix ∈ characteristicMeasures (IsRigidAlong q) cylinderSkewHomeomorph,
      μ_mix ∉ ergodicProbMeasures cylinderSkewHomeomorph := by
  let μ₀ : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) := cylinderFiberProbMeasure t₀
  let μ₁ : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) := cylinderFiberProbMeasure t₁
  let raw : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) :=
    (2 : ℝ≥0∞)⁻¹ • μ₀ + (2 : ℝ≥0∞)⁻¹ • μ₁
  have hraw_prob : IsProbabilityMeasure raw := by
    refine ⟨?_⟩
    simp [raw, μ₀, μ₁, ENNReal.inv_two_add_inv_two]
  let μ_mix : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) := ⟨raw, hraw_prob⟩
  have h₀_rig := (mem_ergodicCharacteristicMeasures_iff.mp h₀).2
  have h₁_rig := (mem_ergodicCharacteristicMeasures_iff.mp h₁).2
  have h₀_mp := (isRigidAlong_iff.mp h₀_rig).1
  have h₁_mp := (isRigidAlong_iff.mp h₁_rig).1
  have hmix_mp : MeasurePreserving cylinderSkewHomeomorph raw raw := by
    refine ⟨cylinderSkewHomeomorph.continuous.measurable, ?_⟩
    dsimp [raw]
    rw [Measure.map_add _ _ cylinderSkewHomeomorph.continuous.measurable,
      Measure.map_smul _ cylinderSkewHomeomorph.continuous.measurable.aemeasurable,
      Measure.map_smul _ cylinderSkewHomeomorph.continuous.measurable.aemeasurable,
      h₀_mp.map_eq, h₁_mp.map_eq]
  have hmix_rig : IsRigidAlong q cylinderSkewHomeomorph raw := by
    refine isRigidAlong_iff.mpr ⟨hmix_mp, fun A hA ↦ ?_⟩
    have h0A := (isRigidAlong_iff.mp h₀_rig).2 A hA
    have h1A := (isRigidAlong_iff.mp h₁_rig).2 A hA
    have hcomb : Tendsto (fun k ↦ (2⁻¹ : ℝ) * μ₀.real ((cylinderSkewHomeomorph^[q k] ⁻¹' A) ∆ A) +
        (2⁻¹ : ℝ) * μ₁.real ((cylinderSkewHomeomorph^[q k] ⁻¹' A) ∆ A)) atTop (𝓝 0) := by
      have hadd := (h0A.const_mul (2⁻¹ : ℝ)).add (h1A.const_mul (2⁻¹ : ℝ))
      rwa [mul_zero, add_zero] at hadd
    refine hcomb.congr fun k ↦ ?_
    let S := (cylinderSkewHomeomorph^[q k] ⁻¹' A) ∆ A
    have hne₀ : (2 : ℝ≥0∞)⁻¹ * μ₀ S ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ₀ S)
    have hne₁ : (2 : ℝ≥0∞)⁻¹ * μ₁ S ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ₁ S)
    change (2⁻¹ : ℝ) * μ₀.real S + (2⁻¹ : ℝ) * μ₁.real S = raw.real S
    simp only [raw, measureReal_def, add_apply, smul_apply, smul_eq_mul,
      ENNReal.toReal_add hne₀ hne₁, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hmix_mem : μ_mix ∈
      characteristicMeasures (IsRigidAlong q) cylinderSkewHomeomorph :=
    mem_characteristicMeasures_iff.mpr ⟨mem_invariantProbMeasures_iff.mpr hmix_mp, hmix_rig⟩
  refine ⟨μ_mix, hmix_mem, fun herg_mem ↦ ?_⟩
  have herg := mem_ergodicProbMeasures_iff.mp herg_mem
  let E : Set (Set.Icc (0 : ℝ) 1 × UnitAddCircle) := {p | p.1 = t₀}
  have hE_meas : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_const
  have hE_inv : (cylinderSkewHomeomorph ⁻¹' E : Set _) =ᵐ[raw] E :=
    Eventually.of_forall fun p ↦ by simp [E, cylinderSkewHomeomorph]
  have hhalf_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  rcases herg.measure_self_or_compl_eq_zero hE_meas.nullMeasurableSet hE_inv with hE0 | hEc0
  · have hμ₀E : μ₀ E = 1 := by
      change ((volume : Measure UnitAddCircle).map (cylinderFiberIncl t₀)) E = 1
      rw [Measure.map_apply (continuous_cylinderFiberIncl t₀).measurable hE_meas]
      have hpre : cylinderFiberIncl t₀ ⁻¹' E = Set.univ := by ext z; simp [cylinderFiberIncl, E]
      rw [hpre, UnitAddCircle.measure_univ]
    have hpos : (2 : ℝ≥0∞)⁻¹ ≤ raw E := by
      simp [raw, hμ₀E]
    exact hhalf_ne (le_antisymm (hE0 ▸ hpos) bot_le)
  · have hμ₁Ec : μ₁ Eᶜ = 1 := by
      change ((volume : Measure UnitAddCircle).map (cylinderFiberIncl t₁)) Eᶜ = 1
      rw [Measure.map_apply (continuous_cylinderFiberIncl t₁).measurable hE_meas.compl]
      have hpre : cylinderFiberIncl t₁ ⁻¹' Eᶜ = Set.univ := by
        ext z
        simp [cylinderFiberIncl, E, Ne.symm hne]
      rw [hpre, UnitAddCircle.measure_univ]
    have hpos : (2 : ℝ≥0∞)⁻¹ ≤ raw Eᶜ := by
      simp [raw, hμ₁Ec]
    exact hhalf_ne (le_antisymm (hEc0 ▸ hpos) bot_le)

/-- **Joint intended-domain non-vacuity and strict separation witness on the cylinder
`Set.Icc (0 : ℝ) 1 × UnitAddCircle`.**
There exist a skew-rotation homeomorphism `T` of the compact metric manifold-with-boundary cylinder
`Set.Icc (0 : ℝ) 1 × UnitAddCircle`, a strictly increasing sequence `q : ℕ → ℕ` of positive
integers, a pairwise distinct sequence `μ_seq` and limit `μ_lim` of atomless `T`-ergodic
probability measures rigid along `q`, and generic points `x_seq` and `x_lim` such that:
- `μ_seq` converges non-stationarily to `μ_lim` in `joiningDist T`,
- `x_seq` converges non-stationarily to `x_lim` in `orbitBesicovitchDist T`,
- `ergodicCharacteristicMeasures (IsRigidAlong q) T` is a strict subset of `ergodicProbMeasures T`,
  and
- `ergodicCharacteristicMeasures (IsRigidAlong q) T` is a strict subset of
  `characteristicMeasures (IsRigidAlong q) T`. -/
theorem exists_intendedDomain_characteristicClass_closedness_witness :
    ∃ (T : (Set.Icc (0 : ℝ) 1 × UnitAddCircle) ≃ₜ (Set.Icc (0 : ℝ) 1 × UnitAddCircle))
      (q : ℕ → ℕ)
      (μ_seq : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))
      (μ_lim : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))
      (x_seq : ℕ → Set.Icc (0 : ℝ) 1 × UnitAddCircle)
      (x_lim : Set.Icc (0 : ℝ) 1 × UnitAddCircle),
      StrictMono q ∧
      (∀ k, 1 ≤ q k) ∧
      (∀ m, μ_seq m ∈ ergodicCharacteristicMeasures (IsRigidAlong q) T) ∧
      μ_lim ∈ ergodicCharacteristicMeasures (IsRigidAlong q) T ∧
      (∀ m x, (μ_seq m : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle)) {x} = 0) ∧
      (∀ x, (μ_lim : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle)) {x} = 0) ∧
      Function.Injective μ_seq ∧
      (∀ m, μ_seq m ≠ μ_lim) ∧
      (∀ m, 0 < joiningDist T
        (μ_seq m : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))
        (μ_lim : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))) ∧
      Tendsto (fun m ↦ joiningDist T
        (μ_seq m : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))
        (μ_lim : Measure (Set.Icc (0 : ℝ) 1 × UnitAddCircle))) atTop (𝓝 0) ∧
      (∀ m, x_seq m ∈ genericPoints T (μ_seq m)) ∧
      (∀ m, x_seq m ∈ genericCharacteristicPoints (IsRigidAlong q) T) ∧
      (∀ m, IsQuasiGenericPoint (fun k ↦ k + 1) T (x_seq m) (μ_seq m)) ∧
      x_lim ∈ genericPoints T μ_lim ∧
      x_lim ∈ genericCharacteristicPoints (IsRigidAlong q) T ∧
      IsQuasiGenericPoint (fun k ↦ k + 1) T x_lim μ_lim ∧
      (∀ m, 0 < orbitBesicovitchDist T (x_seq m) x_lim) ∧
      Tendsto (fun m ↦ orbitBesicovitchDist T (x_seq m) x_lim) atTop (𝓝 0) ∧
      (∃ μ_out ∈ ergodicProbMeasures T,
        μ_out ∉ characteristicMeasures (IsRigidAlong q) T) ∧
      (∃ μ_mix ∈ characteristicMeasures (IsRigidAlong q) T,
        μ_mix ∉ ergodicProbMeasures T) := by
  obtain ⟨q, hq_mono, hq_pos, hq_odd, hq_lim⟩ := exists_odd_rigidity_seq_sqrtTwoRotAngle
  let t_lim : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t_seq : ℕ → Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨1 / ((m : ℝ) + 2), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have ht_seq_le : ∀ m, (t_seq m : ℝ) ≤ 2⁻¹ := fun m ↦ by
    change 1 / ((m : ℝ) + 2) ≤ 2⁻¹
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by linarith)
  have ht_lim_le : (t_lim : ℝ) ≤ 2⁻¹ := by norm_num [t_lim]
  have ht_seq_inj : Function.Injective t_seq := by
    intro m₁ m₂ hm
    have hval : 1 / ((m₁ : ℝ) + 2) = 1 / ((m₂ : ℝ) + 2) := congrArg Subtype.val hm
    rw [one_div, one_div, inv_inj] at hval
    exact Nat.cast_injective (add_right_cancel hval)
  have ht_seq_ne_lim : ∀ m, t_seq m ≠ t_lim := fun m hm ↦ by
    have hval : (1 / ((m : ℝ) + 2) : ℝ) = 0 := congrArg Subtype.val hm
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  let μ_seq : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) :=
    fun m ↦ cylinderFiberProbMeasure (t_seq m)
  let μ_lim : ProbabilityMeasure (Set.Icc (0 : ℝ) 1 × UnitAddCircle) :=
    cylinderFiberProbMeasure t_lim
  have hμ_seq_mem : ∀ m,
      μ_seq m ∈ ergodicCharacteristicMeasures (IsRigidAlong q)
        cylinderSkewHomeomorph :=
    fun m ↦ mem_ergodicCharacteristicMeasures_cylinderFiber hq_lim (ht_seq_le m)
  have hμ_lim_mem :
      μ_lim ∈ ergodicCharacteristicMeasures (IsRigidAlong q)
        cylinderSkewHomeomorph :=
    mem_ergodicCharacteristicMeasures_cylinderFiber hq_lim ht_lim_le
  have hμ_seq_inj : Function.Injective μ_seq :=
    injective_cylinderFiberProbMeasure.comp ht_seq_inj
  have hμ_seq_ne_lim : ∀ m, μ_seq m ≠ μ_lim :=
    fun m hm ↦ ht_seq_ne_lim m (injective_cylinderFiberProbMeasure hm)
  have hμ_seq_inv : ∀ m, μ_seq m ∈ invariantProbMeasures cylinderSkewHomeomorph :=
    fun m ↦ ergodicProbMeasures_subset_invariantProbMeasures cylinderSkewHomeomorph
      (mem_ergodicCharacteristicMeasures_iff.mp (hμ_seq_mem m)).1
  have hμ_lim_inv : μ_lim ∈ invariantProbMeasures cylinderSkewHomeomorph :=
    ergodicProbMeasures_subset_invariantProbMeasures cylinderSkewHomeomorph
      (mem_ergodicCharacteristicMeasures_iff.mp hμ_lim_mem).1
  have hjoin_pos : ∀ m, 0 < joiningDist cylinderSkewHomeomorph
      (μ_seq m : Measure _) (μ_lim : Measure _) := fun m ↦ by
    refine lt_of_le_of_ne (joiningDist_nonneg _ _ _) (Ne.symm fun h0 ↦ hμ_seq_ne_lim m ?_)
    exact ProbabilityMeasure.toMeasure_injective
      ((joiningDist_eq_zero_iff (mem_invariantProbMeasures_iff.mp (hμ_seq_inv m))
        (mem_invariantProbMeasures_iff.mp hμ_lim_inv)).mp h0)
  have hjoin_conv : Tendsto (fun m ↦ joiningDist cylinderSkewHomeomorph
      (μ_seq m : Measure _) (μ_lim : Measure _)) atTop (𝓝 0) := by
    have hbound : ∀ m, joiningDist cylinderSkewHomeomorph
        (μ_seq m : Measure _) (μ_lim : Measure _) ≤ 1 / ((m : ℝ) + 2) := fun m ↦ by
      refine (joiningDist_cylinderFiber_le_dist (ht_seq_le m) ht_lim_le).trans_eq ?_
      change dist (1 / ((m : ℝ) + 2) : ℝ) 0 = 1 / ((m : ℝ) + 2)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h1_div : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have hshift := (tendsto_add_atTop_iff_nat 1
        (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))).mpr tendsto_one_div_add_atTop_nhds_zero_nat
      exact hshift.congr fun m ↦ by push_cast; ring
    exact squeeze_zero (fun m ↦ joiningDist_nonneg _ _ _) hbound h1_div
  obtain ⟨-, x_seq, x_lim, hx_seq, hx_lim, hdist_eq⟩ :=
    exists_seq_isGenericPoint_orbitBesicovitchDist_eq_joiningDist
      cylinderSkewHomeomorph.continuous
      (fun m ↦ (mem_ergodicCharacteristicMeasures_iff.mp (hμ_seq_mem m)).1)
      hμ_lim_inv hjoin_conv
  have hx_seq_char : ∀ m,
      x_seq m ∈ genericCharacteristicPoints (IsRigidAlong q)
        cylinderSkewHomeomorph := fun m ↦
    mem_genericCharacteristicPoints_iff.mpr
      ⟨μ_seq m, ergodicCharacteristicMeasures_subset_characteristicMeasures _ _ (hμ_seq_mem m),
        hx_seq m⟩
  have hx_lim_char :
      x_lim ∈ genericCharacteristicPoints (IsRigidAlong q)
        cylinderSkewHomeomorph :=
    mem_genericCharacteristicPoints_iff.mpr
      ⟨μ_lim, ergodicCharacteristicMeasures_subset_characteristicMeasures _ _ hμ_lim_mem,
        hx_lim⟩
  exact ⟨cylinderSkewHomeomorph, q, μ_seq, μ_lim, x_seq, x_lim, hq_mono, hq_pos, hμ_seq_mem,
    hμ_lim_mem, fun m ↦ cylinderFiberProbMeasure_singleton (t_seq m),
    cylinderFiberProbMeasure_singleton t_lim, hμ_seq_inj, hμ_seq_ne_lim, hjoin_pos, hjoin_conv,
    hx_seq, hx_seq_char,
    fun m ↦ isQuasiGenericPoint_add_one_iff.mpr (mem_genericPoints_iff.mp (hx_seq m)),
    hx_lim, hx_lim_char, isQuasiGenericPoint_add_one_iff.mpr (mem_genericPoints_iff.mp hx_lim),
    fun m ↦ (hdist_eq m).symm ▸ hjoin_pos m,
    hjoin_conv.congr fun m ↦ (hdist_eq m).symm,
    exists_ergodic_not_mem_characteristicMeasures_cylinder hq_odd,
    exists_characteristicMeasure_not_ergodic_cylinder (ht_seq_ne_lim 0) (hμ_seq_mem 0) hμ_lim_mem⟩

end IntendedDomainWitness

end Papers.arxiv_2510_26564

end
