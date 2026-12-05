module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Infinite topological
   entropy, positive mean dimension, and factors of subshifts", arXiv:2504.11040v1,
   https://arxiv.org/abs/2504.11040v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11040.MainTheorem
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Dynamics.TopologicalEntropy.Symbolic
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Section 3.1 Examples and Sharpness Counterexamples (`arXiv:2504.11040`, §1 Remarks & §3.1)

This module formalizes all sharpness examples and footnotes in Section 3.1 (referenced by Remarks
1.2, 1.3, and 1.4) of Lei Jin and Yixiao Qiao, *"Infinite topological entropy, positive mean
dimension, and factors of subshifts"* (`arXiv:2504.11040v1`):

1. **Disconnected alphabet (`main.tex:48, 98`)**:
   - `disconnectedAlphabet`: $[0, 1] \cup [2, 3] \subseteq \mathbb{R}$.
   - `exists_zeroDim_logTwo_factor_of_disconnectedAlphabet`: the full shift over
     $[0, 1] \cup [2, 3]$ factors onto the two-sided Bernoulli shift $(\mathrm{Bool}^\mathbb{Z},
     \sigma)$, which is zero-dimensional, has zero mean dimension, and has topological entropy
     $\log 2$.
2. **One-dimensional torus alphabet (`main.tex:51, 100–101`)**:
   - `torusShiftBlock`: $B = \{(s, s + 1/10) \in \mathbb{T}^2 : s \in \mathbb{T}\}$, where
     $\mathbb{T} = \mathrm{UnitAddCircle}$.
   - `torusShiftBlock_example`: $B$ is closed, path-connected, and disjoint from the diagonal of
     $\mathbb{T}^2$, yet $X_0 \cap X_1 \ne \emptyset$ and $(X, \sigma)$ has completely positive
     mean dimension and completely infinite topological entropy.
3. **Length-$3$ diagonal-like sets, $3$-point cyclic factors, and necessity (`main.tex:54, 104`)**:
   - `cubeDiag1`, `cubeDiag2`, `cubeDiag3`: $D_1, D_2, D_3 \subseteq [0, 1]^3$ with
     $D_1 \cap D_2 \cap D_3 = D$.
   - `exists_fin3_factor_of_disjoint_blockBaseSet_blockPhaseSet_one`: pairwise disjoint phases
     $X_0, X_1, X_2$ yield a nontrivial $3$-point cyclic factor `(Fin 3, (· + 1))` of zero entropy.
   - `exists_inter_cubeDiag_of_hasCompletelyInfiniteEntropy` (`main.tex:104` fn): if $(X, \sigma)$
     for path-connected closed $B \subseteq [0, 1]^3$ has completely infinite entropy (or
     completely positive mean dimension), then $B$ meets at least one of $D_1, D_2, D_3$.
4. **Length-$3$ counterexamples (`main.tex:106–108`)**:
   - `triangleBoundaryBlock` (`main.tex:106`): boundary of the triangle with vertices $(1,0,0)$,
     $(0,1,0)$, $(0,0,1)$ is disjoint from $D$, yet $X_0 \cap X_1 \cap X_2 \ne \emptyset$ and
     $(X, \sigma)$ has completely positive mean dimension and completely infinite entropy.
   - `unitSegmentBlock` (`main.tex:106` fn): $\{(l, 1 - l, 0) : l \in [0, 1]\}$ has all pairwise
     intersections $X_i \cap X_j \ne \emptyset$ ($i \ne j$), triple intersection
     $X_0 \cap X_1 \cap X_2 = \emptyset$, and still completely positive mean dimension and
     completely infinite entropy.
   - `halfSegmentBlock` (`main.tex:108`): $\{(l, \frac{1}{2}(1 - l), 0) : l \in [0, 1]\}$ meets
     all three $D_1, D_2, D_3$, yet $X_0, X_1, X_2$ are pairwise disjoint and $(X, \sigma)$ fails
     both completely infinite entropy and completely positive mean dimension.
-/

public section

open Dynamics Filter Function Set Topology
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2504_11040

universe u

/-! ### 1. Disconnected alphabet $[0, 1] \cup [2, 3]$ (`main.tex:48, 98`) -/

/-- The non-path-connected compact alphabet $[0, 1] \cup [2, 3] \subseteq \mathbb{R}$
(`main.tex:98`). -/
def disconnectedAlphabet : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3

/-- Definitional formula for `disconnectedAlphabet`. -/
theorem disconnectedAlphabet_def :
    disconnectedAlphabet = Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3 := by rfl

/-- `disconnectedAlphabet` is closed in $\mathbb{R}$. -/
theorem isClosed_disconnectedAlphabet : IsClosed disconnectedAlphabet :=
  isClosed_Icc.union isClosed_Icc

/-- `disconnectedAlphabet` is compact in $\mathbb{R}$. -/
theorem isCompact_disconnectedAlphabet : IsCompact disconnectedAlphabet :=
  isCompact_Icc.union isCompact_Icc

/-- `disconnectedAlphabet` is not path-connected (`main.tex:98`). -/
theorem not_isPathConnected_disconnectedAlphabet : ¬ IsPathConnected disconnectedAlphabet := by
  intro hpc
  have hsub : disconnectedAlphabet ⊆ Set.Iio (3 / 2 : ℝ) ∪ Set.Ioi (3 / 2 : ℝ) := by
    rintro x (⟨_, hx1⟩ | ⟨hx2, _⟩)
    · exact Or.inl (show x < 3 / 2 by linarith)
    · exact Or.inr (show 3 / 2 < x by linarith)
  have hdisj : Disjoint (Set.Iio (3 / 2 : ℝ)) (Set.Ioi (3 / 2 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  rcases hpc.isConnected.isPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hsub with
    hleft | hright
  · have h2 : (2 : ℝ) ∈ Set.Iio (3 / 2 : ℝ) :=
      hleft (Or.inr ⟨le_rfl, by norm_num⟩)
    norm_num at h2
  · have h0 : (0 : ℝ) ∈ Set.Ioi (3 / 2 : ℝ) :=
      hright (Or.inl ⟨le_rfl, zero_le_one⟩)
    norm_num at h0

/-- The Cantor space $\mathrm{Bool}^\mathbb{Z}$ is zero-dimensional (`main.tex:98`). -/
theorem zeroDimensionalSpace_int_to_bool : ZeroDimensionalSpace (ℤ → Bool) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  rw [Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    rw [mem_nhds_iff] at hU
    obtain ⟨V, hVU, hVo, hxV⟩ := hU
    obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp hVo x hxV
    let C : Set (ℤ → Bool) := ⋂ i ∈ s, (fun y : ℤ → Bool ↦ y i) ⁻¹' {x i}
    refine ⟨C, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact isClosed_biInter fun i _ ↦ (isClosed_discrete {x i}).preimage (continuous_apply i)
    · exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {x i}).preimage (continuous_apply i)
    · simp [C]
    · intro y hy
      refine hVU (hsub fun i hi ↦ ?_)
      have hyi : y i = x i := by
        simpa [C] using Set.mem_iInter₂.mp hy i (Finset.mem_coe.mp hi)
      rw [hyi]
      exact (hu i hi).2
  · rintro ⟨C, ⟨hCclop, hxC⟩, hCU⟩
    exact Filter.mem_of_superset (hCclop.isOpen.mem_nhds hxC) hCU

/-- The Lebesgue covering dimension of $\mathrm{Bool}^\mathbb{Z}$ is $0$ (`main.tex:98`). -/
theorem coveringDim_int_to_bool : coveringDim (ℤ → Bool) = 0 := by
  have : ZeroDimensionalSpace (ℤ → Bool) := zeroDimensionalSpace_int_to_bool
  exact coveringDim_eq_zero_of_zeroDimensionalSpace (ℤ → Bool)

/-- The Gromov mean dimension of the two-sided Bernoulli shift $(\mathrm{Bool}^\mathbb{Z}, \sigma)$
is $0$ (`main.tex:98`). -/
theorem meanDim_twoSidedShift_bool : meanDim ⇑(twoSidedShift Bool) = 0 :=
  meanDim_eq_zero_of_coveringDim_lt_top (by rw [coveringDim_int_to_bool]; decide)

/-- The AKM topological entropy of $(\mathrm{Bool}^\mathbb{Z}, \sigma)$ is $\log 2$
(`main.tex:98`). -/
theorem akmEntropy_twoSidedShift_bool :
    akmEntropy ⇑(twoSidedShift Bool) Set.univ = ENNReal.log 2 := by
  let uB : UniformSpace Bool := ⊥
  have hdu : @DiscreteUniformity Bool uB := ⟨rfl⟩
  let uPi : UniformSpace (ℤ → Bool) := @Pi.uniformSpace ℤ (fun _ ↦ Bool) fun _ ↦ uB
  rw [@akmEntropy_eq_coverEntropy (ℤ → Bool) uPi ⇑(twoSidedShift Bool) Set.univ
    isCompact_univ (mapsTo_univ _ Set.univ)]
  have hcov := @coverEntropy_twoSidedShift_univ Bool _ uB hdu
  simpa [Fintype.card_bool] using hcov

/-- **Section 3.1 disconnected-alphabet example (`main.tex:48, 98`)**:
The full shift over $[0, 1] \cup [2, 3]$ admits the two-sided Bernoulli shift
$(\mathrm{Bool}^\mathbb{Z}, \sigma)$ as a nontrivial compact metrizable factor that is
zero-dimensional, has zero mean dimension, and has topological entropy $\log 2 < \infty$. In
particular, the full shift over $[0, 1] \cup [2, 3]$ has neither completely infinite topological
entropy nor completely positive mean dimension. -/
theorem exists_zeroDim_logTwo_factor_of_disconnectedAlphabet :
    IsTopologicalFactor ⇑(twoSidedShift Bool) ⇑(twoSidedShift disconnectedAlphabet) ∧
      ZeroDimensionalSpace (ℤ → Bool) ∧
      coveringDim (ℤ → Bool) = 0 ∧
      meanDim ⇑(twoSidedShift Bool) = 0 ∧
      akmEntropy ⇑(twoSidedShift Bool) Set.univ = ENNReal.log 2 ∧
      ¬ HasCompletelyInfiniteEntropy ⇑(twoSidedShift disconnectedAlphabet) ∧
      ¬ HasCompletelyPositiveMeanDim ⇑(twoSidedShift disconnectedAlphabet) := by
  classical
  let ind : disconnectedAlphabet → Bool := fun a ↦ decide ((3 / 2 : ℝ) < a.1)
  have hind_cont : Continuous ind := by
    rw [continuous_iff_isClosed]
    intro s _
    have hpre_f : ind ⁻¹' {false} = Subtype.val ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ind, decide_eq_false_iff_not, not_lt]
      rcases a.2 with h1 | h2
      · exact ⟨fun _ ↦ h1, fun _ ↦ by linarith [h1.2]⟩
      · exact ⟨fun h ↦ False.elim (by linarith [h2.1]),
          fun h ↦ False.elim (by linarith [h2.1, h.2])⟩
    have hpre_t : ind ⁻¹' {true} = Subtype.val ⁻¹' Set.Icc (2 : ℝ) 3 := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ind, decide_eq_true_eq]
      rcases a.2 with h1 | h2
      · exact ⟨fun h ↦ False.elim (by linarith [h1.2]),
          fun h ↦ False.elim (by linarith [h1.2, h.1])⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ by linarith [h2.1]⟩
    have hsplit : ind ⁻¹' s =
        (if false ∈ s then ind ⁻¹' {false} else ∅) ∪ (if true ∈ s then ind ⁻¹' {true} else ∅) := by
      ext a; cases h : ind a <;> simp [h]
    rw [hsplit, hpre_f, hpre_t]
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact isClosed_Icc.preimage continuous_subtype_val
      · exact isClosed_empty
    · split_ifs
      · exact isClosed_Icc.preimage continuous_subtype_val
      · exact isClosed_empty
  let a0 : disconnectedAlphabet := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩
  let a2 : disconnectedAlphabet := ⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩
  have hind_a0 : ind a0 = false := by
    simp only [ind, a0, decide_eq_false_iff_not, not_lt]; norm_num
  have hind_a2 : ind a2 = true := by
    simp only [ind, a2, decide_eq_true_eq]; norm_num
  let π : (ℤ → disconnectedAlphabet) → (ℤ → Bool) := fun x i ↦ ind (x i)
  have hπ : IsTopologicalSemiconj π ⇑(twoSidedShift disconnectedAlphabet)
      ⇑(twoSidedShift Bool) := by
    rw [isTopologicalSemiconj_iff]
    refine ⟨continuous_pi fun i ↦ hind_cont.comp (continuous_apply i), ?_, fun _ ↦ rfl⟩
    intro y
    refine ⟨fun i ↦ if y i then a2 else a0, funext fun i ↦ ?_⟩
    cases hy : y i <;> simp [π, hy, hind_a0, hind_a2]
  have : TopologicalSpace.MetrizableSpace (ℤ → Bool) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (ℤ → Bool)
  have hlog_ne_top : ENNReal.log (2 : ℝ≥0∞) ≠ ⊤ := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.log_ofReal_of_pos zero_lt_two]
    exact EReal.coe_ne_top _
  refine ⟨⟨π, hπ⟩, zeroDimensionalSpace_int_to_bool, coveringDim_int_to_bool,
    meanDim_twoSidedShift_bool, akmEntropy_twoSidedShift_bool, ?_, ?_⟩
  · intro hent
    have htop := hent.akmEntropy_eq_top (twoSidedShift Bool).continuous hπ
    rw [akmEntropy_twoSidedShift_bool] at htop
    exact hlog_ne_top htop
  · intro hmdim
    have hpos := hmdim.meanDim_pos (twoSidedShift Bool).continuous hπ
    rw [meanDim_twoSidedShift_bool] at hpos
    exact lt_irrefl 0 hpos

/-! ### 2. One-dimensional torus example (`main.tex:51, 100–101`) -/

/-- The shifted diagonal block $B = \{(s, s + 0.1) \in \mathbb{T}^2 : s \in \mathbb{T}\}$ on the
one-dimensional torus $\mathbb{T} = \mathrm{UnitAddCircle}$ (`main.tex:101`). -/
def torusShiftBlock : Set (Fin 2 → UnitAddCircle) :=
  {v : Fin 2 → UnitAddCircle | v 1 = v 0 + ((1 / 10 : ℝ) : UnitAddCircle)}

/-- Definitional formula for `torusShiftBlock`. -/
theorem torusShiftBlock_def :
    torusShiftBlock = {v : Fin 2 → UnitAddCircle | v 1 = v 0 + ((1 / 10 : ℝ) : UnitAddCircle)} := by
  rfl

/-- Membership characterization for `torusShiftBlock`. -/
@[simp, grind =]
theorem mem_torusShiftBlock_iff {v : Fin 2 → UnitAddCircle} :
    v ∈ torusShiftBlock ↔ v 1 = v 0 + ((1 / 10 : ℝ) : UnitAddCircle) := by rfl

/-- `torusShiftBlock` is closed in $\mathbb{T}^2$ (`main.tex:101`). -/
theorem isClosed_torusShiftBlock : IsClosed torusShiftBlock :=
  isClosed_eq (continuous_apply 1) ((continuous_apply 0).add continuous_const)

/-- `torusShiftBlock` is path-connected in $\mathbb{T}^2$ (`main.tex:101`). -/
theorem isPathConnected_torusShiftBlock : IsPathConnected torusShiftBlock := by
  let f : ℝ → (Fin 2 → UnitAddCircle) :=
    fun s ↦ ![((s : ℝ) : UnitAddCircle), ((s + 1 / 10 : ℝ) : UnitAddCircle)]
  have hf_cont : Continuous f := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j
    · exact QuotientAddGroup.continuous_mk
    · exact QuotientAddGroup.continuous_mk.comp (continuous_id.add continuous_const)
  have hrange : torusShiftBlock = f '' Set.univ := by
    ext v
    simp only [mem_torusShiftBlock_iff, Set.image_univ, Set.mem_range]
    constructor
    · intro hv
      obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (v 0)
      refine ⟨s, ?_⟩
      ext j
      fin_cases j
      · exact hs
      · change ((s + 1 / 10 : ℝ) : UnitAddCircle) = v 1
        rw [hv, ← hs]
        exact QuotientAddGroup.mk_add _ s (1 / 10 : ℝ)
    · rintro ⟨s, rfl⟩
      exact QuotientAddGroup.mk_add _ s (1 / 10 : ℝ)
  rw [hrange]
  exact isPathConnected_univ.image' hf_cont.continuousOn

/-- `torusShiftBlock` is disjoint from the diagonal of $\mathbb{T}^2$ (`main.tex:101`). -/
theorem disjoint_torusShiftBlock_blockDiagonal :
    Disjoint torusShiftBlock (blockDiagonal UnitAddCircle 2) := by
  rw [Set.disjoint_left]
  intro v hvB hvD
  have h01 : v 0 = v 1 := mem_blockDiagonal_two_iff.mp hvD
  have hadd : v 0 + ((1 / 10 : ℝ) : UnitAddCircle) = v 0 + 0 := by
    rw [← mem_torusShiftBlock_iff.mp hvB, h01, add_zero]
  have hzero : ((1 / 10 : ℝ) : UnitAddCircle) = 0 := add_left_cancel hadd
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
  rcases hzero with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h10 : ((10 * k : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
  have h10Z : (10 * k : ℤ) = 1 := by exact_mod_cast h10
  omega

/-- The orbit $(0.1 i \bmod 1)_{i \in \mathbb{Z}}$ lies in $X_0 \cap X_1$ for `torusShiftBlock`
(`main.tex:101`). -/
theorem nonempty_inter_phase_torusShiftBlock :
    (blockBaseSet 2 torusShiftBlock ∩ blockPhaseSet 2 torusShiftBlock 1).Nonempty := by
  let x : ℤ → UnitAddCircle := fun i ↦ (((i : ℝ) * (1 / 10 : ℝ)) : UnitAddCircle)
  have hmem : ∀ r : ℤ, x ∈ blockPhaseSet 2 torusShiftBlock r := fun r ↦
    mem_blockPhaseSet_iff.mpr fun k ↦ by
      rw [mem_torusShiftBlock_iff]
      simp only [extractBlock_apply, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero,
        Nat.cast_ofNat, x]
      have hreal :
          (((k * 2 + 1 - r : ℤ) : ℝ) * (1 / 10 : ℝ)) =
            (((k * 2 + 0 - r : ℤ) : ℝ) * (1 / 10 : ℝ)) + (1 / 10 : ℝ) := by
        push_cast; ring
      rw [hreal]
      exact QuotientAddGroup.mk_add _ _ _
  exact ⟨x, blockBaseSet_def 2 torusShiftBlock ▸ hmem 0, hmem 1⟩

/-- **Section 3.1 torus example (`main.tex:51, 100–101`)**:
Over the one-dimensional torus $\mathbb{T} = \mathrm{UnitAddCircle}$, `torusShiftBlock` is a
path-connected closed subset of $\mathbb{T}^2$ disjoint from the diagonal, yet its block subshift
$(X, \sigma)$ has both completely positive mean dimension and completely infinite topological
entropy. -/
theorem torusShiftBlock_example :
    IsClosed torusShiftBlock ∧
      IsPathConnected torusShiftBlock ∧
      Disjoint torusShiftBlock (blockDiagonal UnitAddCircle 2) ∧
      HasCompletelyPositiveMeanDim (blockSubshift 2 torusShiftBlock) ∧
      HasCompletelyInfiniteEntropy (blockSubshift 2 torusShiftBlock) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hinter : (⋂ r : Fin 2, blockPhaseSet 2 torusShiftBlock (r.1 : ℤ)).Nonempty := by
    rcases nonempty_inter_phase_torusShiftBlock with ⟨x, hx0, hx1⟩
    refine ⟨x, Set.mem_iInter.mpr fun r ↦ ?_⟩
    fin_cases r
    · exact blockBaseSet_def 2 torusShiftBlock ▸ hx0
    · exact hx1
  exact ⟨isClosed_torusShiftBlock, isPathConnected_torusShiftBlock,
    disjoint_torusShiftBlock_blockDiagonal,
    hasCompletelyPositiveMeanDim_of_iInter_blockPhaseSet_nonempty (by decide : 0 < 2)
      isClosed_torusShiftBlock isPathConnected_torusShiftBlock hinter,
    hasCompletelyInfiniteEntropy_of_iInter_blockPhaseSet_nonempty (by decide : 0 < 2)
      isClosed_torusShiftBlock isPathConnected_torusShiftBlock hinter⟩

/-! ### 3. Length-$3$ diagonal-like sets, $3$-point cyclic factor, and necessity (`main.tex:104`) -/

/-- The diagonal-like closed set $D_1 = \{(c_1, c_2, c_3) \in [0, 1]^3 : c_2 = c_3\}$
(`main.tex:104`). -/
def cubeDiag1 : Set (Fin 3 → unitInterval) :=
  {v : Fin 3 → unitInterval | v 1 = v 2}

/-- The diagonal-like closed set $D_2 = \{(c_1, c_2, c_3) \in [0, 1]^3 : c_3 = c_1\}$
(`main.tex:104`). -/
def cubeDiag2 : Set (Fin 3 → unitInterval) :=
  {v : Fin 3 → unitInterval | v 2 = v 0}

/-- The diagonal-like closed set $D_3 = \{(c_1, c_2, c_3) \in [0, 1]^3 : c_1 = c_2\}$
(`main.tex:104`). -/
def cubeDiag3 : Set (Fin 3 → unitInterval) :=
  {v : Fin 3 → unitInterval | v 0 = v 1}

/-- Membership in `cubeDiag1`. -/
@[simp, grind =]
theorem mem_cubeDiag1_iff {v : Fin 3 → unitInterval} : v ∈ cubeDiag1 ↔ v 1 = v 2 := by rfl

/-- Membership in `cubeDiag2`. -/
@[simp, grind =]
theorem mem_cubeDiag2_iff {v : Fin 3 → unitInterval} : v ∈ cubeDiag2 ↔ v 2 = v 0 := by rfl

/-- Membership in `cubeDiag3`. -/
@[simp, grind =]
theorem mem_cubeDiag3_iff {v : Fin 3 → unitInterval} : v ∈ cubeDiag3 ↔ v 0 = v 1 := by rfl

/-- $D_1 \cap D_2 \cap D_3 = D$, the main diagonal of $[0, 1]^3$ (`main.tex:104`). -/
theorem cubeDiag_inter_eq_blockDiagonal :
    cubeDiag1 ∩ cubeDiag2 ∩ cubeDiag3 = blockDiagonal unitInterval 3 := by
  ext v
  simp only [Set.mem_inter_iff, mem_cubeDiag1_iff, mem_cubeDiag2_iff, mem_cubeDiag3_iff,
    mem_blockDiagonal_iff]
  constructor
  · rintro ⟨⟨h12, h20⟩, h01⟩
    refine ⟨v 0, funext fun j ↦ ?_⟩
    fin_cases j
    · rfl
    · exact h01.symm
    · exact h20
  · rintro ⟨a, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

private lemma twoSidedShift_mem_blockPhaseSet_three_zero {K : Type u} [TopologicalSpace K]
    (B : Set (Fin 3 → K)) (x : ℤ → K) :
    twoSidedShift K x ∈ blockBaseSet 3 B ↔ x ∈ blockPhaseSet 3 B 2 := by
  rw [blockBaseSet_def, twoSidedShift_mem_blockPhaseSet_iff]
  have h : blockPhaseSet 3 B (0 - 1) = blockPhaseSet 3 B 2 := by
    simpa using (blockPhaseSet_add_mul 3 B (-1) 1).symm
  rw [h]

private lemma twoSidedShift_mem_blockPhaseSet_three_one {K : Type u} [TopologicalSpace K]
    (B : Set (Fin 3 → K)) (x : ℤ → K) :
    twoSidedShift K x ∈ blockPhaseSet 3 B 1 ↔ x ∈ blockBaseSet 3 B := by
  rw [twoSidedShift_mem_blockPhaseSet_iff, sub_self, blockBaseSet_def]

private lemma twoSidedShift_mem_blockPhaseSet_three_two {K : Type u} [TopologicalSpace K]
    (B : Set (Fin 3 → K)) (x : ℤ → K) :
    twoSidedShift K x ∈ blockPhaseSet 3 B 2 ↔ x ∈ blockPhaseSet 3 B 1 := by
  rw [twoSidedShift_mem_blockPhaseSet_iff]
  norm_num

/-- For $q = 3$, disjointness of $X_0$ and $X_1$ automatically implies pairwise disjointness of
$X_0, X_1, X_2$ by $\sigma$-equivariance. -/
theorem pairwise_disjoint_blockPhaseSet_three_of_disjoint_zero_one {K : Type u}
    [TopologicalSpace K] {B : Set (Fin 3 → K)}
    (h01 : Disjoint (blockBaseSet 3 B) (blockPhaseSet 3 B 1)) :
    Disjoint (blockPhaseSet 3 B 1) (blockPhaseSet 3 B 2) ∧
      Disjoint (blockPhaseSet 3 B 2) (blockBaseSet 3 B) := by
  refine ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_, Set.disjoint_left.mpr fun x hx2 hx0 ↦ ?_⟩
  · have hy0 : (twoSidedShift K).symm x ∈ blockBaseSet 3 B := by
      rw [← twoSidedShift_mem_blockPhaseSet_three_one, Homeomorph.apply_symm_apply]
      exact hx1
    have hy1 : (twoSidedShift K).symm x ∈ blockPhaseSet 3 B 1 := by
      rw [← twoSidedShift_mem_blockPhaseSet_three_two, Homeomorph.apply_symm_apply]
      exact hx2
    exact Set.disjoint_left.mp h01 hy0 hy1
  · have hy0 : twoSidedShift K x ∈ blockBaseSet 3 B :=
      (twoSidedShift_mem_blockPhaseSet_three_zero B x).mpr hx2
    have hy1 : twoSidedShift K x ∈ blockPhaseSet 3 B 1 :=
      (twoSidedShift_mem_blockPhaseSet_three_one B x).mpr hx0
    exact Set.disjoint_left.mp h01 hy0 hy1

/-- Whenever $B \subseteq K^3$ is closed and nonempty and $X_0 \cap X_1 = \emptyset$, the subshift
$(X, \sigma)$ admits the nontrivial $3$-point cyclic shift `(Fin 3, (· + 1))` as a topological
factor (`main.tex:104, 108`). -/
theorem exists_fin3_factor_of_disjoint_blockBaseSet_blockPhaseSet_one {K : Type u}
    [TopologicalSpace K] {B : Set (Fin 3 → K)}
    (hB_closed : IsClosed B) (hB_ne : B.Nonempty)
    (h01 : Disjoint (blockBaseSet 3 B) (blockPhaseSet 3 B 1)) :
    ∃ π : blockSubshiftSet 3 B → Fin 3,
      IsTopologicalSemiconj π (blockSubshift 3 B) (fun r : Fin 3 ↦ r + 1) := by
  classical
  obtain ⟨h12, h20⟩ := pairwise_disjoint_blockPhaseSet_three_of_disjoint_zero_one h01
  let π : blockSubshiftSet 3 B → Fin 3 := fun x ↦
    if x.1 ∈ blockBaseSet 3 B then 0 else if x.1 ∈ blockPhaseSet 3 B 1 then 1 else 2
  have hx_mem : ∀ x : blockSubshiftSet 3 B,
      x.1 ∈ blockBaseSet 3 B ∨ x.1 ∈ blockPhaseSet 3 B 1 ∨ x.1 ∈ blockPhaseSet 3 B 2 := fun x ↦ by
    have h := (Set.ext_iff.mp (blockSubshiftSet_three_eq_union B) x.1).mp x.2
    rcases h with (h0 | h1) | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hpre0 : π ⁻¹' {0} = blockPhaseInSubshift 3 B 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_blockPhaseInSubshift_iff, π]
    rw [← blockBaseSet_def]
    by_cases hx0 : x.1 ∈ blockBaseSet 3 B
    · simp [hx0]
    · by_cases hx1 : x.1 ∈ blockPhaseSet 3 B 1 <;> simp [hx0, hx1]
  have hpre1 : π ⁻¹' {1} = blockPhaseInSubshift 3 B 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_blockPhaseInSubshift_iff, π]
    by_cases hx0 : x.1 ∈ blockBaseSet 3 B
    · simp only [hx0, ↓reduceIte, Fin.zero_ne_one, false_iff]
      exact Set.disjoint_left.mp h01 hx0
    · by_cases hx1 : x.1 ∈ blockPhaseSet 3 B 1 <;> simp [hx0, hx1]
  have hpre2 : π ⁻¹' {2} = blockPhaseInSubshift 3 B 2 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_blockPhaseInSubshift_iff, π]
    by_cases hx0 : x.1 ∈ blockBaseSet 3 B
    · simp only [hx0, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, false_iff]
      exact Set.disjoint_right.mp h20 hx0
    · by_cases hx1 : x.1 ∈ blockPhaseSet 3 B 1
      · simp only [hx0, hx1, ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide, false_iff]
        exact Set.disjoint_left.mp h12 hx1
      · simp only [hx0, hx1, ↓reduceIte, true_iff]
        exact ((hx_mem x).resolve_left hx0).resolve_left hx1
  have hcont : Continuous π := by
    rw [continuous_iff_isClosed]
    intro s _
    have hsplit : π ⁻¹' s =
        (if (0 : Fin 3) ∈ s then π ⁻¹' {0} else ∅) ∪
          ((if (1 : Fin 3) ∈ s then π ⁻¹' {1} else ∅) ∪
            (if (2 : Fin 3) ∈ s then π ⁻¹' {2} else ∅)) := by
      ext x
      have hcases : π x = 0 ∨ π x = 1 ∨ π x = 2 := by
        generalize π x = r
        fin_cases r <;> simp
      rcases hcases with h | h | h <;> simp [h]
    rw [hsplit, hpre0, hpre1, hpre2]
    refine IsClosed.union ?_ (IsClosed.union ?_ ?_)
    · split_ifs
      · exact (isClosedInvariant_blockPhaseInSubshift hB_closed 0).1
      · exact isClosed_empty
    · split_ifs
      · exact (isClosedInvariant_blockPhaseInSubshift hB_closed 1).1
      · exact isClosed_empty
    · split_ifs
      · exact (isClosedInvariant_blockPhaseInSubshift hB_closed 2).1
      · exact isClosed_empty
  have hsurj : Surjective π := fun r ↦ by
    fin_cases r
    · obtain ⟨x0, hx0⟩ := nonempty_blockBaseSet (by decide : 0 < 3) hB_ne
      refine ⟨⟨x0, blockBaseSet_subset_blockSubshiftSet 3 B hx0⟩, ?_⟩
      change (if x0 ∈ blockBaseSet 3 B then (0 : Fin 3) else _) = 0
      simp [hx0]
    · obtain ⟨x1, hx1⟩ := nonempty_blockPhaseSet (by decide : 0 < 3) hB_ne 1
      have hx1_not0 : x1 ∉ blockBaseSet 3 B := Set.disjoint_right.mp h01 hx1
      refine ⟨⟨x1, blockPhaseSet_subset_blockSubshiftSet 3 B 1 hx1⟩, ?_⟩
      change (if x1 ∈ blockBaseSet 3 B then (0 : Fin 3)
        else if x1 ∈ blockPhaseSet 3 B 1 then 1 else 2) = 1
      simp [hx1_not0, hx1]
    · obtain ⟨x2, hx2⟩ := nonempty_blockPhaseSet (by decide : 0 < 3) hB_ne 2
      have hx2_not0 : x2 ∉ blockBaseSet 3 B := Set.disjoint_left.mp h20 hx2
      have hx2_not1 : x2 ∉ blockPhaseSet 3 B 1 := Set.disjoint_right.mp h12 hx2
      refine ⟨⟨x2, blockPhaseSet_subset_blockSubshiftSet 3 B 2 hx2⟩, ?_⟩
      change (if x2 ∈ blockBaseSet 3 B then (0 : Fin 3)
        else if x2 ∈ blockPhaseSet 3 B 1 then 1 else 2) = 2
      simp [hx2_not0, hx2_not1]
  have hsemi : Semiconj π (blockSubshift 3 B) (fun r : Fin 3 ↦ r + 1) := fun x ↦ by
    change (if (blockSubshift 3 B x).1 ∈ blockBaseSet 3 B then (0 : Fin 3)
        else if (blockSubshift 3 B x).1 ∈ blockPhaseSet 3 B 1 then 1 else 2) =
      (if x.1 ∈ blockBaseSet 3 B then (0 : Fin 3)
        else if x.1 ∈ blockPhaseSet 3 B 1 then 1 else 2) + 1
    by_cases hx0 : x.1 ∈ blockBaseSet 3 B
    · have hsx1 : (blockSubshift 3 B x).1 ∈ blockPhaseSet 3 B 1 := by
        rw [blockSubshift_coe, twoSidedShift_mem_blockPhaseSet_three_one]; exact hx0
      have hsx0 : (blockSubshift 3 B x).1 ∉ blockBaseSet 3 B := Set.disjoint_right.mp h01 hsx1
      simp only [hx0, hsx0, hsx1, ↓reduceIte]
      decide
    · by_cases hx1 : x.1 ∈ blockPhaseSet 3 B 1
      · have hsx2 : (blockSubshift 3 B x).1 ∈ blockPhaseSet 3 B 2 := by
          rw [blockSubshift_coe, twoSidedShift_mem_blockPhaseSet_three_two]; exact hx1
        have hsx0 : (blockSubshift 3 B x).1 ∉ blockBaseSet 3 B := Set.disjoint_left.mp h20 hsx2
        have hsx1 : (blockSubshift 3 B x).1 ∉ blockPhaseSet 3 B 1 := Set.disjoint_right.mp h12 hsx2
        simp only [hx0, hx1, hsx0, hsx1, ↓reduceIte]
        decide
      · have hx2 : x.1 ∈ blockPhaseSet 3 B 2 := ((hx_mem x).resolve_left hx0).resolve_left hx1
        have hsx0 : (blockSubshift 3 B x).1 ∈ blockBaseSet 3 B := by
          rw [blockSubshift_coe, twoSidedShift_mem_blockPhaseSet_three_zero]; exact hx2
        simp only [hx0, hx1, hsx0, ↓reduceIte]
        decide
  exact ⟨π, isTopologicalSemiconj_iff.mpr ⟨hcont, hsurj, hsemi⟩⟩

/-- When $B \subseteq K^3$ is closed and nonempty and $X_0 \cap X_1 = \emptyset$, $(X, \sigma)$
has neither completely infinite topological entropy nor completely positive mean dimension. -/
theorem not_complete_of_disjoint_blockPhaseSet_three {K : Type u} [TopologicalSpace K]
    {B : Set (Fin 3 → K)} (hB_closed : IsClosed B) (hB_ne : B.Nonempty)
    (h01 : Disjoint (blockBaseSet 3 B) (blockPhaseSet 3 B 1)) :
    ¬ HasCompletelyInfiniteEntropy (blockSubshift 3 B) ∧
      ¬ HasCompletelyPositiveMeanDim (blockSubshift 3 B) := by
  obtain ⟨π, hπ⟩ :=
    exists_fin3_factor_of_disjoint_blockBaseSet_blockPhaseSet_one hB_closed hB_ne h01
  refine ⟨fun hent ↦ ?_, fun hmdim ↦ ?_⟩
  · have htop := hent.akmEntropy_eq_top continuous_of_discreteTopology hπ
    rw [akmEntropy_eq_zero_of_finite] at htop
    exact EReal.zero_ne_top htop
  · have hpos := hmdim.meanDim_pos continuous_of_discreteTopology hπ
    rw [meanDim_eq_zero_of_finite] at hpos
    exact lt_irrefl 0 hpos

private lemma constant_sign_of_isPathConnected_disjoint {B : Set (Fin 3 → unitInterval)}
    (hB_path : IsPathConnected B) (i j : Fin 3)
    (hne : ∀ v ∈ B, v i ≠ v j) :
    (∀ v ∈ B, (v i : ℝ) < (v j : ℝ)) ∨ (∀ v ∈ B, (v j : ℝ) < (v i : ℝ)) := by
  let f : (Fin 3 → unitInterval) → ℝ := fun v ↦ (v j : ℝ) - (v i : ℝ)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp (continuous_apply j)).sub
      (continuous_subtype_val.comp (continuous_apply i))
  have himg_conn : IsPreconnected (f '' B) :=
    hB_path.isConnected.isPreconnected.image f hf_cont.continuousOn
  have himg_sub : f '' B ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨v, hvB, rfl⟩
    refine lt_or_gt_of_ne fun h0 ↦ hne v hvB (Subtype.ext (sub_eq_zero.mp h0).symm)
  have hio_disj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  rcases himg_conn.subset_or_subset isOpen_Iio isOpen_Ioi hio_disj himg_sub with hlt | hgt
  · exact Or.inr fun v hvB ↦ sub_lt_zero.mp (hlt ⟨v, hvB, rfl⟩)
  · exact Or.inl fun v hvB ↦ sub_pos.mp (hgt ⟨v, hvB, rfl⟩)

/-- **Section 3.1 footnote (`main.tex:104`)**: if $B \subseteq [0, 1]^3$ is closed, path-connected,
and disjoint from all three diagonal-like sets $D_1, D_2, D_3$, then $X_0 \cap X_1 = \emptyset$,
and consequently $(X, \sigma)$ has neither completely infinite topological entropy nor completely
positive mean dimension. -/
theorem exists_inter_cubeDiag_of_hasCompletelyInfiniteEntropy
    {B : Set (Fin 3 → unitInterval)} (hB_closed : IsClosed B) (hB_path : IsPathConnected B)
    (hent : HasCompletelyInfiniteEntropy (blockSubshift 3 B)) :
    (B ∩ cubeDiag1).Nonempty ∨ (B ∩ cubeDiag2).Nonempty ∨ (B ∩ cubeDiag3).Nonempty := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, _, h3⟩
  have hne12 : ∀ v ∈ B, v 1 ≠ v 2 := fun v hv heq ↦
    Set.eq_empty_iff_forall_notMem.mp h1 v ⟨hv, heq⟩
  have hne01 : ∀ v ∈ B, v 0 ≠ v 1 := fun v hv heq ↦
    Set.eq_empty_iff_forall_notMem.mp h3 v ⟨hv, heq⟩
  have hs01 := constant_sign_of_isPathConnected_disjoint hB_path 0 1 hne01
  have hs12 := constant_sign_of_isPathConnected_disjoint hB_path 1 2 hne12
  have hdisj : Disjoint (blockBaseSet 3 B) (blockPhaseSet 3 B 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have hx0' : ∀ k : ℤ, extractBlock 3 0 x k ∈ B := mem_blockBaseSet_iff.mp hx0
    have hx1' : ∀ k : ℤ, extractBlock 3 1 x k ∈ B := mem_blockPhaseSet_iff.mp hx1
    rcases hs01 with h01_lt | h10_lt <;> rcases hs12 with h12_lt | h21_lt
    · have hstep_lt : ∀ i : ℤ, (x i : ℝ) < (x (i + 1) : ℝ) := fun i ↦ by
        have hmod := Int.emod_add_mul_ediv i 3
        have hrem_nn : 0 ≤ i % 3 := Int.emod_nonneg i (by norm_num)
        have hrem_lt : i % 3 < 3 := Int.emod_lt_of_pos i (by norm_num)
        let k : ℤ := i / 3
        have hr012 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hr012 with hr | hr | hr
        · have hi : i = k * 3 := by omega
          have h := h01_lt _ (hx0' k)
          simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] at h
          simpa [hi] using h
        · have hi : i = k * 3 + 1 := by omega
          have h := h12_lt _ (hx0' k)
          simp only [extractBlock_apply, Fin.val_one, Fin.val_two, Nat.cast_one,
            Nat.cast_ofNat] at h
          have heq1 : k * 3 + 1 + 1 = k * 3 + 2 - 0 := by ring
          simpa [hi, heq1] using h
        · have hi : i = (k + 1) * 3 + 0 - 1 := by omega
          have hi' : i + 1 = (k + 1) * 3 + 1 - 1 := by omega
          have h := h01_lt _ (hx1' (k + 1))
          simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] at h
          rw [hi', hi]
          exact h
      let a : ℕ → ℝ := fun n ↦ (x (n : ℤ) : ℝ)
      have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ (hstep_lt (n : ℤ)).le
      have ha_bdd : BddAbove (Set.range a) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (x (n : ℤ)).2.2⟩
      let b : ℝ := ⨆ n : ℕ, a n
      have htend : Tendsto a atTop (𝓝 b) := tendsto_atTop_ciSup ha_mono ha_bdd
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(x 0).2.1.trans (le_ciSup ha_bdd 0), ciSup_le fun n ↦ (x (n : ℤ)).2.2⟩
      let b' : unitInterval := ⟨b, hb_mem⟩
      have htend_blk : Tendsto (fun n : ℕ ↦ extractBlock 3 0 x (n : ℤ)) atTop (𝓝 (fun _ ↦ b')) := by
        refine tendsto_pi_nhds.mpr fun j ↦ ?_
        have hshift : Tendsto (fun n : ℕ ↦ 3 * n + j.1) atTop atTop :=
          tendsto_atTop_mono (fun n ↦ by dsimp only [id_eq]; omega) tendsto_id
        refine ((tendsto_subtype_rng.mpr htend).comp hshift).congr fun n ↦ ?_
        simp only [Function.comp_apply, extractBlock_apply]
        congr 1; push_cast; ring
      have hbB : (fun _ : Fin 3 ↦ b') ∈ B :=
        hB_closed.mem_of_tendsto htend_blk (Eventually.of_forall fun n ↦ hx0' (n : ℤ))
      exact hne01 _ hbB rfl
    · have h0 := h01_lt _ (hx0' 0)
      have h1 := h21_lt _ (hx1' 0)
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat] at h0 h1
      have e1 : (0 : ℤ) * 3 + 0 - 0 = (0 : ℤ) * 3 + 1 - 1 := by ring
      have e2 : (0 : ℤ) * 3 + 1 - 0 = (0 : ℤ) * 3 + 2 - 1 := by ring
      rw [e1, e2] at h0
      exact lt_asymm h0 h1
    · have h0 := h10_lt _ (hx0' 0)
      have h1 := h12_lt _ (hx1' 0)
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat] at h0 h1
      have e1 : (0 : ℤ) * 3 + 0 - 0 = (0 : ℤ) * 3 + 1 - 1 := by ring
      have e2 : (0 : ℤ) * 3 + 1 - 0 = (0 : ℤ) * 3 + 2 - 1 := by ring
      rw [e1, e2] at h0
      exact lt_asymm h0 h1
    · have hstep_gt : ∀ i : ℤ, (x (i + 1) : ℝ) < (x i : ℝ) := fun i ↦ by
        have hmod := Int.emod_add_mul_ediv i 3
        have hrem_nn : 0 ≤ i % 3 := Int.emod_nonneg i (by norm_num)
        have hrem_lt : i % 3 < 3 := Int.emod_lt_of_pos i (by norm_num)
        let k : ℤ := i / 3
        have hr012 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hr012 with hr | hr | hr
        · have hi : i = k * 3 := by omega
          have h := h10_lt _ (hx0' k)
          simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] at h
          simpa [hi] using h
        · have hi : i = k * 3 + 1 := by omega
          have h := h21_lt _ (hx0' k)
          simp only [extractBlock_apply, Fin.val_one, Fin.val_two, Nat.cast_one,
            Nat.cast_ofNat] at h
          have heq1 : k * 3 + 1 + 1 = k * 3 + 2 - 0 := by ring
          simpa [hi, heq1] using h
        · have hi : i = (k + 1) * 3 + 0 - 1 := by omega
          have hi' : i + 1 = (k + 1) * 3 + 1 - 1 := by omega
          have h := h10_lt _ (hx1' (k + 1))
          simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat] at h
          rw [hi', hi]
          exact h
      let a : ℕ → ℝ := fun n ↦ (x (n : ℤ) : ℝ)
      have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ (hstep_gt (n : ℤ)).le
      have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (x (n : ℤ)).2.1⟩
      let b : ℝ := ⨅ n : ℕ, a n
      have htend : Tendsto a atTop (𝓝 b) := tendsto_atTop_ciInf ha_anti ha_bdd
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_ciInf fun n ↦ (x (n : ℤ)).2.1, (ciInf_le ha_bdd 0).trans (x 0).2.2⟩
      let b' : unitInterval := ⟨b, hb_mem⟩
      have htend_blk : Tendsto (fun n : ℕ ↦ extractBlock 3 0 x (n : ℤ)) atTop (𝓝 (fun _ ↦ b')) := by
        refine tendsto_pi_nhds.mpr fun j ↦ ?_
        have hshift : Tendsto (fun n : ℕ ↦ 3 * n + j.1) atTop atTop :=
          tendsto_atTop_mono (fun n ↦ by dsimp only [id_eq]; omega) tendsto_id
        refine ((tendsto_subtype_rng.mpr htend).comp hshift).congr fun n ↦ ?_
        simp only [Function.comp_apply, extractBlock_apply]
        congr 1; push_cast; ring
      have hbB : (fun _ : Fin 3 ↦ b') ∈ B :=
        hB_closed.mem_of_tendsto htend_blk (Eventually.of_forall fun n ↦ hx0' (n : ℤ))
      exact hne01 _ hbB rfl
  exact (not_complete_of_disjoint_blockPhaseSet_three hB_closed hB_path.nonempty hdisj).1 hent

/-! ### 4. Length-$3$ counterexamples (`main.tex:54, 106–108`) -/

private lemma isPathConnected_unitInterval_univ :
    IsPathConnected (Set.univ : Set unitInterval) := by
  refine ⟨0, trivial, fun y _ ↦ ?_⟩
  let γ : unitInterval → unitInterval := fun t ↦
    ⟨(t : ℝ) * (y : ℝ), mul_nonneg t.2.1 y.2.1, by nlinarith [t.2.1, t.2.2, y.2.1, y.2.2]⟩
  exact ⟨⟨⟨γ, (continuous_subtype_val.mul continuous_const).subtype_mk _⟩,
    Subtype.ext (by simp [γ]), Subtype.ext (by simp [γ])⟩, fun _ ↦ trivial⟩

/-- The boundary of the triangle in $[0, 1]^3$ with vertices $(1, 0, 0)$, $(0, 1, 0)$, and
$(0, 0, 1)$ (`main.tex:106`). -/
def triangleBoundaryBlock : Set (Fin 3 → unitInterval) :=
  {v : Fin 3 → unitInterval |
    (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) = 1 ∧
      ((v 0 : ℝ) = 0 ∨ (v 1 : ℝ) = 0 ∨ (v 2 : ℝ) = 0)}

/-- Membership characterization for `triangleBoundaryBlock`. -/
@[simp, grind =]
theorem mem_triangleBoundaryBlock_iff {v : Fin 3 → unitInterval} :
    v ∈ triangleBoundaryBlock ↔
      (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) = 1 ∧
        ((v 0 : ℝ) = 0 ∨ (v 1 : ℝ) = 0 ∨ (v 2 : ℝ) = 0) := by rfl

private lemma continuous_cubeCoord (j : Fin 3) :
    Continuous fun v : Fin 3 → unitInterval ↦ (v j : ℝ) :=
  continuous_subtype_val.comp (continuous_apply j)

/-- `triangleBoundaryBlock` is closed in $[0, 1]^3$ (`main.tex:106`). -/
theorem isClosed_triangleBoundaryBlock : IsClosed triangleBoundaryBlock :=
  (isClosed_eq (((continuous_cubeCoord 0).add (continuous_cubeCoord 1)).add
      (continuous_cubeCoord 2)) continuous_const).inter
    ((isClosed_eq (continuous_cubeCoord 0) continuous_const).union
      ((isClosed_eq (continuous_cubeCoord 1) continuous_const).union
        (isClosed_eq (continuous_cubeCoord 2) continuous_const)))

/-- `triangleBoundaryBlock` is path-connected in $[0, 1]^3$ (`main.tex:106`). -/
theorem isPathConnected_triangleBoundaryBlock : IsPathConnected triangleBoundaryBlock := by
  let e1 : unitInterval → (Fin 3 → unitInterval) := fun t ↦ ![t, σ t, 0]
  let e2 : unitInterval → (Fin 3 → unitInterval) := fun t ↦ ![0, t, σ t]
  let e3 : unitInterval → (Fin 3 → unitInterval) := fun t ↦ ![σ t, 0, t]
  have he1_cont : Continuous e1 := continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_id
    · exact unitInterval.continuous_symm
    · exact continuous_const
  have he2_cont : Continuous e2 := continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_const
    · exact continuous_id
    · exact unitInterval.continuous_symm
  have he3_cont : Continuous e3 := continuous_pi fun j ↦ by
    fin_cases j
    · exact unitInterval.continuous_symm
    · exact continuous_const
    · exact continuous_id
  have hunion : triangleBoundaryBlock =
      (e1 '' Set.univ ∪ e2 '' Set.univ) ∪ e3 '' Set.univ := by
    ext v
    simp only [mem_triangleBoundaryBlock_iff, Set.mem_union, Set.image_univ, Set.mem_range]
    constructor
    · rintro ⟨hsum, hv0 | hv1 | hv2⟩
      · refine Or.inl (Or.inr ⟨v 1, ?_⟩)
        ext j
        fin_cases j
        · exact hv0.symm
        · rfl
        · change (1 - (v 1 : ℝ)) = (v 2 : ℝ); linarith
      · refine Or.inr ⟨v 2, ?_⟩
        ext j
        fin_cases j
        · change (1 - (v 2 : ℝ)) = (v 0 : ℝ); linarith
        · exact hv1.symm
        · rfl
      · refine Or.inl (Or.inl ⟨v 0, ?_⟩)
        ext j
        fin_cases j
        · rfl
        · change (1 - (v 0 : ℝ)) = (v 1 : ℝ); linarith
        · exact hv2.symm
    · rintro ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · exact ⟨by simp [e1], Or.inr (Or.inr rfl)⟩
      · exact ⟨by simp [e2], Or.inl rfl⟩
      · exact ⟨by simp [e3], Or.inr (Or.inl rfl)⟩
  rw [hunion]
  have hp1 : IsPathConnected (e1 '' Set.univ) :=
    isPathConnected_unitInterval_univ.image' he1_cont.continuousOn
  have hp2 : IsPathConnected (e2 '' Set.univ) :=
    isPathConnected_unitInterval_univ.image' he2_cont.continuousOn
  have hp3 : IsPathConnected (e3 '' Set.univ) :=
    isPathConnected_unitInterval_univ.image' he3_cont.continuousOn
  have hp12 : IsPathConnected (e1 '' Set.univ ∪ e2 '' Set.univ) :=
    hp1.union hp2 ⟨![0, 1, 0], ⟨0, trivial, by ext j; fin_cases j <;> simp [e1]⟩,
      ⟨1, trivial, by ext j; fin_cases j <;> simp [e2]⟩⟩
  exact hp12.union hp3 ⟨![1, 0, 0],
    Or.inl ⟨1, trivial, by ext j; fin_cases j <;> simp [e1]⟩,
    ⟨0, trivial, by ext j; fin_cases j <;> simp [e3]⟩⟩

/-- **First length-$3$ example (`main.tex:54, 106`)**:
`triangleBoundaryBlock` is closed, path-connected, and disjoint from the main diagonal $D$ of
$[0, 1]^3$, yet $X_0 \cap X_1 \cap X_2 \ne \emptyset$ and the associated block subshift
$(X, \sigma)$ has both completely positive mean dimension and completely infinite topological
entropy. -/
theorem triangleBoundaryBlock_example :
    IsClosed triangleBoundaryBlock ∧
      IsPathConnected triangleBoundaryBlock ∧
      Disjoint triangleBoundaryBlock (blockDiagonal unitInterval 3) ∧
      (⋂ r : Fin 3, blockPhaseSet 3 triangleBoundaryBlock (r.1 : ℤ)).Nonempty ∧
      HasCompletelyPositiveMeanDim (blockSubshift 3 triangleBoundaryBlock) ∧
      HasCompletelyInfiniteEntropy (blockSubshift 3 triangleBoundaryBlock) := by
  have hdisj : Disjoint triangleBoundaryBlock (blockDiagonal unitInterval 3) := by
    rw [Set.disjoint_left]
    intro v hvB hvD
    rcases mem_triangleBoundaryBlock_iff.mp hvB with ⟨hsum, hz⟩
    rcases mem_blockDiagonal_iff.mp hvD with ⟨a, rfl⟩
    rcases hz with h | h | h <;> linarith
  let x : ℤ → unitInterval := fun i ↦ if i % 3 = 0 then 1 else 0
  have hinter : (⋂ r : Fin 3, blockPhaseSet 3 triangleBoundaryBlock (r.1 : ℤ)).Nonempty := by
    refine ⟨x, Set.mem_iInter.mpr fun r ↦ mem_blockPhaseSet_iff.mpr fun k ↦ ?_⟩
    rw [mem_triangleBoundaryBlock_iff]
    fin_cases r
    · have h0 : (k * 3 + 0 - 0) % 3 = 0 := by omega
      have h1 : (k * 3 + 1 - 0) % 3 ≠ 0 := by omega
      have h2 : (k * 3 + 2 - 0) % 3 ≠ 0 := by omega
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, x, h0, h1, h2, ↓reduceIte]
      simp
    · have h0 : (k * 3 + 0 - 1) % 3 ≠ 0 := by omega
      have h1 : (k * 3 + 1 - 1) % 3 = 0 := by omega
      have h2 : (k * 3 + 2 - 1) % 3 ≠ 0 := by omega
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, x, h0, h1, h2, ↓reduceIte]
      simp
    · have h0 : (k * 3 + 0 - 2) % 3 ≠ 0 := by omega
      have h1 : (k * 3 + 1 - 2) % 3 ≠ 0 := by omega
      have h2 : (k * 3 + 2 - 2) % 3 = 0 := by omega
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, x, h0, h1, h2, ↓reduceIte]
      simp
  exact ⟨isClosed_triangleBoundaryBlock, isPathConnected_triangleBoundaryBlock, hdisj, hinter,
    hasCompletelyPositiveMeanDim_of_iInter_blockPhaseSet_nonempty (by decide : 0 < 3)
      isClosed_triangleBoundaryBlock isPathConnected_triangleBoundaryBlock hinter,
    hasCompletelyInfiniteEntropy_of_iInter_blockPhaseSet_nonempty (by decide : 0 < 3)
      isClosed_triangleBoundaryBlock isPathConnected_triangleBoundaryBlock hinter⟩

/-- The segment block $B = \{(l, 1 - l, 0) \in [0, 1]^3 : 0 \le l \le 1\}$ (`main.tex:106` fn). -/
def unitSegmentBlock : Set (Fin 3 → unitInterval) :=
  {v : Fin 3 → unitInterval | (v 0 : ℝ) + (v 1 : ℝ) = 1 ∧ (v 2 : ℝ) = 0}

/-- Membership characterization for `unitSegmentBlock`. -/
@[simp, grind =]
theorem mem_unitSegmentBlock_iff {v : Fin 3 → unitInterval} :
    v ∈ unitSegmentBlock ↔ (v 0 : ℝ) + (v 1 : ℝ) = 1 ∧ (v 2 : ℝ) = 0 := by rfl

/-- **Footnote length-$3$ example (`main.tex:106` fn)**:
For $B = \{(l, 1 - l, 0) : l \in [0, 1]\}$, $B$ is closed and path-connected, every pairwise
intersection $X_0 \cap X_1$, $X_1 \cap X_2$, $X_2 \cap X_0$ is nonempty, the triple intersection
$X_0 \cap X_1 \cap X_2$ is empty, and yet $(X, \sigma)$ has completely positive mean dimension and
completely infinite topological entropy (by two applications of Lemma 2.1). -/
theorem unitSegmentBlock_example :
    IsClosed unitSegmentBlock ∧
      IsPathConnected unitSegmentBlock ∧
      (blockBaseSet 3 unitSegmentBlock ∩ blockPhaseSet 3 unitSegmentBlock 1).Nonempty ∧
      (blockPhaseSet 3 unitSegmentBlock 1 ∩ blockPhaseSet 3 unitSegmentBlock 2).Nonempty ∧
      (blockPhaseSet 3 unitSegmentBlock 2 ∩ blockBaseSet 3 unitSegmentBlock).Nonempty ∧
      blockBaseSet 3 unitSegmentBlock ∩ blockPhaseSet 3 unitSegmentBlock 1 ∩
        blockPhaseSet 3 unitSegmentBlock 2 = ∅ ∧
      HasCompletelyPositiveMeanDim (blockSubshift 3 unitSegmentBlock) ∧
      HasCompletelyInfiniteEntropy (blockSubshift 3 unitSegmentBlock) := by
  have hclosed : IsClosed unitSegmentBlock :=
    (isClosed_eq ((continuous_cubeCoord 0).add (continuous_cubeCoord 1)) continuous_const).inter
      (isClosed_eq (continuous_cubeCoord 2) continuous_const)
  let e : unitInterval → (Fin 3 → unitInterval) := fun t ↦ ![t, σ t, 0]
  have he_cont : Continuous e := continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_id
    · exact unitInterval.continuous_symm
    · exact continuous_const
  have hpath : IsPathConnected unitSegmentBlock := by
    have hrange : unitSegmentBlock = e '' Set.univ := by
      ext v
      simp only [mem_unitSegmentBlock_iff, Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨hsum, hv2⟩
        refine ⟨v 0, ?_⟩
        ext j
        fin_cases j
        · rfl
        · change (1 - (v 0 : ℝ)) = (v 1 : ℝ); linarith
        · exact hv2.symm
      · rintro ⟨t, rfl⟩
        exact ⟨by simp [e], rfl⟩
    rw [hrange]
    exact isPathConnected_unitInterval_univ.image' he_cont.continuousOn
  let x : ℤ → unitInterval := fun i ↦ if i % 3 = 0 then 1 else 0
  have hx0 : x ∈ blockBaseSet 3 unitSegmentBlock := mem_blockBaseSet_iff.mpr fun k ↦ by
    rw [mem_unitSegmentBlock_iff]
    have h0 : (k * 3 + 0 - 0) % 3 = 0 := by omega
    have h1 : (k * 3 + 1 - 0) % 3 ≠ 0 := by omega
    have h2 : (k * 3 + 2 - 0) % 3 ≠ 0 := by omega
    simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, x, h0, h1, h2, ↓reduceIte]
    simp
  have hx1 : x ∈ blockPhaseSet 3 unitSegmentBlock 1 := mem_blockPhaseSet_iff.mpr fun k ↦ by
    rw [mem_unitSegmentBlock_iff]
    have h0 : (k * 3 + 0 - 1) % 3 ≠ 0 := by omega
    have h1 : (k * 3 + 1 - 1) % 3 = 0 := by omega
    have h2 : (k * 3 + 2 - 1) % 3 ≠ 0 := by omega
    simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, x, h0, h1, h2, ↓reduceIte]
    simp
  have h01_ne : (blockBaseSet 3 unitSegmentBlock ∩ blockPhaseSet 3 unitSegmentBlock 1).Nonempty :=
    ⟨x, hx0, hx1⟩
  have h12_ne :
      (blockPhaseSet 3 unitSegmentBlock 1 ∩ blockPhaseSet 3 unitSegmentBlock 2).Nonempty :=
    ⟨twoSidedShift unitInterval x,
      (twoSidedShift_mem_blockPhaseSet_three_one _ _).mpr hx0,
      (twoSidedShift_mem_blockPhaseSet_three_two _ _).mpr hx1⟩
  have h20_ne :
      (blockPhaseSet 3 unitSegmentBlock 2 ∩ blockBaseSet 3 unitSegmentBlock).Nonempty :=
    ⟨twoSidedShift unitInterval (twoSidedShift unitInterval x),
      (twoSidedShift_mem_blockPhaseSet_three_two _ _).mpr
        ((twoSidedShift_mem_blockPhaseSet_three_one _ _).mpr hx0),
      (twoSidedShift_mem_blockPhaseSet_three_zero _ _).mpr
        ((twoSidedShift_mem_blockPhaseSet_three_two _ _).mpr hx1)⟩
  have htriple : blockBaseSet 3 unitSegmentBlock ∩ blockPhaseSet 3 unitSegmentBlock 1 ∩
      blockPhaseSet 3 unitSegmentBlock 2 = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hy0, hy1⟩ hy2
    have hsum : (y 0 : ℝ) + (y 1 : ℝ) = 1 := by
      simpa [extractBlock_apply] using (mem_blockBaseSet_iff.mp hy0 0).1
    have hy1_zero : (y 1 : ℝ) = 0 := by
      simpa [extractBlock_apply] using (mem_blockPhaseSet_iff.mp hy1 0).2
    have hy0_zero : (y 0 : ℝ) = 0 := by
      simpa [extractBlock_apply] using (mem_blockPhaseSet_iff.mp hy2 0).2
    linarith
  have : CompactSpace (blockSubshiftSet 3 unitSegmentBlock) :=
    isCompact_iff_compactSpace.mp (isClosed_blockSubshiftSet (by decide : 0 < 3) hclosed).isCompact
  have : TopologicalSpace.MetrizableSpace (ℤ → unitInterval) := by
    let : MetricSpace unitInterval := TopologicalSpace.metrizableSpaceMetric unitInterval
    exact UniformSpace.metrizableSpace
  have : TopologicalSpace.MetrizableSpace (blockSubshiftSet 3 unitSegmentBlock) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  let S3 := (blockSubshift 3 unitSegmentBlock)^[3]
  let P0 : Set (blockSubshiftSet 3 unitSegmentBlock) := blockPhaseInSubshift 3 unitSegmentBlock 0
  let P1 : Set (blockSubshiftSet 3 unitSegmentBlock) := blockPhaseInSubshift 3 unitSegmentBlock 1
  let P2 : Set (blockSubshiftSet 3 unitSegmentBlock) := blockPhaseInSubshift 3 unitSegmentBlock 2
  have hP0 : IsClosedInvariant S3 P0 := isClosedInvariant_blockPhaseInSubshift hclosed 0
  have hP1 : IsClosedInvariant S3 P1 := isClosedInvariant_blockPhaseInSubshift hclosed 1
  have hP2 : IsClosedInvariant S3 P2 := isClosedInvariant_blockPhaseInSubshift hclosed 2
  have hP01 : IsClosedInvariant S3 (P0 ∪ P1) := ⟨hP0.1.union hP1.1, hP0.2.union_union hP1.2⟩
  have hcov : (P0 ∪ P1) ∪ P2 = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_univ, iff_true, P0, P1, P2, mem_blockPhaseInSubshift_iff]
    rw [← blockBaseSet_def]
    exact (Set.ext_iff.mp (blockSubshiftSet_three_eq_union unitSegmentBlock) y.1).mp y.2
  have hP01_inter : ((P0 ∪ P1) ∩ P2).Nonempty := by
    rcases h12_ne with ⟨y, hy1, hy2⟩
    exact ⟨⟨y, blockPhaseSet_subset_blockSubshiftSet 3 unitSegmentBlock 1 hy1⟩,
      Or.inr (mem_blockPhaseInSubshift_iff.mpr hy1), mem_blockPhaseInSubshift_iff.mpr hy2⟩
  have : CompactSpace (P0 ∪ P1 : Set (blockSubshiftSet 3 unitSegmentBlock)) :=
    isCompact_iff_compactSpace.mp hP01.1.isCompact
  let Q0 : Set (P0 ∪ P1 : Set (blockSubshiftSet 3 unitSegmentBlock)) := {z | z.1 ∈ P0}
  let Q1 : Set (P0 ∪ P1 : Set (blockSubshiftSet 3 unitSegmentBlock)) := {z | z.1 ∈ P1}
  let S01 := hP01.2.restrict S3 (P0 ∪ P1) (P0 ∪ P1)
  have hQ0 : IsClosedInvariant S01 Q0 :=
    ⟨hP0.1.preimage continuous_subtype_val, fun _ hz ↦ hP0.2 hz⟩
  have hQ1 : IsClosedInvariant S01 Q1 :=
    ⟨hP1.1.preimage continuous_subtype_val, fun _ hz ↦ hP1.2 hz⟩
  have hQcov : Q0 ∪ Q1 = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, Q0, Q1, Set.mem_ofPred_eq]; exact z.2
  have hQinter : (Q0 ∩ Q1).Nonempty := by
    have hx0' : (⟨x, blockBaseSet_subset_blockSubshiftSet 3 unitSegmentBlock hx0⟩ :
        blockSubshiftSet 3 unitSegmentBlock) ∈ P0 :=
      mem_blockPhaseInSubshift_iff.mpr (blockBaseSet_def 3 unitSegmentBlock ▸ hx0)
    have hx1' : (⟨x, blockBaseSet_subset_blockSubshiftSet 3 unitSegmentBlock hx0⟩ :
        blockSubshiftSet 3 unitSegmentBlock) ∈ P1 :=
      mem_blockPhaseInSubshift_iff.mpr hx1
    exact ⟨⟨⟨x, blockBaseSet_subset_blockSubshiftSet 3 unitSegmentBlock hx0⟩, Or.inl hx0'⟩,
      hx0', hx1'⟩
  have hconjQ0 : IsTopologicallyConjugate (hQ0.2.restrict S01 Q0 Q0) (hP0.2.restrict S3 P0 P0) := by
    let eQ : Q0 ≃ₜ P0 :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, z.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact isTopologicallyConjugate_iff.mpr ⟨eQ, fun _ ↦ Subtype.ext rfl⟩
  have hconjQ1 : IsTopologicallyConjugate (hQ1.2.restrict S01 Q1 Q1) (hP1.2.restrict S3 P1 P1) := by
    let eQ : Q1 ≃ₜ P1 :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, Or.inr z.2⟩, z.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact isTopologicallyConjugate_iff.mpr ⟨eQ, fun _ ↦ Subtype.ext rfl⟩
  have hmdim_P : ∀ r : ℤ,
      HasCompletelyPositiveMeanDim
        ((isClosedInvariant_blockPhaseInSubshift hclosed r).2.restrict S3 _ _) := fun r ↦
    (isTopologicallyConjugate_blockPhaseInSubshift hclosed r).hasCompletelyPositiveMeanDim_iff.mpr
      (hasCompletelyPositiveMeanDim_blockPhaseIterateMap (by decide : 0 < 3) hclosed hpath r)
  have hent_P : ∀ r : ℤ,
      HasCompletelyInfiniteEntropy
        ((isClosedInvariant_blockPhaseInSubshift hclosed r).2.restrict S3 _ _) := fun r ↦
    (isTopologicallyConjugate_blockPhaseInSubshift hclosed r).hasCompletelyInfiniteEntropy_iff.mpr
      (hasCompletelyInfiniteEntropy_blockPhaseIterateMap (by decide : 0 < 3) hclosed hpath r)
  have hmdim_01 : HasCompletelyPositiveMeanDim S01 :=
    hasCompletelyPositiveMeanDim_of_union hQ0 hQ1 hQcov hQinter
      (hconjQ0.hasCompletelyPositiveMeanDim_iff.mpr (hmdim_P 0))
      (hconjQ1.hasCompletelyPositiveMeanDim_iff.mpr (hmdim_P 1))
  have hent_01 : HasCompletelyInfiniteEntropy S01 :=
    hasCompletelyInfiniteEntropy_of_union hQ0 hQ1 hQcov hQinter
      (hconjQ0.hasCompletelyInfiniteEntropy_iff.mpr (hent_P 0))
      (hconjQ1.hasCompletelyInfiniteEntropy_iff.mpr (hent_P 1))
  have hmdim : HasCompletelyPositiveMeanDim (blockSubshift 3 unitSegmentBlock) :=
    HasCompletelyPositiveMeanDim.of_iterate (k := 3)
      (hasCompletelyPositiveMeanDim_of_union hP01 hP2 hcov hP01_inter hmdim_01 (hmdim_P 2))
  have hent : HasCompletelyInfiniteEntropy (blockSubshift 3 unitSegmentBlock) :=
    HasCompletelyInfiniteEntropy.of_iterate (k := 3)
      (hasCompletelyInfiniteEntropy_of_union hP01 hP2 hcov hP01_inter hent_01 (hent_P 2))
  exact ⟨hclosed, hpath, h01_ne, h12_ne, h20_ne, htriple, hmdim, hent⟩

/-- The segment block $B = \{(l, \frac{1}{2}(1 - l), 0) \in [0, 1]^3 : 0 \le l \le 1\}$
(`main.tex:108`). -/
def halfSegmentBlock : Set (Fin 3 → unitInterval) :=
  {v : Fin 3 → unitInterval | (v 1 : ℝ) = (1 - (v 0 : ℝ)) / 2 ∧ (v 2 : ℝ) = 0}

/-- Membership characterization for `halfSegmentBlock`. -/
@[simp, grind =]
theorem mem_halfSegmentBlock_iff {v : Fin 3 → unitInterval} :
    v ∈ halfSegmentBlock ↔ (v 1 : ℝ) = (1 - (v 0 : ℝ)) / 2 ∧ (v 2 : ℝ) = 0 := by rfl

/-- **Second length-$3$ example (`main.tex:54, 108`)**:
For $B = \{(l, \frac{1}{2}(1 - l), 0) : l \in [0, 1]\}$, $B$ is closed and path-connected and
meets all three diagonal-like sets $D_1, D_2, D_3$, yet $X_0, X_1, X_2$ are pairwise disjoint and
the associated block subshift $(X, \sigma)$ has neither completely infinite topological entropy
nor completely positive mean dimension. -/
theorem halfSegmentBlock_example :
    IsClosed halfSegmentBlock ∧
      IsPathConnected halfSegmentBlock ∧
      (halfSegmentBlock ∩ cubeDiag1).Nonempty ∧
      (halfSegmentBlock ∩ cubeDiag2).Nonempty ∧
      (halfSegmentBlock ∩ cubeDiag3).Nonempty ∧
      Disjoint (blockBaseSet 3 halfSegmentBlock) (blockPhaseSet 3 halfSegmentBlock 1) ∧
      Disjoint (blockPhaseSet 3 halfSegmentBlock 1) (blockPhaseSet 3 halfSegmentBlock 2) ∧
      Disjoint (blockPhaseSet 3 halfSegmentBlock 2) (blockBaseSet 3 halfSegmentBlock) ∧
      ¬ HasCompletelyInfiniteEntropy (blockSubshift 3 halfSegmentBlock) ∧
      ¬ HasCompletelyPositiveMeanDim (blockSubshift 3 halfSegmentBlock) := by
  have hclosed : IsClosed halfSegmentBlock :=
    (isClosed_eq (continuous_cubeCoord 1)
      ((continuous_const.sub (continuous_cubeCoord 0)).div_const 2)).inter
      (isClosed_eq (continuous_cubeCoord 2) continuous_const)
  let e : unitInterval → (Fin 3 → unitInterval) := fun t ↦
    ![t, ⟨(1 - (t : ℝ)) / 2, by linarith [t.2.2], by linarith [t.2.1]⟩, 0]
  have he_cont : Continuous e := continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_id
    · exact ((continuous_const.sub continuous_subtype_val).div_const 2).subtype_mk _
    · exact continuous_const
  have hpath : IsPathConnected halfSegmentBlock := by
    have hrange : halfSegmentBlock = e '' Set.univ := by
      ext v
      simp only [mem_halfSegmentBlock_iff, Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨hv1, hv2⟩
        refine ⟨v 0, ?_⟩
        ext j
        fin_cases j
        · rfl
        · exact hv1.symm
        · exact hv2.symm
      · rintro ⟨t, rfl⟩
        exact ⟨rfl, rfl⟩
    rw [hrange]
    exact isPathConnected_unitInterval_univ.image' he_cont.continuousOn
  have hD1 : (halfSegmentBlock ∩ cubeDiag1).Nonempty :=
    ⟨e 1, ⟨by simp [e], rfl⟩, Subtype.ext (by simp [e])⟩
  have hD2 : (halfSegmentBlock ∩ cubeDiag2).Nonempty :=
    ⟨e 0, ⟨by simp [e], rfl⟩, Subtype.ext (by simp [e])⟩
  have hD3 : (halfSegmentBlock ∩ cubeDiag3).Nonempty := by
    let third : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    refine ⟨e third, ⟨by simp [e], rfl⟩, Subtype.ext ?_⟩
    change (1 / 3 : ℝ) = (1 - (1 / 3 : ℝ)) / 2
    norm_num
  have h01 : Disjoint (blockBaseSet 3 halfSegmentBlock) (blockPhaseSet 3 halfSegmentBlock 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have hxm1 : (x (-1) : ℝ) = 0 := by
      have h := (mem_blockBaseSet_iff.mp hx0 (-1)).2
      simp only [extractBlock_apply, Fin.val_two, Nat.cast_ofNat] at h
      have heq : (-1 : ℤ) * 3 + 2 - 0 = -1 := by ring
      rwa [heq] at h
    have hx0_val : (x 0 : ℝ) = (1 - (x (-1) : ℝ)) / 2 := by
      have h := (mem_blockPhaseSet_iff.mp hx1 0).1
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] at h
      simpa using h
    have hx1_zero : (x 1 : ℝ) = 0 := by
      have h := (mem_blockPhaseSet_iff.mp hx1 0).2
      simp only [extractBlock_apply, Fin.val_two, Nat.cast_ofNat] at h
      simpa using h
    have hx1_val : (x 1 : ℝ) = (1 - (x 0 : ℝ)) / 2 := by
      have h := (mem_blockBaseSet_iff.mp hx0 0).1
      simp only [extractBlock_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat] at h
      simpa using h
    linarith
  obtain ⟨h12, h20⟩ := pairwise_disjoint_blockPhaseSet_three_of_disjoint_zero_one h01
  obtain ⟨hnent, hnmdim⟩ := not_complete_of_disjoint_blockPhaseSet_three hclosed hpath.nonempty h01
  exact ⟨hclosed, hpath, hD1, hD2, hD3, h01, h12, h20, hnent, hnmdim⟩

end Papers.arxiv_2504_11040
