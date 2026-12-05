module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PolishIsometryGroup
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Papers.arxiv_2502_14813.UniversalHyperbolic

import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Isometry Group of $\mathbb{H}_\delta$: Polish Topology, Auxiliary Forests, and Imprimitivity

Formalizes the first half of Section 6 (`\label{sec:isomgroup}`, `hyperbolicUrysohn.tex:635-685`)
of Katrin Tent, *On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`), together with the refutation of the passing discreteness remark at
`hyperbolicUrysohn.tex:501`:

1. **Transitivity and non-discreteness of $\mathbb{H}_\delta$**:
   `isPretransitive_isometryEquiv_universalHyperbolicSpace`,
   `exists_deltaClosed_pair_from_of_rat`, and `not_discreteTopology_universalHyperbolicSpace`.
2. **Open point stabilizers, Polish group structure, and finite $\delta$-closed stabilizer basis**:
   `isOpen_stabilizer_universalHyperbolicSpace`,
   `polishSpace_isometryEquiv_universalHyperbolicSpace`,
   `polishSpace_fixingSubgroup_universalHyperbolicSpace`, and
   `mem_nhds_one_iff_exists_finite_deltaClosed_fixing`.
3. **Auxiliary forest $E_R$ and $T_R$-trees**:
   `auxGraph`, `isAcyclic_auxGraph`, `isGeodeticTuple_support_of_isPath_auxGraph`,
   `isDeltaClosed_support_of_isPath_auxGraph`, `infinite_neighborSet_auxGraph`,
   `isDeltaClosed_of_connected_auxGraph`, and `IsTRTree`.
4. **Imprimitivity and uncountably many invariant equivalence relations**:
   `treeComponentSetoid`, `uncountable_invariant_setoid_universalHyperbolicSpace`, and
   `not_isPreprimitive_isometryEquiv_universalHyperbolicSpace`.

## Main declarations

- `exists_isometryEquiv_apply_eq_universalHyperbolicSpace`,
  `isPretransitive_isometryEquiv_universalHyperbolicSpace`,
  `exists_deltaClosed_pair_from_of_rat`, `not_discreteTopology_universalHyperbolicSpace`
- `isOpen_stabilizer_universalHyperbolicSpace`,
  `polishSpace_isometryEquiv_universalHyperbolicSpace`,
  `baireSpace_isometryEquiv_universalHyperbolicSpace`,
  `secondCountableTopology_isometryEquiv_universalHyperbolicSpace`,
  `polishSpace_fixingSubgroup_universalHyperbolicSpace`,
  `baireSpace_fixingSubgroup_universalHyperbolicSpace`,
  `secondCountableTopology_fixingSubgroup_universalHyperbolicSpace`,
  `exists_finite_isDeltaClosed_superset`, `mem_nhds_one_iff_exists_finite_deltaClosed_fixing`
- `auxGraph`, `auxGraphIso`, `isDeltaClosed_insert_of_auxGraph_adj`,
  `isDeltaClosed_support_of_isPath_auxGraph`, `isGeodeticTuple_support_of_isPath_auxGraph`,
  `isAcyclic_auxGraph`, `infinite_neighborSet_auxGraph`,
  `nonempty_equiv_nat_neighborSet_auxGraph`, `isDeltaClosed_of_connected_auxGraph`,
  `isDeltaClosed_verts_of_connected_subgraph_auxGraph`, `IsTRTree`
- `treeComponentSetoid`, `IsIsometryInvariantSetoid`,
  `reachable_auxGraph_iff_mem_of_isDeltaClosed_pair`,
  `uncountable_invariant_setoid_universalHyperbolicSpace`,
  `not_isPreprimitive_isometryEquiv_universalHyperbolicSpace`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{sec:isomgroup}`, `\label{rem: trees are closed}`.

## Formalization Notes

- `hyperbolicUrysohn.tex:501`: the passing remark that $\mathbb{H}_\delta$ is discrete does not
  hold, since arbitrarily small positive rational distances are realized at every point
  (`not_discreteTopology_universalHyperbolicSpace`). See `README.md#formalization-notes`.
-/

public section

open Filter Function Metric MulAction Set TopologicalSpace Topology

namespace Papers.arxiv_2502_14813

/-! ### Transitivity, Point-Anchored $\delta$-Closed Pairs, and Non-Discreteness -/

section TransitivityAndNonDiscreteness

/-- Any point `x` of `universalHyperbolicSpace δ hδ` can be mapped to any point `y` by a global
self-isometry (`hyperbolicUrysohn.tex:637, 666`). -/
theorem exists_isometryEquiv_apply_eq_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    (x y : universalHyperbolicSpace.{0} δ hδ) :
    ∃ g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ, g x = y := by
  let f : ({x} : Set (universalHyperbolicSpace.{0} δ hδ)) ≃ᵢ
      ({y} : Set (universalHyperbolicSpace.{0} δ hδ)) :=
    { toFun := fun _ ↦ ⟨y, rfl⟩
      invFun := fun _ ↦ ⟨x, rfl⟩
      left_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (mem_singleton_iff.mp hz).symm
      right_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (mem_singleton_iff.mp hz).symm
      isometry_toFun := Isometry.of_dist_eq fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
        cases mem_singleton_iff.mp h₁; cases mem_singleton_iff.mp h₂; simp }
  obtain ⟨φ, hφ⟩ := isometryEquiv_extends_universalHyperbolicSpace.{0} hδ
    (finite_singleton x) (isDeltaClosed_singleton hδ x)
    (finite_singleton y) (isDeltaClosed_singleton hδ y) f
  exact ⟨φ.toIsometryEquiv, hφ ⟨x, rfl⟩⟩

/-- The isometry group of $\mathbb{H}_\delta$ acts transitively on $\mathbb{H}_\delta$
(`hyperbolicUrysohn.tex:637`). -/
theorem isPretransitive_isometryEquiv_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    MulAction.IsPretransitive
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
      (universalHyperbolicSpace.{0} δ hδ) :=
  ⟨fun x y ↦ exists_isometryEquiv_apply_eq_universalHyperbolicSpace hδ x y⟩

/-- Every point `x₀` of `universalHyperbolicSpace δ hδ` belongs to a $\delta$-closed pair
`{x₀, y}` of any prescribed positive rational distance `q > 0`. -/
theorem exists_deltaClosed_pair_from_of_rat {δ : ℝ} (hδ : 0 ≤ δ)
    (x₀ : universalHyperbolicSpace.{0} δ hδ) {q : ℚ} (hq : 0 < q) :
    ∃ y : universalHyperbolicSpace.{0} δ hδ, dist x₀ y = (q : ℝ) ∧
      IsDeltaClosed δ ({x₀, y} : Set (universalHyperbolicSpace.{0} δ hδ)) := by
  obtain ⟨a, b, hab_dist, hab_dc⟩ := exists_deltaClosed_pair_of_rat.{0} hδ hq
  obtain ⟨g, hg⟩ := exists_isometryEquiv_apply_eq_universalHyperbolicSpace hδ a x₀
  have hImg : g '' ({a, b} : Set (universalHyperbolicSpace.{0} δ hδ)) = {x₀, g b} := by
    rw [image_pair, hg]
  exact ⟨g b, by rw [← hg, g.dist_eq, hab_dist], hImg ▸ hab_dc.image_isometryEquiv g⟩

/-- Every open ball around every point of `universalHyperbolicSpace δ hδ` contains a distinct
point. -/
theorem exists_ne_dist_lt_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    (x₀ : universalHyperbolicSpace.{0} δ hδ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : universalHyperbolicSpace.{0} δ hδ, y ≠ x₀ ∧ dist y x₀ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let q : ℚ := 1 / (n + 1 : ℚ)
  have hq_pos : 0 < q := by positivity
  obtain ⟨y, hy_dist, -⟩ := exists_deltaClosed_pair_from_of_rat hδ x₀ hq_pos
  have hy_ne : y ≠ x₀ := by
    rintro rfl; rw [dist_self] at hy_dist
    linarith [show (0 : ℝ) < (q : ℝ) by exact_mod_cast hq_pos]
  exact ⟨y, hy_ne, by rw [dist_comm, hy_dist]; simpa [q] using hn⟩

/-- Refutation of the passing discreteness remark (`hyperbolicUrysohn.tex:501`): for every
$\delta \ge 0$, `universalHyperbolicSpace δ hδ` does not carry the discrete topology. -/
theorem not_discreteTopology_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    ¬ DiscreteTopology (universalHyperbolicSpace.{0} δ hδ) := by
  intro _
  let x₀ : universalHyperbolicSpace.{0} δ hδ := (nonempty_universalHyperbolicSpace.{0} δ hδ).some
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete {x₀}) x₀ rfl
  obtain ⟨y, hy_ne, hy_lt⟩ := exists_ne_dist_lt_universalHyperbolicSpace hδ x₀ hε
  exact hy_ne (mem_singleton_iff.mp (hball hy_lt))

end TransitivityAndNonDiscreteness

/-! ### Open Stabilizers, Polish Topology, and Finite $\delta$-Closed Stabilizer Basis -/

section PolishIsometryGroup

/-- Every point stabilizer `{g | g x₀ = x₀}` in the isometry group of $\mathbb{H}_\delta$ is open
in the pointwise convergence topology (`hyperbolicUrysohn.tex:637`). -/
theorem isOpen_stabilizer_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ)
    (x₀ : universalHyperbolicSpace.{0} δ hδ) :
    IsOpen {g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ | g x₀ =
      x₀} := by
  obtain ⟨q, hq_gt⟩ := exists_rat_gt δ
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := hδ.trans_lt hq_gt
  obtain ⟨y, hxy_dist, hxy_dc⟩ :=
    exists_deltaClosed_pair_from_of_rat hδ x₀ (by exact_mod_cast hq_real_pos)
  let G := universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ
  let U : Set G :=
    {g : G | dist (g x₀) x₀ < (q : ℝ) / 2} ∩ {g : G | dist (g y) y < (q : ℝ) / 2}
  have hcont : ∀ z : universalHyperbolicSpace.{0} δ hδ, Continuous fun g : G ↦ dist (g z) z :=
    fun z ↦ Continuous.dist (IsometryEquiv.continuous_iff.mp continuous_id z) continuous_const
  have hU_open : IsOpen U :=
    (isOpen_lt (hcont x₀) continuous_const).inter (isOpen_lt (hcont y) continuous_const)
  have h1U : (1 : G) ∈ U := by
    refine ⟨?_, ?_⟩
    · change dist x₀ x₀ < (q : ℝ) / 2; rw [dist_self]; linarith
    · change dist y y < (q : ℝ) / 2; rw [dist_self]; linarith
  have hU_fix : ∀ g ∈ U, g x₀ = x₀ := by
    rintro g ⟨hx, hy⟩
    change dist (g x₀) x₀ < (q : ℝ) / 2 at hx
    change dist (g y) y < (q : ℝ) / 2 at hy
    let p : Set (universalHyperbolicSpace.{0} δ hδ) := {x₀, y}
    have hpG : IsGated p := hxy_dc.isGated
    have hg₁ : gate p hpG (g x₀) = x₀ := by
      rcases gate_mem p hpG (g x₀) with hmem | hmem
      · exact hmem
      · have hdeq := dist_eq_dist_gate_add p hpG (g x₀) (Or.inl rfl : x₀ ∈ p)
        rw [mem_singleton_iff.mp hmem, dist_comm y x₀, hxy_dist] at hdeq
        linarith [dist_nonneg (x := g x₀) (y := y)]
    have hg₂ : gate p hpG (g y) = y := by
      rcases gate_mem p hpG (g y) with hmem | hmem
      · have hdeq := dist_eq_dist_gate_add p hpG (g y) (Or.inr rfl : y ∈ p)
        rw [hmem, hxy_dist] at hdeq
        linarith [dist_nonneg (x := g y) (y := x₀)]
      · exact mem_singleton_iff.mp hmem
    have hdecomp := hxy_dc.dist_eq_of_gt_delta (b₁ := g x₀) (b₂ := g y)
      (by rwa [hg₁, hg₂, hxy_dist])
    rw [hg₁, hg₂, g.dist_eq, hxy_dist] at hdecomp
    exact eq_of_dist_eq_zero
      (by linarith [dist_nonneg (x := g x₀) (y := x₀), dist_nonneg (x := y) (y := g y)])
  rw [isOpen_iff_forall_mem_open]
  intro g₀ hg₀
  refine ⟨(fun g : G ↦ g₀⁻¹ * g) ⁻¹' U, fun g hg ↦ ?_,
    hU_open.preimage (continuous_const.mul continuous_id), ?_⟩
  · calc g x₀ = g₀ ((g₀⁻¹ * g) x₀) := by simp
      _ = g₀ x₀ := by rw [hU_fix (g₀⁻¹ * g) hg]
      _ = x₀ := hg₀
  · change g₀⁻¹ * g₀ ∈ U; rwa [inv_mul_cancel]

/-- The isometry group of $\mathbb{H}_\delta$ is a Polish space (`hyperbolicUrysohn.tex:637`). -/
theorem polishSpace_isometryEquiv_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    PolishSpace (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) := by
  have := countable_universalHyperbolicSpace.{0} δ hδ
  exact Metric.polishSpace_isometryEquiv_of_countable_of_isOpen_stabilizer
    (isOpen_stabilizer_universalHyperbolicSpace δ hδ)

/-- The isometry group of $\mathbb{H}_\delta$ is a Baire space. -/
theorem baireSpace_isometryEquiv_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    BaireSpace (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) := by
  have := polishSpace_isometryEquiv_universalHyperbolicSpace δ hδ; infer_instance

/-- The isometry group of $\mathbb{H}_\delta$ has a second-countable topology. -/
theorem secondCountableTopology_isometryEquiv_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    SecondCountableTopology
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) := by
  have := polishSpace_isometryEquiv_universalHyperbolicSpace δ hδ; infer_instance

/-- For any subset `S` of $\mathbb{H}_\delta$, the pointwise stabilizer `fixingSubgroup` in the
isometry group of $\mathbb{H}_\delta$ is a Polish space. -/
theorem polishSpace_fixingSubgroup_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ)
    (S : Set (universalHyperbolicSpace.{0} δ hδ)) :
    PolishSpace (fixingSubgroup
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S) := by
  have := countable_universalHyperbolicSpace.{0} δ hδ
  exact Metric.polishSpace_fixingSubgroup_isometryEquiv
    (isOpen_stabilizer_universalHyperbolicSpace δ hδ) S

/-- For any subset `S` of $\mathbb{H}_\delta$, the pointwise stabilizer `fixingSubgroup` in the
isometry group of $\mathbb{H}_\delta$ is a Baire space. -/
theorem baireSpace_fixingSubgroup_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ)
    (S : Set (universalHyperbolicSpace.{0} δ hδ)) :
    BaireSpace (fixingSubgroup
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S) := by
  have := polishSpace_fixingSubgroup_universalHyperbolicSpace δ hδ S; infer_instance

/-- For any subset `S` of $\mathbb{H}_\delta$, the pointwise stabilizer `fixingSubgroup` in the
isometry group of $\mathbb{H}_\delta$ has a second-countable topology. -/
theorem secondCountableTopology_fixingSubgroup_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ)
    (S : Set (universalHyperbolicSpace.{0} δ hδ)) :
    SecondCountableTopology (fixingSubgroup
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S) := by
  have := polishSpace_fixingSubgroup_universalHyperbolicSpace δ hδ S; infer_instance

/-- Every finite subset `S` of `universalHyperbolicSpace δ hδ` is contained in a finite
$\delta$-closed subset of `universalHyperbolicSpace δ hδ`. -/
theorem exists_finite_isDeltaClosed_superset {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Set (universalHyperbolicSpace.{0} δ hδ)} (hS : S.Finite) :
    ∃ B : Set (universalHyperbolicSpace.{0} δ hδ), B.Finite ∧ IsDeltaClosed δ B ∧ S ⊆ B := by
  classical
  obtain ⟨chain, hmem, hmono, huniv, -⟩ :=
    (isMarkedFraisseLimit_universalHyperbolicSpace.{0} δ hδ).cofinal
  have _ : Fintype S := hS.fintype
  choose idx hidx using fun x : S ↦ mem_iUnion.mp (huniv.symm ▸ mem_univ x.1)
  let N : ℕ := Finset.univ.sup idx
  obtain ⟨hN_fin, hN_dc⟩ := (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mp (hmem N)
  exact ⟨chain N, hN_fin, hN_dc, fun x hx ↦
    hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩

/-- Pointwise stabilizers of finite subsets of $\mathbb{H}_\delta$ are open subgroups of
$\mathrm{Isom}(\mathbb{H}_\delta)$. -/
theorem isOpen_fixingSubgroup_of_finite_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Set (universalHyperbolicSpace.{0} δ hδ)} (hS : S.Finite) :
    IsOpen (fixingSubgroup
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S :
      Set (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)) := by
  classical
  have hEq : (fixingSubgroup
        (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S :
        Set (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)) =
      {g | ∀ x ∈ hS.toFinset, g x = (1 : _ ≃ᵢ _) x} := by
    ext g; simp [mem_fixingSubgroup_iff, IsometryEquiv.smul_def]
  rw [hEq]
  exact Metric.isOpen_isometryEquiv_finset_eq
    (isOpen_stabilizer_universalHyperbolicSpace δ hδ) hS.toFinset 1

/-- Pointwise stabilizers of finite $\delta$-closed subsets form a neighborhood basis of `1` in
`universalHyperbolicSpace δ hδ ≃ᵢ universalHyperbolicSpace δ hδ` (`hyperbolicUrysohn.tex:637`). -/
theorem mem_nhds_one_iff_exists_finite_deltaClosed_fixing {δ : ℝ} (hδ : 0 ≤ δ)
    {U : Set (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)} :
    U ∈ 𝓝 (1 : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) ↔
      ∃ S : Set (universalHyperbolicSpace.{0} δ hδ),
        S.Finite ∧ IsDeltaClosed δ S ∧
          (fixingSubgroup
            (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S :
            Set (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)) ⊆ U := by
  rw [Metric.mem_nhds_isometryEquiv_iff_finset_eq
    (isOpen_stabilizer_universalHyperbolicSpace δ hδ)]
  constructor
  · rintro ⟨F, hFU⟩
    obtain ⟨B, hB_fin, hB_dc, hFB⟩ := exists_finite_isDeltaClosed_superset hδ F.finite_toSet
    exact ⟨B, hB_fin, hB_dc, fun g hg ↦
      hFU fun x hx ↦ (mem_fixingSubgroup_iff _).mp hg x (hFB hx)⟩
  · rintro ⟨S, hS_fin, -, hSU⟩
    classical
    exact ⟨hS_fin.toFinset, fun g hg ↦ hSU
      ((mem_fixingSubgroup_iff _).mpr fun x hx ↦ hg x (hS_fin.mem_toFinset.mpr hx))⟩

end PolishIsometryGroup

/-! ### Auxiliary Graph $E_R$, Forest Structure, and $T_R$-Trees -/

section AuxGraphAndForest

/-- The auxiliary graph $(\mathbb{H}_\delta, E_R)$ on `universalHyperbolicSpace δ hδ` for
$R \subseteq \mathbb{Q}$, with an edge between distinct `x, y` iff $d(x, y) \in R$ and
`{x, y}` is $\delta$-closed (`hyperbolicUrysohn.tex:645`). -/
def auxGraph (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ) :
    SimpleGraph (universalHyperbolicSpace.{0} δ hδ) where
  Adj x y := x ≠ y ∧ (∃ q ∈ R, dist x y = (q : ℝ)) ∧
    IsDeltaClosed δ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ))
  symm := ⟨fun x y ⟨hne, ⟨q, hqR, hdist⟩, hdc⟩ ↦
    ⟨hne.symm, ⟨q, hqR, by rw [dist_comm, hdist]⟩, by rwa [pair_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma auxGraph_adj_def (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (x y : universalHyperbolicSpace.{0} δ hδ) :
    (auxGraph δ hδ R).Adj x y =
      (x ≠ y ∧ (∃ q ∈ R, dist x y = (q : ℝ)) ∧
        IsDeltaClosed δ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ))) := by rfl

@[simp, grind =]
lemma auxGraph_adj_iff {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {x y : universalHyperbolicSpace.{0} δ hδ} :
    (auxGraph δ hδ R).Adj x y ↔
      x ≠ y ∧ (∃ q ∈ R, dist x y = (q : ℝ)) ∧
        IsDeltaClosed δ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)) := by rfl

/-- Every edge of `auxGraph δ hδ R` has length strictly greater than $\delta$ whenever
$R \subseteq \mathbb{Q}_{> \delta}$. -/
lemma dist_gt_delta_of_auxGraph_adj {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {x y : universalHyperbolicSpace.{0} δ hδ}
    (hadj : (auxGraph δ hδ R).Adj x y) : δ < dist x y := by
  obtain ⟨-, ⟨q, hqR, hdist⟩, -⟩ := hadj
  exact hdist ▸ hR q hqR

/-- Isometries of $\mathbb{H}_\delta$ preserve and reflect adjacency in `auxGraph δ hδ R`
(`hyperbolicUrysohn.tex:646`). -/
lemma auxGraph_adj_map_iff {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
    {x y : universalHyperbolicSpace.{0} δ hδ} :
    (auxGraph δ hδ R).Adj (g x) (g y) ↔ (auxGraph δ hδ R).Adj x y := by
  simp only [auxGraph_adj_iff, g.injective.ne_iff, g.dist_eq]
  rw [← image_pair g x y, isDeltaClosed_image_isometryEquiv_iff]

/-- Graph automorphism of `auxGraph δ hδ R` induced by a self-isometry of $\mathbb{H}_\delta$. -/
def auxGraphIso (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) :
    auxGraph δ hδ R ≃g auxGraph δ hδ R where
  toEquiv := g.toEquiv
  map_rel_iff' := auxGraph_adj_map_iff g

@[simp]
lemma auxGraphIso_apply {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
    (x : universalHyperbolicSpace.{0} δ hδ) :
    auxGraphIso δ hδ R g x = g x := by rfl

/-- Leaf-extension lemma (`hyperbolicUrysohn.tex:654`): extending a $\delta$-closed,
$\delta$-separated subset `A` by an `auxGraph δ hδ R`-edge from `x ∈ A` to `y ∉ A` (for
$R \subseteq \mathbb{Q}_{> \delta}$) yields a $\delta$-closed, $\delta$-separated set `insert y A`
in which `x` is the gate of `y`. -/
theorem isDeltaClosed_insert_of_auxGraph_adj {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ))
    {A : Set (universalHyperbolicSpace.{0} δ hδ)} (hA : IsDeltaClosed δ A)
    (hsepA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → δ < dist u v)
    {x y : universalHyperbolicSpace.{0} δ hδ} (hx : x ∈ A) (hy : y ∉ A)
    (hadj : (auxGraph δ hδ R).Adj x y) :
    IsDeltaClosed δ (insert y A) ∧
      gate A hA.isGated y = x ∧
      (∀ a ∈ A, dist y a = dist y x + dist x a) ∧
      ∀ u ∈ insert y A, ∀ v ∈ insert y A, u ≠ v → δ < dist u v := by
  have hxy_dc : IsDeltaClosed δ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)) := hadj.2.2
  have hxy_gt : δ < dist x y := dist_gt_delta_of_auxGraph_adj hR hadj
  have hinter : A ∩ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)) = {x} := by
    ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hzA, rfl | rfl⟩
      · rfl
      · exact False.elim (hy hzA)
    · rintro rfl; exact ⟨hx, Or.inl rfl⟩
  have hunion : A ∪ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)) = insert y A := by
    ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (hzA | rfl | rfl)
      · exact Or.inr hzA
      · exact Or.inr hx
      · exact Or.inl rfl
    · rintro (rfl | hzA)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hzA
  have hball_sep : ∀ z ∈ A ∪ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)),
      (∃ c ∈ A ∩ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)), dist z c ≤ δ) →
        z ∈ A ∩ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ)) := by
    rw [hinter]; rintro z hz ⟨c, hc, hdist⟩
    rw [mem_singleton_iff.mp hc] at hdist; rw [mem_singleton_iff]
    rcases hz with hzA | (rfl | rfl)
    · by_contra hzx; exact (hsepA z hzA x hx hzx).not_ge hdist
    · rfl
    · rw [dist_comm] at hdist; exact False.elim (hxy_gt.not_ge hdist)
  have hdc_ins : IsDeltaClosed δ (insert y A) :=
    hunion ▸ hA.union_of_closedBall_inter hxy_dc ⟨x, hx, Or.inl rfl⟩ hball_sep
  have hgate : gate A hA.isGated y = x := by
    have hmem := hA.gate_mem_inter hxy_dc ⟨x, hx, Or.inl rfl⟩ (Or.inr rfl)
    rwa [hinter, mem_singleton_iff] at hmem
  have hdist_eq : ∀ a ∈ A, dist y a = dist y x + dist x a := fun a ha ↦ by
    have h := dist_eq_dist_gate_add A hA.isGated y ha; rwa [hgate] at h
  refine ⟨hdc_ins, hgate, hdist_eq, fun u hu v hv huv ↦ ?_⟩
  rcases hu with rfl | huA <;> rcases hv with rfl | hvA
  · exact False.elim (huv rfl)
  · rw [hdist_eq v hvA, dist_comm u x]; linarith [dist_nonneg (x := x) (y := v)]
  · rw [dist_comm, hdist_eq u huA, dist_comm v x]; linarith [dist_nonneg (x := x) (y := u)]
  · exact hsepA u huA v hvA huv

private lemma walk_support_getLastD_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (d : V) : p.support.getLastD d = v := by
  induction p generalizing d with
  | nil => rfl
  | @cons a b c _ q ih =>
    cases q with
    | nil => rfl
    | cons _ _ => exact ih b

private lemma isPath_auxGraph_props {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {u v : universalHyperbolicSpace.{0} δ hδ}
    {p : (auxGraph δ hδ R).Walk u v} (hp : p.IsPath) :
    IsDeltaClosed δ {z | z ∈ p.support} ∧
      (∀ x ∈ p.support, ∀ y ∈ p.support, x ≠ y → δ < dist x y) ∧
      IsGeodeticTuple p.support := by
  induction p with
  | @nil w =>
    rw [SimpleGraph.Walk.support_nil]
    have hset : {z : universalHyperbolicSpace.{0} δ hδ | z ∈ ([w] : List _)} = {w} := by ext z; simp
    refine ⟨hset ▸ isDeltaClosed_singleton hδ w, fun x hx y hy hxy ↦ ?_,
      isGeodeticTuple_singleton w⟩
    exact False.elim (hxy ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))
  | @cons a b c hadj q ih =>
    obtain ⟨hq_path, ha_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp
    obtain ⟨hq_dc, hq_sep, hq_geo⟩ := ih hq_path
    have hset :
        {z : universalHyperbolicSpace.{0} δ hδ |
          z ∈ (SimpleGraph.Walk.cons hadj q).support} =
        insert a {z | z ∈ q.support} := by ext z; simp
    obtain ⟨hdc, -, hdist_eq, hsep⟩ := isDeltaClosed_insert_of_auxGraph_adj hR hq_dc hq_sep
      q.start_mem_support ha_notMem hadj.symm
    refine ⟨hset ▸ hdc, fun x hx y hy hxy ↦ hsep x (hset ▸ hx) y (hset ▸ hy) hxy, ?_⟩
    rw [SimpleGraph.Walk.support_cons]
    have hac : dist a c = dist a b + dist b c := hdist_eq c q.end_mem_support
    cases q with
    | nil => rw [SimpleGraph.Walk.support_nil]; exact isGeodeticTuple_pair a b
    | cons hadj' r =>
      have hgl : r.support.getLastD b = c := walk_support_getLastD_eq r b
      have hgl' : (SimpleGraph.Walk.cons hadj' r).support.getLastD a = c :=
        walk_support_getLastD_eq (SimpleGraph.Walk.cons hadj' r) a
      rw [SimpleGraph.Walk.support_cons, isGeodeticTuple_cons_def] at hq_geo
      rw [isGeodeticTuple_cons_def, hgl', SimpleGraph.Walk.support_cons,
        polygonalLength_cons_cons, ← hq_geo, hgl]
      exact hac

/-- For $R \subseteq \mathbb{Q}_{> \delta}$, the vertex set of every simple path in
`auxGraph δ hδ R` is $\delta$-closed in $\mathbb{H}_\delta$. -/
theorem isDeltaClosed_support_of_isPath_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {u v : universalHyperbolicSpace.{0} δ hδ}
    {p : (auxGraph δ hδ R).Walk u v} (hp : p.IsPath) :
    IsDeltaClosed δ {z | z ∈ p.support} :=
  (isPath_auxGraph_props hδ hR hp).1

/-- Distinct vertices along a simple path in `auxGraph δ hδ R` ($R \subseteq \mathbb{Q}_{> \delta}$)
lie at distance strictly greater than $\delta$. -/
theorem dist_gt_delta_of_isPath_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {u v : universalHyperbolicSpace.{0} δ hδ}
    {p : (auxGraph δ hδ R).Walk u v} (hp : p.IsPath)
    {x y : universalHyperbolicSpace.{0} δ hδ} (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : x ≠ y) : δ < dist x y :=
  (isPath_auxGraph_props hδ hR hp).2.1 x hx y hy hxy

/-- Every simple path in `auxGraph δ hδ R` ($R \subseteq \mathbb{Q}_{> \delta}$) is a geodetic
tuple in $\mathbb{H}_\delta$. -/
theorem isGeodeticTuple_support_of_isPath_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {u v : universalHyperbolicSpace.{0} δ hδ}
    {p : (auxGraph δ hδ R).Walk u v} (hp : p.IsPath) :
    IsGeodeticTuple p.support :=
  (isPath_auxGraph_props hδ hR hp).2.2

/-- Along any simple path in `auxGraph δ hδ R` ($R \subseteq \mathbb{Q}_{> \delta}$), the metric
distance between the endpoints equals the polygonal length of the path. -/
theorem dist_eq_polygonalLength_of_isPath_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {u v : universalHyperbolicSpace.{0} δ hδ}
    {p : (auxGraph δ hδ R).Walk u v} (hp : p.IsPath) :
    dist u v = polygonalLength p.support := by
  have hgeo := isGeodeticTuple_support_of_isPath_auxGraph hδ hR hp
  cases p with
  | nil => simp
  | cons _ q =>
    rwa [SimpleGraph.Walk.support_cons, isGeodeticTuple_cons_def,
      walk_support_getLastD_eq q] at hgeo

/-- **Lemma 6.1 (acyclicity).** For any $R \subseteq \mathbb{Q}_{> \delta}$,
the auxiliary graph `auxGraph δ hδ R` is acyclic (a forest). -/
theorem isAcyclic_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) : (auxGraph δ hδ R).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen3
  | @cons _ v _ hadj₁ p =>
    obtain ⟨hp_path, -⟩ := (SimpleGraph.Walk.cons_isCycle_iff p hadj₁).mp hc
    have hprev_path : p.reverse.IsPath := hp_path.reverse
    have hprev_len : 2 ≤ p.reverse.length := by simpa using hlen3
    cases hrev : p.reverse with
    | nil => rw [hrev] at hprev_len; simp at hprev_len
    | @cons _ w _ hadj₂ r =>
      rw [hrev] at hprev_path hprev_len
      obtain ⟨hr_path, hu_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj₂ r).mp hprev_path
      have hr_len : 1 ≤ r.length := by simpa using hprev_len
      have hwv_ne : w ≠ v := by
        rintro rfl
        cases hr_path.nil_iff_eq.mpr rfl
        simp at hr_len
      let X₀ : Set (universalHyperbolicSpace.{0} δ hδ) := {z | z ∈ r.support}
      have hX₀_dc : IsDeltaClosed δ X₀ := isDeltaClosed_support_of_isPath_auxGraph hδ hR hr_path
      have hgate_v : gate X₀ hX₀_dc.isGated u = v := by
        have hm := hX₀_dc.gate_mem_inter hadj₁.2.2 ⟨v, r.end_mem_support, Or.inr rfl⟩ (Or.inl rfl)
        exact hm.2.elim (fun hEq ↦ False.elim (hu_notMem (hEq ▸ hm.1))) mem_singleton_iff.mp
      have hgate_w : gate X₀ hX₀_dc.isGated u = w := by
        have hm := hX₀_dc.gate_mem_inter hadj₂.2.2 ⟨w, r.start_mem_support, Or.inr rfl⟩ (Or.inl rfl)
        exact hm.2.elim (fun hEq ↦ False.elim (hu_notMem (hEq ▸ hm.1))) mem_singleton_iff.mp
      exact hwv_ne (hgate_w.symm.trans hgate_v)

private def starDepth (n : ℕ) (q : ℚ) : Option (Fin n) → ℝ
  | none => 0
  | some _ => (q : ℝ)

private lemma starDepth_nonneg {n : ℕ} {q : ℚ} (hq : 0 < q) (a : Option (Fin n)) :
    0 ≤ starDepth n q a := by
  cases a with
  | none => exact le_rfl
  | some _ => dsimp [starDepth]; exact_mod_cast hq.le

@[instance_reducible]
private noncomputable def starMetricSpace (n : ℕ) {q : ℚ} (hq : 0 < q) :
    MetricSpace (Option (Fin n)) where
  dist a b := if a = b then 0 else starDepth n q a + starDepth n q b
  dist_self a := by simp
  dist_comm a b := by
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h, add_comm]
  dist_triangle a b c := by
    have ha := starDepth_nonneg hq a
    have hb := starDepth_nonneg hq b
    have hc := starDepth_nonneg hq c
    by_cases hac : a = c
    · subst hac; simp only [↓reduceIte]; positivity
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · by_cases hbc : b = c
        · subst hbc; simp [hab]
        · simp only [hac, hab, hbc, ↓reduceIte]; linarith
  eq_of_dist_eq_zero {a b} h := by
    by_contra hab
    simp only [hab, ↓reduceIte] at h
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    cases a <;> cases b <;> first | exact hab rfl | (simp [starDepth] at h; linarith)

private lemma starDist_eq (n : ℕ) {q : ℚ} (hq : 0 < q) (a b : Option (Fin n)) :
    @dist (Option (Fin n)) (starMetricSpace n hq).toDist a b =
      if a = b then 0 else starDepth n q a + starDepth n q b := rfl

private lemma starSpace_isDeltaHyperbolic (n : ℕ) {q : ℚ} (hq : 0 < q) {δ : ℝ} (hδ : 0 ≤ δ) :
    @Metric.IsDeltaHyperbolic (Option (Fin n)) (starMetricSpace n hq).toPseudoMetricSpace δ := by
  let _ : MetricSpace (Option (Fin n)) := starMetricSpace n hq
  refine (Metric.isDeltaHyperbolic_iff_four_point.mpr ⟨le_rfl, fun p₁ p₂ p₃ p₄ ↦ ?_⟩).mono hδ
  rw [mul_zero, add_zero]
  by_cases h13 : p₁ = p₃
  · subst h13; rw [dist_self, zero_add]
    exact (dist_triangle p₂ p₁ p₄).trans (by rw [dist_comm p₂ p₁]; exact le_max_left _ _)
  · by_cases h24 : p₂ = p₄
    · subst h24; rw [dist_self, add_zero]
      exact (dist_triangle p₁ p₂ p₃).trans (le_max_right _ _)
    · have hlhs : dist p₁ p₃ + dist p₂ p₄ =
          starDepth n q p₁ + starDepth n q p₃ + (starDepth n q p₂ + starDepth n q p₄) := by
        simp [starDist_eq n hq, h13, h24]
      by_cases hleft : p₁ ≠ p₂ ∧ p₃ ≠ p₄
      · have hr₁ : dist p₁ p₂ + dist p₃ p₄ =
            starDepth n q p₁ + starDepth n q p₂ + (starDepth n q p₃ + starDepth n q p₄) := by
          simp [starDist_eq n hq, hleft.1, hleft.2]
        linarith [le_max_left (dist p₁ p₂ + dist p₃ p₄) (dist p₁ p₄ + dist p₂ p₃)]
      · have hright : p₁ ≠ p₄ ∧ p₂ ≠ p₃ := by
          rw [not_and_or, not_ne_iff, not_ne_iff] at hleft
          rcases hleft with rfl | rfl
          · exact ⟨h24, h13⟩
          · exact ⟨h13, h24⟩
        have hr₂ : dist p₁ p₄ + dist p₂ p₃ =
            starDepth n q p₁ + starDepth n q p₄ + (starDepth n q p₂ + starDepth n q p₃) := by
          simp [starDist_eq n hq, hright.1, hright.2]
        linarith [le_max_right (dist p₁ p₂ + dist p₃ p₄) (dist p₁ p₄ + dist p₂ p₃)]

private lemma starSpace_hasRatDist (n : ℕ) {q : ℚ} (hq : 0 < q) :
    @HasRatDist (Option (Fin n)) (starMetricSpace n hq).toPseudoMetricSpace := by
  let _ : MetricSpace (Option (Fin n)) := starMetricSpace n hq
  intro a b
  by_cases hab : a = b
  · subst hab; exact ⟨0, by simp⟩
  · cases a with
    | none =>
      cases b with
      | none => exact False.elim (hab rfl)
      | some _ => exact ⟨q, by simp [starDist_eq n hq, starDepth]⟩
    | some i =>
      cases b with
      | none => exact ⟨q, by simp [starDist_eq n hq, starDepth]⟩
      | some j =>
        refine ⟨2 * q, ?_⟩
        rw [starDist_eq n hq, ite_eq_right hab]
        dsimp [starDepth]
        push_cast
        ring

private lemma starSpace_edge_isDeltaClosed (n : ℕ) {q : ℚ} (hq : 0 < q) {δ : ℝ} (hδ : 0 ≤ δ)
    (i : Fin n) :
    @IsDeltaClosed (Option (Fin n)) (starMetricSpace n hq).toPseudoMetricSpace δ
      ({(none : Option (Fin n)), some i} : Set (Option (Fin n))) := by
  let _ : MetricSpace (Option (Fin n)) := starMetricSpace n hq
  let E : Set (Option (Fin n)) := {(none : Option (Fin n)), some i}
  have hgate_out : ∀ b : Option (Fin n), b ∉ E → IsGate E b (none : Option (Fin n)) := by
    intro b hb
    cases b with
    | none => exact False.elim (hb (Or.inl rfl))
    | some j =>
      have hne : (some j : Option (Fin n)) ≠ some i :=
        fun h ↦ hb (Or.inr (congrArg some (Option.some.inj h)))
      refine ⟨Or.inl rfl, fun a ha ↦ ?_⟩
      rcases ha with rfl | ha'
      · simp
      · rw [mem_singleton_iff.mp ha']
        simp [starDist_eq n hq, hne, starDepth]
  refine ⟨⟨⟨(none : Option (Fin n)), Or.inl rfl⟩, fun b ↦ ?_⟩,
    fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩
  · exact if hb : b ∈ E then ⟨b, isGate_self_of_mem hb⟩ else ⟨none, hgate_out b hb⟩
  · rw [hg₁.unique (hgate_out b₁ hb₁), hg₂.unique (hgate_out b₂ hb₂), dist_self] at hgt
    exact False.elim (hgt.not_ge hδ)

/-- **Lemma 6.1 (infinite valency).** For any nonempty
$R \subseteq \mathbb{Q}_{> \delta}$, every vertex of `auxGraph δ hδ R` has infinitely many
neighbors. -/
theorem infinite_neighborSet_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) (hRne : R.Nonempty)
    (x : universalHyperbolicSpace.{0} δ hδ) :
    ((auxGraph δ hδ R).neighborSet x).Infinite := by
  obtain ⟨q, hqR⟩ := hRne
  have hq_pos : 0 < q := by exact_mod_cast (hδ.trans_lt (hR q hqR))
  intro hfin
  classical
  let m := hfin.toFinset.card
  let _ : MetricSpace (Option (Fin (m + 1))) := starMetricSpace (m + 1) hq_pos
  let emb : ({x} : Set (universalHyperbolicSpace.{0} δ hδ)) → Option (Fin (m + 1)) := fun _ ↦ none
  have hemb_iso : Isometry emb := Isometry.of_dist_eq fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
    cases mem_singleton_iff.mp h₁; cases mem_singleton_iff.mp h₂; simp
  have hemb_range : Set.range emb = ({(none : Option (Fin (m + 1)))} : Set _) := by
    ext z; exact ⟨by rintro ⟨_, rfl⟩; rfl,
      fun hz ↦ mem_singleton_iff.mp hz ▸ ⟨⟨x, rfl⟩, rfl⟩⟩
  obtain ⟨k, hk_iso, hk_dc, hk_ext⟩ := exists_strong_extension_universalHyperbolicSpace.{0, 0} hδ
    (finite_singleton x) (isDeltaClosed_singleton hδ x) (Option (Fin (m + 1)))
    (starSpace_isDeltaHyperbolic (m + 1) hq_pos hδ)
    (starSpace_hasRatDist (m + 1) hq_pos)
    emb hemb_iso (hemb_range ▸ isDeltaClosed_singleton hδ _)
  have hk_none : k (none : Option (Fin (m + 1))) = x := hk_ext ⟨x, rfl⟩
  have hadj_leaf : ∀ j : Fin (m + 1),
      k (some j) ∈ (auxGraph δ hδ R).neighborSet x := fun j ↦ by
    rw [SimpleGraph.mem_neighborSet, auxGraph_adj_iff]
    have hne_B : (none : Option (Fin (m + 1))) ≠ some j := by simp
    have hdist_j : dist x (k (some j)) = (q : ℝ) := by
      rw [← hk_none, hk_iso.dist_eq]; simp [starDist_eq (m + 1) hq_pos, starDepth]
    let E : Set (Option (Fin (m + 1))) := {none, some j}
    have hE_dc : IsDeltaClosed δ E := starSpace_edge_isDeltaClosed (m + 1) hq_pos hδ j
    have hImg : k '' E = {x, k (some j)} := by rw [image_pair, hk_none]
    have hPreEq : ((↑) : Set.range k → universalHyperbolicSpace.{0} δ hδ) ⁻¹' (k '' E) =
        hk_iso.isometryEquivOnRange '' E := by
      ext ⟨z, _⟩
      exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩,
        by rintro ⟨w, hw, hwz⟩; exact ⟨w, hw, congrArg Subtype.val hwz⟩⟩
    have hSub_dc : IsDeltaClosed δ
        (((↑) : Set.range k → universalHyperbolicSpace.{0} δ hδ) ⁻¹' (k '' E)) := by
      rw [hPreEq]; exact hE_dc.image_isometryEquiv hk_iso.isometryEquivOnRange
    exact ⟨fun hEq ↦ hne_B (hk_iso.injective (hk_none.trans hEq)),
      ⟨q, hqR, hdist_j⟩, hImg ▸ hSub_dc.trans (image_subset_range k E) hk_dc⟩
  let f : Fin (m + 1) → hfin.toFinset :=
    fun j ↦ ⟨k (some j), hfin.mem_toFinset.mpr (hadj_leaf j)⟩
  have hf_inj : Injective f := fun i j hij ↦
    Option.some.inj (hk_iso.injective (congrArg Subtype.val hij))
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp [m] at hcard

/-- For any nonempty $R \subseteq \mathbb{Q}_{> \delta}$, every vertex of `auxGraph δ hδ R` has
countably infinite degree (`Nonempty (_ ≃ ℕ)`). -/
theorem nonempty_equiv_nat_neighborSet_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) (hRne : R.Nonempty)
    (x : universalHyperbolicSpace.{0} δ hδ) :
    Nonempty (↥((auxGraph δ hδ R).neighborSet x) ≃ ℕ) := by
  have _ : Countable (universalHyperbolicSpace.{0} δ hδ) :=
    countable_universalHyperbolicSpace.{0} δ hδ
  have _ : Infinite ↥((auxGraph δ hδ R).neighborSet x) :=
    (infinite_neighborSet_auxGraph hδ hR hRne x).to_subtype
  exact nonempty_equiv_of_countable

private lemma isDeltaClosed_of_pathConnected_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hX_ne : X.Nonempty)
    (hX_path : ∀ ⦃x y : universalHyperbolicSpace.{0} δ hδ⦄, x ∈ X → y ∈ X →
      ∃ p : (auxGraph δ hδ R).Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ X) :
    IsDeltaClosed δ X := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hX_gated : IsGated X := by
    refine ⟨⟨x₀, hx₀⟩, fun a ↦ ?_⟩
    obtain ⟨C, hC_fin, hC_dc, haC⟩ :=
      exists_finite_isDeltaClosed_superset hδ ((finite_singleton x₀).insert a)
    have ha_mem : a ∈ C := haC (Or.inl rfl)
    have hx₀_mem : x₀ ∈ C := haC (Or.inr rfl)
    have hXC_fin : (X ∩ C).Finite := hC_fin.subset inter_subset_right
    have hXC_ne : (X ∩ C).Nonempty := ⟨x₀, hx₀, hx₀_mem⟩
    have hproj : ∀ x ∈ X,
        gate C hC_dc.isGated x ∈ X ∩ C ∧ dist a (gate C hC_dc.isGated x) ≤ dist a x := by
      intro x hx
      obtain ⟨p, hp, hpX⟩ := hX_path hx hx₀
      let P : Set (universalHyperbolicSpace.{0} δ hδ) := {z | z ∈ p.support}
      have hP_dc : IsDeltaClosed δ P := isDeltaClosed_support_of_isPath_auxGraph hδ hR hp
      let gx := gate C hC_dc.isGated x
      have htri : IsGeodeticTriple x gx x₀ :=
        isGeodeticTriple_iff.mpr (dist_eq_dist_gate_add C hC_dc.isGated x hx₀_mem)
      have hgx_P : gx ∈ P :=
        isMetricConvex_iff.mp hP_dc.isMetricConvex p.start_mem_support p.end_mem_support htri
      have hxa := dist_eq_dist_gate_add C hC_dc.isGated x ha_mem
      rw [dist_comm x a, dist_comm gx a] at hxa
      exact ⟨⟨hpX gx hgx_P, gate_mem C hC_dc.isGated x⟩,
        by linarith [dist_nonneg (x := x) (y := gx)]⟩
    obtain ⟨g₀, hg₀_mem, hg₀_min⟩ :=
      Finset.exists_min_image hXC_fin.toFinset (fun z ↦ dist a z)
        (hXC_fin.toFinset_nonempty.mpr hXC_ne)
    have hg₀_XC : g₀ ∈ X ∩ C := hXC_fin.mem_toFinset.mp hg₀_mem
    have hg₀_le : ∀ x ∈ X, dist a g₀ ≤ dist a x := fun x hx ↦
      (hg₀_min _ (hXC_fin.mem_toFinset.mpr (hproj x hx).1)).trans (hproj x hx).2
    refine ⟨g₀, hg₀_XC.1, fun y hy ↦ ?_⟩
    obtain ⟨q, hq, hqX⟩ := hX_path hg₀_XC.1 hy
    let Q : Set (universalHyperbolicSpace.{0} δ hδ) := {z | z ∈ q.support}
    have hQ_dc : IsDeltaClosed δ Q := isDeltaClosed_support_of_isPath_auxGraph hδ hR hq
    set gQ := gate Q hQ_dc.isGated a
    have hle : dist a g₀ ≤ dist a gQ := hg₀_le gQ (hqX gQ (gate_mem Q hQ_dc.isGated a))
    have heq_g₀ : dist a g₀ = dist a gQ + dist gQ g₀ :=
      dist_eq_dist_gate_add Q hQ_dc.isGated a (q.start_mem_support : g₀ ∈ Q)
    have hgQ_eq : gQ = g₀ :=
      eq_of_dist_eq_zero (by linarith [dist_nonneg (x := gQ) (y := g₀)])
    have heq_y : dist a y = dist a gQ + dist gQ y :=
      dist_eq_dist_gate_add Q hQ_dc.isGated a (q.end_mem_support : y ∈ Q)
    rwa [hgQ_eq] at heq_y
  refine ⟨hX_gated, fun b₁ b₂ g₁ g₂ _ _ hg₁ hg₂ hgt ↦ ?_⟩
  obtain ⟨r, hr, hrX⟩ := hX_path hg₁.mem hg₂.mem
  let P : Set (universalHyperbolicSpace.{0} δ hδ) := {z | z ∈ r.support}
  have hP_dc : IsDeltaClosed δ P := isDeltaClosed_support_of_isPath_auxGraph hδ hR hr
  exact hP_dc.dist_eq_of_isGate
    ⟨r.start_mem_support, fun z hz ↦ hg₁.dist_eq (hrX z hz)⟩
    ⟨r.end_mem_support, fun z hz ↦ hg₂.dist_eq (hrX z hz)⟩ hgt

/-- **Lemma 6.1 (connected induced subgraphs).** For any
$R \subseteq \mathbb{Q}_{> \delta}$, every subset $X \subseteq \mathbb{H}_\delta$ whose induced
subgraph in `auxGraph δ hδ R` is connected is $\delta$-closed in $\mathbb{H}_\delta$. -/
theorem isDeltaClosed_of_connected_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hconn : ((auxGraph δ hδ R).induce X).Connected) :
    IsDeltaClosed δ X := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  refine isDeltaClosed_of_pathConnected_auxGraph hδ hR ⟨x₀, hx₀⟩ fun x y hx hy ↦ ?_
  obtain ⟨p, hp⟩ := (hconn ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  let emb : (auxGraph δ hδ R).induce X ↪g auxGraph δ hδ R := SimpleGraph.Embedding.induce X
  let q := p.map emb.toHom
  have hsupp : q.support = p.support.map emb.toHom := SimpleGraph.Walk.support_map emb.toHom p
  have hqX : ∀ z ∈ q.support, z ∈ X := by
    intro z hz; rw [hsupp, List.mem_map] at hz; obtain ⟨w, -, hwz⟩ := hz; exact hwz ▸ w.2
  exact ⟨q, hp.map emb.injective, hqX⟩

/-- **Lemma 6.1 (arbitrary connected subgraphs).** For any
$R \subseteq \mathbb{Q}_{> \delta}$ and any connected subgraph `H` of `auxGraph δ hδ R`, the
vertex set `H.verts` is $\delta$-closed in $\mathbb{H}_\delta$. -/
theorem isDeltaClosed_verts_of_connected_subgraph_auxGraph {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {H : (auxGraph δ hδ R).Subgraph} (hconn : H.Connected) :
    IsDeltaClosed δ H.verts := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  refine isDeltaClosed_of_pathConnected_auxGraph hδ hR ⟨x₀, hx₀⟩ fun x y hx hy ↦ ?_
  obtain ⟨p, hp⟩ := (hconn ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  let q := p.map H.hom
  have hsupp : q.support = p.support.map H.hom := SimpleGraph.Walk.support_map H.hom p
  have hqX : ∀ z ∈ q.support, z ∈ H.verts := by
    intro z hz; rw [hsupp, List.mem_map] at hz; obtain ⟨w, -, hwz⟩ := hz; exact hwz ▸ w.2
  exact ⟨q, hp.map Subtype.val_injective, hqX⟩

/-- **Definition 6.3.** For $R \subseteq \mathbb{Q}$, a subset
$X \subseteq \mathbb{H}_\delta$ is a *$T_R$-tree* if it is the vertex set of a connected component
of `auxGraph δ hδ R`. -/
def IsTRTree (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (X : Set (universalHyperbolicSpace.{0} δ hδ)) : Prop :=
  ∃ C : (auxGraph δ hδ R).ConnectedComponent, X = C.supp

lemma isTRTree_def (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (X : Set (universalHyperbolicSpace.{0} δ hδ)) :
    IsTRTree δ hδ R X = (∃ C : (auxGraph δ hδ R).ConnectedComponent, X = C.supp) := by rfl

@[simp, grind =]
lemma isTRTree_iff {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)} :
    IsTRTree δ hδ R X ↔
      ∃ x : universalHyperbolicSpace.{0} δ hδ, X = {y | (auxGraph δ hδ R).Reachable x y} := by
  constructor
  · rintro ⟨C, rfl⟩
    induction C using SimpleGraph.ConnectedComponent.ind with | h x =>
    refine ⟨x, ?_⟩; ext y
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm]
    rfl
  · rintro ⟨x, rfl⟩
    refine ⟨(auxGraph δ hδ R).connectedComponentMk x, ?_⟩; ext y
    rw [mem_ofPred_eq, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]

/-- For every `x : universalHyperbolicSpace δ hδ`, its `auxGraph δ hδ R`-reachable component is a
$T_R$-tree. -/
theorem isTRTree_reachable (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ)
    (x : universalHyperbolicSpace.{0} δ hδ) :
    IsTRTree δ hδ R {y | (auxGraph δ hδ R).Reachable x y} :=
  isTRTree_iff.mpr ⟨x, rfl⟩

/-- Self-isometries of $\mathbb{H}_\delta$ map $T_R$-trees to $T_R$-trees. -/
theorem IsTRTree.image_isometryEquiv {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)} (hX : IsTRTree δ hδ R X)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) :
    IsTRTree δ hδ R (g '' X) := by
  obtain ⟨x, rfl⟩ := isTRTree_iff.mp hX
  refine isTRTree_iff.mpr ⟨g x, ?_⟩
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩; exact (auxGraphIso δ hδ R g).reachable_iff.mpr hy
  · intro hz
    refine ⟨g.symm z, (auxGraphIso δ hδ R g).reachable_iff.mp ?_, g.apply_symm_apply z⟩
    simpa [auxGraphIso_apply] using hz

/-- Every $T_R$-tree induces a connected subgraph of `auxGraph δ hδ R`. -/
theorem IsTRTree.connected {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {X : Set (universalHyperbolicSpace.{0} δ hδ)} (hX : IsTRTree δ hδ R X) :
    ((auxGraph δ hδ R).induce X).Connected := by
  obtain ⟨x₀, rfl⟩ := isTRTree_iff.mp hX
  let X₀ : Set (universalHyperbolicSpace.{0} δ hδ) := {y | (auxGraph δ hδ R).Reachable x₀ y}
  refine @SimpleGraph.Connected.mk _ ((auxGraph δ hδ R).induce X₀) ?_
    ⟨⟨x₀, SimpleGraph.Reachable.refl x₀⟩⟩
  intro u v
  refine (u.2.symm.trans v.2).elim fun w ↦ ?_
  exact (w.induce X₀ fun z hz ↦
    u.2.trans (w.reachable_of_mem_support w.start_mem_support hz)).reachable

/-- For $R \subseteq \mathbb{Q}_{> \delta}$, every $T_R$-tree is a graph-theoretic tree
(`SimpleGraph.IsTree`). -/
theorem IsTRTree.isTree {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hX : IsTRTree δ hδ R X) :
    ((auxGraph δ hδ R).induce X).IsTree :=
  ⟨hX.connected, (isAcyclic_auxGraph hδ hR).induce X⟩

/-- **Remark 6.4.** For $R \subseteq \mathbb{Q}_{> \delta}$,
every $T_R$-tree is $\delta$-closed in $\mathbb{H}_\delta$. -/
theorem IsTRTree.isDeltaClosed {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hX : IsTRTree δ hδ R X) :
    IsDeltaClosed δ X :=
  isDeltaClosed_of_connected_auxGraph hδ hR hX.connected

/-- **Remark 6.4 (geodetic embedding).** Every simple path inside
a $T_R$-tree ($R \subseteq \mathbb{Q}_{> \delta}$) embeds as a geodetic tuple in
$\mathbb{H}_\delta$. -/
theorem IsTRTree.isGeodeticTuple_of_isPath {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {X : Set (universalHyperbolicSpace.{0} δ hδ)}
    (_hX : IsTRTree δ hδ R X) {u v : X}
    {p : ((auxGraph δ hδ R).induce X).Walk u v} (hp : p.IsPath) :
    IsGeodeticTuple (p.support.map Subtype.val) := by
  let emb : (auxGraph δ hδ R).induce X ↪g auxGraph δ hδ R := SimpleGraph.Embedding.induce X
  have hp' : (p.map emb.toHom).IsPath := hp.map emb.injective
  have hsupp : (p.map emb.toHom).support = p.support.map Subtype.val :=
    SimpleGraph.Walk.support_map emb.toHom p
  exact hsupp ▸ isGeodeticTuple_support_of_isPath_auxGraph hδ hR hp'

/-- When $R \subseteq \mathbb{Q}_{> \delta}$ is nonempty, every vertex of a $T_R$-tree `X` has
countably infinite degree inside `(auxGraph δ hδ R).induce X`. -/
theorem IsTRTree.nonempty_equiv_nat_neighborSet {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) (hRne : R.Nonempty)
    {X : Set (universalHyperbolicSpace.{0} δ hδ)} (hX : IsTRTree δ hδ R X) (v : X) :
    Nonempty (↥(((auxGraph δ hδ R).induce X).neighborSet v) ≃ ℕ) := by
  obtain ⟨x₀, rfl⟩ := isTRTree_iff.mp hX
  let e : ↥(((auxGraph δ hδ R).induce {y | (auxGraph δ hδ R).Reachable x₀ y}).neighborSet v) ≃
      ↥((auxGraph δ hδ R).neighborSet v.1) :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun y ↦ ⟨⟨y.1, v.2.trans y.2.reachable⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨eNat⟩ := nonempty_equiv_nat_neighborSet_auxGraph hδ hR hRne v.1
  exact ⟨e.trans eNat⟩

end AuxGraphAndForest

/-! ### Proposition 6.2: Uncountably Many Invariant Equivalence Relations and Imprimitivity -/

section Imprimitivity

/-- The equivalence relation $T_R$ on $\mathbb{H}_\delta$ whose classes are the connected
components of `auxGraph δ hδ R`. -/
def treeComponentSetoid (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ) :
    Setoid (universalHyperbolicSpace.{0} δ hδ) :=
  (auxGraph δ hδ R).reachableSetoid

lemma treeComponentSetoid_def (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ) :
    treeComponentSetoid δ hδ R = (auxGraph δ hδ R).reachableSetoid := by rfl

lemma treeComponentSetoid_rel_iff {δ : ℝ} {hδ : 0 ≤ δ} {R : Set ℚ}
    {x y : universalHyperbolicSpace.{0} δ hδ} :
    (treeComponentSetoid δ hδ R).r x y ↔ (auxGraph δ hδ R).Reachable x y := by rfl

/-- A `Setoid` on a (pseudo)metric space `X` is *isometry-invariant* if it is preserved and
reflected by every `g : X ≃ᵢ X`. -/
def IsIsometryInvariantSetoid {X : Type*} [PseudoMetricSpace X] (S : Setoid X) : Prop :=
  ∀ (g : X ≃ᵢ X) (x y : X), S.r (g x) (g y) ↔ S.r x y

lemma isIsometryInvariantSetoid_def {X : Type*} [PseudoMetricSpace X] (S : Setoid X) :
    IsIsometryInvariantSetoid S = ∀ (g : X ≃ᵢ X) (x y : X), S.r (g x) (g y) ↔ S.r x y := by rfl

@[simp, grind =]
lemma isIsometryInvariantSetoid_iff {X : Type*} [PseudoMetricSpace X] {S : Setoid X} :
    IsIsometryInvariantSetoid S ↔ ∀ (g : X ≃ᵢ X) (x y : X), S.r (g x) (g y) ↔ S.r x y := by rfl

/-- Every `treeComponentSetoid δ hδ R` is invariant under the isometry group of
$\mathbb{H}_\delta$. -/
theorem isIsometryInvariantSetoid_treeComponentSetoid (δ : ℝ) (hδ : 0 ≤ δ) (R : Set ℚ) :
    IsIsometryInvariantSetoid (treeComponentSetoid δ hδ R) :=
  fun g _ _ ↦ (auxGraphIso δ hδ R g).reachable_iff

/-- Exact reachability separation for $\delta$-closed pairs: if $R \subseteq \mathbb{Q}_{> \delta}$,
$q > 0$, `dist x y = q`, and `{x, y}` is $\delta$-closed, then `x` and `y` lie in the same
$E_R$-component if and only if $q \in R$. -/
theorem reachable_auxGraph_iff_mem_of_isDeltaClosed_pair {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ r ∈ R, δ < (r : ℝ)) {q : ℚ} (hq : 0 < q)
    {x y : universalHyperbolicSpace.{0} δ hδ} (hdist : dist x y = (q : ℝ))
    (hdc : IsDeltaClosed δ ({x, y} : Set (universalHyperbolicSpace.{0} δ hδ))) :
    (auxGraph δ hδ R).Reachable x y ↔ q ∈ R := by
  have hxy_ne : x ≠ y := by
    rintro rfl; rw [dist_self] at hdist
    linarith [show (0 : ℝ) < (q : ℝ) by exact_mod_cast hq]
  constructor
  · intro hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    cases p with
    | nil => exact False.elim (hxy_ne rfl)
    | @cons _ z₁ _ hadj₁ p₁ =>
      cases p₁ with
      | nil =>
        obtain ⟨-, ⟨r, hrR, hr_dist⟩, -⟩ := hadj₁
        exact Rat.cast_injective (hdist.symm.trans hr_dist) ▸ hrR
      | @cons _ z₂ _ hadj₂ p₂ =>
        exfalso
        obtain ⟨hp₁_path, hx_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ _).mp hp
        obtain ⟨_, hz₁_notMem⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj₂ p₂).mp hp₁_path
        have hz₁_ne_x : z₁ ≠ x := hadj₁.ne.symm
        have hz₁_ne_y : z₁ ≠ y := fun hEq ↦ hz₁_notMem (hEq ▸ p₂.end_mem_support)
        obtain ⟨-, -, hdist_eq, -⟩ := isDeltaClosed_insert_of_auxGraph_adj hR
          (isDeltaClosed_support_of_isPath_auxGraph hδ hR hp₁_path)
          (fun u hu v hv huv ↦ dist_gt_delta_of_isPath_auxGraph hδ hR hp₁_path hu hv huv)
          (SimpleGraph.Walk.cons hadj₂ p₂).start_mem_support hx_notMem hadj₁.symm
        have htri : IsGeodeticTriple x z₁ y :=
          isGeodeticTriple_iff.mpr
            (hdist_eq y (SimpleGraph.Walk.cons hadj₂ p₂).end_mem_support)
        rcases isMetricConvex_iff.mp hdc.isMetricConvex (Or.inl rfl) (Or.inr rfl) htri with
          hEq | hEq
        · exact hz₁_ne_x hEq
        · exact hz₁_ne_y (mem_singleton_iff.mp hEq)
  · exact fun hqR ↦ (auxGraph_adj_iff.mpr ⟨hxy_ne, ⟨q, hqR, hdist⟩, hdc⟩).reachable

/-- Distinct subsets $R_1, R_2 \subseteq \mathbb{Q}_{> \delta}$ induce distinct equivalence
relations `treeComponentSetoid`. -/
theorem treeComponentSetoid_injective {δ : ℝ} (hδ : 0 ≤ δ) {R₁ R₂ : Set ℚ}
    (hR₁ : ∀ q ∈ R₁, δ < (q : ℝ)) (hR₂ : ∀ q ∈ R₂, δ < (q : ℝ))
    (heq : treeComponentSetoid δ hδ R₁ = treeComponentSetoid δ hδ R₂) :
    R₁ = R₂ := by
  ext q
  by_cases hq_gt : δ < (q : ℝ)
  · have hq_pos : 0 < q := by exact_mod_cast (hδ.trans_lt hq_gt)
    obtain ⟨x, y, hdist, hdc⟩ := exists_deltaClosed_pair_of_rat.{0} hδ hq_pos
    have hrel : (treeComponentSetoid δ hδ R₁).r x y ↔ (treeComponentSetoid δ hδ R₂).r x y := by
      rw [heq]
    rwa [treeComponentSetoid_rel_iff, treeComponentSetoid_rel_iff,
      reachable_auxGraph_iff_mem_of_isDeltaClosed_pair hδ hR₁ hq_pos hdist hdc,
      reachable_auxGraph_iff_mem_of_isDeltaClosed_pair hδ hR₂ hq_pos hdist hdc] at hrel
  · exact ⟨fun h ↦ False.elim (hq_gt (hR₁ q h)), fun h ↦ False.elim (hq_gt (hR₂ q h))⟩

/-- If $R \subseteq \mathbb{Q}_{> \delta}$ is nonempty and omits at least one rational $> \delta$,
then `treeComponentSetoid δ hδ R` is nontrivial (`≠ ⊥` and `≠ ⊤`). -/
theorem treeComponentSetoid_nontrivial {δ : ℝ} (hδ : 0 ≤ δ) {R : Set ℚ}
    (hR : ∀ q ∈ R, δ < (q : ℝ)) {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ R)
    (hq₂_gt : δ < (q₂ : ℝ)) (hq₂_notMem : q₂ ∉ R) :
    treeComponentSetoid δ hδ R ≠ ⊥ ∧ treeComponentSetoid δ hδ R ≠ ⊤ := by
  constructor
  · intro hbot
    have hq₁_pos : 0 < q₁ := by exact_mod_cast (hδ.trans_lt (hR q₁ hq₁))
    obtain ⟨x, y, hdist, hdc⟩ := exists_deltaClosed_pair_of_rat.{0} hδ hq₁_pos
    have hreach : (treeComponentSetoid δ hδ R).r x y :=
      (reachable_auxGraph_iff_mem_of_isDeltaClosed_pair hδ hR hq₁_pos hdist hdc).mpr hq₁
    rw [hbot] at hreach
    have hxy : x = y := hreach
    rw [hxy, dist_self] at hdist
    linarith [show (0 : ℝ) < (q₁ : ℝ) by exact_mod_cast hq₁_pos]
  · intro htop
    have hq₂_pos : 0 < q₂ := by exact_mod_cast (hδ.trans_lt hq₂_gt)
    obtain ⟨x, y, hdist, hdc⟩ := exists_deltaClosed_pair_of_rat.{0} hδ hq₂_pos
    have hreach : (treeComponentSetoid δ hδ R).r x y := by rw [htop]; trivial
    exact hq₂_notMem
      ((reachable_auxGraph_iff_mem_of_isDeltaClosed_pair hδ hR hq₂_pos hdist hdc).mp hreach)

/-- **Proposition 6.2 (uncountably many invariant equivalence relations).** There exist
uncountably many nontrivial (`≠ ⊥`, `≠ ⊤`)
equivalence relations on $\mathbb{H}_\delta$ invariant under $\mathrm{Isom}(\mathbb{H}_\delta)$. -/
theorem uncountable_invariant_setoid_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    ¬ ({S : Setoid (universalHyperbolicSpace.{0} δ hδ) |
        IsIsometryInvariantSetoid S ∧ S ≠ ⊥ ∧ S ≠ ⊤}).Countable := by
  let base : ℚ := Nat.floor δ
  have hbase : δ < (base : ℝ) + 1 := by simpa [base] using Nat.lt_floor_add_one δ
  let q₀ : ℚ := base + 1
  let q₁ : ℚ := base + 2
  let seq : ℕ → ℚ := fun n ↦ base + (n + 3 : ℚ)
  have hq₀_gt : δ < (q₀ : ℝ) := by push_cast [q₀]; linarith
  have hq₁_gt : δ < (q₁ : ℝ) := by push_cast [q₁]; linarith
  have hseq_gt : ∀ n : ℕ, δ < (seq n : ℝ) := fun n ↦ by
    push_cast [seq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let R_of : Set ℕ → Set ℚ := fun s ↦ insert q₀ (seq '' s)
  have hR_gt : ∀ s : Set ℕ, ∀ q ∈ R_of s, δ < (q : ℝ) := by
    rintro s q (rfl | ⟨n, -, rfl⟩)
    · exact hq₀_gt
    · exact hseq_gt n
  have hq₁_notMem : ∀ s : Set ℕ, q₁ ∉ R_of s := by
    rintro s (hEq | ⟨n, -, hEq⟩)
    · have : (1 : ℚ) = 2 := by dsimp [q₀, q₁] at hEq; linarith
      norm_num at this
    · have : (n : ℚ) + 3 = 2 := by dsimp [seq, q₁] at hEq; linarith
      linarith [Nat.cast_nonneg (α := ℚ) n]
  have hR_inj : Injective R_of := by
    intro s₁ s₂ hEq; ext n
    have hmem : seq n ∈ R_of s₁ ↔ seq n ∈ R_of s₂ := by rw [hEq]
    have hne₀ : seq n ≠ q₀ := fun h ↦ by
      have : (n : ℚ) + 3 = 1 := by dsimp [seq, q₀] at h; linarith
      linarith [Nat.cast_nonneg (α := ℚ) n]
    have hseq_inj : Injective seq := fun a b hab ↦
      Nat.cast_injective (by dsimp [seq] at hab; linarith : (a : ℚ) = (b : ℚ))
    simpa [R_of, hne₀, hseq_inj.eq_iff] using hmem
  let Φ : Set ℕ → Setoid (universalHyperbolicSpace.{0} δ hδ) :=
    fun s ↦ treeComponentSetoid δ hδ (R_of s)
  have hΦ_mem : ∀ s : Set ℕ, Φ s ∈ {S : Setoid (universalHyperbolicSpace.{0} δ hδ) |
      IsIsometryInvariantSetoid S ∧ S ≠ ⊥ ∧ S ≠ ⊤} := fun s ↦
    ⟨isIsometryInvariantSetoid_treeComponentSetoid δ hδ (R_of s),
      treeComponentSetoid_nontrivial hδ (hR_gt s) (Or.inl rfl) hq₁_gt (hq₁_notMem s)⟩
  have hΦ_inj : Injective Φ := fun s₁ s₂ hEq ↦
    hR_inj (treeComponentSetoid_injective hδ (hR_gt s₁) (hR_gt s₂) hEq)
  intro hcnt
  have _ : Countable (Set.range Φ) := (hcnt.mono (range_subset_iff.mpr hΦ_mem)).to_subtype
  have hSetNat_cnt : Countable (Set ℕ) :=
    Function.Injective.countable (f := rangeFactorization Φ)
      (fun a b h ↦ hΦ_inj (congrArg Subtype.val h))
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp hSetNat_cnt
  exact Function.cantor_surjective f hf

/-- **Proposition 6.2 (imprimitivity).** The action of the isometry
group $\mathrm{Isom}(\mathbb{H}_\delta)$ on $\mathbb{H}_\delta$ is not primitive. -/
theorem not_isPreprimitive_isometryEquiv_universalHyperbolicSpace (δ : ℝ) (hδ : 0 ≤ δ) :
    ¬ MulAction.IsPreprimitive
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
      (universalHyperbolicSpace.{0} δ hδ) := by
  intro _
  let q₀ : ℚ := Nat.floor δ + 1
  let q₁ : ℚ := Nat.floor δ + 2
  have hq₀_gt : δ < (q₀ : ℝ) := by simpa [q₀] using Nat.lt_floor_add_one δ
  have hq₁_gt : δ < (q₁ : ℝ) := by push_cast [q₁]; linarith [Nat.lt_floor_add_one δ]
  have hq₀_pos : 0 < q₀ := by exact_mod_cast (hδ.trans_lt hq₀_gt)
  have hq₁_pos : 0 < q₁ := by exact_mod_cast (hδ.trans_lt hq₁_gt)
  have hR_gt : ∀ q ∈ ({q₀} : Set ℚ), δ < (q : ℝ) := fun q hq ↦ mem_singleton_iff.mp hq ▸ hq₀_gt
  let x₀ : universalHyperbolicSpace.{0} δ hδ := (nonempty_universalHyperbolicSpace.{0} δ hδ).some
  let B : Set (universalHyperbolicSpace.{0} δ hδ) := {y | (auxGraph δ hδ {q₀}).Reachable x₀ y}
  have hB_block : MulAction.IsBlock
      (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) B := by
    rw [MulAction.isBlock_iff_smul_eq_of_mem]
    intro g a ha hga; ext z
    simp only [mem_smul_set, IsometryEquiv.smul_def, B, mem_ofPred_eq] at ha hga ⊢
    have hga' : (auxGraph δ hδ {q₀}).Reachable (g x₀) (g a) :=
      (auxGraphIso δ hδ {q₀} g).reachable_iff.mpr ha
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hga.trans (hga'.symm.trans ((auxGraphIso δ hδ {q₀} g).reachable_iff.mpr hb))
    · intro hz
      refine ⟨g.symm z, (auxGraphIso δ hδ {q₀} g).reachable_iff.mp ?_, g.apply_symm_apply z⟩
      simpa [auxGraphIso_apply] using hga'.trans (hga.symm.trans hz)
  rcases hB_block.subsingleton_or_eq_univ with hsub | huniv
  · obtain ⟨y, hy_dist, hy_dc⟩ := exists_deltaClosed_pair_from_of_rat hδ x₀ hq₀_pos
    have hy_mem : y ∈ B :=
      (reachable_auxGraph_iff_mem_of_isDeltaClosed_pair hδ hR_gt hq₀_pos hy_dist hy_dc).mpr rfl
    rw [hsub (SimpleGraph.Reachable.refl x₀) hy_mem, dist_self] at hy_dist
    linarith [show (0 : ℝ) < (q₀ : ℝ) by exact_mod_cast hq₀_pos]
  · obtain ⟨z, hz_dist, hz_dc⟩ := exists_deltaClosed_pair_from_of_rat hδ x₀ hq₁_pos
    have hz_mem : z ∈ B := by rw [huniv]; exact mem_univ z
    have hq₁_eq : q₁ = q₀ := mem_singleton_iff.mp
      ((reachable_auxGraph_iff_mem_of_isDeltaClosed_pair hδ hR_gt hq₁_pos hz_dist hz_dc).mp hz_mem)
    have : (2 : ℚ) = 1 := by dsimp [q₀, q₁] at hq₁_eq; linarith
    norm_num at this

end Imprimitivity

end Papers.arxiv_2502_14813
