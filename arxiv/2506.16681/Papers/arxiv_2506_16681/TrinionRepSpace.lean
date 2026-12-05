module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "About the Bohr-Sommerfeld
   polytope and the multiplicative SU(2)-eigenvalue problem for the trinion", arXiv:2506.16681
   (v1, 29-Jan-2025-Trinion-Quantum-Horn.tex), https://arxiv.org/abs/2506.16681v1. Original paper
   copyright (c) 2025 Nathan Grieve, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.RepresentationTheory.SU2.ConjugacyClasses

/-!
# The $\mathrm{SU}(2)$ Trinion Representation Space and Holonomy Angle Functions

This module formalizes the group-theoretic, matrix-theoretic, and topological foundations for the
$\mathrm{SU}(2)$-representation space of the trinion (three-punctured sphere) and its holonomy
angle functions from Nathan Grieve, *About the Bohr-Sommerfeld polytope and the multiplicative
$\mathrm{SU}(2)$-eigenvalue problem for the trinion* (`arXiv:2506.16681v1`), proved in Lean with
standard axioms on top of `TauCeti.RepresentationTheory.SU2.ConjugacyClasses` and
`Mathlib.GroupTheory.PresentedGroup`.

## Main declarations

* **Special unitary matrix characterization**:
  * `Papers.arxiv_2506_16681.mem_specialUnitaryGroup_iff_mul_conjTranspose`: an $n \times n$
    complex matrix $A$ belongs to $\mathrm{SU}(n)$ if and only if $A A^* = 1$ and $\det(A) = 1$.
* **Planar trinion model**:
  * `Trinion.planarTrinion`, `Trinion.planarTrinion_def`, `Trinion.mem_planarTrinion_iff`,
    `Trinion.zero_mem_planarTrinion`, `Trinion.disjoint_closedBall_one_neg_one`,
    `Trinion.closedBall_one_subset_ball_zero_two`,
    `Trinion.closedBall_neg_one_subset_ball_zero_two`: the two-punctured open disc
    $D = \{z \in \mathbb{C} : |z| < 2\} \setminus (\{|z - 1| < 1/2\} \cup \{|z + 1| < 1/2\})$
    together with disjointness and strict containment of the two excised closed discs.
* **Trinion fundamental group $\pi_1 = \langle c_1, c_2, c_3 \mid c_1 c_2 c_3 = 1 \rangle$**:
  * `Trinion.trinionRelator`, `Trinion.TrinionGroup`, `Trinion.gen`,
    `Trinion.gen_zero_mul_gen_one_mul_gen_two`, `Trinion.gen_two_eq_inv`: the presented group on
    three generators satisfying $c_1 c_2 c_3 = 1$.
  * `Trinion.lift`, `Trinion.lift_gen`, `Trinion.hom_ext`, `Trinion.homEquivTriple`,
    `Trinion.homEquivPair`, `Trinion.trinionGroupMulEquivFreeTwo`: universal property, equivalence
    of $\mathrm{Hom}(\pi_1, G)$ with triples $(A_1, A_2, A_3) \in G^3$ satisfying
    $A_1 A_2 A_3 = 1$ and with pairs $G \times G$, and group isomorphism
    $\pi_1 \simeq_* F_2$.
* **$\mathrm{SU}(2)$-conjugacy representatives and classes**:
  * `Trinion.conjRep`, `Trinion.trace_conjRep`, `Trinion.conjClass`, `Trinion.mem_conjClass_iff`,
    `Trinion.conjRep_mem_conjClass`, `Trinion.mem_conjClass_iff_trace_eq`,
    `Trinion.inv_mem_conjClass_iff`, `Trinion.conjClassesEquivIcc`: diagonal conjugacy
    representatives $C(\theta) = \mathrm{diag}(e^{i\theta}, e^{-i\theta})$, their conjugacy
    classes $\mathrm{C}(\theta) \subseteq \mathrm{SU}(2)$, trace classification, closure under
    inversion, and bijection $\mathrm{ConjClasses}(\mathrm{SU}(2)) \simeq [0, \pi]$.
* **Representation space $\mathcal{M} = \mathrm{Hom}(\pi_1, \mathrm{SU}(2)) / \mathrm{SU}(2)$**:
  * `Trinion.instMulActionSU2Hom`, `Trinion.smul_apply`, `Trinion.RepSpace`, `Trinion.mkRep`,
    `Trinion.mkRep_eq_iff`, `Trinion.mkRep_smul`: conjugation action on representations and orbit
    quotient $\mathcal{M}$.
  * `Trinion.instTopologicalSpaceHomSU2`, `Trinion.homHomeomorphPair`,
    `Trinion.instCompactSpaceHomSU2`, `Trinion.instT2SpaceHomSU2`, `Trinion.continuous_eval_gen`,
    `Trinion.instContinuousSMulSU2Hom`, `Trinion.instCompactSpaceRepSpace`: compact Hausdorff
    topology on $\mathrm{Hom}(\pi_1, \mathrm{SU}(2)) \simeq_{\mathrm{top}} \mathrm{SU}(2)^2$,
    continuity of generator evaluations and conjugation, and compactness of $\mathcal{M}$.
* **Holonomy angle functions and moment map**:
  * `Trinion.su2Angle`, `Trinion.trace_eq_ofReal_re`, `Trinion.abs_trace_re_div_two_le_one`,
    `Trinion.su2Angle_mem_Icc`, `Trinion.cos_su2Angle`, `Trinion.su2Angle_conjRep`,
    `Trinion.mem_conjClass_iff_su2Angle_eq`, `Trinion.su2Angle_conj`, `Trinion.su2Angle_inv`,
    `Trinion.continuous_su2Angle`: the conjugation-invariant angle
    $\arccos(\frac{1}{2}\mathrm{Re}\,\mathrm{Tr}(g)) \in [0, \pi]$ on $\mathrm{SU}(2)$.
  * `Trinion.repAngle`, `Trinion.holonomyAngle`, `Trinion.momentMap`,
    `Trinion.momentMap_mem_cube`, `Trinion.continuous_momentMap`: the representation angle
    functions $\theta_i(\rho)$, the descended holonomy angle functions
    $\theta_i : \mathcal{M} \to [0, \pi]$, and the continuous moment map
    $\theta = (\theta_1, \theta_2, \theta_3) : \mathcal{M} \to [0, \pi]^3$.

## Source correspondence

Specification file: `29-Jan-2025-Trinion-Quantum-Horn.tex`
(`arXiv:2506.16681v1`).
* Section 1 (lines 192–195, 273–282): matrix characterization of $\mathrm{SU}(n)$ and diagonal
  representatives $C(\theta)$ of $\mathrm{SU}(2)$-conjugacy classes $\mathrm{C}(\theta)$ for
  $\theta \in [0, \pi]$.
* Section 2 (lines 340–420, ): planar trinion domain $D$, presented
  fundamental group $\pi_1 = \langle c_1, c_2, c_3 \mid c_1 c_2 c_3 = 1 \rangle$, representation
  space $\mathcal{M} = \mathrm{Hom}(\pi_1, \mathrm{SU}(2)) / \mathrm{SU}(2)$, angle functions
  $\theta_i(\rho) = \arccos(\frac{1}{2}\mathrm{Tr}\,\rho(c_i))$, and moment map
  $\theta : \mathcal{M} \to [0, \pi]^3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16681

/-- An $n \times n$ complex matrix $A$ belongs to the special unitary group $\mathrm{SU}(n)$ if
and only if $A A^* = 1$ and $\det A = 1$, where $A^*$ is the conjugate transpose. -/
theorem mem_specialUnitaryGroup_iff_mul_conjTranspose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔ A * A.conjTranspose = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]

namespace Trinion

/-! ### Planar trinion domain -/

/-- The planar model of the trinion (two-punctured open disc of radius $2$):
$D = \{z \in \mathbb{C} : |z| < 2\} \setminus (\{|z - 1| < 1/2\} \cup \{|z + 1| < 1/2\})$. -/
noncomputable def planarTrinion : Set ℂ :=
  Metric.ball (0 : ℂ) 2 \ (Metric.ball (1 : ℂ) (1 / 2) ∪ Metric.ball (-1 : ℂ) (1 / 2))

/-- Unfolding identity for `Trinion.planarTrinion`. -/
theorem planarTrinion_def :
    planarTrinion =
      Metric.ball (0 : ℂ) 2 \ (Metric.ball (1 : ℂ) (1 / 2) ∪ Metric.ball (-1 : ℂ) (1 / 2)) :=
  (rfl)

/-- Membership in `Trinion.planarTrinion` in terms of complex norms. -/
@[simp, grind =]
theorem mem_planarTrinion_iff {z : ℂ} :
    z ∈ planarTrinion ↔ ‖z‖ < 2 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖ := by
  simp only [planarTrinion, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_union,
    Complex.dist_eq, sub_neg_eq_add, not_or, not_lt]

/-- The origin lies in the planar trinion $D$. -/
theorem zero_mem_planarTrinion : (0 : ℂ) ∈ planarTrinion := by
  rw [mem_planarTrinion_iff]
  norm_num

/-- The planar trinion $D$ is nonempty. -/
theorem planarTrinion_nonempty : planarTrinion.Nonempty :=
  ⟨0, zero_mem_planarTrinion⟩

/-- The two closed discs of radius $1/2$ centered at $1$ and $-1$ are disjoint in $\mathbb{C}$. -/
theorem disjoint_closedBall_one_neg_one :
    Disjoint (Metric.closedBall (1 : ℂ) (1 / 2)) (Metric.closedBall (-1 : ℂ) (1 / 2)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz1 hz2
  rw [sub_neg_eq_add] at hz2
  have htwo : ‖(2 : ℂ)‖ ≤ 1 / 2 + 1 / 2 := by
    calc
      ‖(2 : ℂ)‖ = ‖(z + 1) - (z - 1)‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hz2 hz1
  norm_num at htwo

/-- The excised closed disc $\{z \in \mathbb{C} : |z - 1| \le 1/2\}$ is strictly contained in the
outer open disc $\{z \in \mathbb{C} : |z| < 2\}$. -/
theorem closedBall_one_subset_ball_zero_two :
    Metric.closedBall (1 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 2 := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
    _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = ‖z - 1‖ + 1 := by rw [norm_one]
    _ ≤ 1 / 2 + 1 := by linarith
    _ < 2 := by norm_num

/-- The excised closed disc $\{z \in \mathbb{C} : |z + 1| \le 1/2\}$ is strictly contained in the
outer open disc $\{z \in \mathbb{C} : |z| < 2\}$. -/
theorem closedBall_neg_one_subset_ball_zero_two :
    Metric.closedBall (-1 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 2 := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq, sub_neg_eq_add] at hz
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
    _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖z + 1‖ + 1 := by rw [norm_one]
    _ ≤ 1 / 2 + 1 := by linarith
    _ < 2 := by norm_num

/-! ### Trinion fundamental group $\pi_1 = \langle c_1, c_2, c_3 \mid c_1 c_2 c_3 = 1 \rangle$ -/

/-- The defining relator $c_1 c_2 c_3$ in the free group on three generators `Fin 3`. -/
def trinionRelator : FreeGroup (Fin 3) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2

/-- Unfolding identity for `Trinion.trinionRelator`. -/
theorem trinionRelator_def :
    trinionRelator = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 :=
  (rfl)

/-- The fundamental group $\pi_1 = \langle c_1, c_2, c_3 \mid c_1 c_2 c_3 = 1 \rangle$ of the
trinion, realized as a `PresentedGroup` on `Fin 3`. -/
abbrev TrinionGroup : Type :=
  PresentedGroup ({trinionRelator} : Set (FreeGroup (Fin 3)))

/-- The $i$-th boundary loop generator $c_i$ (`i : Fin 3`) of `Trinion.TrinionGroup`. -/
def gen (i : Fin 3) : TrinionGroup :=
  PresentedGroup.of i

/-- Unfolding identity for `Trinion.gen`. -/
theorem gen_def (i : Fin 3) : gen i = PresentedGroup.of i :=
  (rfl)

/-- The defining relation $c_1 c_2 c_3 = 1$ in `Trinion.TrinionGroup`. -/
@[simp, grind =]
theorem gen_zero_mul_gen_one_mul_gen_two : gen 0 * gen 1 * gen 2 = 1 := by
  change PresentedGroup.mk _ (FreeGroup.of 0) * PresentedGroup.mk _ (FreeGroup.of 1) *
      PresentedGroup.mk _ (FreeGroup.of 2) = 1
  rw [← map_mul, ← map_mul]
  exact PresentedGroup.one_of_mem (Set.mem_singleton trinionRelator)

/-- The third generator $c_3$ equals $(c_1 c_2)^{-1}$ in `Trinion.TrinionGroup`. -/
theorem gen_two_eq_inv : gen 2 = (gen 0 * gen 1)⁻¹ :=
  eq_inv_of_mul_eq_one_right gen_zero_mul_gen_one_mul_gen_two

private theorem lift_relator_eq_one {G : Type*} [Group G] {g : Fin 3 → G}
    (hg : g 0 * g 1 * g 2 = 1) :
    ∀ r ∈ ({trinionRelator} : Set (FreeGroup (Fin 3))), FreeGroup.lift g r = 1 := by
  rintro r hr
  rw [Set.mem_singleton_iff.mp hr, trinionRelator, map_mul, map_mul, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  exact hg

/-- Universal property of `Trinion.TrinionGroup`: any triple $g : \mathrm{Fin}\, 3 \to G$ in a
group $G$ satisfying $g_0 g_1 g_2 = 1$ extends to a group homomorphism `TrinionGroup →* G`. -/
def lift {G : Type*} [Group G] (g : Fin 3 → G) (hg : g 0 * g 1 * g 2 = 1) :
    TrinionGroup →* G :=
  PresentedGroup.toGroup (lift_relator_eq_one hg)

@[simp, grind =]
theorem lift_gen {G : Type*} [Group G] (g : Fin 3 → G) (hg : g 0 * g 1 * g 2 = 1) (i : Fin 3) :
    lift g hg (gen i) = g i :=
  PresentedGroup.toGroup.of (lift_relator_eq_one hg)

/-- Two group homomorphisms out of `Trinion.TrinionGroup` are equal if they agree on the three
generators `gen 0`, `gen 1`, `gen 2`. -/
theorem hom_ext {G : Type*} [Group G] {ρ₁ ρ₂ : TrinionGroup →* G}
    (h : ∀ i : Fin 3, ρ₁ (gen i) = ρ₂ (gen i)) : ρ₁ = ρ₂ :=
  PresentedGroup.ext h

/-- Uniqueness part of the universal property of `Trinion.TrinionGroup`. -/
theorem lift_unique {G : Type*} [Group G] {g : Fin 3 → G} (hg : g 0 * g 1 * g 2 = 1)
    {ρ : TrinionGroup →* G} (hρ : ∀ i : Fin 3, ρ (gen i) = g i) : ρ = lift g hg :=
  hom_ext fun i ↦ by rw [hρ i, lift_gen]

/-- Equivalence between group homomorphisms $\mathrm{Hom}(\pi_1, G)$ and triples
$(A_0, A_1, A_2) \in G^3$ satisfying $A_0 A_1 A_2 = 1$. -/
def homEquivTriple (G : Type*) [Group G] :
    (TrinionGroup →* G) ≃ {A : Fin 3 → G // A 0 * A 1 * A 2 = 1} where
  toFun ρ := ⟨fun i ↦ ρ (gen i), by
    rw [← map_mul, ← map_mul, gen_zero_mul_gen_one_mul_gen_two, map_one]⟩
  invFun A := lift A.1 A.2
  left_inv ρ := hom_ext fun i ↦ lift_gen _ _ i
  right_inv A := Subtype.ext (funext fun i ↦ lift_gen A.1 A.2 i)

@[simp, grind =]
theorem homEquivTriple_apply_coe {G : Type*} [Group G] (ρ : TrinionGroup →* G) (i : Fin 3) :
    (homEquivTriple G ρ : Fin 3 → G) i = ρ (gen i) :=
  (rfl)

@[simp, grind =]
theorem homEquivTriple_symm_apply {G : Type*} [Group G]
    (A : {A : Fin 3 → G // A 0 * A 1 * A 2 = 1}) :
    (homEquivTriple G).symm A = lift A.1 A.2 :=
  (rfl)

private theorem pairTriple_mul_eq_one {G : Type*} [Group G] (p : G × G) :
    (![p.1, p.2, (p.1 * p.2)⁻¹] : Fin 3 → G) 0 *
      (![p.1, p.2, (p.1 * p.2)⁻¹] : Fin 3 → G) 1 *
      (![p.1, p.2, (p.1 * p.2)⁻¹] : Fin 3 → G) 2 = 1 := by
  simp

/-- Equivalence $\mathrm{Hom}(\pi_1, G) \simeq G \times G$ evaluating a homomorphism on the first
two generators `(gen 0, gen 1)`. -/
def homEquivPair (G : Type*) [Group G] : (TrinionGroup →* G) ≃ G × G where
  toFun ρ := (ρ (gen 0), ρ (gen 1))
  invFun p := lift ![p.1, p.2, (p.1 * p.2)⁻¹] (pairTriple_mul_eq_one p)
  left_inv ρ := by
    refine hom_ext fun i ↦ ?_
    fin_cases i
    · simp
    · simp
    · simp [gen_two_eq_inv]
  right_inv p := by
    ext <;> simp

@[simp, grind =]
theorem homEquivPair_apply {G : Type*} [Group G] (ρ : TrinionGroup →* G) :
    homEquivPair G ρ = (ρ (gen 0), ρ (gen 1)) :=
  (rfl)

@[simp, grind =]
theorem homEquivPair_symm_apply_gen_zero {G : Type*} [Group G] (p : G × G) :
    (homEquivPair G).symm p (gen 0) = p.1 := by
  simp [homEquivPair]

@[simp, grind =]
theorem homEquivPair_symm_apply_gen_one {G : Type*} [Group G] (p : G × G) :
    (homEquivPair G).symm p (gen 1) = p.2 := by
  simp [homEquivPair]

@[simp, grind =]
theorem homEquivPair_symm_apply_gen_two {G : Type*} [Group G] (p : G × G) :
    (homEquivPair G).symm p (gen 2) = (p.1 * p.2)⁻¹ := by
  simp [homEquivPair]

/-- Group isomorphism between `Trinion.TrinionGroup` and the free group `FreeGroup (Fin 2)` on two
generators, sending `gen 0` and `gen 1` to the two free generators and `gen 2` to the inverse of
their product. -/
def trinionGroupMulEquivFreeTwo : TrinionGroup ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (lift ![FreeGroup.of 0, FreeGroup.of 1, (FreeGroup.of 0 * FreeGroup.of 1)⁻¹] (by simp))
    (FreeGroup.lift ![gen 0, gen 1])
    (hom_ext fun i ↦ by
      fin_cases i
      · simp
      · simp
      · simp [gen_two_eq_inv])
    (FreeGroup.ext_hom _ _ fun i ↦ by
      fin_cases i <;> simp)

@[simp, grind =]
theorem trinionGroupMulEquivFreeTwo_gen_zero :
    trinionGroupMulEquivFreeTwo (gen 0) = FreeGroup.of 0 := by
  simp [trinionGroupMulEquivFreeTwo]

@[simp, grind =]
theorem trinionGroupMulEquivFreeTwo_gen_one :
    trinionGroupMulEquivFreeTwo (gen 1) = FreeGroup.of 1 := by
  simp [trinionGroupMulEquivFreeTwo]

@[simp, grind =]
theorem trinionGroupMulEquivFreeTwo_gen_two :
    trinionGroupMulEquivFreeTwo (gen 2) = (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ := by
  simp [trinionGroupMulEquivFreeTwo]

@[simp, grind =]
theorem trinionGroupMulEquivFreeTwo_symm_of_zero :
    trinionGroupMulEquivFreeTwo.symm (FreeGroup.of 0) = gen 0 := by
  simp [trinionGroupMulEquivFreeTwo]

@[simp, grind =]
theorem trinionGroupMulEquivFreeTwo_symm_of_one :
    trinionGroupMulEquivFreeTwo.symm (FreeGroup.of 1) = gen 1 := by
  simp [trinionGroupMulEquivFreeTwo]

/-! ### $\mathrm{SU}(2)$-conjugacy representatives $C(\theta)$ and classes $\mathrm{C}(\theta)$ -/

/-- The diagonal $\mathrm{SU}(2)$-conjugacy representative
$C(\theta) = \mathrm{diag}(\cos\theta + i\sin\theta, \cos\theta - i\sin\theta)$. -/
noncomputable def conjRep (θ : ℝ) : TauCeti.SU2 :=
  TauCeti.SU2.torusExp θ

/-- Unfolding identity for `Trinion.conjRep`. -/
theorem conjRep_def (θ : ℝ) : conjRep θ = TauCeti.SU2.torusExp θ :=
  (rfl)

@[simp, grind =]
theorem conjRep_apply_zero_zero (θ : ℝ) :
    (conjRep θ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Real.cos θ + Complex.I * Real.sin θ := by
  rw [conjRep_def, TauCeti.SU2.coe_torusExp, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Complex.exp_mul_I]
  push_cast
  ring

@[simp, grind =]
theorem conjRep_apply_zero_one (θ : ℝ) :
    (conjRep θ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  rw [conjRep_def, TauCeti.SU2.coe_torusExp]
  simp

@[simp, grind =]
theorem conjRep_apply_one_zero (θ : ℝ) :
    (conjRep θ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [conjRep_def, TauCeti.SU2.coe_torusExp]
  simp

@[simp, grind =]
theorem conjRep_apply_one_one (θ : ℝ) :
    (conjRep θ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = Real.cos θ - Complex.I * Real.sin θ := by
  rw [conjRep_def, TauCeti.SU2.coe_torusExp, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
    Matrix.cons_val_zero,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

/-- The trace of $C(\theta)$ is $2 \cos\theta$. -/
@[simp, grind =]
theorem trace_conjRep (θ : ℝ) :
    (conjRep θ : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * Real.cos θ : ℂ) := by
  rw [conjRep_def, TauCeti.SU2.trace_torusExp]

@[simp, grind =]
theorem conjRep_zero : conjRep 0 = 1 := by
  rw [conjRep_def, TauCeti.SU2.torusExp_zero]

@[simp, grind =]
theorem conjRep_add (θ φ : ℝ) : conjRep (θ + φ) = conjRep θ * conjRep φ := by
  rw [conjRep_def, conjRep_def, conjRep_def, TauCeti.SU2.torusExp_add]

@[simp, grind =]
theorem conjRep_neg (θ : ℝ) : conjRep (-θ) = (conjRep θ)⁻¹ := by
  rw [conjRep_def, conjRep_def, TauCeti.SU2.torusExp_neg]

/-- The map $\theta \mapsto C(\theta)$ from $\mathbb{R}$ to $\mathrm{SU}(2)$ is continuous. -/
theorem continuous_conjRep : Continuous conjRep :=
  TauCeti.SU2.continuous_torusExp

/-- The $\mathrm{SU}(2)$-conjugacy class $\mathrm{C}(\theta)$ consisting of all matrices in
$\mathrm{SU}(2)$ conjugate to $C(\theta)$. -/
def conjClass (θ : ℝ) : Set TauCeti.SU2 :=
  {A | IsConj A (conjRep θ)}

/-- Unfolding identity for `Trinion.conjClass`. -/
theorem conjClass_def (θ : ℝ) : conjClass θ = {A | IsConj A (conjRep θ)} :=
  (rfl)

@[simp, grind =]
theorem mem_conjClass_iff {θ : ℝ} {A : TauCeti.SU2} :
    A ∈ conjClass θ ↔ IsConj A (conjRep θ) :=
  Iff.rfl

/-- The diagonal representative $C(\theta)$ belongs to its conjugacy class $\mathrm{C}(\theta)$. -/
theorem conjRep_mem_conjClass (θ : ℝ) : conjRep θ ∈ conjClass θ :=
  IsConj.refl (conjRep θ)

/-- An element $A \in \mathrm{SU}(2)$ belongs to $\mathrm{C}(\theta)$ if and only if its trace
equals $2 \cos\theta$. -/
theorem mem_conjClass_iff_trace_eq {θ : ℝ} {A : TauCeti.SU2} :
    A ∈ conjClass θ ↔ (A : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * Real.cos θ : ℂ) := by
  rw [mem_conjClass_iff, TauCeti.SU2.isConj_iff_trace_eq, trace_conjRep]

private theorem trace_inv_su2 (g : TauCeti.SU2) :
    ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, (TauCeti.SU2.isSelfAdjoint_trace g).star_eq]

/-- Every $\mathrm{SU}(2)$-conjugacy class $\mathrm{C}(\theta)$ is closed under group inversion:
$A^{-1} \in \mathrm{C}(\theta) \iff A \in \mathrm{C}(\theta)$. -/
theorem inv_mem_conjClass_iff {θ : ℝ} {A : TauCeti.SU2} :
    A⁻¹ ∈ conjClass θ ↔ A ∈ conjClass θ := by
  rw [mem_conjClass_iff_trace_eq, mem_conjClass_iff_trace_eq, trace_inv_su2]

/-- Conjugation by any element of $\mathrm{SU}(2)$ preserves membership in $\mathrm{C}(\theta)$. -/
theorem conj_mem_conjClass_iff (u : TauCeti.SU2) {θ : ℝ} {A : TauCeti.SU2} :
    u * A * u⁻¹ ∈ conjClass θ ↔ A ∈ conjClass θ := by
  rw [mem_conjClass_iff, mem_conjClass_iff]
  exact ⟨fun h ↦ (isConj_iff.mpr ⟨u, rfl⟩).trans h,
    fun h ↦ (isConj_iff.mpr ⟨u, rfl⟩).symm.trans h⟩

/-- Distinct angles in $[0, \pi]$ define disjoint $\mathrm{SU}(2)$-conjugacy classes. -/
theorem eq_of_mem_Icc_of_mem_conjClass {θ φ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hφ : φ ∈ Set.Icc (0 : ℝ) Real.pi) {A : TauCeti.SU2}
    (hAθ : A ∈ conjClass θ) (hAφ : A ∈ conjClass φ) : θ = φ := by
  apply TauCeti.SU2.eq_of_mem_Icc_of_isConj_torusExp hθ hφ
  rw [← conjRep_def, ← conjRep_def]
  exact hAθ.symm.trans hAφ

private theorem two_mul_ofReal_re_div_two (x : ℝ) : ((2 * (x : ℂ)).re) / 2 = x := by
  rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  ring

/-- Bijection between the set of conjugacy classes of $\mathrm{SU}(2)$ and the interval
$[0, \pi]$, with inverse $\theta \mapsto [C(\theta)]$. -/
noncomputable def conjClassesEquivIcc : ConjClasses TauCeti.SU2 ≃ Set.Icc (0 : ℝ) Real.pi where
  toFun := Quotient.lift
    (fun g : TauCeti.SU2 ↦
      ⟨Real.arccos (((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2),
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩⟩)
    (fun g h hgh ↦ by
      ext
      dsimp
      rw [TauCeti.SU2.trace_eq_of_isConj hgh])
  invFun θ := ConjClasses.mk (conjRep θ.1)
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨θ, hθ, hg⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g
    rw [← conjRep_def] at hg
    have hmk : ConjClasses.mk g = ConjClasses.mk (conjRep θ) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr hg
    rw [hmk]
    dsimp [ConjClasses.mk]
    congr 1
    rw [trace_conjRep, two_mul_ofReal_re_div_two, Real.arccos_cos hθ.1 hθ.2]
  right_inv θ := by
    ext
    dsimp [ConjClasses.mk]
    rw [trace_conjRep, two_mul_ofReal_re_div_two, Real.arccos_cos θ.2.1 θ.2.2]

@[simp, grind =]
theorem conjClassesEquivIcc_symm_apply (θ : Set.Icc (0 : ℝ) Real.pi) :
    conjClassesEquivIcc.symm θ = ConjClasses.mk (conjRep θ.1) :=
  (rfl)

@[simp, grind =]
theorem conjClassesEquivIcc_mk_conjRep {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    conjClassesEquivIcc (ConjClasses.mk (conjRep θ)) = ⟨θ, hθ⟩ :=
  conjClassesEquivIcc.right_inv ⟨θ, hθ⟩

/-! ### Representation space $\mathcal{M} = \mathrm{Hom}(\pi_1, \mathrm{SU}(2)) / \mathrm{SU}(2)$ -/

/-- Pointwise conjugation action of $\mathrm{SU}(2)$ on group homomorphisms
$\rho : \pi_1 \to \mathrm{SU}(2)$, given by $(u \cdot \rho)(\gamma) = u \rho(\gamma) u^{-1}$. -/
instance instMulActionSU2Hom : MulAction TauCeti.SU2 (TrinionGroup →* TauCeti.SU2) where
  smul u ρ :=
    { toFun := fun γ ↦ u * ρ γ * u⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [mul_assoc] }
  one_smul ρ := DFunLike.ext _ _ fun γ ↦ by
    change 1 * ρ γ * 1⁻¹ = ρ γ
    simp
  mul_smul u v ρ := DFunLike.ext _ _ fun γ ↦ by
    change (u * v) * ρ γ * (u * v)⁻¹ = u * (v * ρ γ * v⁻¹) * u⁻¹
    group

@[simp, grind =]
theorem smul_apply (u : TauCeti.SU2) (ρ : TrinionGroup →* TauCeti.SU2) (γ : TrinionGroup) :
    (u • ρ) γ = u * ρ γ * u⁻¹ :=
  (rfl)

/-- The $\mathrm{SU}(2)$-representation space
$\mathcal{M} = \mathrm{Hom}(\pi_1, \mathrm{SU}(2)) / \mathrm{SU}(2)$ of the trinion, defined as
the quotient by the conjugation action of $\mathrm{SU}(2)$. -/
abbrev RepSpace : Type :=
  MulAction.orbitRel.Quotient TauCeti.SU2 (TrinionGroup →* TauCeti.SU2)

/-- The canonical quotient projection sending a representation $\rho : \pi_1 \to \mathrm{SU}(2)$
to its conjugacy class $[\rho] \in \mathcal{M}$. -/
def mkRep (ρ : TrinionGroup →* TauCeti.SU2) : RepSpace :=
  Quotient.mk'' ρ

/-- Unfolding identity for `Trinion.mkRep`. -/
theorem mkRep_def (ρ : TrinionGroup →* TauCeti.SU2) : mkRep ρ = Quotient.mk'' ρ :=
  (rfl)

/-- Every point of `Trinion.RepSpace` is represented by some homomorphism
$\rho : \pi_1 \to \mathrm{SU}(2)$. -/
theorem mkRep_surjective : Function.Surjective mkRep :=
  fun x ↦ Quotient.inductionOn' x fun ρ ↦ ⟨ρ, rfl⟩

/-- Two representations $\rho_1, \rho_2 : \pi_1 \to \mathrm{SU}(2)$ define the same point of
$\mathcal{M}$ if and only if they lie in the same $\mathrm{SU}(2)$-conjugation orbit. -/
theorem mkRep_eq_iff {ρ₁ ρ₂ : TrinionGroup →* TauCeti.SU2} :
    mkRep ρ₁ = mkRep ρ₂ ↔ ∃ u : TauCeti.SU2, u • ρ₁ = ρ₂ := by
  rw [mkRep_def, mkRep_def, Quotient.eq'']
  change (∃ u : TauCeti.SU2, u • ρ₂ = ρ₁) ↔ ∃ u : TauCeti.SU2, u • ρ₁ = ρ₂
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_smul_smul u ρ₂⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_smul_smul u ρ₁⟩

@[simp, grind =]
theorem mkRep_smul (u : TauCeti.SU2) (ρ : TrinionGroup →* TauCeti.SU2) :
    mkRep (u • ρ) = mkRep ρ :=
  mkRep_eq_iff.mpr ⟨u⁻¹, inv_smul_smul u ρ⟩

/-- The topology on $\mathrm{Hom}(\pi_1, \mathrm{SU}(2))$ induced from the product topology on
$\mathrm{SU}(2) \times \mathrm{SU}(2)$ via evaluation at `(gen 0, gen 1)`. -/
noncomputable instance instTopologicalSpaceHomSU2 :
    TopologicalSpace (TrinionGroup →* TauCeti.SU2) :=
  TopologicalSpace.induced (homEquivPair TauCeti.SU2) inferInstance

/-- Homeomorphism $\mathrm{Hom}(\pi_1, \mathrm{SU}(2)) \simeq_{\mathrm{top}} \mathrm{SU}(2)^2$
given by evaluating a representation at the first two boundary generators. -/
noncomputable def homHomeomorphPair :
    (TrinionGroup →* TauCeti.SU2) ≃ₜ TauCeti.SU2 × TauCeti.SU2 where
  toEquiv := homEquivPair TauCeti.SU2
  continuous_toFun := continuous_induced_dom
  continuous_invFun :=
    continuous_induced_rng.mpr <|
      continuous_id.congr fun p ↦ ((homEquivPair TauCeti.SU2).apply_symm_apply p).symm

@[simp, grind =]
theorem homHomeomorphPair_apply (ρ : TrinionGroup →* TauCeti.SU2) :
    homHomeomorphPair ρ = (ρ (gen 0), ρ (gen 1)) :=
  (rfl)

@[simp, grind =]
theorem homHomeomorphPair_symm_apply (p : TauCeti.SU2 × TauCeti.SU2) :
    homHomeomorphPair.symm p = (homEquivPair TauCeti.SU2).symm p :=
  (rfl)

/-- The representation variety $\mathrm{Hom}(\pi_1, \mathrm{SU}(2))$ is compact. -/
instance instCompactSpaceHomSU2 : CompactSpace (TrinionGroup →* TauCeti.SU2) :=
  homHomeomorphPair.symm.compactSpace

/-- The representation variety $\mathrm{Hom}(\pi_1, \mathrm{SU}(2))$ is Hausdorff. -/
instance instT2SpaceHomSU2 : T2Space (TrinionGroup →* TauCeti.SU2) :=
  homHomeomorphPair.symm.t2Space

/-- Evaluation at each boundary loop generator `gen i` (`i : Fin 3`) is continuous on
$\mathrm{Hom}(\pi_1, \mathrm{SU}(2))$. -/
theorem continuous_eval_gen (i : Fin 3) :
    Continuous (fun ρ : TrinionGroup →* TauCeti.SU2 ↦ ρ (gen i)) := by
  fin_cases i
  · exact continuous_fst.comp homHomeomorphPair.continuous
  · exact continuous_snd.comp homHomeomorphPair.continuous
  · dsimp
    have h2 : (fun ρ : TrinionGroup →* TauCeti.SU2 ↦ ρ (gen 2)) =
        fun ρ ↦ (ρ (gen 0) * ρ (gen 1))⁻¹ := by
      funext ρ
      rw [gen_two_eq_inv, map_inv, map_mul]
    rw [h2]
    exact ((continuous_fst.comp homHomeomorphPair.continuous).mul
      (continuous_snd.comp homHomeomorphPair.continuous)).inv

/-- The conjugation action of $\mathrm{SU}(2)$ on $\mathrm{Hom}(\pi_1, \mathrm{SU}(2))$ is jointly
continuous. -/
instance instContinuousSMulSU2Hom : ContinuousSMul TauCeti.SU2 (TrinionGroup →* TauCeti.SU2) where
  continuous_smul := by
    refine continuous_induced_rng.mpr ?_
    have hcomp :
        (homEquivPair TauCeti.SU2 ∘ fun p : TauCeti.SU2 × (TrinionGroup →* TauCeti.SU2) ↦
          p.1 • p.2) =
        fun p ↦ (p.1 * p.2 (gen 0) * p.1⁻¹, p.1 * p.2 (gen 1) * p.1⁻¹) := by
      funext p
      simp [Function.comp_apply]
    rw [hcomp]
    exact Continuous.prodMk
      ((continuous_fst.mul ((continuous_eval_gen 0).comp continuous_snd)).mul continuous_fst.inv)
      ((continuous_fst.mul ((continuous_eval_gen 1).comp continuous_snd)).mul continuous_fst.inv)

/-- The quotient projection `mkRep : Hom(π₁, SU(2)) → RepSpace` is continuous. -/
theorem continuous_mkRep : Continuous mkRep :=
  continuous_quotient_mk'

/-- The trinion $\mathrm{SU}(2)$-representation space $\mathcal{M}$ is compact in the quotient
topology. -/
instance instCompactSpaceRepSpace : CompactSpace RepSpace :=
  Quotient.compactSpace

/-! ### Holonomy angle functions $\theta_i$ and moment map $\theta : \mathcal{M} \to [0, \pi]^3$ -/

/-- The conjugacy angle $\arccos(\frac{1}{2}\mathrm{Re}\,\mathrm{Tr}(g)) \in [0, \pi]$ of an
element $g \in \mathrm{SU}(2)$. -/
noncomputable def su2Angle (g : TauCeti.SU2) : ℝ :=
  Real.arccos (((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2)

/-- Unfolding identity for `Trinion.su2Angle`. -/
theorem su2Angle_def (g : TauCeti.SU2) :
    su2Angle g = Real.arccos (((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2) :=
  (rfl)

/-- Every matrix in $\mathrm{SU}(2)$ has real trace, equal to the coercion of its real part. -/
theorem trace_eq_ofReal_re (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp (TauCeti.SU2.isSelfAdjoint_trace g).star_eq).symm

/-- Half the real part of the trace of any $g \in \mathrm{SU}(2)$ has absolute value at most $1$. -/
theorem abs_trace_re_div_two_le_one (g : TauCeti.SU2) :
    |((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2| ≤ 1 := by
  have hle : |((g : Matrix (Fin 2) (Fin 2) ℂ).trace).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (TauCeti.SU2.norm_trace_le_two g)
  rw [abs_le] at hle ⊢
  constructor <;> linarith

/-- For every $g \in \mathrm{SU}(2)$, `su2Angle g` lies in $[0, \pi]$. -/
theorem su2Angle_mem_Icc (g : TauCeti.SU2) : su2Angle g ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

@[simp, grind =]
theorem cos_su2Angle (g : TauCeti.SU2) :
    Real.cos (su2Angle g) = ((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2 := by
  obtain ⟨hlb, hub⟩ := abs_le.mp (abs_trace_re_div_two_le_one g)
  exact Real.cos_arccos hlb hub

/-- The trace of $g \in \mathrm{SU}(2)$ equals $2 \cos(\mathrm{su2Angle}(g))$. -/
theorem trace_eq_two_mul_cos_su2Angle (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * Real.cos (su2Angle g) : ℂ) := by
  rw [cos_su2Angle]
  nth_rw 1 [trace_eq_ofReal_re g]
  push_cast
  ring

/-- Every $g \in \mathrm{SU}(2)$ belongs to the conjugacy class $\mathrm{C}(\mathrm{su2Angle}(g))$.
-/
theorem mem_conjClass_su2Angle (g : TauCeti.SU2) : g ∈ conjClass (su2Angle g) :=
  mem_conjClass_iff_trace_eq.mpr (trace_eq_two_mul_cos_su2Angle g)

@[simp, grind =]
theorem su2Angle_conjRep {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    su2Angle (conjRep θ) = θ := by
  rw [su2Angle_def, trace_conjRep, two_mul_ofReal_re_div_two, Real.arccos_cos hθ.1 hθ.2]

@[simp, grind =]
theorem su2Angle_one : su2Angle 1 = 0 := by
  simpa only [conjRep_zero] using su2Angle_conjRep (θ := 0) ⟨le_rfl, Real.pi_nonneg⟩

/-- For $\theta \in [0, \pi]$, an element $A \in \mathrm{SU}(2)$ belongs to $\mathrm{C}(\theta)$ if
and only if `su2Angle A = θ`. -/
theorem mem_conjClass_iff_su2Angle_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    {A : TauCeti.SU2} : A ∈ conjClass θ ↔ su2Angle A = θ := by
  constructor
  · intro hA
    exact eq_of_mem_Icc_of_mem_conjClass (su2Angle_mem_Icc A) hθ (mem_conjClass_su2Angle A) hA
  · rintro rfl
    exact mem_conjClass_su2Angle A

@[simp, grind =]
theorem su2Angle_conj (u g : TauCeti.SU2) : su2Angle (u * g * u⁻¹) = su2Angle g := by
  have htr : ((u * g * u⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    TauCeti.SU2.trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩).symm
  rw [su2Angle_def, su2Angle_def, htr]

/-- Two elements of $\mathrm{SU}(2)$ have the same `su2Angle` if and only if they are conjugate. -/
theorem su2Angle_eq_iff_isConj {g h : TauCeti.SU2} : su2Angle g = su2Angle h ↔ IsConj g h := by
  rw [← mem_conjClass_iff_su2Angle_eq (su2Angle_mem_Icc h), mem_conjClass_iff]
  exact ⟨fun hgh ↦ hgh.trans (mem_conjClass_su2Angle h).symm,
    fun hgh ↦ hgh.trans (mem_conjClass_su2Angle h)⟩

@[simp, grind =]
theorem su2Angle_inv (g : TauCeti.SU2) : su2Angle g⁻¹ = su2Angle g :=
  (mem_conjClass_iff_su2Angle_eq (su2Angle_mem_Icc g)).mp
    ((inv_mem_conjClass_iff).mpr (mem_conjClass_su2Angle g))

@[simp, grind =]
theorem coe_conjClassesEquivIcc_mk (g : TauCeti.SU2) :
    (conjClassesEquivIcc (ConjClasses.mk g) : ℝ) = su2Angle g :=
  (rfl)

/-- The conjugacy angle function `su2Angle : SU(2) → ℝ` is continuous. -/
theorem continuous_su2Angle : Continuous su2Angle :=
  Real.continuous_arccos.comp <|
    ((Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const 2)

/-- The $i$-th angle function
$\theta_i(\rho) = \arccos(\frac{1}{2}\mathrm{Re}\,\mathrm{Tr}\,\rho(c_i))$ on representations
$\rho : \pi_1 \to \mathrm{SU}(2)$. -/
noncomputable def repAngle (i : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) : ℝ :=
  su2Angle (ρ (gen i))

/-- Unfolding identity for `Trinion.repAngle`. -/
theorem repAngle_def (i : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    repAngle i ρ = su2Angle (ρ (gen i)) :=
  (rfl)

/-- Each representation angle $\theta_i(\rho)$ lies in $[0, \pi]$. -/
theorem repAngle_mem_Icc (i : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    repAngle i ρ ∈ Set.Icc (0 : ℝ) Real.pi :=
  su2Angle_mem_Icc (ρ (gen i))

@[simp, grind =]
theorem repAngle_smul (i : Fin 3) (u : TauCeti.SU2) (ρ : TrinionGroup →* TauCeti.SU2) :
    repAngle i (u • ρ) = repAngle i ρ := by
  rw [repAngle_def, repAngle_def, smul_apply, su2Angle_conj]

/-- For each $i \in \mathrm{Fin}\, 3$, the angle function `repAngle i` is continuous on
$\mathrm{Hom}(\pi_1, \mathrm{SU}(2))$. -/
theorem continuous_repAngle (i : Fin 3) : Continuous (repAngle i) :=
  continuous_su2Angle.comp (continuous_eval_gen i)

/-- The descended $i$-th holonomy angle function $\theta_i : \mathcal{M} \to [0, \pi]$ on the
trinion representation space. -/
noncomputable def holonomyAngle (i : Fin 3) : RepSpace → ℝ :=
  Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 (TrinionGroup →* TauCeti.SU2))
    (repAngle i) fun _ _ ⟨u, hu⟩ ↦ hu ▸ repAngle_smul i u _

/-- Unfolding identity for `Trinion.holonomyAngle`. -/
theorem holonomyAngle_def (i : Fin 3) (x : RepSpace) :
    holonomyAngle i x =
      Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 (TrinionGroup →* TauCeti.SU2))
        (repAngle i) (fun _ _ ⟨u, hu⟩ ↦ hu ▸ repAngle_smul i u _) x :=
  (rfl)

@[simp, grind =]
theorem holonomyAngle_mkRep (i : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    holonomyAngle i (mkRep ρ) = repAngle i ρ :=
  (rfl)

/-- Evaluating `holonomyAngle i` on a represented class `mkRep ρ` equals `su2Angle (ρ (gen i))`. -/
theorem holonomyAngle_mkRep_eq_su2Angle (i : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    holonomyAngle i (mkRep ρ) = su2Angle (ρ (gen i)) :=
  (rfl)

/-- Each holonomy angle $\theta_i(x)$ lies in $[0, \pi]$ for all $x \in \mathcal{M}$. -/
theorem holonomyAngle_mem_Icc (i : Fin 3) (x : RepSpace) :
    holonomyAngle i x ∈ Set.Icc (0 : ℝ) Real.pi := by
  obtain ⟨ρ, rfl⟩ := mkRep_surjective x
  exact repAngle_mem_Icc i ρ

/-- For each $i \in \mathrm{Fin}\, 3$, the holonomy angle function
$\theta_i : \mathcal{M} \to \mathbb{R}$ is continuous in the quotient topology. -/
theorem continuous_holonomyAngle (i : Fin 3) : Continuous (holonomyAngle i) :=
  (continuous_repAngle i).quotient_lift fun _ b h ↦ by
    obtain ⟨u, rfl⟩ := h
    exact repAngle_smul i u b

/-- The moment map $\theta = (\theta_1, \theta_2, \theta_3) : \mathcal{M} \to [0, \pi]^3$ on the
trinion $\mathrm{SU}(2)$-representation space. -/
noncomputable def momentMap (x : RepSpace) : Fin 3 → ℝ :=
  fun i ↦ holonomyAngle i x

/-- Unfolding identity for `Trinion.momentMap`. -/
theorem momentMap_def (x : RepSpace) : momentMap x = fun i ↦ holonomyAngle i x :=
  (rfl)

@[simp, grind =]
theorem momentMap_apply (x : RepSpace) (i : Fin 3) : momentMap x i = holonomyAngle i x :=
  (rfl)

@[simp, grind =]
theorem momentMap_mkRep (ρ : TrinionGroup →* TauCeti.SU2) :
    momentMap (mkRep ρ) = fun i ↦ repAngle i ρ :=
  (rfl)

/-- The moment map takes values in the cube $[0, \pi]^3 \subseteq \mathbb{R}^3$. -/
theorem momentMap_mem_cube (x : RepSpace) :
    momentMap x ∈ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) Real.pi) :=
  fun i _ ↦ holonomyAngle_mem_Icc i x

/-- The moment map $\theta : \mathcal{M} \to \mathbb{R}^3$ is continuous. -/
theorem continuous_momentMap : Continuous momentMap :=
  continuous_pi continuous_holonomyAngle

end Trinion

end Papers.arxiv_2506_16681

end
