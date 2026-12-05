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

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Papers.arxiv_2506_16681.MomentMapImage

/-!
# Normalized Holonomy Functions, Boundary Twist Flows, and the Torus Kernel Lattice

This module formalizes Section 4 (*The kernel of the Hamiltonian flows*) of Nathan Grieve, *About
the Bohr-Sommerfeld polytope and the multiplicative $\mathrm{SU}(2)$-eigenvalue problem for the
trinion* (`arXiv:2506.16681v1`), together with the boundary circle markings of Section 2, proved
under standard Lean axioms on top of `Papers.arxiv-2506.16681.TrinionRepSpace` and
`Papers.arxiv-2506.16681.MomentMapImage`.

## Main declarations

* **Normalized holonomy functions, trace functions, and normalized tetrahedron**:
  * `Trinion.normalizedAngle`, `Trinion.normalizedAngle_mem_Icc`,
    `Trinion.continuous_normalizedAngle`: the normalized holonomy angle functions
    $h_j := \frac{1}{\pi}\theta_j : \mathcal{M} \to [0, 1]$.
  * `Trinion.traceFunc`, `Trinion.coe_traceFunc_mkRep`,
    `Trinion.traceFunc_eq_two_mul_cos_pi_mul`: the boundary trace functions
    $f_{c_j} : \mathcal{M} \to \mathbb{R}$ descending $\mathrm{Re}\,\mathrm{Tr}(\rho(c_j))$ modulo
    $\mathrm{SU}(2)$-conjugation and satisfying $f_{c_j} = 2\cos(\pi h_j)$.
  * `Trinion.normalizedMomentMap`, `Trinion.normalizedMomentMap_eq_inv_pi_smul_momentMap`,
    `Trinion.normalizedTetrahedron`, `Trinion.mem_normalizedTetrahedron_iff_pi_smul`,
    `Trinion.convex_normalizedTetrahedron`, `Trinion.isClosed_normalizedTetrahedron`,
    `Trinion.isCompact_normalizedTetrahedron`, `Trinion.normalizedTetrahedron_eq_convexHull`,
    `Trinion.normalizedMomentMap_injective`, `Trinion.range_normalizedMomentMap`,
    `Trinion.normalizedMomentMapHomeomorph`: the normalized moment map $\mu = (h_1, h_2, h_3)$,
    the normalized Bohr–Sommerfeld tetrahedron in $[0, 1]^3$ and its convex-hull presentation
    $\mathrm{conv}\{(0,0,0), (1,1,0), (0,1,1), (1,0,1)\}$, and the homeomorphism
    $\mathcal{M} \simeq_{\mathrm{top}} \Delta_{\mathrm{norm}}$.
* **Open dense regular locus $U = \bigcap_j h_j^{-1}((0, 1))$ and convex polyhedral closure**:
  * `Trinion.regularAngleLocus`, `Trinion.isOpen_regularAngleLocus`,
    `Trinion.dense_regularAngleLocus`, `Trinion.image_normalizedMomentMap_regularAngleLocus`,
    `Trinion.closure_image_normalizedMomentMap_regularAngleLocus`,
    `Trinion.closure_image_normalizedMomentMap_regularAngleLocus_eq_convexHull`: openness and
    density of $U$ in $\mathcal{M}$ and identification of $\overline{\mu(U)}$ as the convex
    polyhedron $\Delta_{\mathrm{norm}}$.
* **Boundary circle $U(1)$, framed trinion space, and Hamiltonian twist flows**:
  * `Trinion.boundaryCircleExp`, `Trinion.coe_boundaryCircleExp`,
    `Trinion.image_boundaryCircleExp_Icc`, `Trinion.image_complex_exp_two_pi_Icc`: the boundary
    circle parameterization $U(1) = \{\exp(2\pi i \phi_j) : 0 \le \phi_j \le 1\}$.
  * `Trinion.FramedRep`, `Trinion.FramedRepSpace`, `Trinion.mkFramedRep`, `Trinion.forgetFrame`,
    `Trinion.forgetFrame_surjective`, `Trinion.instAddActionR3FramedRepSpace`,
    `Trinion.hamiltonianFlow`, `Trinion.hamiltonianFlow_zero`, `Trinion.hamiltonianFlow_add`,
    `Trinion.hamiltonianFlow_comm`, `Trinion.vadd_eq_comp_hamiltonianFlow`,
    `Trinion.normalizedAngle_forgetFrame_hamiltonianFlow`,
    `Trinion.hasDerivAt_normalizedAngle_hamiltonianFlow`, `Trinion.framedRegularLocus`,
    `Trinion.closure_image_framedRegularLocus`: the boundary-framed trinion representation space,
    the commuting boundary twist flows $\Phi^{h_j}_t$, conservation and vanishing time derivative
    of $h_k$ along $\Phi^{h_j}_t$, and invariance of the open regular locus.
* **Kernel lattice $\Lambda \subseteq \mathbb{R}^3$ of rank $3$ and torus
  $\mathrm{K} = \mathbb{R}^3 / \Lambda$**:
  * `Trinion.latticeGenE1`, `Trinion.latticeGenE2`, `Trinion.latticeGenE3`,
    `Trinion.latticeGenE0`, `Trinion.latticeGenE0_eq_half_smul_sum`, `Trinion.flowLattice`,
    `Trinion.mem_flowLattice_iff`, `Trinion.hamiltonianFlowKernel`,
    `Trinion.hamiltonianFlowKernel_eq_flowLattice`,
    `Trinion.forall_vadd_eq_self_iff_mem_flowLattice`, `Trinion.flowLatticeBasis`,
    `Trinion.finrank_flowLattice`: the four spanning vectors
    $\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3, \mathbf{e}_0$, equality of the Hamiltonian flow
    kernel with $\Lambda$, explicit $3$-element $\mathbb{Z}$-basis, and rank identity
    $\mathrm{rank}_{\mathbb{Z}}(\Lambda) = 3$.
  * `Trinion.FlowTorus`, `Trinion.instCompactSpaceFlowTorus`, `Trinion.instT2SpaceFlowTorus`,
    `Trinion.instAddActionFlowTorusFramedRegularLocus`,
    `Trinion.flowTorus_vadd_eq_self_forall_iff`, `Trinion.exists_flowTorus_vadd_eq_iff`,
    `Trinion.existsUnique_flowTorus_vadd_eq_of_isIrreducibleRep`: the compact Hausdorff quotient
    torus $\mathrm{K} = \mathbb{R}^3 / \Lambda$, its faithful action on the regular locus,
    transitivity on every regular moment-map fiber, and free-and-transitive torsor action on every
    irreducible fiber.

## Source correspondence

Specification file: `29-Jan-2025-Trinion-Quantum-Horn.tex`
(`arXiv:2506.16681v1`).
* Section 2 (lines 340–344): boundary marked points on the three boundary components of the planar
  trinion, realized algebraically via `Trinion.FramedRep` and `Trinion.FramedRepSpace`.
* Section 4 (lines 748–777): normalized holonomy functions $h_j = \frac{1}{\pi}\theta_j$, trace
  relation $f_{c_j} = 2\cos(\pi h_j)$, and bijection between $\mathcal{M}$ and the normalized
  tetrahedron in $[0, 1]^3$.
* Section 4 (lines 778–786): open locus $U = \bigcap_j h_j^{-1}((0, 1))$, its density, and the
  convex polyhedral closure $\overline{\mu(U)}$.
* Section 4 (lines 753–762, 788–806): boundary circle parameterization of $U(1)$, commuting
  Hamiltonian twist flows $\Phi^{h_j}_t$, rank-$3$ kernel lattice $\Lambda$ spanned by
  $\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3, \mathbf{e}_0$, and induced action of the compact torus
  $\mathrm{K} = \mathbb{R}^3 / \Lambda$.

## Formalization Notes

None. Note a minor typographical comma in display line 800 of `arXiv:2506.16681v1`, which writes
$\mathbf{e}_0 = \frac{1}{2}(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3) = (\frac{1}{2}, \frac{1}{2},
\frac{1}{2})$ where the vector sum $\frac{1}{2}(\mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3)$ is
meant and immediately evaluated to $(\frac{1}{2}, \frac{1}{2}, \frac{1}{2})$.
-/

public section

namespace Papers.arxiv_2506_16681

namespace Trinion

/-! ### Normalized holonomy functions, trace functions, and the normalized tetrahedron -/

/-- The $j$-th normalized holonomy angle function $h_j(x) := \frac{1}{\pi} \theta_j(x)$ on the
trinion $\mathrm{SU}(2)$-representation space $\mathcal{M}$. -/
noncomputable def normalizedAngle (j : Fin 3) (x : RepSpace) : ℝ := holonomyAngle j x / Real.pi

/-- Unfolding identity for `Trinion.normalizedAngle`. -/
theorem normalizedAngle_def (j : Fin 3) (x : RepSpace) :
    normalizedAngle j x = holonomyAngle j x / Real.pi := (rfl)

@[simp, grind =]
theorem normalizedAngle_mkRep (j : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    normalizedAngle j (mkRep ρ) = repAngle j ρ / Real.pi := by
  rw [normalizedAngle_def, holonomyAngle_mkRep]

/-- Each normalized holonomy angle $h_j(x)$ takes values in $[0, 1]$. -/
theorem normalizedAngle_mem_Icc (j : Fin 3) (x : RepSpace) :
    normalizedAngle j x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlb, hub⟩ := holonomyAngle_mem_Icc j x
  exact ⟨div_nonneg hlb Real.pi_pos.le, (div_le_one Real.pi_pos).mpr hub⟩

/-- For each $j \in \mathrm{Fin}\, 3$, the normalized holonomy angle function
$h_j : \mathcal{M} \to \mathbb{R}$ is continuous. -/
theorem continuous_normalizedAngle (j : Fin 3) : Continuous (normalizedAngle j) :=
  (continuous_holonomyAngle j).div_const Real.pi

private lemma trace_re_smul_gen (j : Fin 3) (u : TauCeti.SU2)
    (ρ : TrinionGroup →* TauCeti.SU2) :
    (((u • ρ) (gen j) : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
      ((ρ (gen j) : Matrix (Fin 2) (Fin 2) ℂ).trace).re := by
  rw [smul_apply, TauCeti.SU2.trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩).symm]

/-- The $j$-th boundary trace function $f_{c_j} : \mathcal{M} \to \mathbb{R}$, descended from
$\rho \mapsto \mathrm{Re}\,\mathrm{Tr}(\rho(c_j))$ modulo $\mathrm{SU}(2)$-conjugation. -/
noncomputable def traceFunc (j : Fin 3) : RepSpace → ℝ :=
  Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 (TrinionGroup →* TauCeti.SU2))
    (fun ρ ↦ ((ρ (gen j) : Matrix (Fin 2) (Fin 2) ℂ).trace).re)
    fun _ _ ⟨u, hu⟩ ↦ hu ▸ trace_re_smul_gen j u _

/-- Unfolding identity for `Trinion.traceFunc`. -/
theorem traceFunc_def (j : Fin 3) (x : RepSpace) :
    traceFunc j x =
      Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 (TrinionGroup →* TauCeti.SU2))
        (fun ρ ↦ ((ρ (gen j) : Matrix (Fin 2) (Fin 2) ℂ).trace).re)
        (fun _ _ ⟨u, hu⟩ ↦ hu ▸ by
          rw [smul_apply, TauCeti.SU2.trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩).symm]) x :=
  (rfl)

@[simp, grind =]
theorem traceFunc_mkRep (j : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    traceFunc j (mkRep ρ) = ((ρ (gen j) : Matrix (Fin 2) (Fin 2) ℂ).trace).re := by
  rw [traceFunc_def, mkRep_def]; rfl

/-- Complex coercion of `traceFunc j (mkRep ρ)` recovers the complex matrix trace
$\mathrm{Tr}(\rho(c_j))$. -/
theorem coe_traceFunc_mkRep (j : Fin 3) (ρ : TrinionGroup →* TauCeti.SU2) :
    (traceFunc j (mkRep ρ) : ℂ) = (ρ (gen j) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [traceFunc_mkRep, ← trace_eq_ofReal_re]

/-- For every $j \in \mathrm{Fin}\, 3$, the trace function $f_{c_j} : \mathcal{M} \to \mathbb{R}$
is continuous. -/
theorem continuous_traceFunc (j : Fin 3) : Continuous (traceFunc j) :=
  (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_eval_gen j)).matrix_trace)).quotient_lift
    fun _ b h ↦ by
      obtain ⟨u, rfl⟩ := h
      exact trace_re_smul_gen j u b

/-- The boundary trace function satisfies $f_{c_j}(x) = 2 \cos(\pi h_j(x))$ for every
$x \in \mathcal{M}$. -/
theorem traceFunc_eq_two_mul_cos_pi_mul (j : Fin 3) (x : RepSpace) :
    traceFunc j x = 2 * Real.cos (Real.pi * normalizedAngle j x) := by
  obtain ⟨ρ, rfl⟩ := mkRep_surjective x
  rw [traceFunc_mkRep, normalizedAngle_mkRep, mul_div_cancel₀ _ Real.pi_ne_zero, repAngle_def,
    cos_su2Angle]
  ring

/-- The normalized moment map $\mu = (h_0, h_1, h_2) : \mathcal{M} \to \mathbb{R}^3$. -/
noncomputable def normalizedMomentMap (x : RepSpace) : Fin 3 → ℝ := fun j ↦ normalizedAngle j x

/-- Unfolding identity for `Trinion.normalizedMomentMap`. -/
theorem normalizedMomentMap_def (x : RepSpace) :
    normalizedMomentMap x = fun j ↦ normalizedAngle j x := (rfl)

@[simp, grind =]
theorem normalizedMomentMap_apply (x : RepSpace) (j : Fin 3) :
    normalizedMomentMap x j = normalizedAngle j x := (rfl)

/-- The normalized moment map equals $\pi^{-1}$ times `Trinion.momentMap`. -/
theorem normalizedMomentMap_eq_inv_pi_smul_momentMap (x : RepSpace) :
    normalizedMomentMap x = (Real.pi)⁻¹ • momentMap x := by
  ext j; simp [normalizedAngle_def, div_eq_inv_mul]

/-- Continuity of the normalized moment map $\mu : \mathcal{M} \to \mathbb{R}^3$. -/
theorem continuous_normalizedMomentMap : Continuous normalizedMomentMap :=
  continuous_pi continuous_normalizedAngle

/-- The normalized Bohr–Sommerfeld tetrahedron in $[0, 1]^3$ cut out by
$|t_0 - t_1| \le t_2 \le t_0 + t_1$ and $t_0 + t_1 + t_2 \le 2$. -/
def normalizedTetrahedron : Set (Fin 3 → ℝ) :=
  {t | (∀ j : Fin 3, t j ∈ Set.Icc (0 : ℝ) 1) ∧ |t 0 - t 1| ≤ t 2 ∧ t 2 ≤ t 0 + t 1 ∧
    t 0 + t 1 + t 2 ≤ 2}

/-- Unfolding identity for `Trinion.normalizedTetrahedron`. -/
theorem normalizedTetrahedron_def :
    normalizedTetrahedron = {t | (∀ j : Fin 3, t j ∈ Set.Icc (0 : ℝ) 1) ∧ |t 0 - t 1| ≤ t 2 ∧
      t 2 ≤ t 0 + t 1 ∧ t 0 + t 1 + t 2 ≤ 2} := (rfl)

@[simp, grind =]
theorem mem_normalizedTetrahedron_iff {t : Fin 3 → ℝ} :
    t ∈ normalizedTetrahedron ↔ (∀ j : Fin 3, t j ∈ Set.Icc (0 : ℝ) 1) ∧ |t 0 - t 1| ≤ t 2 ∧
      t 2 ≤ t 0 + t 1 ∧ t 0 + t 1 + t 2 ≤ 2 := Iff.rfl

/-- A triple $t \in \mathbb{R}^3$ lies in `normalizedTetrahedron` if and only if $\pi \cdot t$ lies
in `bohrSommerfeldTetrahedron`. -/
theorem mem_normalizedTetrahedron_iff_pi_smul {t : Fin 3 → ℝ} :
    t ∈ normalizedTetrahedron ↔ Real.pi • t ∈ bohrSommerfeldTetrahedron := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨-, habs, hsum, htwo⟩
    obtain ⟨hneg, hpos⟩ := abs_le.mp habs
    rw [mem_bohrSommerfeldTetrahedron_iff]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro hθ
    have hcube := fun j ↦ mem_Icc_of_mem_bohrSommerfeldTetrahedron hθ j
    obtain ⟨h1, h2, h3, h4⟩ := mem_bohrSommerfeldTetrahedron_iff.mp hθ
    simp only [Pi.smul_apply, smul_eq_mul] at hcube h1 h2 h3 h4
    refine ⟨fun j ↦ ⟨by nlinarith [(hcube j).1], by nlinarith [(hcube j).2]⟩,
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- The normalized tetrahedron is convex in $\mathbb{R}^3$. -/
theorem convex_normalizedTetrahedron : Convex ℝ normalizedTetrahedron := by
  rintro x hx y hy a b ha hb hab
  rw [mem_normalizedTetrahedron_iff_pi_smul] at hx hy ⊢
  rw [smul_add, smul_comm Real.pi a, smul_comm Real.pi b]
  exact convex_bohrSommerfeldTetrahedron hx hy ha hb hab

/-- The normalized tetrahedron is closed in $\mathbb{R}^3$. -/
theorem isClosed_normalizedTetrahedron : IsClosed normalizedTetrahedron := by
  have heq :
      normalizedTetrahedron =
        (fun t : Fin 3 → ℝ ↦ Real.pi • t) ⁻¹' bohrSommerfeldTetrahedron :=
    Set.ext fun _ ↦ mem_normalizedTetrahedron_iff_pi_smul
  rw [heq]
  exact isClosed_bohrSommerfeldTetrahedron.preimage
    ((continuous_const (y := Real.pi)).smul continuous_id)

/-- The normalized tetrahedron is compact in $\mathbb{R}^3$. -/
theorem isCompact_normalizedTetrahedron : IsCompact normalizedTetrahedron :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    isClosed_normalizedTetrahedron fun _ ht j _ ↦ ht.1 j

/-- Compactness of `Trinion.normalizedTetrahedron` with the subspace topology. -/
instance instCompactSpaceNormalizedTetrahedron : CompactSpace normalizedTetrahedron :=
  isCompact_iff_compactSpace.mp isCompact_normalizedTetrahedron

/-- The normalized tetrahedron equals the convex hull of its four vertices
$(0, 0, 0)$, $(1, 1, 0)$, $(0, 1, 1)$, and $(1, 0, 1)$. -/
theorem normalizedTetrahedron_eq_convexHull :
    normalizedTetrahedron =
      convexHull ℝ ({![0, 0, 0], ![1, 1, 0], ![0, 1, 1], ![1, 0, 1]} : Set (Fin 3 → ℝ)) := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (Real.pi)⁻¹ • LinearMap.id
  have himg : normalizedTetrahedron = f '' bohrSommerfeldTetrahedron := by
    ext t
    rw [mem_normalizedTetrahedron_iff_pi_smul]
    constructor
    · intro ht
      refine ⟨Real.pi • t, ht, ?_⟩
      simp [f]
    · rintro ⟨θ, hθ, rfl⟩
      simpa [f, smul_inv_smul₀ Real.pi_ne_zero] using hθ
  rw [himg, bohrSommerfeldTetrahedron_eq_convexHull, f.image_convexHull]
  congr 1
  have hfS : f vertexS = ![0, 0, 0] := by ext j; fin_cases j <;> simp [f]
  have hfR : f vertexR = ![1, 1, 0] := by ext j; fin_cases j <;> simp [f, Real.pi_ne_zero]
  have hfQ : f vertexQ = ![0, 1, 1] := by ext j; fin_cases j <;> simp [f, Real.pi_ne_zero]
  have hfP : f vertexP = ![1, 0, 1] := by ext j; fin_cases j <;> simp [f, Real.pi_ne_zero]
  simp [Set.image_insert_eq, hfS, hfR, hfQ, hfP]

/-- For every $x \in \mathcal{M}$, `normalizedMomentMap x` belongs to `normalizedTetrahedron`. -/
theorem normalizedMomentMap_mem_normalizedTetrahedron (x : RepSpace) :
    normalizedMomentMap x ∈ normalizedTetrahedron := by
  rw [mem_normalizedTetrahedron_iff_pi_smul, normalizedMomentMap_eq_inv_pi_smul_momentMap,
    smul_inv_smul₀ Real.pi_ne_zero]
  exact momentMap_mem_bohrSommerfeldTetrahedron x

/-- The normalized moment map $\mu : \mathcal{M} \to \mathbb{R}^3$ is injective. -/
theorem normalizedMomentMap_injective : Function.Injective normalizedMomentMap := by
  intro x₁ x₂ h
  apply momentMap_injective
  have hpi : Real.pi • normalizedMomentMap x₁ = Real.pi • normalizedMomentMap x₂ :=
    congrArg (Real.pi • ·) h
  simpa only [normalizedMomentMap_eq_inv_pi_smul_momentMap, smul_inv_smul₀ Real.pi_ne_zero]
    using hpi

/-- The image of `normalizedMomentMap` is precisely `normalizedTetrahedron`. -/
theorem range_normalizedMomentMap : Set.range normalizedMomentMap = normalizedTetrahedron := by
  refine Set.Subset.antisymm ?_ (fun t ht ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    exact normalizedMomentMap_mem_normalizedTetrahedron x
  · have hpi : Real.pi • t ∈ Set.range momentMap := by
      rw [range_momentMap]
      exact mem_normalizedTetrahedron_iff_pi_smul.mp ht
    obtain ⟨x, hx⟩ := hpi
    refine ⟨x, ?_⟩
    rw [normalizedMomentMap_eq_inv_pi_smul_momentMap, hx, inv_smul_smul₀ Real.pi_ne_zero]

private noncomputable def normalizedMomentMapToTetrahedron (x : RepSpace) :
    normalizedTetrahedron :=
  ⟨normalizedMomentMap x, normalizedMomentMap_mem_normalizedTetrahedron x⟩

/-- Bijection between `RepSpace` and `normalizedTetrahedron` induced by `normalizedMomentMap`. -/
noncomputable def normalizedMomentMapEquiv : RepSpace ≃ normalizedTetrahedron :=
  Equiv.ofBijective normalizedMomentMapToTetrahedron
    ⟨fun _ _ h ↦ normalizedMomentMap_injective (congrArg Subtype.val h), fun y ↦ by
      have hy : (y : Fin 3 → ℝ) ∈ Set.range normalizedMomentMap := by
        rw [range_normalizedMomentMap]; exact y.2
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =]
theorem coe_normalizedMomentMapEquiv (x : RepSpace) :
    (normalizedMomentMapEquiv x : Fin 3 → ℝ) = normalizedMomentMap x :=
  (rfl)

@[simp, grind =]
theorem normalizedMomentMap_normalizedMomentMapEquiv_symm (y : normalizedTetrahedron) :
    normalizedMomentMap (normalizedMomentMapEquiv.symm y) = (y : Fin 3 → ℝ) :=
  (coe_normalizedMomentMapEquiv (normalizedMomentMapEquiv.symm y)).symm.trans
    (congrArg Subtype.val (normalizedMomentMapEquiv.apply_symm_apply y))

/-- Topological homeomorphism between the trinion $\mathrm{SU}(2)$-representation space
$\mathcal{M}$ and the normalized Bohr–Sommerfeld tetrahedron induced by `normalizedMomentMap`. -/
noncomputable def normalizedMomentMapHomeomorph : RepSpace ≃ₜ normalizedTetrahedron :=
  Continuous.homeoOfEquivCompactToT2 (f := normalizedMomentMapEquiv)
    (continuous_normalizedMomentMap.subtype_mk normalizedMomentMap_mem_normalizedTetrahedron)

@[simp, grind =]
theorem coe_normalizedMomentMapHomeomorph (x : RepSpace) :
    (normalizedMomentMapHomeomorph x : Fin 3 → ℝ) = normalizedMomentMap x :=
  (rfl)

@[simp, grind =]
theorem normalizedMomentMap_normalizedMomentMapHomeomorph_symm (y : normalizedTetrahedron) :
    normalizedMomentMap (normalizedMomentMapHomeomorph.symm y) = (y : Fin 3 → ℝ) :=
  (coe_normalizedMomentMapHomeomorph (normalizedMomentMapHomeomorph.symm y)).symm.trans
    (congrArg Subtype.val (normalizedMomentMapHomeomorph.apply_symm_apply y))

@[simp, grind =]
theorem normalizedMomentMapHomeomorph_symm_mk (x : RepSpace) :
    normalizedMomentMapHomeomorph.symm
      ⟨normalizedMomentMap x, normalizedMomentMap_mem_normalizedTetrahedron x⟩ = x :=
  normalizedMomentMapHomeomorph.symm_apply_apply x

/-! ### Open dense locus $U = \bigcap_j h_j^{-1}((0, 1))$ and convex polyhedral closure -/

/-- The open locus $U = \bigcap_{j=0}^2 h_j^{-1}((0, 1)) \subseteq \mathcal{M}$ where all three
normalized holonomy angles lie strictly between $0$ and $1$. -/
noncomputable def regularAngleLocus : Set RepSpace :=
  ⋂ j : Fin 3, normalizedAngle j ⁻¹' Set.Ioo (0 : ℝ) 1

/-- Unfolding identity for `Trinion.regularAngleLocus`. -/
theorem regularAngleLocus_def :
    regularAngleLocus = ⋂ j : Fin 3, normalizedAngle j ⁻¹' Set.Ioo (0 : ℝ) 1 :=
  (rfl)

@[simp, grind =]
theorem mem_regularAngleLocus_iff {x : RepSpace} :
    x ∈ regularAngleLocus ↔ ∀ j : Fin 3, normalizedAngle j x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [regularAngleLocus_def, Set.mem_iInter]
  rfl

/-- The locus $U = \bigcap_j h_j^{-1}((0, 1))$ is open in $\mathcal{M}$. -/
theorem isOpen_regularAngleLocus : IsOpen regularAngleLocus :=
  isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (continuous_normalizedAngle j)

/-- The normalized moment map carries `[quarterTurnRep]` to $(1/2, 1/2, 1/2)$. -/
theorem normalizedMomentMap_mkRep_quarterTurnRep :
    normalizedMomentMap (mkRep quarterTurnRep) = ![1 / 2, 1 / 2, 1 / 2] := by
  rw [normalizedMomentMap_eq_inv_pi_smul_momentMap, momentMap_mkRep_quarterTurnRep]
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp [Real.pi_ne_zero]

/-- The explicit irreducible representation class `[quarterTurnRep]` belongs to
`regularAngleLocus`. -/
theorem mkRep_quarterTurnRep_mem_regularAngleLocus :
    mkRep quarterTurnRep ∈ regularAngleLocus := by
  rw [mem_regularAngleLocus_iff]
  intro j
  have hj := congrFun normalizedMomentMap_mkRep_quarterTurnRep j
  rw [normalizedMomentMap_apply] at hj
  rw [hj]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Set.mem_Ioo] <;> norm_num

/-- `regularAngleLocus` is nonempty. -/
theorem regularAngleLocus_nonempty : regularAngleLocus.Nonempty :=
  ⟨mkRep quarterTurnRep, mkRep_quarterTurnRep_mem_regularAngleLocus⟩

/-- The image of `regularAngleLocus` under `normalizedMomentMap` is the intersection of
`normalizedTetrahedron` with the open unit cube $(0, 1)^3$. -/
theorem image_normalizedMomentMap_regularAngleLocus :
    normalizedMomentMap '' regularAngleLocus =
      normalizedTetrahedron ∩ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨normalizedMomentMap_mem_normalizedTetrahedron x,
      fun j _ ↦ mem_regularAngleLocus_iff.mp hx j⟩
  · rintro t ⟨ht, hcube⟩
    have hrange : t ∈ Set.range normalizedMomentMap := by
      rw [range_normalizedMomentMap]; exact ht
    obtain ⟨x, rfl⟩ := hrange
    exact ⟨x, mem_regularAngleLocus_iff.mpr fun j ↦ hcube j trivial, rfl⟩

private lemma half_triple_mem_normalizedTetrahedron :
    (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ normalizedTetrahedron := by
  rw [← normalizedMomentMap_mkRep_quarterTurnRep]
  exact normalizedMomentMap_mem_normalizedTetrahedron (mkRep quarterTurnRep)

private lemma mem_closure_normalizedTetrahedron_inter_open_cube {t : Fin 3 → ℝ}
    (ht : t ∈ normalizedTetrahedron) :
    t ∈ closure (normalizedTetrahedron ∩ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  set c : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
  set ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have h1mε_nonneg : 0 ≤ 1 - ε := by linarith
  let s : Fin 3 → ℝ := (1 - ε) • t + ε • c
  have hs_tet : s ∈ normalizedTetrahedron :=
    convex_normalizedTetrahedron ht half_triple_mem_normalizedTetrahedron h1mε_nonneg hε_pos.le
      (by ring)
  have hs_cube : s ∈ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1) := by
    intro j _
    have htj := ht.1 j
    have hcj : c j = 1 / 2 := by fin_cases j <;> rfl
    simp only [s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcj]
    exact ⟨by nlinarith [htj.1], by nlinarith [htj.2]⟩
  refine ⟨s, ⟨hs_tet, hs_cube⟩, ?_⟩
  have hdiff : t - s = ε • (t - c) := by
    ext j; simp only [s, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hε_pos.le]
  have hnorm_le : ‖t - c‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    have htj := ht.1 j
    have hcj : c j = 1 / 2 := by fin_cases j <;> rfl
    rw [Pi.sub_apply, hcj, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [htj.1], by linarith [htj.2]⟩
  nlinarith

/-- The closure of $\mu(U)$ in $\mathbb{R}^3$ equals `normalizedTetrahedron`. -/
theorem closure_image_normalizedMomentMap_regularAngleLocus :
    closure (normalizedMomentMap '' regularAngleLocus) = normalizedTetrahedron := by
  rw [image_normalizedMomentMap_regularAngleLocus]
  exact Set.Subset.antisymm
    (closure_minimal Set.inter_subset_left isClosed_normalizedTetrahedron)
    fun _ ht ↦ mem_closure_normalizedTetrahedron_inter_open_cube ht

/-- The closure of $\mu(U)$ in $\mathbb{R}^3$ is the convex polyhedron spanned by
$(0, 0, 0)$, $(1, 1, 0)$, $(0, 1, 1)$, and $(1, 0, 1)$. -/
theorem closure_image_normalizedMomentMap_regularAngleLocus_eq_convexHull :
    closure (normalizedMomentMap '' regularAngleLocus) =
      convexHull ℝ ({![0, 0, 0], ![1, 1, 0], ![0, 1, 1], ![1, 0, 1]} : Set (Fin 3 → ℝ)) := by
  rw [closure_image_normalizedMomentMap_regularAngleLocus, normalizedTetrahedron_eq_convexHull]

/-- The open locus $U = \bigcap_j h_j^{-1}((0, 1))$ is dense in $\mathcal{M}$. -/
theorem dense_regularAngleLocus : Dense regularAngleLocus := by
  intro x
  rw [mem_closure_iff]
  intro V hV hxV
  let W : Set normalizedTetrahedron := normalizedMomentMapHomeomorph.symm ⁻¹' V
  have hW_open : IsOpen W := hV.preimage normalizedMomentMapHomeomorph.symm.continuous
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hW_open
  have hmx_O : normalizedMomentMap x ∈ O := by
    have hmx_W : normalizedMomentMapHomeomorph x ∈ W := by
      change normalizedMomentMapHomeomorph.symm (normalizedMomentMapHomeomorph x) ∈ V
      rwa [normalizedMomentMapHomeomorph.symm_apply_apply]
    have hmx_pre :
        (⟨normalizedMomentMap x, normalizedMomentMap_mem_normalizedTetrahedron x⟩ :
          normalizedTetrahedron) ∈ Subtype.val ⁻¹' O := by
      rwa [hO_eq]
    exact hmx_pre
  have hcl : normalizedMomentMap x ∈ closure (normalizedMomentMap '' regularAngleLocus) := by
    rw [closure_image_normalizedMomentMap_regularAngleLocus]
    exact normalizedMomentMap_mem_normalizedTetrahedron x
  obtain ⟨t, htO, y, hyU, rfl⟩ := (mem_closure_iff.mp hcl) O hO_open hmx_O
  refine ⟨y, ?_, hyU⟩
  have hyW : normalizedMomentMapHomeomorph y ∈ W := by
    rw [← hO_eq]
    exact htO
  simpa only [W, Set.mem_preimage, normalizedMomentMapHomeomorph.symm_apply_apply] using hyW

/-! ### Boundary circle $U(1)$, framed trinion space, and Hamiltonian twist flows -/

/-- Parameterization of the boundary circle $U(1)$ by $\varphi \mapsto \exp(2\pi i \varphi)$ for
$\varphi \in \mathbb{R}$. -/
noncomputable def boundaryCircleExp (φ : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * φ)

/-- Unfolding identity for `Trinion.boundaryCircleExp`. -/
theorem boundaryCircleExp_def (φ : ℝ) :
    boundaryCircleExp φ = Circle.exp (2 * Real.pi * φ) :=
  (rfl)

@[simp, grind =]
theorem coe_boundaryCircleExp (φ : ℝ) :
    (boundaryCircleExp φ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) := by
  rw [boundaryCircleExp_def, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The interval $[0, 1]$ maps surjectively onto the unitary circle $U(1)$ under
`boundaryCircleExp`. -/
theorem image_boundaryCircleExp_Icc :
    Set.image boundaryCircleExp (Set.Icc (0 : ℝ) 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  let φ : ℝ := Int.fract (θ / (2 * Real.pi))
  have hφ : φ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨φ, hφ, ?_⟩
  rw [boundaryCircleExp_def, Circle.exp_eq_exp]
  refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  change 2 * Real.pi * (θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋) = _
  push_cast; field_simp [h2pi]; ring

/-- In $\mathbb{C}$, the image of $[0, 1]$ under $\varphi \mapsto \exp(2\pi i \varphi)$ equals the
unit circle $\{z \in \mathbb{C} : |z| = 1\}$. -/
theorem image_complex_exp_two_pi_Icc :
    Set.image (fun φ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)))
      (Set.Icc (0 : ℝ) 1) = Metric.sphere (0 : ℂ) 1 := by
  ext w; refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨φ, -, rfl⟩; dsimp only; rw [← coe_boundaryCircleExp]; exact (boundaryCircleExp φ).2
  · have hz : (⟨w, hw⟩ : Circle) ∈ Set.image boundaryCircleExp (Set.Icc (0 : ℝ) 1) := by
      rw [image_boundaryCircleExp_Icc]; trivial
    obtain ⟨φ, hφ, hφz⟩ := hz
    exact ⟨φ, hφ, by dsimp only; rw [← coe_boundaryCircleExp, hφz]⟩

/-- A boundary-framed $\mathrm{SU}(2)$-representation of the trinion consists of a representation
$\rho : \pi_1 \to \mathrm{SU}(2)$ together with boundary frames $g : \mathrm{Fin}\, 3 \to
\mathrm{SU}(2)$ satisfying $\rho(c_j) = g_j C(\theta_j(\rho)) g_j^{-1}$ for each boundary
component $c_j$. -/
abbrev FramedRep : Type :=
  {p : (TrinionGroup →* TauCeti.SU2) × (Fin 3 → TauCeti.SU2) //
    ∀ j : Fin 3, p.1 (gen j) = p.2 j * conjRep (repAngle j p.1) * (p.2 j)⁻¹}

/-- Simultaneous action of $\mathrm{SU}(2)$ on boundary-framed representations by conjugating the
representation and left-multiplying each boundary frame. -/
instance instMulActionSU2FramedRep : MulAction TauCeti.SU2 FramedRep where
  smul u x :=
    ⟨(u • x.1.1, fun j ↦ u * x.1.2 j), fun j ↦ by
      rw [smul_apply, repAngle_smul, x.2 j]
      group⟩
  one_smul x := Subtype.ext <| Prod.ext (one_smul _ x.1.1) (funext fun j ↦ one_mul (x.1.2 j))
  mul_smul u v x := Subtype.ext <| Prod.ext (mul_smul u v x.1.1)
    (funext fun j ↦ mul_assoc u v (x.1.2 j))

@[simp, grind =]
theorem coe_smul_framedRep_fst (u : TauCeti.SU2) (x : FramedRep) :
    (u • x).1.1 = u • x.1.1 :=
  (rfl)

@[simp, grind =]
theorem coe_smul_framedRep_snd (u : TauCeti.SU2) (x : FramedRep) (j : Fin 3) :
    (u • x).1.2 j = u * x.1.2 j :=
  (rfl)

/-- Continuity of the simultaneous $\mathrm{SU}(2)$-action on `FramedRep`. -/
instance instContinuousSMulSU2FramedRep : ContinuousSMul TauCeti.SU2 FramedRep where
  continuous_smul :=
    Continuous.subtype_mk
      (Continuous.prodMk
        (continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd))))
        (continuous_pi fun j ↦ continuous_fst.mul
          ((continuous_apply j).comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_snd))))) _

/-- The boundary-framed trinion $\mathrm{SU}(2)$-representation space, defined as the quotient of
`FramedRep` by the simultaneous $\mathrm{SU}(2)$-action. -/
abbrev FramedRepSpace : Type := MulAction.orbitRel.Quotient TauCeti.SU2 FramedRep

/-- Quotient projection sending a boundary-framed representation to its $\mathrm{SU}(2)$-orbit in
`FramedRepSpace`. -/
def mkFramedRep (x : FramedRep) : FramedRepSpace := Quotient.mk'' x

/-- Unfolding identity for `Trinion.mkFramedRep`. -/
theorem mkFramedRep_def (x : FramedRep) : mkFramedRep x = Quotient.mk'' x := (rfl)

/-- Surjectivity of `mkFramedRep : FramedRep → FramedRepSpace`. -/
theorem mkFramedRep_surjective : Function.Surjective mkFramedRep :=
  fun x ↦ Quotient.inductionOn' x fun p ↦ ⟨p, rfl⟩

/-- Two boundary-framed representations define the same point in `FramedRepSpace` if and only if
they lie in the same $\mathrm{SU}(2)$-orbit. -/
theorem mkFramedRep_eq_iff {x₁ x₂ : FramedRep} :
    mkFramedRep x₁ = mkFramedRep x₂ ↔ ∃ u : TauCeti.SU2, u • x₁ = x₂ := by
  rw [mkFramedRep_def, mkFramedRep_def, Quotient.eq'']
  change (∃ u : TauCeti.SU2, u • x₂ = x₁) ↔ ∃ u : TauCeti.SU2, u • x₁ = x₂
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u⁻¹, hu ▸ inv_smul_smul u x₂⟩,
    fun ⟨u, hu⟩ ↦ ⟨u⁻¹, hu ▸ inv_smul_smul u x₁⟩⟩

@[simp, grind =]
theorem mkFramedRep_smul (u : TauCeti.SU2) (x : FramedRep) :
    mkFramedRep (u • x) = mkFramedRep x :=
  mkFramedRep_eq_iff.mpr ⟨u⁻¹, inv_smul_smul u x⟩

/-- Continuity of `mkFramedRep`. -/
theorem continuous_mkFramedRep : Continuous mkFramedRep := continuous_quotient_mk'

/-- Forgetful projection `FramedRepSpace → RepSpace` forgetting the boundary frames. -/
def forgetFrame : FramedRepSpace → RepSpace :=
  Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 FramedRep) (fun x ↦ mkRep x.1.1)
    fun _ b ⟨u, hu⟩ ↦ by rw [← hu]; exact mkRep_smul u b.1.1

/-- Unfolding identity for `Trinion.forgetFrame`. -/
theorem forgetFrame_def (x : FramedRepSpace) :
    forgetFrame x = Quotient.lift (s := MulAction.orbitRel TauCeti.SU2 FramedRep)
      (fun p ↦ mkRep p.1.1) (fun _ b ⟨u, hu⟩ ↦ by rw [← hu]; exact mkRep_smul u b.1.1) x := (rfl)

@[simp, grind =]
theorem forgetFrame_mkFramedRep (x : FramedRep) :
    forgetFrame (mkFramedRep x) = mkRep x.1.1 := (rfl)

/-- Every representation $\rho : \pi_1 \to \mathrm{SU}(2)$ admits boundary frames placing each
generator $\rho(c_j)$ into its standard diagonal conjugacy representative $C(\theta_j(\rho))$. -/
theorem exists_framedRep_fst_eq (ρ : TrinionGroup →* TauCeti.SU2) :
    ∃ x : FramedRep, x.1.1 = ρ := by
  have hex : ∀ j : Fin 3, ∃ g : TauCeti.SU2,
      ρ (gen j) = g * conjRep (repAngle j ρ) * g⁻¹ := by
    intro j
    obtain ⟨u, hu⟩ := isConj_iff.mp
      (mem_conjClass_iff.mp (mem_conjClass_su2Angle (ρ (gen j))))
    refine ⟨u⁻¹, ?_⟩
    rw [repAngle_def, ← hu]
    group
  choose g hg using hex
  exact ⟨⟨(ρ, g), hg⟩, rfl⟩

/-- The forgetful projection `forgetFrame : FramedRepSpace → RepSpace` is surjective. -/
theorem forgetFrame_surjective : Function.Surjective forgetFrame := by
  intro y
  obtain ⟨ρ, rfl⟩ := mkRep_surjective y
  obtain ⟨x, hx⟩ := exists_framedRep_fst_eq ρ
  exact ⟨mkFramedRep x, by rw [forgetFrame_mkFramedRep, hx]⟩

/-- The forgetful projection `forgetFrame : FramedRepSpace → RepSpace` is continuous. -/
theorem continuous_forgetFrame : Continuous forgetFrame :=
  (continuous_mkRep.comp (continuous_fst.comp continuous_subtype_val)).quotient_lift
    fun _ b h ↦ by
      obtain ⟨u, rfl⟩ := h
      exact mkRep_smul u b.1.1

/-- Right boundary-frame twist action of $\mathbb{R}^3$ on `FramedRep`, rotating the $j$-th
boundary frame by $C(2\pi \lambda_j)$. -/
noncomputable instance instAddActionR3FramedRep : AddAction (Fin 3 → ℝ) FramedRep where
  vadd v x := ⟨(x.1.1, fun j ↦ x.1.2 j * conjRep (2 * Real.pi * v j)), fun j ↦ by
    have hcomm : conjRep (2 * Real.pi * v j) * conjRep (repAngle j x.1.1) *
        (conjRep (2 * Real.pi * v j))⁻¹ = conjRep (repAngle j x.1.1) := by
      rw [← conjRep_neg, ← conjRep_add, ← conjRep_add]
      congr 1
      ring
    calc
      x.1.1 (gen j) = x.1.2 j * conjRep (repAngle j x.1.1) * (x.1.2 j)⁻¹ := x.2 j
      _ = x.1.2 j * (conjRep (2 * Real.pi * v j) * conjRep (repAngle j x.1.1) *
            (conjRep (2 * Real.pi * v j))⁻¹) * (x.1.2 j)⁻¹ := by rw [hcomm]
      _ = (x.1.2 j * conjRep (2 * Real.pi * v j)) * conjRep (repAngle j x.1.1) *
            (x.1.2 j * conjRep (2 * Real.pi * v j))⁻¹ := by group⟩
  zero_vadd x := Subtype.ext <| Prod.ext rfl <| funext fun j ↦ by
    change x.1.2 j * conjRep (2 * Real.pi * (0 : Fin 3 → ℝ) j) = x.1.2 j
    rw [Pi.zero_apply, mul_zero, conjRep_zero, mul_one]
  add_vadd v₁ v₂ x := Subtype.ext <| Prod.ext rfl <| funext fun j ↦ by
    change x.1.2 j * conjRep (2 * Real.pi * ((v₁ + v₂) j)) =
      (x.1.2 j * conjRep (2 * Real.pi * v₂ j)) * conjRep (2 * Real.pi * v₁ j)
    rw [Pi.add_apply, mul_assoc (x.1.2 j), ← conjRep_add]
    congr 2
    ring

@[simp, grind =]
theorem coe_vadd_framedRep_fst (v : Fin 3 → ℝ) (x : FramedRep) :
    (v +ᵥ x).1.1 = x.1.1 :=
  (rfl)

@[simp, grind =]
theorem coe_vadd_framedRep_snd (v : Fin 3 → ℝ) (x : FramedRep) (j : Fin 3) :
    (v +ᵥ x).1.2 j = x.1.2 j * conjRep (2 * Real.pi * v j) :=
  (rfl)

/-- The left $\mathrm{SU}(2)$-action and the right $\mathbb{R}^3$ boundary-frame twist action on
`FramedRep` commute. -/
theorem smul_vadd_framedRep (u : TauCeti.SU2) (v : Fin 3 → ℝ) (x : FramedRep) :
    u • (v +ᵥ x) = v +ᵥ (u • x) :=
  Subtype.ext <| Prod.ext rfl <| funext fun j ↦ (mul_assoc u (x.1.2 j) _).symm

/-- Continuity of the $\mathbb{R}^3$ twist action on `FramedRep`. -/
instance instContinuousVAddR3FramedRep : ContinuousVAdd (Fin 3 → ℝ) FramedRep where
  continuous_vadd :=
    Continuous.subtype_mk
      (Continuous.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
        (continuous_pi fun j ↦
          ((continuous_apply j).comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_snd))).mul
            (continuous_conjRep.comp
              ((continuous_const (y := 2 * Real.pi)).mul
                ((continuous_apply j).comp continuous_fst))))) _

/-- Time-$1$ combined Hamiltonian flow action $(\lambda, x) \mapsto
\Phi_{t=1}^{\sum_j \lambda_j h_j}(x)$ of $\mathbb{R}^3$ on `FramedRepSpace`, descended from the
right boundary-frame twist action on `FramedRep`. -/
noncomputable instance instAddActionR3FramedRepSpace : AddAction (Fin 3 → ℝ) FramedRepSpace where
  vadd v := Quotient.map' (v +ᵥ ·) fun a b ⟨u, hu⟩ ↦
    ⟨u, by
      change u • (v +ᵥ b) = v +ᵥ a
      rw [← hu, smul_vadd_framedRep]⟩
  zero_vadd x := Quotient.inductionOn' x fun p ↦ congrArg Quotient.mk'' (zero_vadd _ p)
  add_vadd v₁ v₂ x := Quotient.inductionOn' x fun p ↦ congrArg Quotient.mk'' (add_vadd v₁ v₂ p)

@[simp, grind =]
theorem vadd_mkFramedRep (v : Fin 3 → ℝ) (x : FramedRep) :
    v +ᵥ mkFramedRep x = mkFramedRep (v +ᵥ x) := by
  rw [mkFramedRep_def, mkFramedRep_def]; rfl

/-- Continuity of the $\mathbb{R}^3$ Hamiltonian flow action on `FramedRepSpace`. -/
instance instContinuousVAddR3FramedRepSpace : ContinuousVAdd (Fin 3 → ℝ) FramedRepSpace where
  continuous_vadd := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (MulAction.isOpenQuotientMap_quotientMk
        (Γ := TauCeti.SU2) (T := FramedRep))).continuous_comp_iff]
    exact continuous_quot_mk.comp continuous_vadd

/-- The Hamiltonian flow $\Phi^{h_j}_t(x)$ of the $j$-th normalized holonomy function $h_j$ at
time $t \in \mathbb{R}$ on `FramedRepSpace`. -/
noncomputable def hamiltonianFlow (j : Fin 3) (t : ℝ) (x : FramedRepSpace) : FramedRepSpace :=
  (Pi.single j t : Fin 3 → ℝ) +ᵥ x

/-- Unfolding identity for `Trinion.hamiltonianFlow`. -/
theorem hamiltonianFlow_def (j : Fin 3) (t : ℝ) (x : FramedRepSpace) :
    hamiltonianFlow j t x = (Pi.single j t : Fin 3 → ℝ) +ᵥ x := (rfl)

@[simp, grind =]
theorem hamiltonianFlow_zero (j : Fin 3) (x : FramedRepSpace) : hamiltonianFlow j 0 x = x := by
  rw [hamiltonianFlow_def, Pi.single_zero, zero_vadd]

/-- Group law $\Phi^{h_j}_{s + t}(x) = \Phi^{h_j}_s(\Phi^{h_j}_t(x))$ of each component
Hamiltonian flow. -/
theorem hamiltonianFlow_add (j : Fin 3) (s t : ℝ) (x : FramedRepSpace) :
    hamiltonianFlow j (s + t) x = hamiltonianFlow j s (hamiltonianFlow j t x) := by
  rw [hamiltonianFlow_def, hamiltonianFlow_def, hamiltonianFlow_def, Pi.single_add, add_vadd]

/-- Pairwise commutativity $\Phi^{h_j}_s(\Phi^{h_k}_t(x)) = \Phi^{h_k}_t(\Phi^{h_j}_s(x))$ of the
Hamiltonian flows. -/
theorem hamiltonianFlow_comm (j k : Fin 3) (s t : ℝ) (x : FramedRepSpace) :
    hamiltonianFlow j s (hamiltonianFlow k t x) = hamiltonianFlow k t (hamiltonianFlow j s x) := by
  rw [hamiltonianFlow_def, hamiltonianFlow_def, hamiltonianFlow_def, hamiltonianFlow_def,
    ← add_vadd, ← add_vadd, add_comm]

/-- Decomposition of the combined $\mathbb{R}^3$ action $\Phi_{t=1}^{\sum_j \lambda_j h_j}$ as the
composition of the three individual Hamiltonian flows $\Phi^{h_0}_{\lambda_0}$,
$\Phi^{h_1}_{\lambda_1}$, and $\Phi^{h_2}_{\lambda_2}$. -/
theorem vadd_eq_comp_hamiltonianFlow (v : Fin 3 → ℝ) (x : FramedRepSpace) :
    v +ᵥ x =
      hamiltonianFlow 0 (v 0) (hamiltonianFlow 1 (v 1) (hamiltonianFlow 2 (v 2) x)) := by
  rw [hamiltonianFlow_def, hamiltonianFlow_def, hamiltonianFlow_def, ← add_vadd, ← add_vadd]
  exact congrArg (· +ᵥ x) (by ext j; fin_cases j <;> simp)

@[simp, grind =]
theorem forgetFrame_vadd (v : Fin 3 → ℝ) (x : FramedRepSpace) :
    forgetFrame (v +ᵥ x) = forgetFrame x := by
  obtain ⟨p, rfl⟩ := mkFramedRep_surjective x
  rw [vadd_mkFramedRep, forgetFrame_mkFramedRep, forgetFrame_mkFramedRep, coe_vadd_framedRep_fst]

@[simp, grind =]
theorem forgetFrame_hamiltonianFlow (j : Fin 3) (t : ℝ) (x : FramedRepSpace) :
    forgetFrame (hamiltonianFlow j t x) = forgetFrame x := forgetFrame_vadd (Pi.single j t) x

/-- Conservation of every normalized holonomy angle $h_k$ along the Hamiltonian flow
$\Phi^{h_j}_t$. -/
theorem normalizedAngle_forgetFrame_hamiltonianFlow (k j : Fin 3) (t : ℝ) (x : FramedRepSpace) :
    normalizedAngle k (forgetFrame (hamiltonianFlow j t x)) =
      normalizedAngle k (forgetFrame x) := by
  rw [forgetFrame_hamiltonianFlow]

/-- Vanishing time derivative $\frac{d}{dt}\big|_{t = t_0} h_k(\Phi^{h_j}_t(x)) = 0$, expressing
infinitesimal invariance (Poisson commutativity) of the normalized holonomy functions along each
Hamiltonian flow. -/
theorem hasDerivAt_normalizedAngle_hamiltonianFlow (k j : Fin 3) (x : FramedRepSpace) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ normalizedAngle k (forgetFrame (hamiltonianFlow j t x))) 0 t₀ := by
  rw [funext fun t ↦ normalizedAngle_forgetFrame_hamiltonianFlow k j t x]
  exact hasDerivAt_const t₀ (normalizedAngle k (forgetFrame x))

/-- The open regular locus $U_{\mathrm{fr}} = \mathrm{forgetFrame}^{-1}(U)$ in `FramedRepSpace`
where all three normalized holonomy angles lie in $(0, 1)$. -/
noncomputable def framedRegularLocus : Set FramedRepSpace := forgetFrame ⁻¹' regularAngleLocus

/-- Unfolding identity for `Trinion.framedRegularLocus`. -/
theorem framedRegularLocus_def : framedRegularLocus = forgetFrame ⁻¹' regularAngleLocus := (rfl)

@[simp, grind =]
theorem mem_framedRegularLocus_iff {x : FramedRepSpace} :
    x ∈ framedRegularLocus ↔ forgetFrame x ∈ regularAngleLocus := Iff.rfl

/-- `framedRegularLocus` is open in `FramedRepSpace`. -/
theorem isOpen_framedRegularLocus : IsOpen framedRegularLocus :=
  isOpen_regularAngleLocus.preimage continuous_forgetFrame

/-- `framedRegularLocus` is nonempty. -/
theorem framedRegularLocus_nonempty : framedRegularLocus.Nonempty := by
  obtain ⟨y, hy⟩ := regularAngleLocus_nonempty
  obtain ⟨x, rfl⟩ := forgetFrame_surjective y
  exact ⟨x, hy⟩

/-- Invariance of `framedRegularLocus` under the $\mathbb{R}^3$ Hamiltonian flow action. -/
theorem vadd_mem_framedRegularLocus_iff (v : Fin 3 → ℝ) {x : FramedRepSpace} :
    v +ᵥ x ∈ framedRegularLocus ↔ x ∈ framedRegularLocus := by
  rw [mem_framedRegularLocus_iff, forgetFrame_vadd, mem_framedRegularLocus_iff]

/-- Invariance of `framedRegularLocus` under each component Hamiltonian flow $\Phi^{h_j}_t$. -/
theorem hamiltonianFlow_mem_framedRegularLocus_iff (j : Fin 3) (t : ℝ) {x : FramedRepSpace} :
    hamiltonianFlow j t x ∈ framedRegularLocus ↔ x ∈ framedRegularLocus :=
  vadd_mem_framedRegularLocus_iff (Pi.single j t)

/-- The image of `framedRegularLocus` under $\mu \circ \mathrm{forgetFrame}$ equals $\mu(U)$. -/
theorem image_normalizedMomentMap_forgetFrame_framedRegularLocus :
    (normalizedMomentMap ∘ forgetFrame) '' framedRegularLocus =
      normalizedMomentMap '' regularAngleLocus := by
  rw [Set.image_comp, framedRegularLocus_def, Set.image_preimage_eq _ forgetFrame_surjective]

/-- The closure of $(\mu \circ \mathrm{forgetFrame})(U_{\mathrm{fr}})$ in $\mathbb{R}^3$ is the
normalized Bohr–Sommerfeld tetrahedron. -/
theorem closure_image_framedRegularLocus :
    closure ((normalizedMomentMap ∘ forgetFrame) '' framedRegularLocus) =
      normalizedTetrahedron := by
  rw [image_normalizedMomentMap_forgetFrame_framedRegularLocus,
    closure_image_normalizedMomentMap_regularAngleLocus]

/-! ### Kernel lattice $\Lambda \subseteq \mathbb{R}^3$ and quotient torus $\mathrm{K}$ -/

/-- The first standard spanning vector $\mathbf{e}_1 = (1, 0, 0)$ of the flow kernel lattice
$\Lambda \subseteq \mathbb{R}^3$. -/
def latticeGenE1 : Fin 3 → ℝ := ![1, 0, 0]

/-- Unfolding identity for `Trinion.latticeGenE1`. -/
theorem latticeGenE1_def : latticeGenE1 = ![1, 0, 0] := (rfl)
@[simp, grind =] theorem latticeGenE1_zero : latticeGenE1 0 = 1 := (rfl)
@[simp, grind =] theorem latticeGenE1_one : latticeGenE1 1 = 0 := (rfl)
@[simp, grind =] theorem latticeGenE1_two : latticeGenE1 2 = 0 := (rfl)

/-- The second standard spanning vector $\mathbf{e}_2 = (0, 1, 0)$ of the flow kernel lattice
$\Lambda \subseteq \mathbb{R}^3$. -/
def latticeGenE2 : Fin 3 → ℝ := ![0, 1, 0]

/-- Unfolding identity for `Trinion.latticeGenE2`. -/
theorem latticeGenE2_def : latticeGenE2 = ![0, 1, 0] := (rfl)
@[simp, grind =] theorem latticeGenE2_zero : latticeGenE2 0 = 0 := (rfl)
@[simp, grind =] theorem latticeGenE2_one : latticeGenE2 1 = 1 := (rfl)
@[simp, grind =] theorem latticeGenE2_two : latticeGenE2 2 = 0 := (rfl)

/-- The third standard spanning vector $\mathbf{e}_3 = (0, 0, 1)$ of the flow kernel lattice
$\Lambda \subseteq \mathbb{R}^3$. -/
def latticeGenE3 : Fin 3 → ℝ := ![0, 0, 1]

/-- Unfolding identity for `Trinion.latticeGenE3`. -/
theorem latticeGenE3_def : latticeGenE3 = ![0, 0, 1] := (rfl)
@[simp, grind =] theorem latticeGenE3_zero : latticeGenE3 0 = 0 := (rfl)
@[simp, grind =] theorem latticeGenE3_one : latticeGenE3 1 = 0 := (rfl)
@[simp, grind =] theorem latticeGenE3_two : latticeGenE3 2 = 1 := (rfl)

/-- The half-sum spanning vector $\mathbf{e}_0 = (1/2, 1/2, 1 / 2)$ of the flow kernel lattice
$\Lambda \subseteq \mathbb{R}^3$. -/
noncomputable def latticeGenE0 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]

/-- Unfolding identity for `Trinion.latticeGenE0`. -/
theorem latticeGenE0_def : latticeGenE0 = ![1 / 2, 1 / 2, 1 / 2] := (rfl)
@[simp, grind =] theorem latticeGenE0_zero : latticeGenE0 0 = 1 / 2 := (rfl)
@[simp, grind =] theorem latticeGenE0_one : latticeGenE0 1 = 1 / 2 := (rfl)
@[simp, grind =] theorem latticeGenE0_two : latticeGenE0 2 = 1 / 2 := (rfl)

/-- The vector $\mathbf{e}_0$ equals $\frac{1}{2}(\mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3)$. -/
theorem latticeGenE0_eq_half_smul_sum :
    latticeGenE0 = (1 / 2 : ℝ) • (latticeGenE1 + latticeGenE2 + latticeGenE3) := by
  ext j; fin_cases j <;> simp

/-- Integer relation $\mathbf{e}_3 = 2 \mathbf{e}_0 - \mathbf{e}_1 - \mathbf{e}_2$ among the four
generating vectors of $\Lambda$. -/
theorem latticeGenE3_eq_two_zsmul_sub :
    latticeGenE3 = (2 : ℤ) • latticeGenE0 - latticeGenE1 - latticeGenE2 := by
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.sub_apply,
    zsmul_eq_mul, Pi.mul_apply, latticeGenE3_zero, latticeGenE3_one, latticeGenE3_two,
    latticeGenE0_zero, latticeGenE0_one, latticeGenE0_two, latticeGenE1_zero, latticeGenE1_one,
    latticeGenE1_two, latticeGenE2_zero, latticeGenE2_one, latticeGenE2_two] <;> norm_num

/-- The $\mathbb{Z}$-submodule $\Lambda \subseteq \mathbb{R}^3$ spanned by
$\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3, \mathbf{e}_0$. -/
noncomputable def flowLattice : Submodule ℤ (Fin 3 → ℝ) :=
  Submodule.span ℤ ({latticeGenE1, latticeGenE2, latticeGenE3, latticeGenE0} : Set (Fin 3 → ℝ))

/-- Unfolding identity for `Trinion.flowLattice`. -/
theorem flowLattice_def :
    flowLattice =
      Submodule.span ℤ
        ({latticeGenE1, latticeGenE2, latticeGenE3, latticeGenE0} : Set (Fin 3 → ℝ)) :=
  (rfl)

/-- `flowLattice` is already spanned over $\mathbb{Z}$ by the three vectors
$\{\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_0\}$. -/
theorem flowLattice_eq_span_three :
    flowLattice =
      Submodule.span ℤ ({latticeGenE1, latticeGenE2, latticeGenE0} : Set (Fin 3 → ℝ)) := by
  rw [flowLattice_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono fun v hv ↦ ?_)
  · rintro v (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rw [latticeGenE3_eq_two_zsmul_sub]
      exact sub_mem (sub_mem (zsmul_mem (Submodule.subset_span (by simp)) 2)
        (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
  · rcases hv with rfl | rfl | rfl <;> simp

/-- Membership characterization for `flowLattice`: a vector $\lambda \in \mathbb{R}^3$ belongs to
$\Lambda$ if and only if either all three coordinates are integers or all three coordinates are
half-integers $n_j + \frac{1}{2}$. -/
theorem mem_flowLattice_iff {v : Fin 3 → ℝ} :
    v ∈ flowLattice ↔
      (∀ j : Fin 3, ∃ n : ℤ, v j = n) ∨ (∀ j : Fin 3, ∃ n : ℤ, v j = n + 1 / 2) := by
  let S : AddSubgroup (Fin 3 → ℝ) :=
    { carrier := {w | (∀ j : Fin 3, ∃ n : ℤ, w j = n) ∨ (∀ j : Fin 3, ∃ n : ℤ, w j = n + 1 / 2)}
      zero_mem' := Or.inl fun _ ↦ ⟨0, by simp⟩
      add_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl fun j ↦ by
            obtain ⟨n, hn⟩ := ha j; obtain ⟨m, hm⟩ := hb j
            exact ⟨n + m, by rw [Pi.add_apply, hn, hm]; push_cast; ring⟩
        · exact Or.inr fun j ↦ by
            obtain ⟨n, hn⟩ := ha j; obtain ⟨m, hm⟩ := hb j
            exact ⟨n + m, by rw [Pi.add_apply, hn, hm]; push_cast; ring⟩
        · exact Or.inr fun j ↦ by
            obtain ⟨n, hn⟩ := ha j; obtain ⟨m, hm⟩ := hb j
            exact ⟨n + m, by rw [Pi.add_apply, hn, hm]; push_cast; ring⟩
        · exact Or.inl fun j ↦ by
            obtain ⟨n, hn⟩ := ha j; obtain ⟨m, hm⟩ := hb j
            exact ⟨n + m + 1, by rw [Pi.add_apply, hn, hm]; push_cast; ring⟩
      neg_mem' := by
        rintro a (ha | ha)
        · exact Or.inl fun j ↦ by
            obtain ⟨n, hn⟩ := ha j; exact ⟨-n, by rw [Pi.neg_apply, hn]; push_cast; ring⟩
        · exact Or.inr fun j ↦ by
            obtain ⟨n, hn⟩ := ha j; exact ⟨-n - 1, by rw [Pi.neg_apply, hn]; push_cast; ring⟩ }
  constructor
  · intro hv
    have hle : flowLattice ≤ S.toIntSubmodule := by
      rw [flowLattice_def, Submodule.span_le]
      rintro w (rfl | rfl | rfl | rfl)
      · refine Or.inl fun j ↦ ?_; fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩;
          exact ⟨0, by simp⟩]
      · refine Or.inl fun j ↦ ?_; fin_cases j <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
          exact ⟨0, by simp⟩]
      · refine Or.inl fun j ↦ ?_; fin_cases j <;> [exact ⟨0, by simp⟩; exact ⟨0, by simp⟩;
          exact ⟨1, by simp⟩]
      · exact Or.inr fun j ↦ ⟨0, by fin_cases j <;> simp⟩
    exact hle hv
  · rintro (hint | hhalf)
    · choose n hn using hint
      have hv_eq : v = n 0 • latticeGenE1 + n 1 • latticeGenE2 + n 2 • latticeGenE3 := by
        ext j; fin_cases j <;> simp [hn]
      rw [hv_eq, flowLattice_def]
      exact add_mem (add_mem (zsmul_mem (Submodule.subset_span (by simp)) _)
        (zsmul_mem (Submodule.subset_span (by simp)) _))
        (zsmul_mem (Submodule.subset_span (by simp)) _)
    · choose n hn using hhalf
      have hv_eq :
          v = n 0 • latticeGenE1 + n 1 • latticeGenE2 + n 2 • latticeGenE3 + latticeGenE0 := by
        ext j; fin_cases j <;> simp [hn]
      rw [hv_eq, flowLattice_def]
      exact add_mem (add_mem (add_mem (zsmul_mem (Submodule.subset_span (by simp)) _)
        (zsmul_mem (Submodule.subset_span (by simp)) _))
        (zsmul_mem (Submodule.subset_span (by simp)) _))
        (Submodule.subset_span (by simp))

/-- The action kernel subgroup of $\mathbb{R}^3$ consisting of all $\lambda \in \mathbb{R}^3$
acting trivially at every point of `framedRegularLocus`. -/
noncomputable def hamiltonianFlowKernel : AddSubgroup (Fin 3 → ℝ) where
  carrier := {v | ∀ x ∈ framedRegularLocus, v +ᵥ x = x}
  zero_mem' x _ := zero_vadd _ x
  add_mem' {v₁ v₂} hv₁ hv₂ x hx := by rw [add_vadd, hv₂ x hx, hv₁ x hx]
  neg_mem' {v} hv x hx := by simpa only [neg_vadd_vadd] using (congrArg ((-v) +ᵥ ·) (hv x hx)).symm

@[simp, grind =]
theorem mem_hamiltonianFlowKernel_iff {v : Fin 3 → ℝ} :
    v ∈ hamiltonianFlowKernel ↔ ∀ x ∈ framedRegularLocus, v +ᵥ x = x :=
  Iff.rfl

private lemma conjRep_two_pi_mul_int (n : ℤ) : conjRep (2 * Real.pi * (n : ℝ)) = 1 := by
  rw [conjRep_def, TauCeti.SU2.torusExp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma conjRep_two_pi_mul_int_add_half (n : ℤ) :
    conjRep (2 * Real.pi * ((n : ℝ) + 1 / 2)) = conjRep Real.pi := by
  have hsplit : 2 * Real.pi * ((n : ℝ) + 1 / 2) = 2 * Real.pi * (n : ℝ) + Real.pi := by ring
  rw [hsplit, conjRep_add, conjRep_two_pi_mul_int, one_mul]

private lemma mul_conjRep_pi_eq_conjRep_pi_mul (g : TauCeti.SU2) :
    g * conjRep Real.pi = conjRep Real.pi * g := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_conjRep_pi, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, one_mul]

private lemma conjRep_pi_mul_self : conjRep Real.pi * conjRep Real.pi = 1 := by
  rw [← conjRep_add, show Real.pi + Real.pi = 2 * Real.pi * ((1 : ℤ) : ℝ) by push_cast; ring,
    conjRep_two_pi_mul_int]

private lemma conjRep_pi_smul_rep (ρ : TrinionGroup →* TauCeti.SU2) :
    conjRep Real.pi • ρ = ρ := by
  refine hom_ext fun i ↦ ?_
  rw [smul_apply, ← mul_conjRep_pi_eq_conjRep_pi_mul (ρ (gen i))]
  group

/-- Every vector in `flowLattice` acts trivially on the entire framed representation space
`FramedRepSpace`. -/
theorem vadd_eq_self_of_mem_flowLattice {v : Fin 3 → ℝ} (hv : v ∈ flowLattice)
    (x : FramedRepSpace) : v +ᵥ x = x := by
  obtain ⟨p, rfl⟩ := mkFramedRep_surjective x
  rw [vadd_mkFramedRep]
  rcases mem_flowLattice_iff.mp hv with hint | hhalf
  · refine congrArg mkFramedRep (Subtype.ext <| Prod.ext rfl <| funext fun j ↦ ?_)
    obtain ⟨n, hn⟩ := hint j
    rw [coe_vadd_framedRep_snd, hn, conjRep_two_pi_mul_int, mul_one]
  · refine mkFramedRep_eq_iff.mpr ⟨conjRep Real.pi, Subtype.ext <| Prod.ext ?_ ?_⟩
    · rw [coe_smul_framedRep_fst, coe_vadd_framedRep_fst, conjRep_pi_smul_rep]
    · funext j
      obtain ⟨n, hn⟩ := hhalf j
      rw [coe_smul_framedRep_snd, coe_vadd_framedRep_snd, hn, conjRep_two_pi_mul_int_add_half,
        mul_conjRep_pi_eq_conjRep_pi_mul, ← mul_assoc, conjRep_pi_mul_self, one_mul]

/-- If $\lambda \in \mathbb{R}^3$ fixes a point $x \in \mathrm{FramedRepSpace}$ whose underlying
representation class `forgetFrame x` is irreducible, then $\lambda \in \Lambda$. -/
theorem mem_flowLattice_of_vadd_eq_of_isIrreducibleRep {v : Fin 3 → ℝ} {x : FramedRepSpace}
    (hirr : IsIrreducibleRep (forgetFrame x)) (hfix : v +ᵥ x = x) : v ∈ flowLattice := by
  obtain ⟨p, rfl⟩ := mkFramedRep_surjective x
  rw [forgetFrame_mkFramedRep, isIrreducibleRep_mkRep_iff] at hirr
  rw [vadd_mkFramedRep, mkFramedRep_eq_iff] at hfix
  obtain ⟨u, hu⟩ := hfix
  have hu_fst : u • p.1.1 = p.1.1 := by
    simpa only [coe_smul_framedRep_fst, coe_vadd_framedRep_fst] using
      congrArg (fun q : FramedRep ↦ q.1.1) hu
  have hu_snd : ∀ j : Fin 3, u * (p.1.2 j * conjRep (2 * Real.pi * v j)) = p.1.2 j := fun j ↦ by
    simpa only [coe_smul_framedRep_snd, coe_vadd_framedRep_snd] using
      congrFun (congrArg (fun q : FramedRep ↦ q.1.2) hu) j
  rcases eq_one_or_eq_conjRep_pi_of_isIrreducible_of_smul_eq hirr hu_fst with rfl | rfl
  · refine mem_flowLattice_iff.mpr (Or.inl fun j ↦ ?_)
    have hj := hu_snd j
    rw [one_mul] at hj
    have hconj : conjRep (2 * Real.pi * v j) = 1 :=
      mul_left_cancel (hj.trans (mul_one (p.1.2 j)).symm)
    rw [conjRep_def, TauCeti.SU2.torusExp_eq_one_iff] at hconj
    obtain ⟨n, hn⟩ := hconj
    refine ⟨n, ?_⟩
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact mul_left_cancel₀ h2pi (by linarith)
  · refine mem_flowLattice_iff.mpr (Or.inr fun j ↦ ?_)
    have hj := hu_snd j
    rw [← mul_assoc, ← mul_conjRep_pi_eq_conjRep_pi_mul (p.1.2 j), mul_assoc] at hj
    have hprod : conjRep Real.pi * conjRep (2 * Real.pi * v j) = 1 :=
      mul_left_cancel (hj.trans (mul_one (p.1.2 j)).symm)
    rw [← conjRep_add, conjRep_def, TauCeti.SU2.torusExp_eq_one_iff] at hprod
    obtain ⟨m, hm⟩ := hprod
    refine ⟨m - 1, ?_⟩
    push_cast
    have hlin : Real.pi * (2 * v j) = Real.pi * (2 * (m : ℝ) - 1) := by linarith
    have h2v := mul_left_cancel₀ Real.pi_ne_zero hlin
    linarith

/-- Headline kernel identity: the kernel of the $\mathbb{R}^3$ Hamiltonian flow action on
`framedRegularLocus` equals the additive subgroup of `flowLattice`. -/
theorem hamiltonianFlowKernel_eq_flowLattice :
    hamiltonianFlowKernel = flowLattice.toAddSubgroup := by
  refine le_antisymm (fun v hv ↦ ?_) (fun v hv x _ ↦ vadd_eq_self_of_mem_flowLattice hv x)
  obtain ⟨p, hp⟩ := exists_framedRep_fst_eq quarterTurnRep
  have hx_reg : mkFramedRep p ∈ framedRegularLocus := by
    rw [mem_framedRegularLocus_iff, forgetFrame_mkFramedRep, hp]
    exact mkRep_quarterTurnRep_mem_regularAngleLocus
  have hx_irr : IsIrreducibleRep (forgetFrame (mkFramedRep p)) := by
    rw [forgetFrame_mkFramedRep, hp]
    exact isIrreducibleRep_mkRep_quarterTurnRep
  exact mem_flowLattice_of_vadd_eq_of_isIrreducibleRep hx_irr (hv (mkFramedRep p) hx_reg)

/-- Global action-kernel characterization: a vector $\lambda \in \mathbb{R}^3$ acts trivially on
all of `FramedRepSpace` if and only if $\lambda \in \Lambda$. -/
theorem forall_vadd_eq_self_iff_mem_flowLattice {v : Fin 3 → ℝ} :
    (∀ x : FramedRepSpace, v +ᵥ x = x) ↔ v ∈ flowLattice := by
  refine ⟨fun h ↦ ?_, fun hv x ↦ vadd_eq_self_of_mem_flowLattice hv x⟩
  have hker : v ∈ hamiltonianFlowKernel := fun x _ ↦ h x
  rwa [hamiltonianFlowKernel_eq_flowLattice] at hker

/-- Explicit coordinate characterization of `hamiltonianFlowKernel`. -/
theorem mem_hamiltonianFlowKernel_iff_int_or_half_int {v : Fin 3 → ℝ} :
    v ∈ hamiltonianFlowKernel ↔
      (∀ j : Fin 3, ∃ n : ℤ, v j = n) ∨ (∀ j : Fin 3, ∃ n : ℤ, v j = n + 1 / 2) := by
  rw [hamiltonianFlowKernel_eq_flowLattice]
  exact mem_flowLattice_iff

/-- The three vectors $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_0)$ form an $\mathbb{R}$-basis of
$\mathbb{R}^3$. -/
noncomputable def flowRealBasis : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  Module.Basis.mk
    ((Fintype.linearIndependent_iff (R := ℝ)
      (v := (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ))).mpr fun c hc i ↦ by
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, latticeGenE1_zero,
        latticeGenE1_one, latticeGenE1_two, latticeGenE2_zero, latticeGenE2_one, latticeGenE2_two,
        latticeGenE0_zero, latticeGenE0_one, latticeGenE0_two] at h0 h1 h2
      fin_cases i
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
      · simp only [Fin.reduceFinMk]; linarith)
    (by
      rintro v -
      have hv :
          v = (v 0 - v 2) • (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) 0 +
            (v 1 - v 2) • (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) 1 +
            (2 * v 2) • (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) 2 := by
        ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, latticeGenE1_zero, latticeGenE1_one, latticeGenE1_two,
          latticeGenE2_zero, latticeGenE2_one, latticeGenE2_two, latticeGenE0_zero,
          latticeGenE0_one, latticeGenE0_two] <;> ring
      rw [hv]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

@[simp, grind =]
theorem flowRealBasis_apply (i : Fin 3) :
    flowRealBasis i = (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) i := by
  rw [flowRealBasis, Module.Basis.coe_mk]

private lemma range_three_gens_eq :
    Set.range (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) =
      ({latticeGenE1, latticeGenE2, latticeGenE0} : Set (Fin 3 → ℝ)) := by
  ext w; refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- `flowLattice` equals the $\mathbb{Z}$-span of the range of `flowRealBasis`. -/
theorem flowLattice_eq_span_range_flowRealBasis :
    flowLattice = Submodule.span ℤ (Set.range flowRealBasis) := by
  rw [flowLattice_eq_span_three, funext flowRealBasis_apply, range_three_gens_eq]

private noncomputable def flowLatticeBasisVec (i : Fin 3) : flowLattice :=
  ⟨(![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) i, by
    rw [flowLattice_def]; fin_cases i <;> exact Submodule.subset_span (by simp)⟩

/-- Explicit $3$-element $\mathbb{Z}$-basis $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_0)$ of the
kernel lattice `flowLattice`. -/
noncomputable def flowLatticeBasis : Module.Basis (Fin 3) ℤ flowLattice :=
  Module.Basis.mk
    ((Fintype.linearIndependent_iff (R := ℤ) (v := flowLatticeBasisVec)).mpr fun c hc i ↦ by
      have hc_val := congrArg flowLattice.subtype hc
      rw [map_sum, map_zero] at hc_val
      have h0 := congrFun hc_val 0; have h1 := congrFun hc_val 1; have h2 := congrFun hc_val 2
      simp only [Fin.sum_univ_three, map_zsmul, Submodule.subtype_apply, flowLatticeBasisVec,
        Pi.add_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_def, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, latticeGenE1_zero,
        latticeGenE1_one, latticeGenE1_two, latticeGenE2_zero, latticeGenE2_one, latticeGenE2_two,
        latticeGenE0_zero, latticeGenE0_one, latticeGenE0_two] at h0 h1 h2
      have hc2 : c 2 = 0 := Int.cast_eq_zero.mp (show (c 2 : ℝ) = 0 by linarith)
      have hc0 : c 0 = 0 := Int.cast_eq_zero.mp (show (c 0 : ℝ) = 0 by linarith)
      have hc1 : c 1 = 0 := Int.cast_eq_zero.mp (show (c 1 : ℝ) = 0 by linarith)
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2)
    (by
      rintro ⟨v, hv⟩ -
      rw [flowLattice_eq_span_three] at hv
      have hmap :
          Submodule.map flowLattice.subtype (Submodule.span ℤ (Set.range flowLatticeBasisVec)) =
            Submodule.span ℤ ({latticeGenE1, latticeGenE2, latticeGenE0} : Set (Fin 3 → ℝ)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact congrArg (Submodule.span ℤ) range_three_gens_eq
      obtain ⟨y, hy, hy_eq⟩ := hmap.symm ▸ hv
      have hy_sub : y = ⟨v, by rwa [flowLattice_eq_span_three]⟩ := Subtype.ext hy_eq
      rwa [← hy_sub])

@[simp, grind =]
theorem coe_flowLatticeBasis_apply (i : Fin 3) :
    (flowLatticeBasis i : Fin 3 → ℝ) =
      (![latticeGenE1, latticeGenE2, latticeGenE0] : Fin 3 → Fin 3 → ℝ) i := by
  rw [flowLatticeBasis, Module.Basis.coe_mk, flowLatticeBasisVec]

/-- `flowLattice` is a free $\mathbb{Z}$-module. -/
instance instModuleFreeFlowLattice : Module.Free ℤ flowLattice :=
  Module.Free.of_basis flowLatticeBasis

/-- `flowLattice` is a finitely generated $\mathbb{Z}$-module. -/
instance instModuleFiniteFlowLattice : Module.Finite ℤ flowLattice :=
  Module.Finite.of_basis flowLatticeBasis

/-- The Hamiltonian flow kernel lattice $\Lambda \subseteq \mathbb{R}^3$ has $\mathbb{Z}$-rank $3$.
-/
theorem finrank_flowLattice : Module.finrank ℤ flowLattice = 3 := by
  rw [Module.finrank_eq_card_basis flowLatticeBasis, Fintype.card_fin]

/-- Discrete topology on `flowLattice` induced from $\mathbb{R}^3$. -/
instance instDiscreteTopologyFlowLattice : DiscreteTopology flowLattice := by
  have heq := flowLattice_eq_span_range_flowRealBasis
  exact heq ▸ (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range flowRealBasis)))

/-- `flowLattice` is a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^3$. -/
instance instIsZLatticeFlowLattice : IsZLattice ℝ flowLattice where
  span_top := by
    rw [flowLattice_eq_span_range_flowRealBasis]
    exact ZSpan.span_top flowRealBasis

/-- `hamiltonianFlowKernel` is a closed additive subgroup of $\mathbb{R}^3$. -/
instance instIsClosedHamiltonianFlowKernel :
    IsClosed (hamiltonianFlowKernel : Set (Fin 3 → ℝ)) := by
  have heq :
      (hamiltonianFlowKernel : Set (Fin 3 → ℝ)) =
        (flowLattice.toAddSubgroup : Set (Fin 3 → ℝ)) := by
    rw [hamiltonianFlowKernel_eq_flowLattice]
  rw [heq]
  have hdisc : DiscreteTopology flowLattice.toAddSubgroup :=
    inferInstanceAs (DiscreteTopology flowLattice)
  exact AddSubgroup.isClosed_of_discreteTopology

/-- The quotient torus $\mathrm{K} = \mathbb{R}^3 / \Lambda$ by the kernel of the Hamiltonian
flows. -/
abbrev FlowTorus : Type := (Fin 3 → ℝ) ⧸ hamiltonianFlowKernel

/-- Quotient homomorphism $\mathbb{R}^3 \to \mathrm{K}$ onto `FlowTorus`. -/
noncomputable def mkFlowTorus : (Fin 3 → ℝ) →+ FlowTorus :=
  QuotientAddGroup.mk' hamiltonianFlowKernel

/-- Unfolding identity for `Trinion.mkFlowTorus`. -/
theorem mkFlowTorus_def : mkFlowTorus = QuotientAddGroup.mk' hamiltonianFlowKernel := (rfl)

/-- Surjectivity of `mkFlowTorus`. -/
theorem mkFlowTorus_surjective : Function.Surjective mkFlowTorus := QuotientAddGroup.mk_surjective

/-- Kernel criterion for `mkFlowTorus`: two vectors in $\mathbb{R}^3$ define the same element of
`FlowTorus` if and only if their difference lies in `flowLattice`. -/
theorem mkFlowTorus_eq_iff {v₁ v₂ : Fin 3 → ℝ} :
    mkFlowTorus v₁ = mkFlowTorus v₂ ↔ v₁ - v₂ ∈ flowLattice := by
  rw [mkFlowTorus_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq, hamiltonianFlowKernel_eq_flowLattice]
  change -v₁ + v₂ ∈ flowLattice ↔ v₁ - v₂ ∈ flowLattice
  exact ⟨fun h ↦ by simpa [sub_eq_add_neg, add_comm] using neg_mem h,
    fun h ↦ by simpa [sub_eq_add_neg, add_comm] using neg_mem h⟩

/-- The quotient torus $\mathrm{K} = \mathbb{R}^3 / \Lambda$ is Hausdorff. -/
instance instT2SpaceFlowTorus : T2Space FlowTorus := inferInstance

/-- The quotient torus $\mathrm{K} = \mathbb{R}^3 / \Lambda$ is compact. -/
instance instCompactSpaceFlowTorus : CompactSpace FlowTorus := by
  rw [← isCompact_univ_iff]
  have hrange :
      (Set.univ : Set FlowTorus) =
        Set.range (fun v : Fin 3 → ℝ ↦ (QuotientAddGroup.mk v : FlowTorus)) :=
    (Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective).symm
  rw [hrange]
  refine IsZLattice.isCompact_range_of_periodic flowLattice
    (fun v : Fin 3 → ℝ ↦ (QuotientAddGroup.mk v : FlowTorus)) QuotientAddGroup.continuous_mk
    fun z w hw ↦ ?_
  rw [QuotientAddGroup.eq, hamiltonianFlowKernel_eq_flowLattice]
  simpa using hw

/-- Induced additive action of the torus $\mathrm{K} = \mathbb{R}^3 / \Lambda$ on
`FramedRepSpace`. -/
noncomputable instance instAddActionFlowTorusFramedRepSpace :
    AddAction FlowTorus FramedRepSpace where
  vadd := Quotient.lift (s := QuotientAddGroup.leftRel hamiltonianFlowKernel)
    (fun v x ↦ v +ᵥ x)
    fun v₁ v₂ hrel ↦ funext fun x ↦ by
      have hmem : -v₁ + v₂ ∈ hamiltonianFlowKernel := QuotientAddGroup.leftRel_apply.mp hrel
      rw [hamiltonianFlowKernel_eq_flowLattice] at hmem
      have hfix := vadd_eq_self_of_mem_flowLattice hmem (v₁ +ᵥ x)
      rw [← add_vadd] at hfix
      have hsum : (-v₁ + v₂) + v₁ = v₂ := by abel
      rw [hsum] at hfix
      exact hfix.symm
  zero_vadd x := zero_vadd (Fin 3 → ℝ) x
  add_vadd k₁ k₂ x := by
    obtain ⟨v₁, rfl⟩ := QuotientAddGroup.mk_surjective k₁
    obtain ⟨v₂, rfl⟩ := QuotientAddGroup.mk_surjective k₂
    exact add_vadd v₁ v₂ x

@[simp, grind =]
theorem mkFlowTorus_vadd (v : Fin 3 → ℝ) (x : FramedRepSpace) :
    mkFlowTorus v +ᵥ x = v +ᵥ x :=
  (rfl)

/-- Continuity of the `FlowTorus` action on `FramedRepSpace`. -/
instance instContinuousVAddFlowTorusFramedRepSpace :
    ContinuousVAdd FlowTorus FramedRepSpace where
  continuous_vadd := by
    rw [← ((QuotientAddGroup.isOpenQuotientMap_mk
      (N := hamiltonianFlowKernel)).prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact continuous_vadd

@[simp, grind =]
theorem forgetFrame_flowTorus_vadd (k : FlowTorus) (x : FramedRepSpace) :
    forgetFrame (k +ᵥ x) = forgetFrame x := by
  obtain ⟨v, rfl⟩ := mkFlowTorus_surjective k
  exact forgetFrame_vadd v x

/-- Induced additive action of `FlowTorus` on the open locus `framedRegularLocus`. -/
noncomputable instance instAddActionFlowTorusFramedRegularLocus :
    AddAction FlowTorus framedRegularLocus where
  vadd k x := ⟨k +ᵥ x.1, by
    obtain ⟨v, rfl⟩ := mkFlowTorus_surjective k
    exact (vadd_mem_framedRegularLocus_iff v).mpr x.2⟩
  zero_vadd x := Subtype.ext (zero_vadd FlowTorus x.1)
  add_vadd k₁ k₂ x := Subtype.ext (add_vadd k₁ k₂ x.1)

@[simp, grind =]
theorem coe_flowTorus_vadd_framedRegularLocus (k : FlowTorus) (x : framedRegularLocus) :
    ((k +ᵥ x : framedRegularLocus) : FramedRepSpace) = k +ᵥ (x : FramedRepSpace) :=
  (rfl)

/-- Continuity of the `FlowTorus` action on `framedRegularLocus`. -/
instance instContinuousVAddFlowTorusFramedRegularLocus :
    ContinuousVAdd FlowTorus framedRegularLocus where
  continuous_vadd :=
    Continuous.subtype_mk
      (continuous_vadd.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- Faithfulness of the `FlowTorus` action on `framedRegularLocus`: an element $k \in \mathrm{K}$
fixes every point of `framedRegularLocus` if and only if $k = 0$. -/
theorem flowTorus_vadd_eq_self_forall_iff {k : FlowTorus} :
    (∀ x : framedRegularLocus, k +ᵥ x = x) ↔ k = 0 := by
  obtain ⟨v, rfl⟩ := mkFlowTorus_surjective k
  refine ⟨fun hall ↦ ?_, fun h0 x ↦ by rw [h0, zero_vadd]⟩
  rw [mkFlowTorus_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact fun x hx ↦ congrArg Subtype.val (hall ⟨x, hx⟩)

private lemma circle_exp_sq_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ((Circle.exp θ : Circle) : ℂ) ^ 2 ≠ 1 := by
  intro hsq
  have h1 : Circle.exp (2 * θ) = 1 := Circle.ext <| by
    rw [Circle.coe_one, show (2 * θ : ℝ) = θ + θ by ring, Circle.exp_add, Circle.coe_mul, ← sq, hsq]
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
  have hn0 : (0 : ℤ) < n := Int.cast_pos.mp <|
    (mul_pos_iff_of_pos_right (by positivity : 0 < 2 * Real.pi)).mp (by linarith [hθ.1])
  have hn1 : n < (1 : ℤ) := by
    have hr : (n : ℝ) < (1 : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith [hθ.2] : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi))
        (by positivity)
    exact_mod_cast hr
  omega

/-- Transitivity of `FlowTorus` on every regular fiber: two points of `framedRegularLocus` have
the same normalized moment-map value if and only if they lie in the same `FlowTorus`-orbit. -/
theorem exists_flowTorus_vadd_eq_iff {x y : framedRegularLocus} :
    (∃ k : FlowTorus, k +ᵥ x = y) ↔
      normalizedMomentMap (forgetFrame x.1) = normalizedMomentMap (forgetFrame y.1) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [coe_flowTorus_vadd_framedRegularLocus, forgetFrame_flowTorus_vadd]
  · intro hmu
    have hfg : forgetFrame x.1 = forgetFrame y.1 := normalizedMomentMap_injective hmu
    obtain ⟨px, hx_eq⟩ := mkFramedRep_surjective x.1
    obtain ⟨py, hy_eq⟩ := mkFramedRep_surjective y.1
    have hrep_eq : mkRep px.1.1 = mkRep py.1.1 := by
      simpa only [← hx_eq, ← hy_eq, forgetFrame_mkFramedRep] using hfg
    obtain ⟨u, hu⟩ := mkRep_eq_iff.mp hrep_eq
    let qx : FramedRep := u • px
    have hqx_mk : mkFramedRep qx = x.1 := by rw [← hx_eq, mkFramedRep_smul]
    have hqx_fst : qx.1.1 = py.1.1 := hu
    have hreg_py : ∀ j : Fin 3, repAngle j py.1.1 ∈ Set.Ioo (0 : ℝ) Real.pi := by
      intro j
      have hj := mem_regularAngleLocus_iff.mp y.2 j
      rw [← hy_eq, forgetFrame_mkFramedRep, normalizedAngle_mkRep] at hj
      exact ⟨(div_pos_iff_of_pos_right Real.pi_pos).mp hj.1,
        (div_lt_one Real.pi_pos).mp hj.2⟩
    have hex_v : ∀ j : Fin 3, ∃ t : ℝ, qx.1.2 j * conjRep (2 * Real.pi * t) = py.1.2 j := by
      intro j
      set w : TauCeti.SU2 := (qx.1.2 j)⁻¹ * py.1.2 j
      have hcomm : TauCeti.SU2.torusHom (Circle.exp (repAngle j py.1.1)) * w =
          w * TauCeti.SU2.torusHom (Circle.exp (repAngle j py.1.1)) := by
        rw [← TauCeti.SU2.torusExp_def, ← conjRep_def]
        have hx_gen := qx.2 j
        rw [hqx_fst] at hx_gen
        have heq_conj :
            qx.1.2 j * conjRep (repAngle j py.1.1) * (qx.1.2 j)⁻¹ =
              py.1.2 j * conjRep (repAngle j py.1.1) * (py.1.2 j)⁻¹ :=
          hx_gen.symm.trans (py.2 j)
        dsimp only [w]
        calc
          conjRep (repAngle j py.1.1) * ((qx.1.2 j)⁻¹ * py.1.2 j) =
              (qx.1.2 j)⁻¹ * (qx.1.2 j * conjRep (repAngle j py.1.1) * (qx.1.2 j)⁻¹) *
                py.1.2 j := by group
          _ = (qx.1.2 j)⁻¹ * (py.1.2 j * conjRep (repAngle j py.1.1) * (py.1.2 j)⁻¹) *
                py.1.2 j := by rw [heq_conj]
          _ = ((qx.1.2 j)⁻¹ * py.1.2 j) * conjRep (repAngle j py.1.1) := by group
      have hw_tor : w ∈ TauCeti.SU2.torus :=
        TauCeti.SU2.mem_torus_of_commute_torusHom (circle_exp_sq_ne_one_of_mem_Ioo (hreg_py j))
          hcomm
      obtain ⟨φ, hφ⟩ := TauCeti.SU2.mem_torus_iff_exists_torusExp.mp hw_tor
      refine ⟨φ / (2 * Real.pi), ?_⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      rw [mul_div_cancel₀ φ h2pi, conjRep_def, ← hφ]
      dsimp only [w]
      group
    choose v hv using hex_v
    refine ⟨mkFlowTorus v, Subtype.ext ?_⟩
    rw [coe_flowTorus_vadd_framedRegularLocus, mkFlowTorus_vadd, ← hqx_mk, ← hy_eq,
      vadd_mkFramedRep]
    exact congrArg mkFramedRep (Subtype.ext <| Prod.ext hqx_fst (funext hv))

/-- Free and transitive torsor property on every irreducible fiber: for any two points
$x, y \in \mathrm{FramedRepSpace}$ over the same irreducible representation class in $\mathcal{M}$,
there exists a unique $k \in \mathrm{FlowTorus}$ such that $k +ᵥ x = y$. -/
theorem existsUnique_flowTorus_vadd_eq_of_isIrreducibleRep {x y : FramedRepSpace}
    (hfg : forgetFrame x = forgetFrame y) (hirr : IsIrreducibleRep (forgetFrame x)) :
    ∃! k : FlowTorus, k +ᵥ x = y := by
  have hx_reg : x ∈ framedRegularLocus := by
    rw [mem_framedRegularLocus_iff, mem_regularAngleLocus_iff]
    obtain ⟨h1, h2, h3, h4⟩ := mem_interior_bohrSommerfeldTetrahedron_iff.mp
      ((isIrreducibleRep_iff_momentMap_mem_interior (forgetFrame x)).mp hirr)
    intro j
    rw [normalizedAngle_def, ← momentMap_apply]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Set.mem_Ioo,
      div_pos_iff_of_pos_right Real.pi_pos, div_lt_one Real.pi_pos]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hy_reg : y ∈ framedRegularLocus := by rwa [mem_framedRegularLocus_iff, ← hfg]
  obtain ⟨k, hk⟩ := (exists_flowTorus_vadd_eq_iff (x := ⟨x, hx_reg⟩) (y := ⟨y, hy_reg⟩)).mpr
    (congrArg normalizedMomentMap hfg)
  have hk_val : k +ᵥ x = y := congrArg Subtype.val hk
  refine ⟨k, hk_val, fun k' hk' ↦ ?_⟩
  obtain ⟨v, rfl⟩ := mkFlowTorus_surjective k
  obtain ⟨v', rfl⟩ := mkFlowTorus_surjective k'
  rw [mkFlowTorus_vadd] at hk_val hk'
  have hfix : (v' - v) +ᵥ x = x := by
    rw [show v' - v = -v + v' by abel, add_vadd, hk', ← hk_val, neg_vadd_vadd]
  exact mkFlowTorus_eq_iff.mpr (mem_flowLattice_of_vadd_eq_of_isIrreducibleRep hirr hfix)

end Trinion

end Papers.arxiv_2506_16681

end
