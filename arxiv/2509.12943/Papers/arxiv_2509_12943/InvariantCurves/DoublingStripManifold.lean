module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.FiberBundle.Basic
public import Papers.arxiv_2509_12943.InvariantCurves.DoublingBundle
public import Papers.arxiv_2509_12943.InvariantCurves.ResonantScenarios

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The 2D Doubling Strip Manifold M and Emergent Period-2p Cycles

Formalization of the Section 3.2 attracting 2D manifold $\mathcal{M}$ and emergent period-$2p$
bifurcation dynamics inside $\mathcal{M}$:
1. **Rank-1 doubling line bundle and 2D strip $\mathcal{M}$ (`doublingLineBundleCore`,
   `DoublingLineBundle`, `DoublingStrip`, `DoublingStripCore`, `DoublingStripBoundary`)**:
   glues $\mathcal{M}_\varepsilon = \{(u, y) \mid |y| \le \varepsilon\}$ over `Sphere1`, proves
   `Sphere1 ≃ₜ DoublingStripCore c hc` and `DoublingBoundary c hc ≃ₜ DoublingStripBoundary c hc ε`,
   and proves that $\mathcal{M}_\varepsilon$ splits into a cylinder with two boundary loops iff
   `IsCylindricalDoubling c` while $\partial \mathcal{M}_\varepsilon$ is a connected double cover of
   `Sphere1` iff `IsMobiusDoubling c`.
2. **Emergent $2p$-cycles (`emergentCycle2Pt`, `resonantScenarioMap_emergent_two_cycle`)**: proves
   exact existence, minimal period `2`, lower-triangular Jacobian charpoly, and `IsQUSSPt` /
   `IsPSSSPt` stability types for the emergent period-$2p$ saddle $Q_{2p}^{uss}$ and node
   $P_{2p}^{sss}$ in Stages (b), (d), and (f) of `resonantScenarioMap`.

## Main declarations

* `doublingLineBundleCore`, `DoublingLineBundle`, `DoublingStrip`, `DoublingStripCore`,
  `DoublingStripBoundary`, `exists_cylindricalLineTrivialization`,
  `doublingStripCore_homeomorph_sphere1`, `doublingStripBoundary_homeomorph_doublingBoundary`,
  `doublingStrip_cylindrical_split`, `doublingStrip_mobius_connected_boundary`.
* `emergentCycle2Pt`, `resonantScenarioMap_emergent_two_cycle`,
  `resonantScenarioMap_saddleDoublesFirst_Q2p_stage_b`,
  `resonantScenarioMap_nodeDoublesFirst_P2p_stage_d`,
  `resonantScenarioMap_bothDoubled_2p_cycles_stage_f`.

## Source correspondence

- Specification file: `main.tex`, Section 3.2 (`lines 274–371`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open AlgebraicTopology Bundle Dynamics Function Matrix Metric Set Topology

/-! ### Section 1: Rank-1 doubling line bundle and the 2D strip manifold M -/

section DoublingStripManifold

/-- Rank-1 real line bundle `FiberBundleCore` over `Sphere1` glued by an $O(1)$-cocycle `c`. -/
noncomputable def doublingLineBundleCore
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) : FiberBundleCore (Fin 2) Sphere1 ℝ where
  baseSet := circleTwoCover
  isOpen_baseSet := isOpen_circleTwoCover
  indexAt := circleCoverIndex
  mem_baseSet_at := circleCoverIndex_mem
  coordChange i j u t := (c j i u).1 0 0 * t
  coordChange_self i u hu t := by rw [hc.1 i u hu]; simp
  continuousOn_coordChange i j := by
    have hc_e : ContinuousOn (fun u : Sphere1 ↦ (c j i u).1 0 0)
        (circleTwoCover i ∩ circleTwoCover j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (hc.swap_cont i j).domRestrict).matrix_elem 0 0
    exact (hc_e.comp continuousOn_fst Set.mapsTo_fst_prod).mul continuousOn_snd
  coordChange_comp i j k u hu t := by
    have h00 := congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ ↦ g.1 0 0)
      (hc.swap_mul i j k u hu)
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_one] at h00; rw [← mul_assoc, h00]

@[simp, grind =] lemma doublingLineBundleCore_coordChange
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (i j : Fin 2) (u : Sphere1) (t : ℝ) :
    (doublingLineBundleCore c hc).coordChange i j u t = (c j i u).1 0 0 * t := rfl

/-- Total space of the rank-1 real doubling line bundle over `Sphere1` determined by `c`. -/
abbrev DoublingLineBundle (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) : Type :=
  TotalSpace ℝ (doublingLineBundleCore c hc).Fiber

/-- Fiber coordinate in `ℝ` of a point `p : DoublingLineBundle c hc`. -/
def lineBundleCoord {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    {hc : IsTopOrthogonalCocycle circleTwoCover c} (p : DoublingLineBundle c hc) : ℝ :=
  p.2

@[simp, grind =] lemma lineBundleCoord_mk
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    {hc : IsTopOrthogonalCocycle circleTwoCover c} (u : Sphere1) (y : ℝ) :
    lineBundleCoord (⟨u, y⟩ : DoublingLineBundle c hc) = y := rfl

/-- Closed 2D strip manifold $\mathcal{M}_\varepsilon = \{(u, y) \in L \mid |y| \le \varepsilon\}$
inside `DoublingLineBundle c hc`. -/
abbrev DoublingStrip (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (ε : ℝ) : Type :=
  {p : DoublingLineBundle c hc // |lineBundleCoord p| ≤ ε}

/-- Central ICC zero section $\{p \in L \mid y = 0\}$ inside `DoublingLineBundle c hc`. -/
abbrev DoublingStripCore (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) : Type :=
  {p : DoublingLineBundle c hc // lineBundleCoord p = 0}

/-- Boundary $\partial \mathcal{M}_\varepsilon = \{(u, y) \in L \mid |y| = \varepsilon\}$ of the
2D doubling strip manifold. -/
abbrev DoublingStripBoundary (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (ε : ℝ) : Type :=
  {p : DoublingLineBundle c hc // |lineBundleCoord p| = ε}

private lemma orth1_entry_sq' (g : Matrix.orthogonalGroup (Fin 1) ℝ) : g.1 0 0 ^ 2 = 1 := by
  rcases orthogonalGroup_det_eq_one_or_neg_one g with hd | hd <;>
    rw [Matrix.det_fin_one] at hd <;> rw [hd] <;> norm_num

private lemma orth1_inv_entry' (g : Matrix.orthogonalGroup (Fin 1) ℝ) : (g⁻¹).1 0 0 = g.1 0 0 := by
  have h1 := congrArg (fun x : Matrix.orthogonalGroup (Fin 1) ℝ ↦ x.1 0 0) (inv_mul_cancel g)
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_one, OneMemClass.coe_one,
    Matrix.one_apply_eq] at h1
  have hb : g.1 0 0 ≠ 0 := fun h0 ↦ by have := orth1_entry_sq' g; rw [h0] at this; norm_num at this
  apply mul_right_cancel₀ hb; rw [h1, ← sq, orth1_entry_sq' g]

private noncomputable def sphere0Pos' : Sphere0 :=
  ⟨!₂[1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp⟩

private noncomputable def sphere0Neg' : Sphere0 :=
  ⟨!₂[-1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp⟩

private lemma sphere0_eq_sign' (v : Sphere0) :
    (v.1 0 = 1 ∧ v = sphere0Pos') ∨ (v.1 0 = -1 ∧ v = sphere0Neg') := by
  have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp v.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  rcases sq_eq_one_iff.mp h with h1 | hm1
  · left; exact ⟨h1, Subtype.ext (by ext i; fin_cases i; exact h1)⟩
  · right; exact ⟨hm1, Subtype.ext (by ext i; fin_cases i; exact hm1)⟩

/-- Any cylindrical doubling line bundle admits a global fiber-norm-preserving topological
trivialization `DoublingLineBundle c hc ≃ₜ Sphere1 × ℝ`. -/
theorem exists_cylindricalLineTrivialization
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hcyl : IsCylindricalDoubling c) :
    ∃ (Φ : DoublingLineBundle c hc ≃ₜ Sphere1 × ℝ) (η : Sphere1 → ℝ),
      (∀ u, η u ^ 2 = 1) ∧ ∀ (u : Sphere1) (y : ℝ), Φ ⟨u, y⟩ = (u, η u * y) := by
  obtain ⟨h, hh_c, hh_eq⟩ := (isCylindricalDoubling_iff_gaugeEquiv_trivial c).mp hcyl
  let core := doublingLineBundleCore c hc
  let ηi : Fin 2 → Sphere1 → ℝ := fun i u ↦ (h i u).1 0 0
  let η : Sphere1 → ℝ := fun u ↦ ηi (circleCoverIndex u) u
  have hη_sq : ∀ u, η u ^ 2 = 1 := fun u ↦ orth1_entry_sq' (h (circleCoverIndex u) u)
  have hηi_rel : ∀ i j u, u ∈ circleTwoCover i → u ∈ circleTwoCover j →
      ηi i u * (c i j u).1 0 0 = ηi j u := fun i j u hi hj ↦ by
    have heq := hh_eq i j u hi hj; rw [OrthogonalCocycle.trivial_apply] at heq
    have hmul : h i u * c i j u = h j u := by
      calc h i u * c i j u = (h i u * c i j u * (h j u)⁻¹) * h j u := by group
        _ = h j u := by rw [← heq, one_mul]
    simpa [ηi, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_one] using
      congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ ↦ g.1 0 0) hmul
  have hηi_inv_rel : ∀ i j u, u ∈ circleTwoCover i → u ∈ circleTwoCover j →
      (c j i u).1 0 0 * ηi i u = ηi j u := fun i j u hi hj ↦ by
    have heq := hh_eq j i u hj hi; rw [OrthogonalCocycle.trivial_apply] at heq
    have hmul : (h j u)⁻¹ = c j i u * (h i u)⁻¹ := by
      calc (h j u)⁻¹ = (h j u)⁻¹ * (h j u * c j i u * (h i u)⁻¹) := by rw [← heq, mul_one]
        _ = c j i u * (h i u)⁻¹ := by group
    have h00 := congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ ↦ g.1 0 0) hmul
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_one, orth1_inv_entry'] at h00
    exact h00.symm
  let toFun : DoublingLineBundle c hc → Sphere1 × ℝ :=
    fun p ↦ let y : ℝ := p.2; (p.proj, η p.proj * y)
  let invFun : Sphere1 × ℝ → DoublingLineBundle c hc := fun q ↦ ⟨q.1, η q.1 * q.2⟩
  have hηi_cont : ∀ i, ContinuousOn (ηi i) (circleTwoCover i) := fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (hh_c i).domRestrict).matrix_elem 0 0
  have hcont_to : Continuous toFun := by
    refine Continuous.prodMk (FiberBundle.continuous_proj ℝ core.Fiber) ?_
    rw [continuous_iff_continuousAt]; intro p₀; set i := circleCoverIndex p₀.proj
    have hU : TotalSpace.proj ⁻¹' circleTwoCover i ∈ 𝓝 p₀ :=
      (FiberBundle.continuous_proj ℝ core.Fiber).continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem p₀.proj))
    have hη_c := ((hηi_cont i).continuousAt ((isOpen_circleTwoCover i).mem_nhds
      (circleCoverIndex_mem p₀.proj))).comp (FiberBundle.continuous_proj ℝ core.Fiber).continuousAt
    have htriv_c :=
      continuous_snd.continuousAt.comp ((core.localTriv i).continuousOn.continuousAt hU)
    refine (hη_c.mul htriv_c).congr (Filter.eventually_of_mem hU fun ⟨u, y⟩ hp ↦ ?_)
    let y' : ℝ := y; change ηi i u * (core.localTriv i ⟨u, y'⟩).2 = η u * y'
    rw [FiberBundleCore.localTriv_apply]
    change ηi i u * core.coordChange (circleCoverIndex u) i u y' = η u * y'
    rw [doublingLineBundleCore_coordChange, ← mul_assoc,
      hηi_rel i (circleCoverIndex u) u hp (circleCoverIndex_mem u)]
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]; intro q₀; set i := circleCoverIndex q₀.1
    have hU : Prod.fst ⁻¹' circleTwoCover i ∈ 𝓝 q₀ :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem q₀.1))
    have hη_c := ((hηi_cont i).continuousAt ((isOpen_circleTwoCover i).mem_nhds
      (circleCoverIndex_mem q₀.1))).comp continuous_fst.continuousAt
    have hbase : (core.localTriv i).baseSet = circleTwoCover i := (core.baseSet_at i).symm
    have hmap_c : ContinuousAt (fun q : Sphere1 × ℝ ↦
        (core.localTriv i).toOpenPartialHomeomorph.symm (q.1, ηi i q.1 * q.2)) q₀ :=
      ((core.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        (by rw [Trivialization.target_eq, hbase]
            exact ((isOpen_circleTwoCover i).prod isOpen_univ).mem_nhds
              ⟨circleCoverIndex_mem q₀.1, trivial⟩)).comp
        (continuous_fst.continuousAt.prodMk (hη_c.mul continuous_snd.continuousAt))
    refine hmap_c.congr (Filter.eventually_of_mem hU fun q hq ↦ ?_)
    dsimp only [invFun]; rw [core.localTriv_symm_apply]
    change ⟨q.1, core.coordChange i (circleCoverIndex q.1) q.1 (ηi i q.1 * q.2)⟩ =
      (⟨q.1, η q.1 * q.2⟩ : DoublingLineBundle c hc)
    rw [doublingLineBundleCore_coordChange, ← mul_assoc,
      hηi_inv_rel i (circleCoverIndex q.1) q.1 hq (circleCoverIndex_mem q.1)]
  exact ⟨{ toFun := toFun, invFun := invFun, continuous_toFun := hcont_to,
           continuous_invFun := hcont_inv,
           left_inv := fun ⟨u, y⟩ ↦ by
             dsimp only [toFun, invFun]; let y' : ℝ := y
             change (⟨u, η u * (η u * y')⟩ : DoublingLineBundle c hc) = ⟨u, y'⟩
             congr 1; rw [← mul_assoc, ← sq, hη_sq u, one_mul]
           right_inv := fun ⟨u, t⟩ ↦ Prod.ext rfl (by
             dsimp only [toFun, invFun]; rw [← mul_assoc, ← sq, hη_sq u, one_mul]) },
    η, hη_sq, fun _ _ ↦ rfl⟩

/-- **ICC zero-section embedding**: `Sphere1` embeds homeomorphically onto `DoublingStripCore c hc`.
-/
private lemma totalSpace_line_ext
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    {hc : IsTopOrthogonalCocycle circleTwoCover c} {u : Sphere1}
    {y₁ y₂ : ℝ} (h : y₁ = y₂) :
    (⟨u, y₁⟩ : DoublingLineBundle c hc) = ⟨u, y₂⟩ :=
  congrArg (fun t : ℝ ↦ (⟨u, t⟩ : DoublingLineBundle c hc)) h

/-- **ICC zero-section embedding**: `Sphere1` embeds homeomorphically onto `DoublingStripCore c hc`.
-/
theorem doublingStripCore_homeomorph_sphere1
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    Nonempty (Sphere1 ≃ₜ DoublingStripCore c hc) := by
  let core := doublingLineBundleCore c hc
  let fwd : Sphere1 → DoublingStripCore c hc := fun u ↦ ⟨⟨u, (0 : ℝ)⟩, rfl⟩
  let bwd : DoublingStripCore c hc → Sphere1 := fun p ↦ p.1.proj
  have hcont_fwd : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]; intro u₀; set i := circleCoverIndex u₀
    have hU : circleTwoCover i ∈ 𝓝 u₀ :=
      (isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem u₀)
    have hbase : (core.localTriv i).baseSet = circleTwoCover i := (core.baseSet_at i).symm
    have hmap : ContinuousAt (fun u : Sphere1 ↦
        (core.localTriv i).toOpenPartialHomeomorph.symm (u, (0 : ℝ))) u₀ :=
      ((core.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        (by rw [Trivialization.target_eq, hbase]
            exact ((isOpen_circleTwoCover i).prod isOpen_univ).mem_nhds
              ⟨circleCoverIndex_mem u₀, trivial⟩)).comp
        (continuousAt_id.prodMk continuousAt_const)
    refine hmap.congr (Filter.eventually_of_mem hU fun u _ ↦ ?_)
    dsimp only
    rw [core.localTriv_symm_apply]
    refine totalSpace_line_ext ?_
    change core.coordChange i (core.indexAt u) u 0 = 0
    change (c (circleCoverIndex u) i u).1 0 0 * 0 = 0
    simp
  have hcont_bwd : Continuous bwd :=
    (FiberBundle.continuous_proj ℝ core.Fiber).comp continuous_subtype_val
  exact ⟨{ toFun := fwd, invFun := bwd, continuous_toFun := hcont_fwd,
           continuous_invFun := hcont_bwd, left_inv := fun _ ↦ rfl,
           right_inv := fun ⟨⟨u, y⟩, hy⟩ ↦ Subtype.ext (by
             dsimp only [fwd, bwd]
             let y' : ℝ := y
             have hy0 : y' = 0 := by simpa [lineBundleCoord] using hy
             exact totalSpace_line_ext (u := u) (y₁ := (0 : ℝ)) (y₂ := y') hy0.symm) }⟩

/-- **Strip-boundary identification**: for any `0 < ε`, the boundary `DoublingStripBoundary c hc ε`
is homeomorphic to `DoublingBoundary c hc`. -/
theorem doublingStripBoundary_homeomorph_doublingBoundary
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : DoublingBoundary c hc ≃ₜ DoublingStripBoundary c hc ε,
      ∀ p : DoublingBoundary c hc, (H p).1.proj = p.proj := by
  let bcore := doublingBoundaryCore c hc
  let lcore := doublingLineBundleCore c hc
  let fwd : DoublingBoundary c hc → DoublingStripBoundary c hc ε := fun p ↦
    ⟨⟨p.proj, ε * p.2.1 0⟩, by
      have h1 : |p.2.1 0| = 1 := by
        rcases sphere0_eq_sign' p.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      change |ε * p.2.1 0| = ε
      rw [abs_mul, abs_of_pos hε, h1, mul_one]⟩
  let bwd : DoublingStripBoundary c hc ε → DoublingBoundary c hc := fun p ↦
    ⟨p.1.proj, if 0 < lineBundleCoord p.1 / ε then sphere0Pos' else sphere0Neg'⟩
  have hb_base : ∀ i : Fin 2, (bcore.localTriv i).baseSet = circleTwoCover i := fun i ↦
    TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet _ _ _ _ _ _ _ _ i
  have hb_src : ∀ i : Fin 2, (bcore.localTriv i).source = TotalSpace.proj ⁻¹' circleTwoCover i :=
    fun i ↦ by rw [Trivialization.source_eq, hb_base i]
  have hl_src : ∀ i : Fin 2, (lcore.localTriv i).source = TotalSpace.proj ⁻¹' circleTwoCover i :=
    fun i ↦ by rw [Trivialization.source_eq, (lcore.baseSet_at i).symm]; rfl
  have hb_idx : ∀ u : Sphere1, bcore.indexAt u = circleCoverIndex u := fun u ↦
    congrFun (TauCeti.fiberBundleCoreOfGroupCocycle_indexAt _ _ _ _ _ _ _ _) u
  have hl_idx : ∀ u : Sphere1, lcore.indexAt u = circleCoverIndex u := fun _ ↦ rfl
  have hci_symm : ∀ (i : Fin 2) (u : Sphere1), u ∈ circleTwoCover i →
      (c (circleCoverIndex u) i u).1 0 0 * (c i (circleCoverIndex u) u).1 0 0 = 1 := by
    intro i u hui
    have hm := congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ ↦ g.1 0 0)
      (hc.2.1 (circleCoverIndex u) i (circleCoverIndex u) u (circleCoverIndex_mem u) hui
        (circleCoverIndex_mem u))
    rw [hc.1 (circleCoverIndex u) u (circleCoverIndex_mem u)] at hm
    simpa [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_one] using hm
  have hb_cc : ∀ (i j : Fin 2) (u : Sphere1) (v : Sphere0),
      (bcore.coordChange i j u v).1 0 = (c j i u).1 0 0 * v.1 0 := by
    intro i j u v
    have hcc : bcore.coordChange i j u v = c j i u • v :=
      hc.sphereBundleCore_coordChange isOpen_circleTwoCover circleCoverIndex circleCoverIndex_mem
        i j u v
    rw [hcc, coe_orthogonalGroup_smul_sphere]
    simp [orthogonalEuclideanIsometry_apply, Matrix.mulVec, dotProduct]
  have hcont_fwd : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _; rw [continuous_iff_continuousAt]; intro p₀
    set i := circleCoverIndex p₀.proj
    have hU : TotalSpace.proj ⁻¹' circleTwoCover i ∈ 𝓝 p₀ :=
      (FiberBundle.continuous_proj Sphere0 bcore.Fiber).continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem p₀.proj))
    have hbase : (lcore.localTriv i).baseSet = circleTwoCover i := (lcore.baseSet_at i).symm
    have hloc_b : ContinuousAt (fun p : DoublingBoundary c hc ↦
        (bcore.localTriv i p).2.1 0) p₀ :=
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousAt.comp
        (continuous_snd.continuousAt.comp
          ((bcore.localTriv i).continuousOn.continuousAt (hb_src i ▸ hU)))
    have hmap : ContinuousAt (fun p : DoublingBoundary c hc ↦
        (lcore.localTriv i).toOpenPartialHomeomorph.symm
          (p.proj, ε * (bcore.localTriv i p).2.1 0)) p₀ :=
      ((lcore.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        (by rw [Trivialization.target_eq, hbase]
            exact ((isOpen_circleTwoCover i).prod isOpen_univ).mem_nhds
              ⟨circleCoverIndex_mem p₀.proj, trivial⟩)).comp
        ((FiberBundle.continuous_proj Sphere0 bcore.Fiber).continuousAt.prodMk
          (continuousAt_const.mul hloc_b))
    refine hmap.congr (Filter.eventually_of_mem hU fun ⟨u, v⟩ hu ↦ ?_)
    let v' : Sphere0 := v
    dsimp only
    rw [lcore.localTriv_symm_apply, FiberBundleCore.localTriv_apply]
    dsimp only
    refine totalSpace_line_ext ?_
    change lcore.coordChange i (lcore.indexAt u) u
      (ε * (bcore.coordChange (bcore.indexAt u) i u v').1 0) = ε * v'.1 0
    rw [hl_idx, hb_idx, hb_cc]
    change (c (circleCoverIndex u) i u).1 0 0 *
        (ε * ((c i (circleCoverIndex u) u).1 0 0 * v'.1 0)) = ε * v'.1 0
    calc (c (circleCoverIndex u) i u).1 0 0 * (ε * ((c i (circleCoverIndex u) u).1 0 0 * v'.1 0))
        = ((c (circleCoverIndex u) i u).1 0 0 * (c i (circleCoverIndex u) u).1 0 0) *
            (ε * v'.1 0) := by ring
      _ = ε * v'.1 0 := by rw [hci_symm i u hu, one_mul]
  have hcont_bwd : Continuous bwd := by
    rw [continuous_iff_continuousAt]; intro p₀; set i := circleCoverIndex p₀.1.proj
    have hU : (fun p : DoublingStripBoundary c hc ε ↦ p.1.proj) ⁻¹' circleTwoCover i ∈ 𝓝 p₀ :=
      ((FiberBundle.continuous_proj ℝ lcore.Fiber).comp
        continuous_subtype_val).continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem p₀.1.proj))
    have hU_l : TotalSpace.proj ⁻¹' circleTwoCover i ∈ 𝓝 p₀.1 :=
      (FiberBundle.continuous_proj ℝ lcore.Fiber).continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem p₀.1.proj))
    have htriv_l : ContinuousAt (fun p : DoublingStripBoundary c hc ε ↦
        (lcore.localTriv i p.1).2) p₀ :=
      continuous_snd.continuousAt.comp
        (((lcore.localTriv i).continuousOn.continuousAt (hl_src i ▸ hU_l)).comp
          continuous_subtype_val.continuousAt)
    let vFun : DoublingStripBoundary c hc ε → Sphere0 := fun p ↦
      if 0 < (lcore.localTriv i p.1).2 / ε then sphere0Pos' else sphere0Neg'
    have hsnd_ne : (lcore.localTriv i p₀.1).2 / ε ≠ 0 := by
      rw [FiberBundleCore.localTriv_apply]
      change ((c i (circleCoverIndex p₀.1.proj) p₀.1.proj).1 0 0 * lineBundleCoord p₀.1) / ε ≠ 0
      have hc0 : (c i (circleCoverIndex p₀.1.proj) p₀.1.proj).1 0 0 ≠ 0 := fun h0 ↦ by
        have := orth1_entry_sq' (c i (circleCoverIndex p₀.1.proj) p₀.1.proj)
        rw [h0] at this; norm_num at this
      have hy0 : lineBundleCoord p₀.1 ≠ 0 := fun h0 ↦ by
        have hp2 := p₀.2; rw [h0, abs_zero] at hp2; linarith
      exact div_ne_zero (mul_ne_zero hc0 hy0) hε.ne'
    have hloc_v : ContinuousAt vFun p₀ := by
      rcases lt_or_gt_of_ne hsnd_ne with hlt | hgt
      · have hev : ∀ᶠ p in 𝓝 p₀, (lcore.localTriv i p.1).2 / ε < 0 :=
          (htriv_l.div_const ε).eventually (gt_mem_nhds hlt)
        exact (continuousAt_const (y := sphere0Neg')).congr (hev.mono fun p hp ↦ by
          dsimp only [vFun]; exact (ite_eq_right (not_lt.mpr hp.le)).symm)
      · have hev : ∀ᶠ p in 𝓝 p₀, 0 < (lcore.localTriv i p.1).2 / ε :=
          (htriv_l.div_const ε).eventually (lt_mem_nhds hgt)
        exact (continuousAt_const (y := sphere0Pos')).congr (hev.mono fun p hp ↦ by
          dsimp only [vFun]; exact (ite_eq_left hp).symm)
    have hmap : ContinuousAt (fun p : DoublingStripBoundary c hc ε ↦
        (bcore.localTriv i).toOpenPartialHomeomorph.symm (p.1.proj, vFun p)) p₀ :=
      ((bcore.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        (by rw [Trivialization.target_eq, hb_base i]
            exact ((isOpen_circleTwoCover i).prod isOpen_univ).mem_nhds
              ⟨circleCoverIndex_mem p₀.1.proj, trivial⟩)).comp
        (((FiberBundle.continuous_proj ℝ lcore.Fiber).comp
          continuous_subtype_val).continuousAt.prodMk hloc_v)
    refine hmap.congr (Filter.eventually_of_mem hU fun ⟨⟨u, y⟩, hy⟩ hu ↦ ?_)
    let y' : ℝ := y
    dsimp only
    rw [bcore.localTriv_symm_apply, hb_idx]
    have hlt_eq : (lcore.localTriv i (⟨u, y'⟩ : DoublingLineBundle c hc)).2 =
        (c i (circleCoverIndex u) u).1 0 0 * y' := by
      rw [FiberBundleCore.localTriv_apply]; rfl
    have hyabs : |y'| = ε := by simpa [lineBundleCoord, y'] using hy
    have hcy : |(lcore.localTriv i (⟨u, y'⟩ : DoublingLineBundle c hc)).2 / ε| = 1 := by
      rw [hlt_eq]
      have hcsq : ((c i (circleCoverIndex u) u).1 0 0) ^ 2 = 1 := orth1_entry_sq' _
      have hcabs : |(c i (circleCoverIndex u) u).1 0 0| = 1 := by
        rcases sq_eq_one_iff.mp hcsq with h | h <;> simp [h]
      rw [abs_div, abs_mul, hcabs, one_mul, hyabs, abs_of_pos hε, div_self hε.ne']
    have hsign_y : (vFun ⟨⟨u, y'⟩, hy⟩).1 0 =
        (lcore.localTriv i (⟨u, y'⟩ : DoublingLineBundle c hc)).2 / ε := by
      dsimp only [vFun]
      split_ifs with hp
      · exact ((abs_of_pos hp).symm.trans hcy).symm
      · have hn : (lcore.localTriv i (⟨u, y'⟩ : DoublingLineBundle c hc)).2 / ε < 0 :=
          lt_of_le_of_ne (not_lt.mp hp) (fun h0 ↦ by rw [h0, abs_zero] at hcy; norm_num at hcy)
        have hm := (abs_of_neg hn).symm.trans hcy
        have hsn : sphere0Neg'.1 0 = -1 := by simp [sphere0Neg']
        rw [hsn]; linarith
    have hcoord0 : (bcore.coordChange i (circleCoverIndex u) u (vFun ⟨⟨u, y'⟩, hy⟩)).1 0 =
        y' / ε := by
      rw [hb_cc, hsign_y, hlt_eq, mul_div_assoc', ← mul_assoc, hci_symm i u hu, one_mul]
    dsimp only [bwd]
    refine congrArg (fun w : Sphere0 ↦ (⟨u, w⟩ : DoublingBoundary c hc)) ?_
    apply Subtype.ext; ext j; fin_cases j
    change (bcore.coordChange i (circleCoverIndex u) u (vFun ⟨⟨u, y'⟩, hy⟩)).1 0 =
      (if 0 < y' / ε then sphere0Pos' else sphere0Neg').1 0
    rw [hcoord0]
    have hyd : |y' / ε| = 1 := by rw [abs_div, hyabs, abs_of_pos hε, div_self hε.ne']
    split_ifs with hp
    · have hsp : sphere0Pos'.1 0 = 1 := by simp [sphere0Pos']
      rw [hsp]; exact (abs_of_pos hp).symm.trans hyd
    · have hn : y' / ε < 0 := lt_of_le_of_ne (not_lt.mp hp) (fun h0 ↦ by
        rw [h0, abs_zero] at hyd; norm_num at hyd)
      have hm := (abs_of_neg hn).symm.trans hyd
      have hsn : sphere0Neg'.1 0 = -1 := by simp [sphere0Neg']
      rw [hsn]; linarith
  refine ⟨{ toFun := fwd, invFun := bwd, continuous_toFun := hcont_fwd,
            continuous_invFun := hcont_bwd,
            left_inv := fun ⟨u, v⟩ ↦ by
              let v' : Sphere0 := v
              dsimp only [fwd, bwd]
              refine congrArg (fun w : Sphere0 ↦ (⟨u, w⟩ : DoublingBoundary c hc)) ?_
              change (if 0 < (ε * v'.1 0) / ε then sphere0Pos' else sphere0Neg') = v'
              rw [mul_div_cancel_left₀ _ hε.ne']
              rcases sphere0_eq_sign' v' with ⟨h1, hv⟩ | ⟨hm1, hv⟩
              · rw [hv] at h1 ⊢; exact ite_eq_left (by linarith)
              · rw [hv] at hm1 ⊢; exact ite_eq_right (by linarith)
            right_inv := fun ⟨⟨u, y⟩, hy⟩ ↦ Subtype.ext (by
              let y' : ℝ := y
              dsimp only [fwd, bwd]
              refine totalSpace_line_ext (u := u) (y₂ := y') ?_
              have hyabs : |y'| = ε := by simpa [lineBundleCoord, y'] using hy
              have hyd : |y' / ε| = 1 := by rw [abs_div, hyabs, abs_of_pos hε, div_self hε.ne']
              change ε * (if 0 < y' / ε then sphere0Pos' else sphere0Neg').1 0 = y'
              split_ifs with hp
              · have h1 : y' / ε = 1 := (abs_of_pos hp).symm.trans hyd
                change ε * 1 = y'
                calc ε * 1 = ε * (y' / ε) := by rw [h1]
                  _ = y' := mul_div_cancel₀ _ hε.ne'
              · have hn : y' / ε < 0 := lt_of_le_of_ne (not_lt.mp hp) (fun h0 ↦ by
                  rw [h0, abs_zero] at hyd; norm_num at hyd)
                have hm1 : y' / ε = -1 := by linarith [(abs_of_neg hn).symm.trans hyd]
                change ε * (-1) = y'
                calc ε * (-1) = ε * (y' / ε) := by rw [hm1]
                  _ = y' := mul_div_cancel₀ _ hε.ne') }, fun _ ↦ rfl⟩

/-- **2D strip manifold theorem (cylindrical case)**: if `IsCylindricalDoubling c`, then
`DoublingStrip c hc ε` splits homeomorphically as a cylinder `Sphere1 × Set.Icc (-ε) ε`, and its
boundary `DoublingStripBoundary c hc ε` splits as two disjoint loops `Sphere1 × Sphere0`. -/
theorem doublingStrip_cylindrical_split
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hcyl : IsCylindricalDoubling c)
    {ε : ℝ} (hε : 0 < ε) :
    Nonempty (DoublingStrip c hc ε ≃ₜ Sphere1 × Set.Icc (-ε) ε) ∧
      Nonempty (DoublingStripBoundary c hc ε ≃ₜ Sphere1 × Sphere0) := by
  obtain ⟨Φ, η, hη_sq, hΦ_eval⟩ := exists_cylindricalLineTrivialization hc hcyl
  have hη_abs : ∀ u : Sphere1, |η u| = 1 := fun u ↦ by
    rcases sq_eq_one_iff.mp (hη_sq u) with h | h <;> simp [h]
  have habs_Φ : ∀ p : DoublingLineBundle c hc, |(Φ p).2| = |lineBundleCoord p| := by
    rintro ⟨u, y⟩
    let y' : ℝ := y
    have hΦ : Φ ⟨u, y'⟩ = (u, η u * y') := hΦ_eval u y'
    change |(Φ ⟨u, y'⟩).2| = |y'|
    rw [hΦ, abs_mul, hη_abs u, one_mul]
  let fwd : DoublingStrip c hc ε → Sphere1 × Set.Icc (-ε) ε := fun p ↦
    ⟨(Φ p.1).1, ⟨(Φ p.1).2, abs_le.mp ((habs_Φ p.1).symm ▸ p.2)⟩⟩
  let bwd : Sphere1 × Set.Icc (-ε) ε → DoublingStrip c hc ε := fun q ↦
    ⟨Φ.symm (q.1, q.2.1), by
      have h1 : |(Φ (Φ.symm (q.1, q.2.1))).2| = |lineBundleCoord (Φ.symm (q.1, q.2.1))| := habs_Φ _
      rw [Φ.apply_symm_apply] at h1
      exact h1 ▸ abs_le.mpr q.2.2⟩
  have hstrip : Nonempty (DoublingStrip c hc ε ≃ₜ Sphere1 × Set.Icc (-ε) ε) :=
    ⟨{ toFun := fwd, invFun := bwd,
       continuous_toFun :=
         (continuous_fst.comp (Φ.continuous.comp continuous_subtype_val)).prodMk
           ((continuous_snd.comp (Φ.continuous.comp continuous_subtype_val)).subtype_mk _),
       continuous_invFun := Continuous.subtype_mk (Φ.symm.continuous.comp
         (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _,
       left_inv := fun p ↦ Subtype.ext (by simp [fwd, bwd]),
       right_inv := fun ⟨u, ⟨t, _⟩⟩ ↦ by simp [fwd, bwd] }⟩
  obtain ⟨hb1, _⟩ := doublingStripBoundary_homeomorph_doublingBoundary hc hε
  obtain ⟨hb2, _⟩ := doublingBoundary_cylindrical_split hc hcyl
  exact ⟨hstrip, ⟨hb1.symm.trans hb2⟩⟩

/-- **2D strip manifold theorem (Möbius case)**: if `IsMobiusDoubling c`, then for any `0 < ε`, the
strip boundary `DoublingStripBoundary c hc ε` is a connected double cover of `Sphere1` (a single
loop of double length). -/
theorem doublingStrip_mobius_connected_boundary
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hmob : IsMobiusDoubling c)
    {ε : ℝ} (hε : 0 < ε) :
    ConnectedSpace (DoublingStripBoundary c hc ε) ∧
      IsDoubleCover (fun p : DoublingStripBoundary c hc ε ↦ p.1.proj) := by
  obtain ⟨hb, hbp⟩ := doublingStripBoundary_homeomorph_doublingBoundary hc hε
  obtain ⟨hconn, hcov⟩ := doublingBoundary_mobius_connected_doubleCover hc hmob
  have hconn' : ConnectedSpace (DoublingStripBoundary c hc ε) :=
    hb.surjective.connectedSpace hb.continuous
  have hproj : (fun p : DoublingStripBoundary c hc ε ↦ p.1.proj) =
      doublingBoundaryProj hc ∘ ⇑hb.symm := by
    funext p
    rw [Function.comp_apply, doublingBoundaryProj_def, ← hbp (hb.symm p), hb.apply_symm_apply]
  rw [hproj]
  exact ⟨hconn', hcov.comp_homeomorph hb.symm⟩

end DoublingStripManifold

/-! ### Section 2: Emergent period-2p cycles in `resonantScenarioMap` -/

section EmergentTwoCycles

/-- Explicit emergent period-2 coordinate witness `![x₀, 0, √(λ - 1)]` for `resonantScenarioMap`
when `x₀ ∈ {-1, 1}` and `λ = μ + δ * x₀ > 1`. -/
noncomputable def emergentCycle2Pt (x₀ lam : ℝ) : Fin 3 → ℝ := ![x₀, 0, Real.sqrt (lam - 1)]

lemma emergentCycle2Pt_def (x₀ lam : ℝ) :
    emergentCycle2Pt x₀ lam = ![x₀, 0, Real.sqrt (lam - 1)] := rfl

private lemma emergentCycle2Pt_step (δ μ x₀ s : ℝ) (hx : x₀ = 1 ∨ x₀ = -1)
    (hs : s ^ 2 = μ + δ * x₀ - 1) :
    resonantScenarioMap δ μ ![x₀, 0, s] = ![x₀, 0, -s] := by
  have hxsq : x₀ ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
  ext i; fin_cases i
  · simp [resonantScenarioMap_def, hxsq]
  · simp [resonantScenarioMap_def]
  · change -(μ + δ * x₀) * s + s ^ 3 = -s
    calc -(μ + δ * x₀) * s + s ^ 3 = -(μ + δ * x₀) * s + s * s ^ 2 := by ring
      _ = -(μ + δ * x₀) * s + s * (μ + δ * x₀ - 1) := by rw [hs]
      _ = -s := by ring

private lemma resonantScenarioMap_hasFDerivAt_on_axis (δ μ x₀ z : ℝ) :
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1 - (1 / 4) * (3 * x₀ ^ 2 - 1), 0, 0;
        0, 1 - (1 / 4) * x₀, 0;
        -δ * z, 0, -(μ + δ * x₀) + 3 * z ^ 2]
    HasFDerivAt (resonantScenarioMap δ μ) (Matrix.toLin' J).toContinuousLinearMap ![x₀, 0, z] := by
  intro J
  let pt : Fin 3 → ℝ := ![x₀, 0, z]
  let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hp (j : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j) (p j) pt := (p j).hasFDerivAt
  have hc0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 0)
      ((1 - (1 / 4) * (3 * x₀ ^ 2 - 1)) • p 0) pt := by
    have hfn : (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 0) =
        fun x ↦ x 0 - 1 / 4 * (x 0 * x 0 + x 1 * x 1 - 1) * x 0 :=
      funext fun x ↦ by simp only [resonantScenarioMap_def, Matrix.cons_val_zero]; ring
    rw [hfn]
    have hrad := (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1)) |>.sub_const 1).const_mul (1 / 4 : ℝ)
    refine ((hp 0).sub (hrad.mul (hp 0))).congr_fderiv ?_
    ext v; simp [pt, p]; ring
  have hc1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 1)
      ((1 - (1 / 4) * x₀) • p 1) pt := by
    have hfn : (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 1) =
        fun x ↦ (1 - 1 / 4 * x 0) * x 1 :=
      funext fun x ↦ by simp only [resonantScenarioMap_def, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    rw [hfn]
    refine (((hasFDerivAt_const (1 : ℝ) pt).sub ((hp 0).const_mul (1 / 4 : ℝ))).mul
      (hp 1)).congr_fderiv ?_
    ext v; simp [pt, p]
  have hc2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 2)
      ((-δ * z) • p 0 + (-(μ + δ * x₀) + 3 * z ^ 2) • p 2) pt := by
    have hfn : (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 2) =
        fun x ↦ -(μ + δ * x 0) * x 2 + (x 2 * x 2) * x 2 :=
      funext fun x ↦ by simp only [resonantScenarioMap_def, Matrix.cons_val]; ring
    rw [hfn]
    have hlin := (((hasFDerivAt_const μ pt).add ((hp 0).const_mul δ)).neg).mul (hp 2)
    have hcub := ((hp 2).mul (hp 2)).mul (hp 2)
    refine (hlin.add hcub).congr_fderiv ?_
    ext v; simp [pt, p]; ring
  have hpi : HasFDerivAt (fun x : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ resonantScenarioMap δ μ x i)
      (ContinuousLinearMap.pi ![(1 - (1 / 4) * (3 * x₀ ^ 2 - 1)) • p 0,
        (1 - (1 / 4) * x₀) • p 1,
        (-δ * z) • p 0 + (-(μ + δ * x₀) + 3 * z ^ 2) • p 2]) pt := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  refine hpi.congr_fderiv ?_
  ext v i; fin_cases i <;>
    simp [J, p, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma charpoly_lower_tri (a b c d : ℝ) :
    (!![a, 0, 0; 0, b, 0; c, 0, d] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C d) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Emergent period-2 cycle of `resonantScenarioMap`**: for `x₀ ∈ {-1, 1}` and
`1 < μ + δ * x₀`, `q := emergentCycle2Pt x₀ (μ + δ * x₀)` has `minimalPeriod = 2` and
three real multipliers `1/4`, `(1 - x₀/4)^2`, `(2*(μ + δ * x₀) - 3)^2`. -/
theorem resonantScenarioMap_emergent_two_cycle (δ μ x₀ : ℝ) (hx : x₀ = 1 ∨ x₀ = -1)
    (hlam : 1 < μ + δ * x₀) :
    let q := emergentCycle2Pt x₀ (μ + δ * x₀)
    resonantScenarioMap δ μ q = ![x₀, 0, -Real.sqrt (μ + δ * x₀ - 1)] ∧
      resonantScenarioMap δ μ q ≠ q ∧
      Function.minimalPeriod (resonantScenarioMap δ μ) q = 2 ∧
      HasThreeRealMultipliers (resonantScenarioMap δ μ) 2 q
        (1 / 4) ((1 - x₀ / 4) ^ 2) ((2 * (μ + δ * x₀) - 3) ^ 2) := by
  intro q
  set s := Real.sqrt (μ + δ * x₀ - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = μ + δ * x₀ - 1 := Real.sq_sqrt (by linarith)
  have hns_sq : (-s) ^ 2 = μ + δ * x₀ - 1 := by rw [neg_sq, hs_sq]
  have h1 : resonantScenarioMap δ μ q = ![x₀, 0, -s] :=
    emergentCycle2Pt_step δ μ x₀ s hx hs_sq
  have h2 : resonantScenarioMap δ μ ![x₀, 0, -s] = q := by
    simpa [q, emergentCycle2Pt] using emergentCycle2Pt_step δ μ x₀ (-s) hx hns_sq
  have hfix2 : (resonantScenarioMap δ μ)^[2] q = q := by
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2]
  have hne1 : resonantScenarioMap δ μ q ≠ q := fun heq ↦ by
    have hz := congrFun (h1.symm.trans heq) 2
    simp only [Matrix.cons_val, q, emergentCycle2Pt_def] at hz
    linarith
  have hmin : Function.minimalPeriod (resonantScenarioMap δ μ) q = 2 := by
    have hper : Function.IsPeriodicPt (resonantScenarioMap δ μ) 2 q := hfix2
    have hle := hper.minimalPeriod_le (by norm_num)
    have hpos := hper.minimalPeriod_pos (by norm_num)
    have hm_fix : (resonantScenarioMap δ μ)^[Function.minimalPeriod (resonantScenarioMap δ μ) q] q =
        q := Function.iterate_minimalPeriod
    rcases (by omega : Function.minimalPeriod (resonantScenarioMap δ μ) q = 1 ∨
        Function.minimalPeriod (resonantScenarioMap δ μ) q = 2) with h1' | h2'
    · rw [h1', Function.iterate_one] at hm_fix; exact absurd hm_fix hne1
    · exact h2'
  have hxsq : x₀ ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
  have hdiag0 : 1 - (1 / 4 : ℝ) * (3 * x₀ ^ 2 - 1) = 1 / 2 := by rw [hxsq]; norm_num
  have hdiag2 : -(μ + δ * x₀) + 3 * s ^ 2 = 2 * (μ + δ * x₀) - 3 := by rw [hs_sq]; ring
  have hdiag2' : -(μ + δ * x₀) + 3 * (-s) ^ 2 = 2 * (μ + δ * x₀) - 3 := by rw [hns_sq]; ring
  have hfd1 := resonantScenarioMap_hasFDerivAt_on_axis δ μ x₀ s
  have hfd2 := resonantScenarioMap_hasFDerivAt_on_axis δ μ x₀ (-s)
  have hfd_comp := HasFDerivAt.comp q (h1 ▸ hfd2) hfd1
  have hiter_eq : (resonantScenarioMap δ μ)^[2] =
      resonantScenarioMap δ μ ∘ resonantScenarioMap δ μ := rfl
  rw [← hiter_eq] at hfd_comp
  set J1 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 - (1 / 4) * (3 * x₀ ^ 2 - 1), 0, 0;
      0, 1 - (1 / 4) * x₀, 0;
      -δ * s, 0, -(μ + δ * x₀) + 3 * s ^ 2]
  set J2 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 - (1 / 4) * (3 * x₀ ^ 2 - 1), 0, 0;
      0, 1 - (1 / 4) * x₀, 0;
      -δ * (-s), 0, -(μ + δ * x₀) + 3 * (-s) ^ 2]
  have hjac : jacobianMatrix ((resonantScenarioMap δ μ)^[2]) q = J2 * J1 := by
    refine jacobianMatrix_eq_of_hasFDerivAt (hfd_comp.congr_fderiv ?_)
    ext v; simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  have hJ1 : J1 = !![(1 / 2 : ℝ), 0, 0; 0, 1 - (1 / 4) * x₀, 0;
      -δ * s, 0, 2 * (μ + δ * x₀) - 3] := by
    dsimp only [J1]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith [hdiag0, hdiag2]
  have hJ2 : J2 = !![(1 / 2 : ℝ), 0, 0; 0, 1 - (1 / 4) * x₀, 0;
      -δ * (-s), 0, 2 * (μ + δ * x₀) - 3] := by
    dsimp only [J2]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith [hdiag0, hdiag2']
  have hmul : J2 * J1 = !![(1 / 4 : ℝ), 0, 0; 0, (1 - x₀ / 4) ^ 2, 0;
      (J2 * J1) 2 0, 0, (2 * (μ + δ * x₀) - 3) ^ 2] := by
    rw [hJ1, hJ2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨h1, hne1, hmin, by norm_num, hfix2, hfd_comp.differentiableAt, ?_⟩
  rw [hjac, hmul, charpoly_lower_tri]

/-- **Scenario 1 (saddle doubles first), Stage (b) emergent `Q_{2p}^{uss}`**: at `δ = -1/8, μ = 1`,
`qS = ![-1, 0, √(1/8)]` is a period-2 tangential saddle (`IsQUSSPt`) coexisting with `P_1^{sss}`. -/
theorem resonantScenarioMap_saddleDoublesFirst_Q2p_stage_b :
    let f := resonantScenarioMap (-1 / 8) 1
    let qS := emergentCycle2Pt (-1) (9 / 8)
    Function.minimalPeriod f qS = 2 ∧ IsQUSSPt f 2 qS ∧
      Dynamics.IsDiscreteSaddlePt (f^[2]) qS := by
  intro f qS
  have hbase := resonantScenarioMap_emergent_two_cycle (-1 / 8) 1 (-1) (Or.inr rfl) (by norm_num)
  have hq_eq : qS = emergentCycle2Pt (-1) (1 + (-1 / 8 : ℝ) * (-1)) := by
    dsimp [qS]; congr 1; norm_num
  rw [hq_eq]
  have hmult : HasThreeRealMultipliers f 2 (emergentCycle2Pt (-1) (1 + (-1 / 8 : ℝ) * (-1)))
      (1 / 4) (25 / 16) (9 / 16) := by
    convert hbase.2.2.2 using 2 <;> norm_num
  have hq : IsQUSSPt f 2 (emergentCycle2Pt (-1) (1 + (-1 / 8 : ℝ) * (-1))) :=
    ⟨1 / 4, 25 / 16, 9 / 16, hmult, by norm_num, by norm_num, by norm_num⟩
  exact ⟨hbase.2.2.1, hq, hq.isDiscreteSaddlePt⟩

/-- **Scenario 2 (node doubles first), Stage (d) emergent `P_{2p}^{sss}`**: at `δ = 1/8, μ = 1`,
`qN = ![1, 0, √(1/8)]` is a period-2 attracting node (`IsPSSSPt`) coexisting with `Q_1^{uss}`. -/
theorem resonantScenarioMap_nodeDoublesFirst_P2p_stage_d :
    let f := resonantScenarioMap (1 / 8) 1
    let qN := emergentCycle2Pt 1 (9 / 8)
    Function.minimalPeriod f qN = 2 ∧ IsPSSSPt f 2 qN ∧
      Dynamics.IsDiscreteAttractingPt (f^[2]) qN := by
  intro f qN
  have hbase := resonantScenarioMap_emergent_two_cycle (1 / 8) 1 1 (Or.inl rfl) (by norm_num)
  have hq_eq : qN = emergentCycle2Pt 1 (1 + (1 / 8 : ℝ) * 1) := by
    dsimp [qN]; congr 1; norm_num
  rw [hq_eq]
  have hmult : HasThreeRealMultipliers f 2 (emergentCycle2Pt 1 (1 + (1 / 8 : ℝ) * 1))
      (1 / 4) (9 / 16) (9 / 16) := by
    convert hbase.2.2.2 using 2 <;> norm_num
  have hp : IsPSSSPt f 2 (emergentCycle2Pt 1 (1 + (1 / 8 : ℝ) * 1)) :=
    ⟨1 / 4, 9 / 16, 9 / 16, hmult, by norm_num, by norm_num, by norm_num⟩
  exact ⟨hbase.2.2.1, hp, hp.isDiscreteAttractingPt⟩

/-- **Both scenarios, Stage (f) emergent `P_{2p}^{sss}` and `Q_{2p}^{uss}`**: at `μ = 5/4` for
both `δ = -1/8` and `δ = 1/8`, a stable period-2 node `IsPSSSPt` and a period-2 saddle `IsQUSSPt`
coexist cleanly. -/
theorem resonantScenarioMap_bothDoubled_2p_cycles_stage_f (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let δ : ℝ := s / 8
    let f := resonantScenarioMap δ (5 / 4)
    let qN := emergentCycle2Pt 1 (5 / 4 + δ)
    let qS := emergentCycle2Pt (-1) (5 / 4 - δ)
    Function.minimalPeriod f qN = 2 ∧ IsPSSSPt f 2 qN ∧
      Dynamics.IsDiscreteAttractingPt (f^[2]) qN ∧
      Function.minimalPeriod f qS = 2 ∧ IsQUSSPt f 2 qS ∧
      Dynamics.IsDiscreteSaddlePt (f^[2]) qS := by
  intro δ f qN qS
  have hN_lam : 1 < (5 / 4 : ℝ) + δ * 1 := by rcases hs with rfl | rfl <;> norm_num [δ]
  have hS_lam : 1 < (5 / 4 : ℝ) + δ * (-1) := by rcases hs with rfl | rfl <;> norm_num [δ]
  have hN := resonantScenarioMap_emergent_two_cycle δ (5 / 4) 1 (Or.inl rfl) hN_lam
  have hS := resonantScenarioMap_emergent_two_cycle δ (5 / 4) (-1) (Or.inr rfl) hS_lam
  have hqN_eq : qN = emergentCycle2Pt 1 ((5 / 4 : ℝ) + δ * 1) := by dsimp [qN]; ring_nf
  have hqS_eq : qS = emergentCycle2Pt (-1) ((5 / 4 : ℝ) + δ * (-1)) := by dsimp [qS]; ring_nf
  have hN_bd : |(2 * ((5 / 4 : ℝ) + δ * 1) - 3) ^ 2| < 1 := by
    rcases hs with rfl | rfl <;> norm_num [δ]
  have hS_bd : |(2 * ((5 / 4 : ℝ) + δ * (-1)) - 3) ^ 2| < 1 := by
    rcases hs with rfl | rfl <;> norm_num [δ]
  have hp : IsPSSSPt f 2 (emergentCycle2Pt 1 ((5 / 4 : ℝ) + δ * 1)) :=
    ⟨1 / 4, (1 - 1 / 4 : ℝ) ^ 2, (2 * ((5 / 4 : ℝ) + δ * 1) - 3) ^ 2, hN.2.2.2,
      by norm_num, by norm_num, hN_bd⟩
  have hq : IsQUSSPt f 2 (emergentCycle2Pt (-1) ((5 / 4 : ℝ) + δ * (-1))) :=
    ⟨1 / 4, (1 - (-1) / 4 : ℝ) ^ 2, (2 * ((5 / 4 : ℝ) + δ * (-1)) - 3) ^ 2, hS.2.2.2,
      by norm_num, by norm_num, hS_bd⟩
  rw [hqN_eq, hqS_eq]
  exact ⟨hN.2.2.1, hp, hp.isDiscreteAttractingPt, hS.2.2.1, hq, hq.isDiscreteSaddlePt⟩

end EmergentTwoCycles

end Papers.arxiv_2509_12943
