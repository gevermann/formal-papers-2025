module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Conforming Quadrilateral `Q_k` Finite Element Spaces (Section 5.2)

Formalizes Section 5.2 of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`) over
`TauCeti.W1p`, `TauCeti.PDE.SobolevH1Vec`, `TauCeti.PDE.scalarMixedDirichletSubmodule`,
`TauCeti.PDE.mixedDirichletSubmodule`, and `FiniteElement.openBox` using standard Lean axioms:

- **Conforming quadrilateral meshes**: `QuadCell2D`, `QuadCell2D.openBox`, `quadCellDiam`,
  `quadCellDiam_eq_metric_diam`, `IsConformingQuadMesh`, and `quadMeshSize`.
- **Conforming `Q_k` FE spaces**: `IsBivariatePolyDegLe`, `scalarConformingFESpace` ($S_h^\theta$),
  `scalarConformingTestSpace` ($S_h^\theta \cap W^{1,2}_0(\Omega)$),
  `scalarMixedConformingTestSpace` ($V_{h,0}^\theta$), `vecConformingFESpace` ($\mathbf{S}_h$),
  and `vecConformingTestSpace` ($\mathbf{V}_{h,0}$).
- **Finite-dimensionality & unit-square witness**: `finiteDimensional_scalarConformingFESpace`,
  `finiteDimensional_scalarConformingTestSpace`, `finiteDimensional_scalarMixedConformingTestSpace`,
  `finiteDimensional_vecConformingFESpace`, `finiteDimensional_vecConformingTestSpace`, and
  `isConformingQuadMesh_unitBox`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open MeasureTheory TauCeti TopologicalSpace
open scoped InnerProductSpace Topology

/-- Axis-aligned nondegenerate open quadrilateral cell $\prod_{i=0}^1 (a_i, b_i) \subset
\mathbb{R}^2$. -/
@[ext] structure QuadCell2D where
  /-- Lower-left corner coordinates $(a_0, a_1)$ of the quadrilateral cell. -/
  a : Fin 2 → ℝ
  /-- Upper-right corner coordinates $(b_0, b_1)$ of the quadrilateral cell. -/
  b : Fin 2 → ℝ
  hab : ∀ i : Fin 2, a i < b i

/-- Open box subset associated with a `QuadCell2D`. -/
def QuadCell2D.openBox (K : QuadCell2D) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox K.a K.b

theorem QuadCell2D.openBox_def (K : QuadCell2D) :
    K.openBox = FiniteElement.openBox K.a K.b := by rw [QuadCell2D.openBox]

@[simp] theorem QuadCell2D.mem_openBox_iff {K : QuadCell2D} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ K.openBox ↔ ∀ i : Fin 2, K.a i < x i ∧ x i < K.b i := by
  rw [QuadCell2D.openBox_def, FiniteElement.mem_openBox_iff]

/-- Euclidean diameter $\sqrt{(b_0 - a_0)^2 + (b_1 - a_1)^2}$ of a `QuadCell2D`. -/
def quadCellDiam (K : QuadCell2D) : ℝ :=
  √((K.b 0 - K.a 0) ^ 2 + (K.b 1 - K.a 1) ^ 2)

theorem quadCellDiam_def (K : QuadCell2D) :
    quadCellDiam K = √((K.b 0 - K.a 0) ^ 2 + (K.b 1 - K.a 1) ^ 2) := by rfl

theorem quadCellDiam_pos (K : QuadCell2D) : 0 < quadCellDiam K := by
  rw [quadCellDiam_def]
  exact Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos (sub_pos.mpr (K.hab 0)))
    (sq_pos_of_pos (sub_pos.mpr (K.hab 1))))

theorem boxMeshSize_le_quadCellDiam (K : QuadCell2D) :
    FiniteElement.boxMeshSize K.a K.b ≤ quadCellDiam K := by
  rw [FiniteElement.boxMeshSize_def]; split_ifs with h
  · rw [Finset.sup'_le_iff]; intro i _
    have hi : 0 ≤ K.b i - K.a i := sub_nonneg.mpr (K.hab i).le
    rw [quadCellDiam_def, ← Real.sqrt_sq hi]
    refine Real.sqrt_le_sqrt ?_
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact (quadCellDiam_pos K).le

theorem quadCellDiam_le_sqrt_two_mul_boxMeshSize (K : QuadCell2D) :
    quadCellDiam K ≤ √2 * FiniteElement.boxMeshSize K.a K.b := by
  have hh : 0 ≤ FiniteElement.boxMeshSize K.a K.b :=
    FiniteElement.boxMeshSize_nonneg fun i ↦ (K.hab i).le
  rw [quadCellDiam_def, ← Real.sqrt_sq hh, ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  have h0 : (K.b 0 - K.a 0) ^ 2 ≤ (FiniteElement.boxMeshSize K.a K.b) ^ 2 :=
    sq_le_sq' (by linarith [sub_pos.mpr (K.hab 0), FiniteElement.le_boxMeshSize K.a K.b 0])
      (FiniteElement.le_boxMeshSize K.a K.b 0)
  have h1 : (K.b 1 - K.a 1) ^ 2 ≤ (FiniteElement.boxMeshSize K.a K.b) ^ 2 :=
    sq_le_sq' (by linarith [sub_pos.mpr (K.hab 1), FiniteElement.le_boxMeshSize K.a K.b 1])
      (FiniteElement.le_boxMeshSize K.a K.b 1)
  linarith

theorem quadCellDiam_eq_metric_diam (K : QuadCell2D) :
    quadCellDiam K = Metric.diam (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hbdd : Bornology.IsBounded (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) :=
    FiniteElement.isBounded_openBox K.a K.b
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set D := quadCellDiam K
    have hD : 0 < D := quadCellDiam_pos K
    let t : ℝ := min (1 / 4) (ε / (4 * D))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_lt : t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ K.a i + t * (K.b i - K.a i))
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ K.b i - t * (K.b i - K.a i))
    have hp : p ∈ (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) :=
      QuadCell2D.mem_openBox_iff.mpr fun i ↦ by
        have hba : 0 < K.b i - K.a i := sub_pos.mpr (K.hab i)
        change K.a i < K.a i + t * (K.b i - K.a i) ∧ K.a i + t * (K.b i - K.a i) < K.b i
        exact ⟨by nlinarith, by nlinarith⟩
    have hq : q ∈ (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) :=
      QuadCell2D.mem_openBox_iff.mpr fun i ↦ by
        have hba : 0 < K.b i - K.a i := sub_pos.mpr (K.hab i)
        change K.a i < K.b i - t * (K.b i - K.a i) ∧ K.b i - t * (K.b i - K.a i) < K.b i
        exact ⟨by nlinarith, by nlinarith⟩
    have hdist : dist q p = (1 - 2 * t) * D := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      have h0 : q 0 - p 0 = (1 - 2 * t) * (K.b 0 - K.a 0) := by ring
      have h1 : q 1 - p 1 = (1 - 2 * t) * (K.b 1 - K.a 1) := by ring
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h0, h1]
      rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * t)]
      rfl
    have hle_diam : (1 - 2 * t) * D ≤ Metric.diam (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdist ▸ Metric.dist_le_diam_of_mem hbdd hq hp
    have h2tD : 2 * t * D ≤ ε := by
      calc 2 * t * D ≤ 2 * (ε / (4 * D)) * D := by
            gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp [hD.ne']; ring
        _ ≤ ε := by linarith
    linarith
  · refine Metric.diam_le_of_forall_dist_le (quadCellDiam_pos K).le fun x hx y hy ↦ ?_
    change x ∈ K.openBox at hx; change y ∈ K.openBox at hy
    rw [QuadCell2D.mem_openBox_iff] at hx hy
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, quadCellDiam_def]
    refine Real.sqrt_le_sqrt ?_
    have h0 : ‖(x - y) 0‖ ^ 2 ≤ (K.b 0 - K.a 0) ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (by linarith [(hx 0).1, (hy 0).2]) (by linarith [(hx 0).2, (hy 0).1])
    have h1 : ‖(x - y) 1‖ ^ 2 ≤ (K.b 1 - K.a 1) ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (by linarith [(hx 1).1, (hy 1).2]) (by linarith [(hx 1).2, (hy 1).1])
    linarith

/-- A conforming quadrilateral mesh $\mathcal{T}_h$ of $\Omega \subset \mathbb{R}^2$: pairwise
disjoint open cells contained in $\Omega$ whose closures cover $\overline{\Omega}$. -/
def IsConformingQuadMesh (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (mesh : Finset QuadCell2D) :
    Prop :=
  (∀ K ∈ mesh, (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Ω : Set _)) ∧
    (mesh : Set QuadCell2D).PairwiseDisjoint
      (fun K ↦ (K.openBox : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ K ∈ mesh, closure (K.openBox : Set (EuclideanSpace ℝ (Fin 2)))

@[simp] theorem isConformingQuadMesh_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset QuadCell2D} :
    IsConformingQuadMesh Ω mesh ↔
      (∀ K ∈ mesh, (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Ω : Set _)) ∧
      (mesh : Set QuadCell2D).PairwiseDisjoint
        (fun K ↦ (K.openBox : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
        ⋃ K ∈ mesh, closure (K.openBox : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [IsConformingQuadMesh]

/-- Mesh size $h = \max_{K \in \mathcal{T}_h} \mathrm{diam}(K)$ (`0` when empty). -/
def quadMeshSize (mesh : Finset QuadCell2D) : ℝ :=
  if h : mesh.Nonempty then mesh.sup' h quadCellDiam else 0

theorem quadMeshSize_def (mesh : Finset QuadCell2D) :
    quadMeshSize mesh =
      if h : mesh.Nonempty then mesh.sup' h quadCellDiam else 0 := by rw [quadMeshSize]

theorem quadMeshSize_nonneg (mesh : Finset QuadCell2D) : 0 ≤ quadMeshSize mesh := by
  rw [quadMeshSize_def]; split_ifs with h
  · obtain ⟨K, hK⟩ := h
    exact (quadCellDiam_pos K).le.trans (Finset.le_sup' quadCellDiam hK)
  · exact le_rfl

theorem le_quadMeshSize {mesh : Finset QuadCell2D} {K : QuadCell2D} (hK : K ∈ mesh) :
    quadCellDiam K ≤ quadMeshSize mesh := by
  rw [quadMeshSize_def]; split_ifs with h
  · exact Finset.le_sup' quadCellDiam hK
  · exact absurd ⟨K, hK⟩ h

theorem quadMeshSize_pos {mesh : Finset QuadCell2D} (hne : mesh.Nonempty) :
    0 < quadMeshSize mesh := by
  obtain ⟨K, hK⟩ := hne
  exact (quadCellDiam_pos K).trans_le (le_quadMeshSize hK)

/-- Tensor-product polynomial space $Q_k$ on $\mathbb{R}^2$: coordinate degree at most `k`. -/
def IsBivariatePolyDegLe (k : ℕ) (p : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
    p x = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), c i j * x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ)

@[simp] theorem isBivariatePolyDegLe_iff (k : ℕ) (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsBivariatePolyDegLe k p ↔ ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ,
      ∀ x : EuclideanSpace ℝ (Fin 2),
        p x = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), c i j * x 0 ^ (i : ℕ) * x 1 ^ (j : ℕ) := by
  rw [IsBivariatePolyDegLe]

private theorem w1p_value_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    W1p.value (0 : W1p volume Ω 2) = 0 := by
  simpa only [W1p.valueL_apply] using map_zero (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

/-- Scalar conforming $Q_k$ finite element space
$S_h^\theta = \{ q_h \in H^1(\Omega) \cap C^0(\overline{\Omega}) : q_h|_K \in Q_k(K) \}$. -/
def scalarConformingFESpace (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset QuadCell2D) (k : ℕ) : Submodule ℝ (W1p volume Ω 2) where
  carrier := {u | ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f ∧
    ∀ K ∈ mesh, ∃ p : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsBivariatePolyDegLe k p ∧ Set.EqOn f p (K.openBox : Set _)}
  zero_mem' := ⟨0, continuousOn_const, by rw [w1p_value_zero]; exact Lp.coeFn_zero ℝ 2 _,
    fun _ _ ↦ ⟨0, ⟨fun _ _ ↦ 0, fun _ ↦ by simp⟩, fun _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro u v ⟨f₁, hf₁c, hf₁ae, hf₁p⟩ ⟨f₂, hf₂c, hf₂ae, hf₂p⟩
    refine ⟨f₁ + f₂, hf₁c.add hf₂c, (W1p.value_add_ae u v).trans (hf₁ae.add hf₂ae), ?_⟩
    intro K hK
    obtain ⟨_, ⟨c₁, hc₁⟩, hEq₁⟩ := hf₁p K hK
    obtain ⟨_, ⟨c₂, hc₂⟩, hEq₂⟩ := hf₂p K hK
    refine ⟨_, ⟨fun i j ↦ c₁ i j + c₂ i j, fun _ ↦ rfl⟩, fun x hx ↦ ?_⟩
    simp only [Pi.add_apply, hEq₁ hx, hEq₂ hx, hc₁ x, hc₂ x, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c u ⟨f, hfc, hae, hp⟩
    refine ⟨c • f, hfc.const_smul c, (W1p.value_smul_ae c u).trans (hae.mono fun x hx ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hx]), ?_⟩
    intro K hK
    obtain ⟨_, ⟨d, hd⟩, hEq⟩ := hp K hK
    refine ⟨_, ⟨fun i j ↦ c * d i j, fun _ ↦ rfl⟩, fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hEq hx, hd x, Finset.mul_sum, mul_assoc]

@[simp] theorem mem_scalarConformingFESpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset QuadCell2D} {k : ℕ} {u : W1p volume Ω 2} :
    u ∈ scalarConformingFESpace Ω mesh k ↔ ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f ∧
      ∀ K ∈ mesh, ∃ p : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsBivariatePolyDegLe k p ∧ Set.EqOn f p (K.openBox : Set _) := by
  rw [scalarConformingFESpace]; rfl

/-- Scalar homogeneous Dirichlet conforming $Q_k$ test space
$S_h^\theta \cap W^{1,2}_0(\Omega)$. -/
def scalarConformingTestSpace (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset QuadCell2D) (k : ℕ) : Submodule ℝ (W1p volume Ω 2) :=
  scalarConformingFESpace Ω mesh k ⊓ (w1p0Submodule volume Ω 2).toSubmodule

@[simp] theorem mem_scalarConformingTestSpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset QuadCell2D} {k : ℕ} {u : W1p volume Ω 2} :
    u ∈ scalarConformingTestSpace Ω mesh k ↔
      u ∈ scalarConformingFESpace Ω mesh k ∧ u ∈ w1p0Submodule volume Ω 2 := by
  rw [scalarConformingTestSpace, Submodule.mem_inf, ClosedSubmodule.mem_toSubmodule_iff]

/-- Scalar mixed-Dirichlet conforming $Q_k$ test space
$V_{h,0}^\theta = S_h^\theta \cap V_0^\theta$ with $V_0^\theta =
\{q \in H^1(\Omega) : q = 0 \text{ on } \Gamma_D^\theta\}$. -/
def scalarMixedConformingTestSpace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓDθ : Set (EuclideanSpace ℝ (Fin 2))) (mesh : Finset QuadCell2D) (k : ℕ) :
    Submodule ℝ (W1p volume Ω 2) :=
  scalarConformingFESpace Ω mesh k ⊓
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ

@[simp] theorem mem_scalarMixedConformingTestSpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓDθ : Set (EuclideanSpace ℝ (Fin 2))) (mesh : Finset QuadCell2D) (k : ℕ)
    {u : W1p volume Ω 2} :
    u ∈ scalarMixedConformingTestSpace hΩ ΓDθ mesh k ↔
      u ∈ scalarConformingFESpace Ω mesh k ∧
        u ∈ TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ := by
  rw [scalarMixedConformingTestSpace, Submodule.mem_inf]

/-- Vector-valued conforming $Q_k$ finite element space $\mathbf{S}_h = (S_h^\theta)^2 \le
H^1(\Omega; \mathbb{R}^2)$. -/
def vecConformingFESpace (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (mesh : Finset QuadCell2D) (k : ℕ) : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω) where
  carrier := {u | ∀ i : Fin 2, u i ∈ scalarConformingFESpace Ω mesh k}
  zero_mem' := fun _ ↦ Submodule.zero_mem _
  add_mem' := fun hu hv i ↦ Submodule.add_mem _ (hu i) (hv i)
  smul_mem' := fun c _ hu i ↦ Submodule.smul_mem _ c (hu i)

@[simp] theorem mem_vecConformingFESpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset QuadCell2D} {k : ℕ} {u : TauCeti.PDE.SobolevH1Vec Ω} :
    u ∈ vecConformingFESpace Ω mesh k ↔ ∀ i : Fin 2, u i ∈ scalarConformingFESpace Ω mesh k := by
  rw [vecConformingFESpace]; rfl

/-- Vector-valued mixed-Dirichlet conforming $Q_k$ test space
$\mathbf{V}_{h,0} = \mathbf{S}_h \cap H^1_{\Gamma_D}(\Omega; \mathbb{R}^2)$. -/
def vecConformingTestSpace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) (mesh : Finset QuadCell2D) (k : ℕ) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω) :=
  vecConformingFESpace Ω mesh k ⊓ TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD

@[simp] theorem mem_vecConformingTestSpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) (mesh : Finset QuadCell2D) (k : ℕ)
    {u : TauCeti.PDE.SobolevH1Vec Ω} :
    u ∈ vecConformingTestSpace hΩ ΓD mesh k ↔
      u ∈ vecConformingFESpace Ω mesh k ∧
        u ∈ TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD := by
  rw [vecConformingTestSpace, Submodule.mem_inf]

private theorem continuousOn_eqOn_closure_of_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : W1p volume Ω 2} {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : ContinuousOn f₁ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hf₂ : ContinuousOn f₂ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hae₁ : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f₁)
    (hae₂ : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f₂) :
    Set.EqOn f₁ f₂ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hΩ_eq : Set.EqOn f₁ f₂ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx; by_contra hne
    have hnhds : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨Ω, subset_closure, Ω.isOpen, hx⟩
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp
      (((hf₁ x (subset_closure hx)).continuousAt hnhds).sub
        ((hf₂ x (subset_closure hx)).continuousAt hnhds) |>.eventually_ne (sub_ne_zero.mpr hne))
    have hpos := (hUopen.inter Ω.isOpen).measure_pos volume ⟨x, hxU, hx⟩
    have hm : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (U ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) {y | f₁ y ≠ f₂ y} :=
      measure_mono fun _ hy ↦ sub_ne_zero.mp (hUsub hy.1)
    rw [Measure.restrict_apply (hUopen.inter Ω.isOpen).measurableSet,
      Set.inter_assoc, Set.inter_self] at hm
    exact hpos.ne' (le_antisymm (hm.trans (ae_iff.mp (hae₁.symm.trans hae₂)).le) bot_le)
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique ((hf₁ x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((hf₂ x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (eventually_mem_nhdsWithin.mono fun _ hy ↦ (hΩ_eq hy).symm))

private def quadGridCoord (a b : ℝ) (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  a + ((i : ℝ) + 1) / ((k : ℝ) + 2) * (b - a)

private theorem quadGridCoord_mem {a b : ℝ} (hab : a < b) (k : ℕ) (i : Fin (k + 1)) :
    a < quadGridCoord a b k i ∧ quadGridCoord a b k i < b := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hi2 : (i : ℝ) + 1 < (k : ℝ) + 2 := by
    have : (i : ℝ) ≤ k := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt); linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [quadGridCoord]
  exact ⟨by linarith [mul_pos (div_pos hi1 hk) hba], by nlinarith [(div_lt_one hk).mpr hi2]⟩

private theorem quadGridCoord_injective {a b : ℝ} (hab : a < b) (k : ℕ) :
    Function.Injective (quadGridCoord a b k) := fun i j hij ↦ by
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h1 := mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hij)
  have h2 : (i : ℝ) + 1 = (j : ℝ) + 1 := by
    calc (i : ℝ) + 1 = ((i : ℝ) + 1) / ((k : ℝ) + 2) * ((k : ℝ) + 2) := (div_mul_cancel₀ _ hk).symm
      _ = ((j : ℝ) + 1) / ((k : ℝ) + 2) * ((k : ℝ) + 2) := by rw [h1]
      _ = (j : ℝ) + 1 := div_mul_cancel₀ _ hk
  exact Fin.ext (Nat.cast_injective (add_right_cancel h2))

private def quadGridPt (K : QuadCell2D) (k : ℕ) (i j : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[quadGridCoord (K.a 0) (K.b 0) k i, quadGridCoord (K.a 1) (K.b 1) k j]

private theorem quadGridPt_mem (K : QuadCell2D) (k : ℕ) (i j : Fin (k + 1)) :
    quadGridPt K k i j ∈ K.openBox := by
  rw [QuadCell2D.mem_openBox_iff]; intro r
  fin_cases r <;> [exact quadGridCoord_mem (K.hab 0) k i; exact quadGridCoord_mem (K.hab 1) k j]

private theorem poly_eval_eq_zero_of_roots {k : ℕ} (d : Fin (k + 1) → ℝ)
    {t : Fin (k + 1) → ℝ} (ht : Function.Injective t)
    (hroots : ∀ i : Fin (k + 1), ∑ j : Fin (k + 1), d j * (t i) ^ (j : ℕ) = 0) (z : ℝ) :
    ∑ j : Fin (k + 1), d j * z ^ (j : ℕ) = 0 := by
  let P : Polynomial ℝ := ∑ j : Fin (k + 1), Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)
  have hdeg : P.natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  have hev (w : ℝ) : P.eval w = ∑ j : Fin (k + 1), d j * w ^ (j : ℕ) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hP0 : P = 0 := by
    by_contra hne
    have hcard : (Finset.univ.image t).card = k + 1 := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
    have hsub : (Finset.univ.image t).val ⊆ P.roots := fun w hw ↦ by
      rw [Finset.mem_val, Finset.mem_image] at hw; rcases hw with ⟨i, _, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, hev]; exact hroots i
    have := Polynomial.card_le_degree_of_subset_roots hsub; omega
  simpa [hP0] using (hev z).symm

private theorem bivariatePoly_eq_zero_of_eval_grid {K : QuadCell2D} {k : ℕ}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : IsBivariatePolyDegLe k p)
    (hgrid : ∀ i j : Fin (k + 1), p (quadGridPt K k i j) = 0) :
    ∀ x : EuclideanSpace ℝ (Fin 2), p x = 0 := by
  rcases hp with ⟨c, hc⟩
  let t0 := quadGridCoord (K.a 0) (K.b 0) k
  let t1 := quadGridCoord (K.a 1) (K.b 1) k
  have hrow (i : Fin (k + 1)) (y : ℝ) :
      ∑ j : Fin (k + 1), (∑ r : Fin (k + 1), c r j * (t0 i) ^ (r : ℕ)) * y ^ (j : ℕ) = 0 :=
    poly_eval_eq_zero_of_roots _ (quadGridCoord_injective (K.hab 1) k) (fun j ↦ by
      simp_rw [Finset.sum_mul, ← hgrid i j, hc, quadGridPt]; exact Finset.sum_comm) y
  intro x; rw [hc x]
  have hcol := poly_eval_eq_zero_of_roots (fun r ↦ ∑ j : Fin (k + 1), c r j * x 1 ^ (j : ℕ))
    (quadGridCoord_injective (K.hab 0) k) (fun i ↦ by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      simpa only [Finset.sum_mul, mul_assoc, mul_comm (x 1 ^ _)] using hrow i (x 1)) (x 0)
  simpa only [Finset.sum_mul, mul_assoc, mul_comm (x 1 ^ _)] using hcol

/-- On any conforming quadrilateral mesh, `scalarConformingFESpace Ω mesh k` is
finite-dimensional. -/
theorem finiteDimensional_scalarConformingFESpace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {mesh : Finset QuadCell2D} {k : ℕ}
    (hmesh : IsConformingQuadMesh Ω mesh) :
    FiniteDimensional ℝ (scalarConformingFESpace Ω mesh k) := by
  classical
  have hrep (u : scalarConformingFESpace Ω mesh k) : ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f ∧
      ∀ K ∈ mesh, ∃ p : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsBivariatePolyDegLe k p ∧ Set.EqOn f p (K.openBox : Set _) := u.2
  let rep (u : scalarConformingFESpace Ω mesh k) : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (hrep u).choose
  have hc (u : scalarConformingFESpace Ω mesh k) := (hrep u).choose_spec.1
  have hae (u : scalarConformingFESpace Ω mesh k) := (hrep u).choose_spec.2.1
  have hpoly (u : scalarConformingFESpace Ω mesh k) := (hrep u).choose_spec.2.2
  let evalGrid : scalarConformingFESpace Ω mesh k →ₗ[ℝ]
      (mesh → Fin (k + 1) → Fin (k + 1) → ℝ) :=
    { toFun := fun u K i j ↦ rep u (quadGridPt K.1 k i j)
      map_add' := fun u v ↦ by
        ext ⟨K, hK⟩ i j
        exact continuousOn_eqOn_closure_of_ae_eq (hc (u + v)) ((hc u).add (hc v)) (hae (u + v))
          ((W1p.value_add_ae (u : W1p volume Ω 2) v).trans ((hae u).add (hae v)))
          (subset_closure (hmesh.1 K hK (quadGridPt_mem K k i j)))
      map_smul' := fun c u ↦ by
        ext ⟨K, hK⟩ i j
        exact continuousOn_eqOn_closure_of_ae_eq (hc (c • u)) ((hc u).const_smul c) (hae (c • u))
          ((W1p.value_smul_ae c (u : W1p volume Ω 2)).trans ((hae u).mono fun x hx ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, hx]))
          (subset_closure (hmesh.1 K hK (quadGridPt_mem K k i j))) }
  refine FiniteDimensional.of_injective evalGrid ?_
  rw [injective_iff_map_eq_zero]; intro u hu
  have hzero_cl : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))), rep u x = 0 := fun x hx ↦ by
    have hx' := hx; rw [hmesh.2.2] at hx'
    rcases Set.mem_iUnion₂.mp hx' with ⟨K, hK, hxK⟩
    obtain ⟨p, hpdeg, hEqK⟩ := hpoly u K hK
    have hp0 := bivariatePoly_eq_zero_of_eval_grid hpdeg fun i j ↦ by
      have hpt := congrFun (congrFun (congrFun hu ⟨K, hK⟩) i) j
      have hpt' : rep u (quadGridPt K k i j) = 0 := hpt
      dsimp only [rep] at hpt'
      rw [← hEqK (quadGridPt_mem K k i j), hpt']
    have := mem_closure_iff_nhdsWithin_neBot.mp hxK
    exact tendsto_nhds_unique
      ((hc u x hx).mono_left (nhdsWithin_mono x ((hmesh.1 K hK).trans subset_closure)))
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
        fun y hy ↦ ((hEqK hy).trans (hp0 y)).symm))
  ext1; refine W1p.ext_value (Lp.ext ((hae u).trans ?_))
  rw [Submodule.coe_zero, w1p_value_zero]
  have hz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      rep u x = (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ hzero_cl x (subset_closure hx)
  exact Filter.EventuallyEq.trans hz
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).symm

/-- On any conforming quadrilateral mesh, `scalarConformingTestSpace Ω mesh k` is
finite-dimensional. -/
theorem finiteDimensional_scalarConformingTestSpace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {mesh : Finset QuadCell2D} {k : ℕ}
    (hmesh : IsConformingQuadMesh Ω mesh) :
    FiniteDimensional ℝ (scalarConformingTestSpace Ω mesh k) := by
  have := finiteDimensional_scalarConformingFESpace (k := k) hmesh
  exact Submodule.finiteDimensional_of_le (inf_le_left :
    scalarConformingTestSpace Ω mesh k ≤ scalarConformingFESpace Ω mesh k)

/-- On any conforming quadrilateral mesh, `scalarMixedConformingTestSpace hΩ ΓDθ mesh k` is
finite-dimensional. -/
theorem finiteDimensional_scalarMixedConformingTestSpace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓDθ : Set (EuclideanSpace ℝ (Fin 2))) {mesh : Finset QuadCell2D} {k : ℕ}
    (hmesh : IsConformingQuadMesh Ω mesh) :
    FiniteDimensional ℝ (scalarMixedConformingTestSpace hΩ ΓDθ mesh k) := by
  have := finiteDimensional_scalarConformingFESpace (k := k) hmesh
  exact Submodule.finiteDimensional_of_le (inf_le_left :
    scalarMixedConformingTestSpace hΩ ΓDθ mesh k ≤ scalarConformingFESpace Ω mesh k)

/-- On any conforming quadrilateral mesh, `vecConformingFESpace Ω mesh k` is finite-dimensional.
-/
theorem finiteDimensional_vecConformingFESpace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {mesh : Finset QuadCell2D} {k : ℕ}
    (hmesh : IsConformingQuadMesh Ω mesh) :
    FiniteDimensional ℝ (vecConformingFESpace Ω mesh k) := by
  have := finiteDimensional_scalarConformingFESpace (k := k) hmesh
  let split : vecConformingFESpace Ω mesh k →ₗ[ℝ]
      (Fin 2 → scalarConformingFESpace Ω mesh k) :=
    { toFun := fun u i ↦ ⟨u.1 i, u.2 i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective split fun u v huv ↦ ?_
  ext1; refine PiLp.ext fun i ↦ ?_
  exact congrArg Subtype.val (congrFun huv i)

/-- On any conforming quadrilateral mesh, `vecConformingTestSpace hΩ ΓD mesh k` is
finite-dimensional. -/
theorem finiteDimensional_vecConformingTestSpace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) {mesh : Finset QuadCell2D} {k : ℕ}
    (hmesh : IsConformingQuadMesh Ω mesh) :
    FiniteDimensional ℝ (vecConformingTestSpace hΩ ΓD mesh k) := by
  have := finiteDimensional_vecConformingFESpace (k := k) hmesh
  exact Submodule.finiteDimensional_of_le (inf_le_left :
    vecConformingTestSpace hΩ ΓD mesh k ≤ vecConformingFESpace Ω mesh k)

/-- Non-vacuity witness: the single unit cell `(0, 1)²` forms a conforming quadrilateral mesh of
itself with mesh size `√2` (Euclidean diameter) and coordinate side length `1`. -/
theorem isConformingQuadMesh_unitBox :
    let unitCell : QuadCell2D := ⟨0, 1, fun _ ↦ zero_lt_one⟩
    IsConformingQuadMesh unitCell.openBox {unitCell} ∧ quadMeshSize {unitCell} = √2 ∧
      FiniteElement.boxMeshSize unitCell.a unitCell.b = 1 := by
  intro unitCell
  refine ⟨⟨fun K hK ↦ by rw [Finset.mem_singleton.mp hK], ?_, ?_⟩, ?_, ?_⟩
  · simpa only [Finset.coe_singleton] using Set.pairwiseDisjoint_singleton unitCell _
  · simp
  · rw [quadMeshSize_def]; split_ifs with h
    · rw [Finset.sup'_singleton, quadCellDiam_def]
      norm_num [unitCell]
    · exact absurd (Finset.singleton_nonempty unitCell) h
  · exact FiniteElement.boxMeshSize_zero_one Nat.zero_lt_two

end Papers.arxiv_2510_05704
