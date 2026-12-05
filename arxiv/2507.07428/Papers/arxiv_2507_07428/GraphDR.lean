module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries
public import Papers.arxiv_2507_07428.RelocatedIteration
public import Papers.arxiv_2507_07428.GraphDROperator
public import Papers.arxiv_2507_07428.DouglasRachford

import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Graph-Based Douglas--Rachford Relocator and Variable-Stepsize Convergence

Formalization of the second half of Section 5.1 of Atenas, Bauschke, Dao, and Tam
(`arXiv:2507.07428v3`): `graphDR_eVec`, `graphDRRelocator`, `Lemma 5.2`, `Proposition 5.3`
(including its explicit Lipschitz bound), `IsGraphDRSeq`, and `Corollary 5.4`.
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix NNReal

section Lemma51

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma sum_if_inEdge_const {N : ℕ} (G : GraphDRSetting N) (i : Fin N) (ζ : X) :
    (∑ h : Fin N, if (h, i) ∈ G.E then ζ else 0) = (G.inDeg i : ℝ) • ζ := by
  have hc : (Finset.univ.filter fun h : Fin N ↦ (h, i) ∈ G.E).card = G.inDeg i := by
    rw [GraphDRSetting.inDeg_def]
    refine Finset.card_bij (fun h _ ↦ (h, i))
      (fun _ hh ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).2, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h) fun e he ↦ ?_
    have h := Finset.mem_filter.mp he
    exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ h.1⟩, Prod.ext rfl h.2.symm⟩
  rw [← Finset.sum_filter, Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma sum_deg_sub_two_inDeg_eq_zero {N : ℕ} (G : GraphDRSetting N) :
    ∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    G.sum_deg_eq_two_mul_card, G.sum_inDeg_eq_card, Nat.cast_mul, Nat.cast_ofNat, sub_self]

/-- Centering residual vector `e(x) ∈ X^N` for the graph-based Douglas--Rachford relocator. -/
noncomputable def graphDR_eVec {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : PiLp 2 fun _ : Fin N ↦ X :=
  Matrix.kronIdCLM (Matrix.consensusProjMatrix (Fin N)) <| WithLp.toLp 2 fun i ↦
    ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) • graphDR_z G Z A γ x i

/-- Definitional unfolding of `graphDR_eVec`. -/
theorem graphDR_eVec_def {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_eVec G Z A γ x = Matrix.kronIdCLM (Matrix.consensusProjMatrix (Fin N))
      (WithLp.toLp 2 fun i ↦ ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) •
        graphDR_z G Z A γ x i) := rfl

/-- Explicit coordinatewise formula for `graphDR_eVec`. -/
theorem graphDR_eVec_apply {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (i : Fin N) :
    graphDR_eVec G Z A γ x i =
      ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) • graphDR_z G Z A γ x i -
        (N : ℝ)⁻¹ • ∑ j : Fin N,
          ((G.deg j : ℝ) - 2 * (G.inDeg j : ℝ)) • graphDR_z G Z A γ x j := by
  rw [graphDR_eVec_def, Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]
  simp only [Matrix.consensusProjMatrix_apply, Fintype.card_fin, sub_smul, ite_smul, one_smul,
    zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum]

/-- The coordinates of `graphDR_eVec G Z A γ x` sum to `0`. -/
theorem sum_graphDR_eVec {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ∑ i : Fin N, graphDR_eVec G Z A γ x i = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := G.two_le; omega)
  simp_rw [graphDR_eVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]

/-- `graphDR_eVec G Z A γ x` belongs to `range(Z ⊗ Id_X)`. -/
theorem mem_range_kronIdCLM_graphDR_eVec {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (A : Fin N → X → Set X) (γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_eVec G Z A γ x ∈ (Matrix.kronIdCLM (E := X) Z).range :=
  (hZ.mem_range_kronIdCLM_iff G.connectedSub _).mpr (sum_graphDR_eVec G Z A γ x)

/-- Graph-based Douglas--Rachford fixed-point relocator `Q_{δ←γ}`. -/
noncomputable def graphDRRelocator {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  (δ / γ) • x +
    (1 - δ / γ) • Matrix.kronIdCLM (Matrix.laplacianLeftInv Z) (graphDR_eVec G Z A γ x)

/-- Definitional unfolding of `graphDRRelocator`. -/
theorem graphDRRelocator_def {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (δ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDRRelocator G Z A δ γ x = (δ / γ) • x +
      (1 - δ / γ) • Matrix.kronIdCLM (Matrix.laplacianLeftInv Z) (graphDR_eVec G Z A γ x) :=
  rfl

/-- At equal nonzero stepsizes, `graphDRRelocator` reduces to the identity. -/
@[simp] theorem graphDRRelocator_self {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) {γ : ℝ} (hγ : γ ≠ 0)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDRRelocator G Z A γ γ x = x := by
  simp [graphDRRelocator_def, div_self hγ]

/-- Pseudoinverse formula for `graphDRRelocator` using `ContinuousLinearMap.moorePenrose`. -/
theorem graphDRRelocator_eq_moorePenrose [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (hclosed : IsClosed (((Matrix.kronIdCLM (E := X) Z).range :
      Set (PiLp 2 fun _ : Fin N ↦ X))))
    (A : Fin N → X → Set X) (δ γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDRRelocator G Z A δ γ x = (δ / γ) • x +
      (1 - δ / γ) • ((Matrix.kronIdCLM Z).moorePenrose hclosed) (graphDR_eVec G Z A γ x) := by
  rw [graphDRRelocator_def, hZ.moorePenrose_kronIdCLM hclosed]

private lemma kronIdCLM_laplacianLeftInv_graphDR_eVec {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (A : Fin N → X → Set X) (γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    Matrix.kronIdCLM Z (Matrix.kronIdCLM (Matrix.laplacianLeftInv Z) (graphDR_eVec G Z A γ x)) =
      graphDR_eVec G Z A γ x := by
  rw [Matrix.kronIdCLM_apply, Matrix.kronIdCLM_apply, ← LinearMap.comp_apply,
    ← Matrix.kronIdMap_mul, hZ.mul_laplacianLeftInv G.connectedSub, graphDR_eVec_def,
    Matrix.kronIdCLM_apply, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
    Matrix.consensusProjMatrix_mul_self]

/-- Characterization of the graph-based relocator equation: `Z y = (δ / γ) Z x + (1 - δ / γ) e(x)`
iff `y = graphDRRelocator G Z A δ γ x`. -/
theorem kronIdCLM_graphDRRelocator_eq {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (A : Fin N → X → Set X) (δ γ : ℝ) (x y : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    Matrix.kronIdCLM Z y = (δ / γ) • Matrix.kronIdCLM Z x +
        (1 - δ / γ) • graphDR_eVec G Z A γ x ↔
      y = graphDRRelocator G Z A δ γ x := by
  have hrhs : Matrix.kronIdCLM Z (graphDRRelocator G Z A δ γ x) =
      (δ / γ) • Matrix.kronIdCLM Z x + (1 - δ / γ) • graphDR_eVec G Z A γ x := by
    rw [graphDRRelocator_def, map_add, map_smul, map_smul,
      kronIdCLM_laplacianLeftInv_graphDR_eVec hZ]
  exact ⟨fun h ↦ hZ.injective_kronIdCLM (h.trans hrhs.symm), fun h ↦ h ▸ hrhs⟩

/-- Fixed points of `graphDR_op G Z A θ γ` (`θ ≠ 0`) iff `graphDR_z G Z A γ x` is constant. -/
theorem mem_fixedPoints_graphDR_op_iff_const {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (A : Fin N → X → Set X) {θ : ℝ} (hθ : θ ≠ 0) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    x ∈ Function.fixedPoints (graphDR_op G Z A θ γ) ↔
      ∃ ζ : X, ∀ i : Fin N, graphDR_z G Z A γ x i = ζ := by
  rw [Function.mem_fixedPoints_iff]; change graphDR_op G Z A θ γ x = x ↔ _
  rw [graphDR_op_def, sub_eq_self, smul_eq_zero, or_iff_right hθ]
  have hker : Matrix.kronIdCLM (E := X) Zᵀ (WithLp.toLp 2 (graphDR_z G Z A γ x)) = 0 ↔
      WithLp.toLp 2 (graphDR_z G Z A γ x) ∈ (Matrix.kronIdCLM (E := X) Zᵀ).ker := Iff.rfl
  rw [hker, hZ.mem_ker_kronIdCLM_transpose_iff G.connectedSub]
  exact ⟨fun h ↦ ⟨graphDR_z G Z A γ x ⟨0, Nat.zero_lt_of_lt G.two_le⟩, fun i ↦ h i _⟩,
    fun ⟨ζ, hζ⟩ i j ↦ (hζ i).trans (hζ j).symm⟩

private lemma graphDR_eVec_eq_of_const {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} {A : Fin N → X → Set X} {γ : ℝ}
    {x : PiLp 2 fun _ : Fin (N - 1) ↦ X} {ζ : X} (hz : ∀ i, graphDR_z G Z A γ x i = ζ) :
    graphDR_eVec G Z A γ x =
      WithLp.toLp 2 (fun i : Fin N ↦ ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) • ζ) := by
  have hsum0 : ∑ j : Fin N,
      ((G.deg j : ℝ) - 2 * (G.inDeg j : ℝ)) • graphDR_z G Z A γ x j = 0 := by
    simp_rw [hz, ← Finset.sum_smul, sum_deg_sub_two_inDeg_eq_zero G, zero_smul]
  ext i; rw [graphDR_eVec_apply, hz i, hsum0, smul_zero, sub_zero]

/-- If `graphDR_z G Z A γ x` is identically `ζ`, then
`graphDR_z G Z A δ (graphDRRelocator G Z A δ γ x)` is also identically `ζ`. -/
theorem graphDR_z_graphDRRelocator_eq_const [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) {x : PiLp 2 fun _ : Fin (N - 1) ↦ X}
    {ζ : X} (hz : ∀ i : Fin N, graphDR_z G Z A γ x i = ζ) :
    ∀ i : Fin N, graphDR_z G Z A δ (graphDRRelocator G Z A δ γ x) i = ζ := by
  let y := graphDRRelocator G Z A δ γ x
  have hZy : Matrix.kronIdCLM Z y = (δ / γ) • Matrix.kronIdCLM Z x +
      (1 - δ / γ) • WithLp.toLp 2
        (fun i : Fin N ↦ ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) • ζ) := by
    rw [← graphDR_eVec_eq_of_const hz]; exact (kronIdCLM_graphDRRelocator_eq hZ A δ γ x y).mpr rfl
  have hnat : ∀ k (hk : k < N), graphDR_z G Z A δ y ⟨k, hk⟩ = ζ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let i : Fin N := ⟨k, hk⟩
      have hd_pos : 0 < (G.deg i : ℝ) := Nat.cast_pos.mpr (G.deg_pos i)
      have hd0 : (G.deg i : ℝ) ≠ 0 := hd_pos.ne'
      have hsum_y : (∑ h : Fin N, if (h, i) ∈ G.E then graphDR_z G Z A δ y h else 0) =
          (G.inDeg i : ℝ) • ζ := by
        rw [← sum_if_inEdge_const G i ζ]
        exact Finset.sum_congr rfl fun h _ ↦ by
          split_ifs with he; exacts [ih h.1 (G.acyclic _ he) h.2, rfl]
      have hsum_x : (∑ h : Fin N, if (h, i) ∈ G.E then graphDR_z G Z A γ x h else 0) =
          (G.inDeg i : ℝ) • ζ := by
        rw [← sum_if_inEdge_const G i ζ]
        exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp [hz h]
      let pγ : X := (2 / (G.deg i : ℝ)) • ((G.inDeg i : ℝ) • ζ) +
        (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z x i
      have hpγ_res : resolvent (A i) (γ / G.deg i) pγ = ζ := by
        have hzi := graphDR_z_apply G Z A γ x i; rw [hz i, hsum_x] at hzi; exact hzi.symm
      have hZyi : Matrix.kronIdCLM Z y i = (δ / γ) • Matrix.kronIdCLM Z x i +
          (1 - δ / γ) • (((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) • ζ) := by
        simpa [PiLp.add_apply, PiLp.smul_apply] using congrArg (fun v : PiLp 2 fun _ : Fin N ↦ X ↦
          v i) hZy
      have harg_eq : (2 / (G.deg i : ℝ)) • ((G.inDeg i : ℝ) • ζ) +
          (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z y i =
          (δ / γ) • pγ + (1 - δ / γ) • resolvent (A i) (γ / G.deg i) pγ := by
        rw [hpγ_res, hZyi]; dsimp only [pγ]
        have hζ_coeff : (2 / (G.deg i : ℝ) * (G.inDeg i : ℝ) +
            1 / (G.deg i : ℝ) * ((1 - δ / γ) * ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)))) • ζ =
            (δ / γ * (2 / (G.deg i : ℝ) * (G.inDeg i : ℝ)) + (1 - δ / γ)) • ζ := by
          congr 1; field_simp [hd0]; ring
        have hZx_coeff : (1 / (G.deg i : ℝ) * (δ / γ)) • Matrix.kronIdCLM Z x i =
            (δ / γ * (1 / (G.deg i : ℝ))) • Matrix.kronIdCLM Z x i := by
          rw [mul_comm]
        simp only [smul_add, smul_smul]
        calc (2 / (G.deg i : ℝ) * (G.inDeg i : ℝ)) • ζ +
              ((1 / (G.deg i : ℝ) * (δ / γ)) • Matrix.kronIdCLM Z x i +
                (1 / (G.deg i : ℝ) * ((1 - δ / γ) * ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)))) • ζ)
            = (1 / (G.deg i : ℝ) * (δ / γ)) • Matrix.kronIdCLM Z x i +
                (2 / (G.deg i : ℝ) * (G.inDeg i : ℝ) +
                  1 / (G.deg i : ℝ) * ((1 - δ / γ) * ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)))) •
                  ζ := by rw [add_smul]; abel
          _ = (δ / γ * (1 / (G.deg i : ℝ))) • Matrix.kronIdCLM Z x i +
                (δ / γ * (2 / (G.deg i : ℝ) * (G.inDeg i : ℝ)) + (1 - δ / γ)) • ζ := by
              rw [hZx_coeff, hζ_coeff]
          _ = (δ / γ * (2 / (G.deg i : ℝ) * (G.inDeg i : ℝ))) • ζ +
                (δ / γ * (1 / (G.deg i : ℝ))) • Matrix.kronIdCLM Z x i +
                (1 - δ / γ) • ζ := by rw [add_smul]; abel
      have hstep : δ / (G.deg i : ℝ) = (δ / γ) * (γ / (G.deg i : ℝ)) := by field_simp [hγ.ne']
      rw [graphDR_z_apply G Z A δ y i, hsum_y, harg_eq, hstep,
        ← resolvent_stepsize_trick (hA i) (div_pos hγ hd_pos) (div_pos hδ hγ) pγ, hpγ_res]
  exact fun i ↦ hnat i.1 i.isLt

/-- For `θ ≠ 0` and `γ, δ > 0`, `graphDRRelocator G Z A δ γ` maps `Fix(graphDR_op G Z A θ γ)`
into `Fix(graphDR_op G Z A θ δ)`. -/
theorem mapsTo_graphDRRelocator_fixedPoints [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ δ : ℝ} (hθ : θ ≠ 0) (hγ : 0 < γ) (hδ : 0 < δ) :
    Set.MapsTo (graphDRRelocator G Z A δ γ)
      (Function.fixedPoints (graphDR_op G Z A θ γ))
      (Function.fixedPoints (graphDR_op G Z A θ δ)) := by
  intro x hx; obtain ⟨ζ, hζ⟩ := (mem_fixedPoints_graphDR_op_iff_const hZ A hθ γ x).mp hx
  exact (mem_fixedPoints_graphDR_op_iff_const hZ A hθ δ _).mpr
    ⟨ζ, graphDR_z_graphDRRelocator_eq_const hZ hA hγ hδ hζ⟩

end Lemma51

section Proposition51

/-- Strong-recursion helper on `k : ℕ` computing `graphDR_lip_z`. -/
noncomputable def graphDR_lip_z_nat {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (k : ℕ) : ℝ :=
  if hk : k < N then
    let i : Fin N := ⟨k, hk⟩
    2 * (∑ h : Fin N, if he : (h, i) ∈ G.E then
      have : h.1 < k := G.acyclic _ he
      graphDR_lip_z_nat G Z h.1 / (G.deg h : ℝ) else 0) +
    Real.sqrt (∑ j : Fin (N - 1), Z i j ^ 2)
  else 0
termination_by k

/-- Recursive Lipschitz factors `L_i` for the forward-substitution coordinates `z_i(x)`. -/
noncomputable def graphDR_lip_z {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (i : Fin N) : ℝ :=
  graphDR_lip_z_nat G Z i.1

/-- Recursive defining equation for `graphDR_lip_z`. -/
theorem graphDR_lip_z_apply {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (i : Fin N) :
    graphDR_lip_z G Z i =
      2 * (∑ h : Fin N, if (h, i) ∈ G.E then graphDR_lip_z G Z h / (G.deg h : ℝ) else 0) +
        Real.sqrt (∑ j : Fin (N - 1), Z i j ^ 2) := by
  rw [graphDR_lip_z, graphDR_lip_z_nat.eq_def]; simp only [i.isLt, ↓reduceDIte]
  have hsum : (∑ h : Fin N, if he : (h, (⟨i.1, i.isLt⟩ : Fin N)) ∈ G.E then
      graphDR_lip_z_nat G Z h.1 / (G.deg h : ℝ) else 0) =
      ∑ h : Fin N, if (h, i) ∈ G.E then graphDR_lip_z G Z h / (G.deg h : ℝ) else 0 :=
    Finset.sum_congr rfl fun h _ ↦ by by_cases he : (h, i) ∈ G.E <;> simp [he, graphDR_lip_z]
  rw [hsum]

/-- Nonnegativity of `graphDR_lip_z G Z i` for every vertex `i`. -/
theorem graphDR_lip_z_nonneg {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (i : Fin N) : 0 ≤ graphDR_lip_z G Z i := by
  have hnat : ∀ k (hk : k < N), 0 ≤ graphDR_lip_z G Z ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [graphDR_lip_z_apply]
      refine add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun h _ ↦ ?_))
        (Real.sqrt_nonneg _)
      split_ifs with he
      · exact div_nonneg (ih h.1 (G.acyclic _ he) h.2) (Nat.cast_nonneg _)
      · exact le_rfl
  exact hnat i.1 i.isLt

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma norm_kronIdCLM_apply_le {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (w : PiLp 2 fun _ : Fin (N - 1) ↦ X) (i : Fin N) :
    ‖Matrix.kronIdCLM Z w i‖ ≤ Real.sqrt (∑ j : Fin (N - 1), Z i j ^ 2) * ‖w‖ := by
  have htri : ‖Matrix.kronIdCLM Z w i‖ ≤ ∑ j : Fin (N - 1), |Z i j| * ‖w j‖ := by
    rw [Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]
    exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖Matrix.kronIdCLM Z w i‖ ^ 2 ≤ (∑ j : Fin (N - 1), Z i j ^ 2) * ‖w‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin (N - 1) ↦ |Z i j|) (fun j : Fin (N - 1) ↦ ‖w j‖)
    simpa only [sq_abs, PiLp.norm_sq_eq_of_L2] using h1.trans h2
  have hnn : 0 ≤ ∑ j : Fin (N - 1), Z i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hnn]; exact hsq)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Coordinatewise Lipschitz bound for `graphDR_z G Z A γ`. -/
theorem norm_graphDR_z_sub_le [CompleteSpace X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {γ : ℝ} (hγ : 0 < γ)
    (u v : PiLp 2 fun _ : Fin (N - 1) ↦ X) (i : Fin N) :
    ‖graphDR_z G Z A γ u i - graphDR_z G Z A γ v i‖ ≤
      (graphDR_lip_z G Z i / (G.deg i : ℝ)) * ‖u - v‖ := by
  have hnat : ∀ k (hk : k < N),
      ‖graphDR_z G Z A γ u ⟨k, hk⟩ - graphDR_z G Z A γ v ⟨k, hk⟩‖ ≤
        (graphDR_lip_z G Z ⟨k, hk⟩ / (G.deg ⟨k, hk⟩ : ℝ)) * ‖u - v‖ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let j : Fin N := ⟨k, hk⟩
      have hd_pos : 0 < (G.deg j : ℝ) := Nat.cast_pos.mpr (G.deg_pos j)
      have hres := ((hA j).lipschitzWith_one_resolvent (div_pos hγ hd_pos)).dist_le_mul
        ((2 / (G.deg j : ℝ)) • (∑ h : Fin N, if (h, j) ∈ G.E then graphDR_z G Z A γ u h else 0)
          + (1 / (G.deg j : ℝ)) • Matrix.kronIdCLM Z u j)
        ((2 / (G.deg j : ℝ)) • (∑ h : Fin N, if (h, j) ∈ G.E then graphDR_z G Z A γ v h else 0)
          + (1 / (G.deg j : ℝ)) • Matrix.kronIdCLM Z v j)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      rw [← graphDR_z_apply G Z A γ u j, ← graphDR_z_apply G Z A γ v j] at hres
      have hdiff : ((2 / (G.deg j : ℝ)) • (∑ h : Fin N, if (h, j) ∈ G.E then
              graphDR_z G Z A γ u h else 0) + (1 / (G.deg j : ℝ)) • Matrix.kronIdCLM Z u j) -
            ((2 / (G.deg j : ℝ)) • (∑ h : Fin N, if (h, j) ∈ G.E then
              graphDR_z G Z A γ v h else 0) + (1 / (G.deg j : ℝ)) • Matrix.kronIdCLM Z v j) =
          (2 / (G.deg j : ℝ)) • (∑ h : Fin N, if (h, j) ∈ G.E then
            graphDR_z G Z A γ u h - graphDR_z G Z A γ v h else 0) +
            (1 / (G.deg j : ℝ)) • Matrix.kronIdCLM Z (u - v) j := by
        rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib, ← smul_sub, map_sub,
          PiLp.sub_apply]
        congr 2; refine Finset.sum_congr rfl fun h _ ↦ ?_; split_ifs <;> simp
      have htri : ‖graphDR_z G Z A γ u j - graphDR_z G Z A γ v j‖ ≤
          (2 / (G.deg j : ℝ)) * (∑ h : Fin N, if (h, j) ∈ G.E then
            ‖graphDR_z G Z A γ u h - graphDR_z G Z A γ v h‖ else 0) +
            (1 / (G.deg j : ℝ)) * ‖Matrix.kronIdCLM Z (u - v) j‖ := by
        refine hres.trans ?_; rw [hdiff]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
          exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum_le : (∑ h : Fin N, if (h, j) ∈ G.E then
            ‖graphDR_z G Z A γ u h - graphDR_z G Z A γ v h‖ else 0) ≤
          (∑ h : Fin N, if (h, j) ∈ G.E then
            graphDR_lip_z G Z h / (G.deg h : ℝ) else 0) * ‖u - v‖ := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun h _ ↦ ?_
        split_ifs with he
        · exact ih h.1 (G.acyclic _ he) h.2
        · simp
      calc ‖graphDR_z G Z A γ u j - graphDR_z G Z A γ v j‖
          ≤ (2 / (G.deg j : ℝ)) * ((∑ h : Fin N, if (h, j) ∈ G.E then
              graphDR_lip_z G Z h / (G.deg h : ℝ) else 0) * ‖u - v‖) +
              (1 / (G.deg j : ℝ)) * (Real.sqrt (∑ j_1, Z j j_1 ^ 2) * ‖u - v‖) :=
            htri.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              (mul_le_mul_of_nonneg_left (norm_kronIdCLM_apply_le Z (u - v) j) (by positivity)))
        _ = (graphDR_lip_z G Z j / (G.deg j : ℝ)) * ‖u - v‖ := by
            rw [graphDR_lip_z_apply G Z j]; ring
  exact hnat i.1 i.isLt

/-- Nonexpansiveness of `Matrix.consensusProjMatrix (Fin N) ⊗ Id_X` on `PiLp 2`. -/
theorem norm_consensusProjMatrix_le {N : ℕ} (w : PiLp 2 fun _ : Fin N ↦ X) :
    ‖Matrix.kronIdCLM (Matrix.consensusProjMatrix (Fin N)) w‖ ≤ ‖w‖ := by
  let P := Matrix.consensusProjMatrix (Fin N)
  have hP_sub : Matrix.kronIdMap P (w - Matrix.kronIdMap P w) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      Matrix.consensusProjMatrix_mul_self, sub_self]
  have horth : ⟪Matrix.kronIdMap P w, w - Matrix.kronIdMap P w⟫_ℝ = 0 := by
    rw [Matrix.inner_kronIdMap_left, Matrix.transpose_consensusProjMatrix, hP_sub,
      inner_zero_right]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at hpyth; rw [Matrix.kronIdCLM_apply]
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖w - Matrix.kronIdMap P w‖]) (norm_nonneg w)

/-- Global Lipschitz bound for `graphDR_eVec G Z A γ`. -/
theorem norm_graphDR_eVec_sub_le [CompleteSpace X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {γ : ℝ} (hγ : 0 < γ)
    (u v : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ‖graphDR_eVec G Z A γ u - graphDR_eVec G Z A γ v‖ ≤
      Real.sqrt (∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
        (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2) * ‖u - v‖ := by
  let diff : PiLp 2 fun _ : Fin N ↦ X := WithLp.toLp 2 fun i : Fin N ↦
    ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) • (graphDR_z G Z A γ u i - graphDR_z G Z A γ v i)
  have heq : graphDR_eVec G Z A γ u - graphDR_eVec G Z A γ v =
      Matrix.kronIdCLM (Matrix.consensusProjMatrix (Fin N)) diff := by
    rw [graphDR_eVec_def, graphDR_eVec_def, ← map_sub]
    congr 1; ext i; simp [diff, smul_sub]
  have hnorm_le := heq ▸ norm_consensusProjMatrix_le diff
  have hsum_nn : 0 ≤ ∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
      (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsq : ‖diff‖ ^ 2 ≤ (∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
      (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2) * ‖u - v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hz_sq := pow_le_pow_left₀ (norm_nonneg _) (norm_graphDR_z_sub_le G Z hA hγ u v i) 2
    rw [mul_pow, div_pow] at hz_sq
    calc ‖diff i‖ ^ 2
        = ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 *
            ‖graphDR_z G Z A γ u i - graphDR_z G Z A γ v i‖ ^ 2 := by
          simp [diff, norm_smul, mul_pow, sq_abs]
      _ ≤ ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 *
            (graphDR_lip_z G Z i ^ 2 / (G.deg i : ℝ) ^ 2 * ‖u - v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz_sq (sq_nonneg _)
      _ = ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 / (G.deg i : ℝ) ^ 2 *
            graphDR_lip_z G Z i ^ 2 * ‖u - v‖ ^ 2 := by ring
  exact hnorm_le.trans (le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hsum_nn]; exact hsq)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

end

/-- Explicit Lipschitz constant expression for `graphDRRelocator G Z A δ γ`. -/
noncomputable def graphDR_lipConstExact (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (δ γ : ℝ) : ℝ :=
  δ / γ + |1 - δ / γ| * ‖Matrix.kronIdCLM (E := X) (Matrix.laplacianLeftInv Z)‖ *
    Real.sqrt (∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
      (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2)

/-- Definitional unfolding of `graphDR_lipConstExact`. -/
theorem graphDR_lipConstExact_def (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (δ γ : ℝ) :
    graphDR_lipConstExact X G Z δ γ =
      δ / γ + |1 - δ / γ| * ‖Matrix.kronIdCLM (E := X) (Matrix.laplacianLeftInv Z)‖ *
        Real.sqrt (∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
          (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2) := rfl

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Lipschitz bound for `graphDRRelocator G Z A δ γ` with constant
`graphDR_lipConstExact X G Z δ γ`. -/
theorem norm_graphDRRelocator_sub_le [CompleteSpace X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (u v : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ‖graphDRRelocator G Z A δ γ u - graphDRRelocator G Z A δ γ v‖ ≤
      graphDR_lipConstExact X G Z δ γ * ‖u - v‖ := by
  let K := Matrix.kronIdCLM (E := X) (Matrix.laplacianLeftInv Z)
  have hdiff : graphDRRelocator G Z A δ γ u - graphDRRelocator G Z A δ γ v =
      (δ / γ) • (u - v) + (1 - δ / γ) • K (graphDR_eVec G Z A γ u - graphDR_eVec G Z A γ v) := by
    simp only [graphDRRelocator_def, map_sub]; rw [smul_sub, smul_sub]; abel
  rw [hdiff]
  calc ‖(δ / γ) • (u - v) +
          (1 - δ / γ) • K (graphDR_eVec G Z A γ u - graphDR_eVec G Z A γ v)‖
      ≤ ‖(δ / γ) • (u - v)‖ +
          ‖(1 - δ / γ) • K (graphDR_eVec G Z A γ u - graphDR_eVec G Z A γ v)‖ := norm_add_le _ _
    _ = (δ / γ) * ‖u - v‖ + |1 - δ / γ| *
          ‖K (graphDR_eVec G Z A γ u - graphDR_eVec G Z A γ v)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_pos hδ hγ).le, Real.norm_eq_abs]
    _ ≤ (δ / γ) * ‖u - v‖ + |1 - δ / γ| * (‖K‖ *
          (Real.sqrt (∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
            (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2) * ‖u - v‖)) := by
        gcongr; exact (K.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_graphDR_eVec_sub_le G Z hA hγ u v) (norm_nonneg K))
    _ = graphDR_lipConstExact X G Z δ γ * ‖u - v‖ := by rw [graphDR_lipConstExact_def]; ring

private lemma graphDRRelocator_semigroup [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ δ ε : ℝ} (hθ : θ ≠ 0) (hγ : 0 < γ) (hδ : 0 < δ)
    {x : PiLp 2 fun _ : Fin (N - 1) ↦ X} (hx : x ∈ Function.fixedPoints (graphDR_op G Z A θ γ)) :
    graphDRRelocator G Z A ε δ (graphDRRelocator G Z A δ γ x) =
      graphDRRelocator G Z A ε γ x := by
  obtain ⟨ζ, hζ⟩ := (mem_fixedPoints_graphDR_op_iff_const hZ A hθ γ x).mp hx
  have hζ' := graphDR_z_graphDRRelocator_eq_const hZ hA hγ hδ hζ
  rw [graphDRRelocator_def, graphDR_eVec_eq_of_const hζ', graphDRRelocator_def,
    graphDR_eVec_eq_of_const hζ, graphDRRelocator_def, graphDR_eVec_eq_of_const hζ]
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
    show (ε / δ) * (δ / γ) = ε / γ by field_simp [hδ.ne', hγ.ne'],
    show (ε / δ) * (1 - δ / γ) + (1 - ε / δ) = 1 - ε / γ by field_simp [hδ.ne', hγ.ne']; ring]

/-- `graphDRRelocator G Z A` is a fixed-point relocator for `graphDR_op G Z A θ` (`θ ≠ 0`) on
nonempty `Γ ⊆ (0, ∞)`. -/
theorem isFixedPointRelocator_graphDRRelocator [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {Γ : Set ℝ} (hΓ_ne : Γ.Nonempty) (hΓ_pos : Γ ⊆ Set.Ioi (0 : ℝ))
    {θ : ℝ} (hθ : θ ≠ 0) :
    IsFixedPointRelocator Γ (graphDR_op G Z A θ) (graphDRRelocator G Z A)
      (fun δ γ ↦ max 1 (graphDR_lipConstExact X G Z δ γ)) := by
  refine ⟨hΓ_ne, hΓ_pos, fun γ hγ δ hδ ↦ ?_, fun γ _ x _ ↦ ?_,
    fun _ hγ _ hδ _ _ _ hx ↦ graphDRRelocator_semigroup hZ hA hθ (hΓ_pos hγ) (hΓ_pos hδ) hx,
    fun γ hγ δ hδ ↦ ⟨le_max_left _ _, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
  · refine Set.InvOn.bijOn ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      (mapsTo_graphDRRelocator_fixedPoints hZ hA hθ (hΓ_pos hγ) (hΓ_pos hδ))
      (mapsTo_graphDRRelocator_fixedPoints hZ hA hθ (hΓ_pos hδ) (hΓ_pos hγ))
    · rw [graphDRRelocator_semigroup hZ hA hθ (hΓ_pos hγ) (hΓ_pos hδ) hx,
        graphDRRelocator_self G Z A (hΓ_pos hγ).ne']
    · rw [graphDRRelocator_semigroup hZ hA hθ (hΓ_pos hδ) (hΓ_pos hγ) hy,
        graphDRRelocator_self G Z A (hΓ_pos hδ).ne']
  · exact (((continuous_id.div_const γ).smul continuous_const).add
      ((continuous_const.sub (continuous_id.div_const γ)).smul
        continuous_const)).continuousOn.congr fun δ _ ↦ graphDRRelocator_def G Z A δ γ x
  · rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _)), dist_eq_norm, dist_eq_norm]
    exact (norm_graphDRRelocator_sub_le G Z hA (hΓ_pos hγ) (hΓ_pos hδ) u v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end

/-- Summability of `max 1 (graphDR_lipConstExact X G Z (γ (n + 1)) (γ n)) - 1`. -/
theorem summable_graphDR_lip_sub_one (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγbar : 0 < γbar) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    (hγ_sum : Summable (fun n : ℕ ↦ max 0 (γ (n + 1) - γ n))) :
    Summable (fun n : ℕ ↦ max 1 (graphDR_lipConstExact X G Z (γ (n + 1)) (γ n)) - 1) := by
  obtain ⟨γ_low, hlow_pos, hγ_low⟩ := exists_pos_le_of_tendsto_pos hγ_pos hγ_lim hγbar
  have hdiv_sum := summable_max_zero_div_sub_one ⟨γ_low, hlow_pos, hγ_low⟩ hγ_sum
  obtain ⟨_, -, _, habs_sum⟩ :=
    (summable_max_zero_sub_iff_bounded_summable_abs ⟨γ_low, hlow_pos, hγ_low⟩).mp hγ_sum
  let C : ℝ := ‖Matrix.kronIdCLM (E := X) (Matrix.laplacianLeftInv Z)‖ *
    Real.sqrt (∑ i : Fin N, ((G.deg i : ℝ) - 2 * (G.inDeg i : ℝ)) ^ 2 /
      (G.deg i : ℝ) ^ 2 * graphDR_lip_z G Z i ^ 2)
  have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ ↦ sub_nonneg.mpr (le_max_left _ _)) (fun n ↦ ?_)
    (hdiv_sum.add (habs_sum.mul_left (C * γ_low⁻¹)))
  have hγn_pos : 0 < γ n := hγ_pos n
  have hstep : graphDR_lipConstExact X G Z (γ (n + 1)) (γ n) - 1 ≤
      (max 1 (γ (n + 1) / γ n) - 1) + C * γ_low⁻¹ * |γ (n + 1) - γ n| := by
    have hdiv_le : γ (n + 1) / γ n - 1 ≤ max 1 (γ (n + 1) / γ n) - 1 :=
      sub_le_sub_right (le_max_right _ _) 1
    have habs_div : |1 - γ (n + 1) / γ n| ≤ γ_low⁻¹ * |γ (n + 1) - γ n| := by
      rw [show 1 - γ (n + 1) / γ n = (γ n - γ (n + 1)) / γ n by field_simp [hγn_pos.ne'],
        abs_div, abs_of_pos hγn_pos, abs_sub_comm, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hlow_pos (hγ_low n)) (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left habs_div hC_nn
    rw [graphDR_lipConstExact_def, mul_assoc]
    change γ (n + 1) / γ n + |1 - γ (n + 1) / γ n| * C - 1 ≤ _
    linarith
  have hrhs_nn : 0 ≤ (max 1 (γ (n + 1) / γ n) - 1) + C * γ_low⁻¹ * |γ (n + 1) - γ n| :=
    add_nonneg (sub_nonneg.mpr (le_max_left _ _))
      (mul_nonneg (mul_nonneg hC_nn (inv_nonneg.mpr hlow_pos.le)) (abs_nonneg _))
  rcases le_or_gt (graphDR_lipConstExact X G Z (γ (n + 1)) (γ n)) 1 with hle | hgt
  · rwa [max_eq_left hle, sub_self]
  · rwa [max_eq_right hgt.le]

end Proposition51

section Corollary51

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Iteration predicate for the relocated graph-based Douglas--Rachford algorithm. -/
def IsGraphDRSeq {N : ℕ} (G : GraphDRSetting N) (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X) : Prop :=
  ∀ n : ℕ,
    z n = graphDR_z G Z A (γ n) (x n) ∧
    w n = x n - θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n)) ∧
    x (n + 1) = graphDRRelocator G Z A (γ (n + 1)) (γ n) (w n)

/-- Definitional unfolding of `IsGraphDRSeq`. -/
theorem isGraphDRSeq_def {N : ℕ} (G : GraphDRSetting N) (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X) :
    IsGraphDRSeq G Z A θ γ x w z = (∀ n : ℕ,
      z n = graphDR_z G Z A (γ n) (x n) ∧
      w n = x n - θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n)) ∧
      x (n + 1) = graphDRRelocator G Z A (γ (n + 1)) (γ n) (w n)) := rfl

/-- Constructive primary iterate sequence `x_n`. -/
noncomputable def graphDRSeq_x {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  relocatedIter (graphDRRelocator G Z A) (graphDR_op G Z A θ) γ x₀

/-- Constructive resolvent tuple sequence `z_n`. -/
noncomputable def graphDRSeq_z {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) (n : ℕ) : Fin N → X :=
  graphDR_z G Z A (γ n) (graphDRSeq_x G Z A θ γ x₀ n)

/-- Constructive intermediate iterate sequence `w_n`. -/
noncomputable def graphDRSeq_w {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) (n : ℕ) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  graphDRSeq_x G Z A θ γ x₀ n -
    θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDRSeq_z G Z A θ γ x₀ n))

/-- The constructive sequences `graphDRSeq_{x,w,z}` satisfy `IsGraphDRSeq`. -/
theorem isGraphDRSeq_graphDRSeq {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    IsGraphDRSeq G Z A θ γ (graphDRSeq_x G Z A θ γ x₀) (graphDRSeq_w G Z A θ γ x₀)
      (graphDRSeq_z G Z A θ γ x₀) := fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- Existence of a sequence triple `(x, w, z)` satisfying `IsGraphDRSeq` from any `x₀`. -/
theorem exists_isGraphDRSeq {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ∃ (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X),
      x 0 = x₀ ∧ IsGraphDRSeq G Z A θ γ x w z :=
  ⟨graphDRSeq_x G Z A θ γ x₀, graphDRSeq_w G Z A θ γ x₀, graphDRSeq_z G Z A θ γ x₀, rfl,
    isGraphDRSeq_graphDRSeq G Z A θ γ x₀⟩

/-- Any `IsGraphDRSeq` coincides with `relocatedIter (graphDRRelocator G Z A) (graphDR_op G Z A θ)`.
-/
theorem isGraphDRSeq_eq_relocatedIter {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} {A : Fin N → X → Set X} {θ : ℝ} {γ : ℕ → ℝ}
    {x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : ℕ → Fin N → X}
    (hseq : IsGraphDRSeq G Z A θ γ x w z) :
    ∀ n : ℕ, x n = relocatedIter (graphDRRelocator G Z A) (graphDR_op G Z A θ) γ (x 0) n ∧
      w n = graphDR_op G Z A θ (γ n) (relocatedIter (graphDRRelocator G Z A)
        (graphDR_op G Z A θ) γ (x 0) n) := by
  have hx : ∀ n : ℕ,
      x n = relocatedIter (graphDRRelocator G Z A) (graphDR_op G Z A θ) γ (x 0) n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hz, hw, hx_succ⟩ := hseq n
      rw [hx_succ, hw, hz, ← graphDR_op_def, ih, relocatedIter_succ]
  intro n; obtain ⟨hz, hw, -⟩ := hseq n
  exact ⟨hx n, by rw [hw, hz, ← graphDR_op_def, hx n]⟩

private lemma tendsto_sum_smul_graphDR_z_zero {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {z : ℕ → Fin N → X}
    (hZ_res : Tendsto (fun n ↦ Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n))) atTop (𝓝 0))
    {s : Fin N → ℝ} (hs : ∑ i : Fin N, s i = 0) :
    Tendsto (fun n ↦ ∑ i : Fin N, s i • z n i) atTop (𝓝 0) := by
  let t : Fin (N - 1) → ℝ := Matrix.laplacianLeftInv Z *ᵥ s
  have hZt : Z *ᵥ t = s := by
    dsimp only [t]; rw [Matrix.mulVec_mulVec, hZ.mul_laplacianLeftInv G.connectedSub]
    ext i; rw [Matrix.consensusProjMatrix_mulVec_apply, hs, zero_div, sub_zero]
  have hid : ∀ u : Fin N → X, ∑ i : Fin N, s i • u i =
      ∑ j : Fin (N - 1), t j • (Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 u) j) := fun u ↦ by
    calc ∑ i : Fin N, s i • u i = ∑ i : Fin N, (Z *ᵥ t) i • u i := by simp_rw [hZt]
      _ = ∑ i : Fin N, ∑ j : Fin (N - 1), t j • (Zᵀ j i • u i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, smul_smul, mul_comm]
      _ = ∑ j : Fin (N - 1), t j • (Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 u) j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.smul_sum, Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]
  have hlim : Tendsto (fun n ↦ ∑ j : Fin (N - 1),
      t j • (Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n)) j)) atTop (𝓝 0) := by
    rw [show (0 : X) = ∑ _ : Fin (N - 1), (0 : X) from Finset.sum_const_zero.symm]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hj : Tendsto (fun n ↦ Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n)) j) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ X) j).tendsto 0).comp hZ_res
    simpa only [smul_zero] using hj.const_smul (t j)
  exact hlim.congr fun n ↦ (hid (z n)).symm

private lemma tendsto_toWeakSpace_smul_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ} {u : ℕ → X} {u₀ : X}
    (hc : Tendsto c atTop (𝓝 c₀))
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ X (c k • u k)) atTop (𝓝 (toWeakSpace ℝ X (c₀ • u₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
  simpa only [map_smul, smul_eq_mul] using
    hc.mul ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) f)

private lemma tendsto_toWeakSpace_add_strong_zero {u v : ℕ → X} {u₀ : X}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X u₀)))
    (hv : Tendsto (fun k ↦ v k - u k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X u₀)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
  have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) f
  have h2 : Tendsto (fun k ↦ f (v k - u k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (f.continuous.tendsto 0).comp hv
  simpa only [add_zero] using (h1.add h2).congr fun k ↦ by rw [← map_add, add_sub_cancel]

private lemma tendsto_toWeakSpace_prodLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂]
    {a : ℕ → E₁} {b : ℕ → E₂} {a₀ : E₁} {b₀ : E₂}
    (ha : Tendsto (fun k ↦ toWeakSpace ℝ E₁ (a k)) atTop (𝓝 (toWeakSpace ℝ E₁ a₀)))
    (hb : Tendsto (fun k ↦ toWeakSpace ℝ E₂ (b k)) atTop (𝓝 (toWeakSpace ℝ E₂ b₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (E₁ × E₂)) (WithLp.toLp 2 (a k, b k))) atTop
      (𝓝 (toWeakSpace ℝ (WithLp 2 (E₁ × E₂)) (WithLp.toLp 2 (a₀, b₀)))) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap
  let inl := e.comp (ContinuousLinearMap.inl ℝ E₁ E₂)
  let inr := e.comp (ContinuousLinearMap.inr ℝ E₁ E₂)
  have hsplit : ∀ (f : StrongDual ℝ (WithLp 2 (E₁ × E₂))) (u : E₁) (v : E₂),
      f (WithLp.toLp 2 (u, v)) = (f.comp inl) u + (f.comp inr) v := fun f u v ↦ by
    change f (WithLp.toLp 2 (u, v)) = f (WithLp.toLp 2 (u, 0)) + f (WithLp.toLp 2 (0, v))
    rw [← map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
  have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ha) (f.comp inl)
  have h2 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hb) (f.comp inr)
  simpa only [hsplit f a₀ b₀] using (h1.add h2).congr fun k ↦ (hsplit f (a k) (b k)).symm

end

private noncomputable def graphDRBlockSkewCLM (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (N : ℕ) :
    WithLp 2 ((PiLp 2 fun _ : Fin (N - 1) ↦ X) × X) →L[ℝ]
      WithLp 2 ((PiLp 2 fun _ : Fin (N - 1) ↦ X) × X) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun _ : Fin (N - 1) ↦ -p.snd), ∑ j : Fin (N - 1), p.fst j)
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext
        · ext j; simp [WithLp.add_snd, add_comm]
        · simp [WithLp.add_fst, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext
        · ext j; simp [WithLp.smul_snd]
        · simp [WithLp.smul_fst, Finset.smul_sum] }
    (Real.sqrt N) fun p ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have htri : ‖∑ j : Fin (N - 1), p.fst j‖ ≤ ∑ j : Fin (N - 1), 1 * ‖p.fst j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm)
      have hcs : ‖∑ j : Fin (N - 1), p.fst j‖ ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * ‖p.fst‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin (N - 1) ↦ (1 : ℝ)) (fun j ↦ ‖p.fst j‖)
        simpa [PiLp.norm_sq_eq_of_L2] using h1.trans h2
      rw [PiLp.norm_sq_eq_of_L2] at hcs
      have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin (N - 1) ↦ -p.snd),
            ∑ j : Fin (N - 1), p.fst j)‖ ^ 2 ≤ (N : ℝ) * ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.norm_sq_eq_of_L2,
          norm_neg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg (∑ j : Fin (N - 1), ‖p.fst j‖ ^ 2)),
          mul_le_mul_of_nonneg_right hle (sq_nonneg ‖p.snd‖),
          Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg ‖p.fst j‖)]
      exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; exact hsq)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma graphDRBlockSkewCLM_apply (N : ℕ)
    (p : WithLp 2 ((PiLp 2 fun _ : Fin (N - 1) ↦ X) × X)) :
    graphDRBlockSkewCLM X N p = WithLp.toLp 2
      (WithLp.toLp 2 (fun _ : Fin (N - 1) ↦ -p.snd), ∑ j : Fin (N - 1), p.fst j) := rfl

private lemma inner_graphDRBlockSkewCLM_nonneg (N : ℕ)
    (p : WithLp 2 ((PiLp 2 fun _ : Fin (N - 1) ↦ X) × X)) :
    0 ≤ ⟪p, graphDRBlockSkewCLM X N p⟫_ℝ := by
  rw [WithLp.prod_inner_apply, graphDRBlockSkewCLM_apply]; dsimp only
  rw [PiLp.inner_apply, inner_sum]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_right, real_inner_comm p.snd,
    Finset.sum_neg_distrib, neg_add_cancel, le_refl]

private lemma sum_fin_eq_sum_init_add_last {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 1 ≤ N)
    (f : Fin N → M) :
    ∑ i : Fin N, f i = (∑ j : Fin (N - 1), f ⟨j.1, by omega⟩) + f ⟨N - 1, by omega⟩ := by
  rw [← (finCongr (Nat.sub_add_cancel hN)).sum_comp, Fin.sum_univ_castSucc]; rfl

private lemma tendsto_zero_prodLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {a : ℕ → E₁} {b : ℕ → E₂} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k ↦ WithLp.toLp 2 (a k, b k)) atTop (𝓝 (0 : WithLp 2 (E₁ × E₂))) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsum : Tendsto (fun k ↦ ‖a k‖ ^ 2 + ‖b k‖ ^ 2) atTop (𝓝 0) := by
    simpa [norm_zero] using (ha.norm.pow 2).add (hb.norm.pow 2)
  have hnorm : Tendsto (fun k ↦ Real.sqrt (‖a k‖ ^ 2 + ‖b k‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum
  exact hnorm.congr fun k ↦ by rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]

private lemma isBounded_graphDR_z [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγbar : 0 < γbar) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    {x : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} (hx_bdd : Bornology.IsBounded (Set.range x))
    {z : ℕ → Fin N → X} (hz : ∀ n, z n = graphDR_z G Z A (γ n) (x n)) :
    ∀ i : Fin N, Bornology.IsBounded (Set.range fun n ↦ z n i) := by
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨Cγ, hCγ⟩ := isBounded_iff_forall_norm_le.mp hγ_lim.cauchySeq.isBounded_range
  have hnat : ∀ k (hk : k < N), Bornology.IsBounded (Set.range fun n ↦ z n ⟨k, hk⟩) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let i : Fin N := ⟨k, hk⟩
      have hd_pos : 0 < (G.deg i : ℝ) := Nat.cast_pos.mpr (G.deg_pos i)
      have hprev : ∀ h : Fin N, (h, i) ∈ G.E → ∃ Mh : ℝ, ∀ n, ‖z n h‖ ≤ Mh := fun h he ↦ by
        obtain ⟨Mh, hMh⟩ := isBounded_iff_forall_norm_le.mp (ih h.1 (G.acyclic _ he) h.2)
        exact ⟨max 0 Mh, fun n ↦ (hMh (z n h) (mem_range_self n)).trans (le_max_right _ _)⟩
      choose Mh hMh using hprev
      let Mp : ℝ := (2 / (G.deg i : ℝ)) * (∑ h : Fin N, if he : (h, i) ∈ G.E then
          Mh h he else 0) + (1 / (G.deg i : ℝ)) * ‖Matrix.kronIdCLM (E := X) Z‖ * max 0 Cx
      let p : ℕ → X := fun n ↦ (2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then
          z n h else 0) + (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z (x n) i
      have hp_le : ∀ n, ‖p n‖ ≤ Mp := fun n ↦ by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
            fun h _ ↦ ?_)) (by positivity)
          split_ifs with he; exacts [hMh h he n, by simp]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i).trans
            (((Matrix.kronIdCLM (E := X) Z).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((hCx _ (mem_range_self n)).trans (le_max_right _ _))
                (norm_nonneg _)))) (by positivity)
      rw [isBounded_iff_forall_norm_le]
      let ref : X := resolvent (A i) (γbar / G.deg i) 0
      refine ⟨Mp + ((Cγ + γbar) / γbar) * ‖ref‖ + ‖ref‖, ?_⟩; rintro _ ⟨n, rfl⟩
      dsimp only
      have hz_eq : z n i = resolvent (A i) (γ n / G.deg i) (p n) := by
        rw [hz n, graphDR_z_apply]; dsimp only [p]; simp only [hz n]
      have hJ1 : ‖resolvent (A i) (γ n / G.deg i) (p n) -
          resolvent (A i) (γ n / G.deg i) 0‖ ≤ ‖p n‖ := by
        simpa [dist_eq_norm, sub_zero] using ((hA i).lipschitzWith_one_resolvent
          (div_pos (hγ_pos n) hd_pos)).dist_le_mul (p n) 0
      have hJ2 : ‖resolvent (A i) (γ n / G.deg i) 0 - ref‖ ≤ ((Cγ + γbar) / γbar) * ‖ref‖ := by
        have hC := (hA i).norm_resolvent_sub_resolvent_le (div_pos hγbar hd_pos)
          (div_pos (hγ_pos n) hd_pos) 0
        rw [← norm_sub_rev, zero_sub, norm_neg, ← sub_div, abs_div, abs_of_pos hd_pos,
          div_div_div_cancel_right₀ hd_pos.ne'] at hC
        have hdiff_le : |γbar - γ n| ≤ Cγ + γbar := by
          have h2 := abs_sub γbar (γ n); rw [abs_of_pos hγbar] at h2
          linarith [Real.norm_eq_abs (γ n) ▸ hCγ (γ n) (mem_range_self n)]
        exact hC.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hdiff_le hγbar.le) (norm_nonneg _))
      calc ‖z n i‖ = ‖(z n i - ref) + ref‖ := by abel_nf
        _ ≤ ‖z n i - ref‖ + ‖ref‖ := norm_add_le _ _
        _ ≤ (‖resolvent (A i) (γ n / G.deg i) (p n) - resolvent (A i) (γ n / G.deg i) 0‖ +
              ‖resolvent (A i) (γ n / G.deg i) 0 - ref‖) + ‖ref‖ := by
            rw [hz_eq]
            linarith [norm_sub_le_norm_sub_add_norm_sub
              (resolvent (A i) (γ n / G.deg i) (p n))
              (resolvent (A i) (γ n / G.deg i) 0) ref]
        _ ≤ Mp + ((Cγ + γbar) / γbar) * ‖ref‖ + ‖ref‖ := by linarith [hp_le n, hJ1, hJ2]
  exact fun i ↦ hnat i.1 i.isLt

private lemma tendsto_sum_p_sub_z_zero {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {γ : ℕ → ℝ} {γbar : ℝ} (hγbar : 0 < γbar) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    (x : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) {z : ℕ → Fin N → X}
    (hZ_res : Tendsto (fun n ↦ Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i : Fin N, ((G.deg i : ℝ) / γ n) •
      (((2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then z n h else 0) +
        (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z (x n) i) - z n i)) atTop (𝓝 0) := by
  have hsum_deg : Tendsto (fun n ↦ ∑ i : Fin N,
      ((G.outDeg i : ℝ) - (G.inDeg i : ℝ)) • z n i) atTop (𝓝 0) := by
    refine tendsto_sum_smul_graphDR_z_zero hZ hZ_res ?_
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, G.sum_outDeg_eq_card,
      G.sum_inDeg_eq_card, sub_self]
  have hid : ∀ n, (∑ i : Fin N, ((G.deg i : ℝ) / γ n) •
        (((2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then z n h else 0) +
          (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z (x n) i) - z n i)) =
      (γ n)⁻¹ • ∑ i : Fin N, ((G.outDeg i : ℝ) - (G.inDeg i : ℝ)) • z n i := fun n ↦ by
    have hterm : ∀ i : Fin N, ((G.deg i : ℝ) / γ n) •
        (((2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then z n h else 0) +
          (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z (x n) i) - z n i) =
        (γ n)⁻¹ • ((2 : ℝ) • (∑ h : Fin N, if (h, i) ∈ G.E then z n h else 0) +
          Matrix.kronIdCLM Z (x n) i - (G.deg i : ℝ) • z n i) := fun i ↦ by
      have hd0 : (G.deg i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (G.deg_pos i)).ne'
      rw [smul_sub, smul_add, smul_smul, smul_smul, div_eq_mul_inv,
        show (G.deg i : ℝ) * (γ n)⁻¹ * (2 / (G.deg i : ℝ)) = (γ n)⁻¹ * 2 by field_simp [hd0],
        show (G.deg i : ℝ) * (γ n)⁻¹ * (1 / (G.deg i : ℝ)) = (γ n)⁻¹ by field_simp [hd0],
        mul_comm (G.deg i : ℝ) (γ n)⁻¹, ← smul_smul, ← smul_smul, ← smul_add, ← smul_sub]
    simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hZx : ∑ i : Fin N, Matrix.kronIdCLM Z (x n) i = 0 :=
      (hZ.mem_range_kronIdCLM_iff G.connectedSub _).mp ⟨x n, rfl⟩
    have hedge : ∑ i : Fin N, ∑ h : Fin N, (if (h, i) ∈ G.E then z n h else 0) =
        ∑ h : Fin N, (G.outDeg h : ℝ) • z n h := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, GraphDRSetting.outDeg_def,
        ← Nat.cast_smul_eq_nsmul ℝ]
      congr 2; refine Finset.card_bij (fun i _ ↦ (h, i)) (fun _ hi ↦ ?_)
        (fun _ _ _ _ heq ↦ congrArg Prod.snd heq) fun e he ↦ ?_
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩
      · have hm := Finset.mem_filter.mp he
        exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2 ▸ hm.1⟩,
          Prod.ext hm.2.symm rfl⟩
    rw [hZx, add_zero, ← Finset.smul_sum, hedge, Finset.smul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul, G.deg_def i, Nat.cast_add]; ring_nf
  simpa only [smul_zero] using ((hγ_lim.inv₀ hγbar.ne').smul hsum_deg).congr fun n ↦ (hid n).symm

/-- Shadow-sequence weak convergence for graph-based Douglas--Rachford sequences satisfying the
resolvent, residual, and weak iterate convergence relations. -/
theorem graphDR_shadow_convergence [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ : ℝ} (hθ : θ ≠ 0) {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγbar_pos : 0 < γbar) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    {x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : ℕ → Fin N → X}
    (hz : ∀ n : ℕ, z n = graphDR_z G Z A (γ n) (x n))
    (hw : ∀ n : ℕ, w n = x n - θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n)))
    {x_star : PiLp 2 fun _ : Fin (N - 1) ↦ X}
    (hx_star_fix : x_star ∈ Function.fixedPoints (graphDR_op G Z A θ γbar))
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)))
    (hres : Tendsto (fun n ↦ x n - w n) atTop (𝓝 0)) :
    ∃ z_star ∈ zeroSet (opSum Finset.univ A),
      (∀ i : Fin N, z_star = graphDR_z G Z A γbar x_star i) ∧
      (∀ i : Fin N,
        Tendsto (fun n ↦ toWeakSpace ℝ X (z n i)) atTop (𝓝 (toWeakSpace ℝ X z_star))) := by
  have hZ_res : Tendsto (fun n ↦ Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (z n))) atTop (𝓝 0) := by
    have hinv := hres.const_smul θ⁻¹; rw [smul_zero] at hinv
    exact hinv.congr fun n ↦ by
      rw [hw n, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hθ, one_smul]
  have hz_diff : ∀ i j : Fin N, Tendsto (fun n ↦ z n i - z n j) atTop (𝓝 0) := fun i j ↦ by
    let s : Fin N → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hs : ∑ k : Fin N, s k = 0 := by simp [s, Finset.sum_sub_distrib]
    exact (tendsto_sum_smul_graphDR_z_zero hZ hZ_res hs).congr fun n ↦ by
      simp [s, sub_smul, Finset.sum_sub_distrib]
  let p : ℕ → Fin N → X := fun n i ↦
    (2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then z n h else 0) +
      (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z (x n) i
  have hpz_eq : ∀ n i, z n i = resolvent (A i) (γ n / G.deg i) (p n i) := fun n i ↦ by
    rw [hz n, graphDR_z_apply]; dsimp only [p]; simp only [hz n]
  have hpz_sum := tendsto_sum_p_sub_z_zero hZ hγbar_pos hγ_lim x hZ_res
  have hz_bdd := isBounded_graphDR_z hA hγ_pos hγbar_pos hγ_lim
    hx_lim.isBounded_range_of_toWeakSpace hz
  have hN2 : 2 ≤ N := G.two_le
  let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt hN2⟩
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let toFinN : Fin (N - 1) → Fin N := fun j ↦ ⟨j.1, by omega⟩
  let H_block := WithLp 2 ((PiLp 2 fun _ : Fin (N - 1) ↦ X) × X)
  let S : H_block → Set H_block := opAdd (prodPairOp (prodOp fun j : Fin (N - 1) ↦
    opInv (A (toFinN j))) (A lastIdx)) (ofFun (graphDRBlockSkewCLM X N))
  have hS_max : IsMaximalMonotone S :=
    ((IsMaximalMonotone.prodOp fun j ↦ (hA (toFinN j)).opInv).prodPairOp
      (hA lastIdx)).add_continuousLinearMap (inner_graphDRBlockSkewCLM_nonneg N)
  let u : ℕ → Fin N → X := fun n i ↦ ((G.deg i : ℝ) / γ n) • (p n i - z n i)
  have hu_mem : ∀ n i, u n i ∈ A i (z n i) := fun n i ↦ by
    dsimp only [u]; rw [hpz_eq n i, ← inv_div (γ n) (G.deg i : ℝ)]
    exact (hA i).sub_resolvent_mem (div_pos (hγ_pos n) (Nat.cast_pos.mpr (G.deg_pos i))) (p n i)
  have hmem_S : ∀ n : ℕ, WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin (N - 1) ↦
        z n (toFinN j) - z n lastIdx), ∑ i : Fin N, u n i) ∈
      S (WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin (N - 1) ↦ u n (toFinN j)), z n lastIdx)) :=
    fun n ↦ by
      refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin (N - 1) ↦ z n (toFinN j)), u n lastIdx),
        ⟨fun j ↦ mem_opInv_iff.mpr (hu_mem n (toFinN j)), hu_mem n lastIdx⟩,
        graphDRBlockSkewCLM X N _, rfl, ?_⟩
      rw [← WithLp.toLp_add]; apply WithLp.ofLp_injective; apply Prod.ext
      · ext j; simp [graphDRBlockSkewCLM_apply, sub_eq_add_neg]
      · dsimp only [lastIdx, toFinN]
        simp [graphDRBlockSkewCLM_apply, sum_fin_eq_sum_init_add_last (by omega : 1 ≤ N),
          add_comm]
  let z_star : X := graphDR_z G Z A γbar x_star i₀
  have hcluster : ∀ {φ : ℕ → ℕ} {z_check : X}, Tendsto φ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (z (φ k) i₀)) atTop (𝓝 (toWeakSpace ℝ X z_check)) →
      z_check ∈ zeroSet (opSum Finset.univ A) ∧ z_check = z_star := by
    intro φ z_check hφ hz₀_sub
    have hz_sub : ∀ i : Fin N, Tendsto (fun k ↦ toWeakSpace ℝ X (z (φ k) i)) atTop
        (𝓝 (toWeakSpace ℝ X z_check)) := fun i ↦
      tendsto_toWeakSpace_add_strong_zero hz₀_sub ((hz_diff i i₀).comp hφ)
    let p_bar : Fin N → X := fun i ↦
      (2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then z_check else 0) +
        (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z x_star i
    have hp_sub : ∀ i : Fin N, Tendsto (fun k ↦ toWeakSpace ℝ X (p (φ k) i)) atTop
        (𝓝 (toWeakSpace ℝ X (p_bar i))) := fun i ↦ by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      have hsum_f : Tendsto (fun k ↦ f (∑ h : Fin N, if (h, i) ∈ G.E then z (φ k) h else 0))
          atTop (𝓝 (f (∑ h : Fin N, if (h, i) ∈ G.E then z_check else 0))) := by
        simp only [map_sum]; refine tendsto_finsetSum Finset.univ fun h _ ↦ ?_
        split_ifs with he
        · exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_sub h)) f
        · simp
      let proj_i : (PiLp 2 fun _ : Fin (N - 1) ↦ X) →L[ℝ] X :=
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ X)).toContinuousLinearMap).comp
          (Matrix.kronIdCLM Z)
      have hZx_f : Tendsto (fun k ↦ f (Matrix.kronIdCLM Z (x (φ k)) i)) atTop
          (𝓝 (f (Matrix.kronIdCLM Z x_star i))) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
          (hx_lim.comp hφ)) (f.comp proj_i)
      simpa only [p_bar, map_add, map_smul, smul_eq_mul] using
        ((hsum_f.const_mul (2 / (G.deg i : ℝ))).add
          (hZx_f.const_mul (1 / (G.deg i : ℝ)))).congr fun k ↦ by
            simp only [p, map_add, map_smul, smul_eq_mul]
    let u_bar : Fin N → X := fun i ↦ ((G.deg i : ℝ) / γbar) • (p_bar i - z_check)
    have hu_sub : ∀ i : Fin N, Tendsto (fun k ↦ toWeakSpace ℝ X (u (φ k) i)) atTop
        (𝓝 (toWeakSpace ℝ X (u_bar i))) := fun i ↦ by
      refine tendsto_toWeakSpace_smul_of_tendsto
        (tendsto_const_nhds.div (hγ_lim.comp hφ) hγbar_pos.ne') ?_
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      simpa only [map_sub] using
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hp_sub i)) f).sub
          ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_sub i)) f)
    have harg_weak : Tendsto (fun k ↦ toWeakSpace ℝ H_block (WithLp.toLp 2 (WithLp.toLp 2
          (fun j : Fin (N - 1) ↦ u (φ k) (toFinN j)), z (φ k) lastIdx))) atTop
        (𝓝 (toWeakSpace ℝ H_block (WithLp.toLp 2 (WithLp.toLp 2
          (fun j : Fin (N - 1) ↦ u_bar (toFinN j)), z_check)))) :=
      tendsto_toWeakSpace_prodLp
        (tendsto_toWeakSpace_piLp_iff.mpr fun j ↦ hu_sub (toFinN j)) (hz_sub lastIdx)
    have hrhs_strong : Tendsto (fun k ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin (N - 1) ↦
        z (φ k) (toFinN j) - z (φ k) lastIdx), ∑ i : Fin N, u (φ k) i)) atTop
        (𝓝 (0 : H_block)) := by
      refine tendsto_zero_prodLp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_) (hpz_sum.comp hφ)
      have hsq : Tendsto (fun k ↦ ∑ j : Fin (N - 1),
          ‖z (φ k) (toFinN j) - z (φ k) lastIdx‖ ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _ : Fin (N - 1), (0 : ℝ) from Finset.sum_const_zero.symm]
        refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
        simpa [norm_zero] using ((hz_diff (toFinN j) lastIdx).comp hφ).norm.pow 2
      simpa only [Function.comp_def, Real.sqrt_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun k ↦ by
          rw [PiLp.norm_eq_of_L2]; rfl
    rcases hS_max.mem_of_tendsto_toWeakSpace_of_tendsto harg_weak hrhs_strong
        (fun k ↦ hmem_S (φ k)) with ⟨y, ⟨hy1, hy2⟩, _, hS_fun, hyS⟩
    rw [mem_ofFun_iff] at hS_fun; subst hS_fun
    have hy_eq : y = -graphDRBlockSkewCLM X N (WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin (N - 1) ↦ u_bar (toFinN j)), z_check)) :=
      eq_neg_of_add_eq_zero_left hyS
    have hu_sum_zero : ∑ i : Fin N, u_bar i = 0 := by
      have hw_sum : Tendsto (fun k ↦ toWeakSpace ℝ X (∑ i : Fin N, u (φ k) i)) atTop
          (𝓝 (toWeakSpace ℝ X (∑ i : Fin N, u_bar i))) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f; simp only [map_sum]
        exact tendsto_finsetSum Finset.univ fun i _ ↦
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hu_sub i)) f
      have hs_sum : Tendsto (fun k ↦ toWeakSpace ℝ X (∑ i : Fin N, u (φ k) i)) atTop
          (𝓝 (toWeakSpace ℝ X 0)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
        simpa only [Function.comp_def, map_zero] using
          (f.continuous.tendsto 0).comp (hpz_sum.comp hφ)
      exact (toWeakSpace ℝ X).injective (tendsto_nhds_unique hw_sum hs_sum)
    have hmem_all : ∀ i : Fin N, u_bar i ∈ A i z_check := fun i ↦ by
      by_cases hi : i.1 < N - 1
      · have hj := hy1 ⟨i.1, hi⟩; rw [mem_opInv_iff] at hj
        have hc := congrArg (fun p : H_block ↦ p.fst ⟨i.1, hi⟩) hy_eq
        simp only [WithLp.neg_fst, graphDRBlockSkewCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd,
          PiLp.neg_apply, WithLp.ofLp_toLp, neg_neg] at hc
        have hj' : u_bar i ∈ A i ((WithLp.fst y).ofLp ⟨i.1, hi⟩) := by
          change _ ∈ A (toFinN ⟨i.1, hi⟩) _; exact hj
        rwa [hc] at hj'
      · have hc := congrArg (fun p : H_block ↦ p.snd) hy_eq
        simp only [WithLp.neg_snd, graphDRBlockSkewCLM_apply, WithLp.toLp_snd, WithLp.toLp_fst,
          WithLp.ofLp_toLp] at hc
        have hl : -∑ j : Fin (N - 1), u_bar (toFinN j) = u_bar lastIdx :=
          neg_eq_iff_add_eq_zero.mpr (by rwa [← sum_fin_eq_sum_init_add_last (by omega : 1 ≤ N)])
        have heq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; have := i.isLt; omega)
        change WithLp.snd y ∈ A lastIdx z_check at hy2
        rw [heq, ← hl, ← hc]; exact hy2
    refine ⟨mem_zeroSet_iff.mpr (mem_opSum_iff.mpr ⟨u_bar, fun i _ ↦ hmem_all i, hu_sum_zero⟩),
      ?_⟩
    have hno : ∀ h : Fin N, (h, i₀) ∉ G.E := fun h he ↦ Nat.not_lt_zero h.1 (G.acyclic _ he)
    have hz0 : z_star = resolvent (A i₀) (γbar / G.deg i₀) (p_bar i₀) := by
      dsimp only [z_star, p_bar]; rw [graphDR_z_apply]; congr 1; simp [hno]
    rw [hz0, (hA i₀).eq_resolvent_iff_mem (div_pos hγbar_pos (Nat.cast_pos.mpr (G.deg_pos i₀)))]
    simpa only [inv_div] using hmem_all i₀
  have hcomp : IsCompact (closure (toWeakSpace ℝ X '' Set.range fun n ↦ z n i₀)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (hz_bdd i₀)
  obtain ⟨z₀, φ₀, hφ₀, hz₀_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  obtain ⟨hz₀_zer, hz₀_eq⟩ := hcluster hφ₀.tendsto_atTop hz₀_lim
  obtain ⟨ζ, hζ⟩ := (mem_fixedPoints_graphDR_op_iff_const hZ A hθ γbar x_star).mp hx_star_fix
  have hz_i0_lim : Tendsto (fun n ↦ toWeakSpace ℝ X (z n i₀)) atTop
      (𝓝 (toWeakSpace ℝ X z_star)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z_check, τ, hτ, hsub⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      hcomp (u := fun k ↦ z (ν (σ k)) i₀) fun _ ↦ mem_range_self _
    have hEq := (hcluster ((hνσ.comp hτ).tendsto_atTop) hsub).2
    exact ⟨fun k ↦ σ (τ k), hEq ▸ hsub⟩
  exact ⟨z_star, hz₀_eq ▸ hz₀_zer, fun i ↦ by dsimp only [z_star]; rw [hζ i₀, hζ i],
    fun i ↦ tendsto_toWeakSpace_add_strong_zero hz_i0_lim (hz_diff i i₀)⟩

/-- Weak convergence of the variable-stepsize relocated fixed-point graph-based Douglas--Rachford
algorithm. -/
theorem graphDR_convergence [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    (hzer : (zeroSet (opSum Finset.univ A)).Nonempty) {Γ : Set ℝ} (hΓ_pos : Γ ⊆ Set.Ioi (0 : ℝ))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 2) {γ : ℕ → ℝ} {γbar : ℝ}
    (hγ_mem : ∀ n : ℕ, γ n ∈ Γ) (hγbar : γbar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    (hγ_sum : Summable (fun n : ℕ ↦ max 0 (γ (n + 1) - γ n)))
    {x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : ℕ → Fin N → X}
    (hseq : IsGraphDRSeq G Z A θ γ x w z) :
    ∃ x_star ∈ Function.fixedPoints (graphDR_op G Z A θ γbar),
      Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (w n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) ∧
      ∃ z_star ∈ zeroSet (opSum Finset.univ A),
        (∀ i : Fin N, z_star = graphDR_z G Z A γbar x_star i) ∧
        (∀ i : Fin N,
          Tendsto (fun n ↦ toWeakSpace ℝ X (z n i)) atTop (𝓝 (toWeakSpace ℝ X z_star))) := by
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ hΓ_pos (hγ_mem n)
  have hγbar_pos : 0 < γbar := hΓ_pos hγbar
  have hQ := isFixedPointRelocator_graphDRRelocator hZ hA ⟨γbar, hγbar⟩ hΓ_pos hθ.1.ne'
  have hFix : ∀ δ ∈ Γ, (Function.fixedPoints (graphDR_op G Z A θ δ)).Nonempty := fun δ hδ ↦
    nonempty_fixedPoints_graphDR_op hZ hA hθ.1.ne' (hΓ_pos hδ) hzer
  have havg : HasUniformAveraged Γ (graphDR_op G Z A θ) :=
    ⟨θ / 2, ⟨half_pos hθ.1, div_lt_one (by norm_num) |>.mpr hθ.2⟩,
      fun δ hδ ↦ isAveraged_graphDR_op hZ hA hθ (hΓ_pos hδ)⟩
  have hcont : IsJointlyContinuousOn Γ (graphDR_op G Z A θ) := by
    rw [isJointlyContinuousOn_iff]
    exact (isJointlyContinuousOn_iff.mp (isJointlyContinuousOn_graphDR_op G Z hA θ)).mono
      (Set.prod_mono Subset.rfl hΓ_pos)
  have hL_sum := summable_graphDR_lip_sub_one X G Z hγ_pos hγbar_pos hγ_lim hγ_sum
  have hx_eq := isGraphDRSeq_eq_relocatedIter hseq
  have hres : Tendsto (fun n ↦ x n - w n) atTop (𝓝 0) :=
    (relocatedIter_tendsto_residual_zero hQ hFix havg hγ_mem hL_sum (x 0)).congr fun n ↦ by
      rw [(hx_eq n).1, (hx_eq n).2]
  obtain ⟨x_star, hx_star_fix, hx_lim, hw_lim⟩ :=
    relocatedIter_exists_mem_tendsto_toWeakSpace hQ hFix havg hcont hγ_mem hγ_lim hγbar hL_sum (x 0)
  have hx_lim' : Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) :=
    hx_lim.congr fun n ↦ by rw [← (hx_eq n).1]
  have hw_lim' : Tendsto (fun n ↦ toWeakSpace ℝ _ (w n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) :=
    hw_lim.congr fun n ↦ by rw [← (hx_eq n).2]
  exact ⟨x_star, hx_star_fix, hx_lim', hw_lim',
    graphDR_shadow_convergence hZ hA hθ.1.ne' hγ_pos hγbar_pos hγ_lim
      (fun n ↦ (hseq n).1) (fun n ↦ (hseq n).2.1) hx_star_fix hx_lim' hres⟩

end Corollary51

end Papers.arxiv_2507_07428
