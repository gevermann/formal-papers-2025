module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.GraphAmenability
public import Papers.arxiv_2510_15546.PeriodicLattices
public import Papers.arxiv_2510_15546.Schur

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Graph Adjacency, Laplacians, and the Discrete Cheeger Equivalence

Bounded adjacency operator `A_G`, vertex Laplacian `Δ_0 = d I - A_G`, and signless Laplacian
`Q_G = d I + A_G` on `ℓ²(V, ℂ)` for any `d`-regular simple graph `G`, Rayleigh spectral
characterizations, and the discrete Cheeger equivalence `IsGraphAmenable G ↔ 0 ∈ spec(Δ_0)`
under standard Lean axioms (`0712_v26.tex`, Section `sharp`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2510_15546
open Finset SimpleGraph
open scoped ComplexConjugate ENNReal InnerProductSpace

section GraphOperators
/-- Adjacency indicator kernel `w(x, y) = 1` if `G.Adj x y` else `0` on a simple graph `G`. -/
noncomputable def graphAdjKernel {V : Type*} (G : SimpleGraph V) (x y : V) : ℝ :=
  @ite ℝ (G.Adj x y) (Classical.propDecidable _) 1 0

theorem graphAdjKernel_def {V : Type*} (G : SimpleGraph V) :
    graphAdjKernel G = fun x y ↦ @ite ℝ (G.Adj x y) (Classical.propDecidable _) 1 0 := by rfl

@[simp] theorem graphAdjKernel_of_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) : graphAdjKernel G x y = 1 := by simp [graphAdjKernel, h]

@[simp] theorem graphAdjKernel_of_not_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Adj x y) : graphAdjKernel G x y = 0 := by simp [graphAdjKernel, h]

theorem graphAdjKernel_symm {V : Type*} (G : SimpleGraph V) (x y : V) :
    graphAdjKernel G x y = graphAdjKernel G y x := by
  by_cases h : G.Adj x y
  · rw [graphAdjKernel_of_adj h, graphAdjKernel_of_adj h.symm]
  · rw [graphAdjKernel_of_not_adj h, graphAdjKernel_of_not_adj fun hyx ↦ h hyx.symm]

private lemma graphAdjKernel_nonneg {V : Type*} (G : SimpleGraph V) (x y : V) :
    0 ≤ graphAdjKernel G x y := by by_cases h : G.Adj x y <;> simp [h]

theorem summable_abs_graphAdjKernel {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hG : IsRegularOfDeg G d) (x : V) : Summable (fun y ↦ |graphAdjKernel G x y|) :=
  summable_of_ne_finset_zero (s := (hG x).choose) fun _ hy ↦ by
    rw [graphAdjKernel_of_not_adj fun h ↦ hy ((hG x).choose_spec.1 _ |>.mpr h), abs_zero]

theorem schurDegree_graphAdjKernel {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hG : IsRegularOfDeg G d) (x : V) : schurDegree (graphAdjKernel G) x = d := by
  rw [schurDegree_def, tsum_eq_sum (s := (hG x).choose) fun _ hy ↦ by
    rw [graphAdjKernel_of_not_adj fun h ↦ hy ((hG x).choose_spec.1 _ |>.mpr h), abs_zero],
    Finset.sum_congr rfl fun _ hy ↦ by
      rw [graphAdjKernel_of_adj ((hG x).choose_spec.1 _ |>.mp hy), abs_one],
    sum_const, (hG x).choose_spec.2, nsmul_eq_mul, mul_one]

theorem bddAbove_schurDegree_graphAdjKernel {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hG : IsRegularOfDeg G d) : BddAbove (Set.range (schurDegree (graphAdjKernel G))) :=
  ⟨(d : ℝ), by rintro _ ⟨x, rfl⟩; rw [schurDegree_graphAdjKernel G hG x]⟩

theorem schurDegreeSup_graphAdjKernel_le {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hG : IsRegularOfDeg G d) : schurDegreeSup (graphAdjKernel G) ≤ d :=
  schurDegreeSup_le_of_forall (Nat.cast_nonneg d)
    fun x ↦ (schurDegree_graphAdjKernel G hG x).le

/-- Bounded adjacency operator `(A_G u)(x) = ∑_{y ∼ x} u(y)` on `ℓ²(V, ℂ)`. -/
noncomputable def graphAdjacencyOp {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  schurOp (graphAdjKernel G) (graphAdjKernel_symm G)
    (summable_abs_graphAdjKernel G hG) (bddAbove_schurDegree_graphAdjKernel G hG)

theorem graphAdjacencyOp_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) :
    graphAdjacencyOp G d hG = schurOp (graphAdjKernel G) (graphAdjKernel_symm G)
      (summable_abs_graphAdjKernel G hG) (bddAbove_schurDegree_graphAdjKernel G hG) := by rfl

/-- Bounded vertex Laplacian `Δ_0 = d • I - A_G` on `ℓ²(V, ℂ)`. -/
noncomputable def graphVertexLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  (d : ℂ) • ContinuousLinearMap.id ℂ _ - graphAdjacencyOp G d hG

theorem graphVertexLaplacian_def {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : graphVertexLaplacian G d hG =
      (d : ℂ) • ContinuousLinearMap.id ℂ _ - graphAdjacencyOp G d hG := by rfl

/-- Bounded signless Laplacian `Q_G = d • I + A_G` on `ℓ²(V, ℂ)`. -/
noncomputable def graphSignlessLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  (d : ℂ) • ContinuousLinearMap.id ℂ _ + graphAdjacencyOp G d hG

theorem graphSignlessLaplacian_def {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : graphSignlessLaplacian G d hG =
      (d : ℂ) • ContinuousLinearMap.id ℂ _ + graphAdjacencyOp G d hG := by rfl

private lemma tsum_nb_ℂ {V : Type*} {G : SimpleGraph V} {x : V} {s : Finset V}
    (hs : ∀ y, y ∈ s ↔ G.Adj x y) (f : V → ℂ) : (∑' y : G.neighborSet x, f y) = ∑ y ∈ s, f y :=
  ((Set.equivOfEq (by ext y; simp [hs] : (s : Set V) = G.neighborSet x).symm).tsum_eq
    fun y : (s : Set V) ↦ f y).trans (Finset.tsum_subtype s f)

private lemma tsum_k_mul {V : Type*} {G : SimpleGraph V} {d : ℕ} (hG : IsRegularOfDeg G d)
    (x : V) (f : V → ℝ) : (∑' y : V, graphAdjKernel G x y * f y) = ∑ y ∈ (hG x).choose, f y := by
  rw [tsum_eq_sum (s := (hG x).choose) fun _ hy ↦ by
    rw [graphAdjKernel_of_not_adj fun h ↦ hy ((hG x).choose_spec.1 _ |>.mpr h), zero_mul]]
  exact Finset.sum_congr rfl fun _ hy ↦ by
    rw [graphAdjKernel_of_adj ((hG x).choose_spec.1 _ |>.mp hy), one_mul]

private lemma tsum_k_mul_ℂ {V : Type*} {G : SimpleGraph V} {d : ℕ} (hG : IsRegularOfDeg G d)
    (x : V) (f : V → ℂ) :
    (∑' y : V, (graphAdjKernel G x y : ℂ) * f y) = ∑ y ∈ (hG x).choose, f y := by
  rw [tsum_eq_sum (s := (hG x).choose) fun _ hy ↦ by
    rw [graphAdjKernel_of_not_adj fun h ↦ hy ((hG x).choose_spec.1 _ |>.mpr h),
      Complex.ofReal_zero, zero_mul]]
  exact Finset.sum_congr rfl fun _ hy ↦ by
    rw [graphAdjKernel_of_adj ((hG x).choose_spec.1 _ |>.mp hy), Complex.ofReal_one, one_mul]

theorem graphAdjacencyOp_apply_sum {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) {s : Finset V}
    (hs : ∀ y, y ∈ s ↔ G.Adj x y) : graphAdjacencyOp G d hG u x = ∑ y ∈ s, u y := by
  rw [graphAdjacencyOp_def, schurOp_apply, tsum_eq_sum (s := s) fun _ hy ↦ by
    rw [graphAdjKernel_of_not_adj fun h ↦ hy ((hs _).mpr h), Complex.ofReal_zero, zero_mul]]
  exact Finset.sum_congr rfl fun _ hy ↦ by
    rw [graphAdjKernel_of_adj ((hs _).mp hy), Complex.ofReal_one, one_mul]

theorem graphAdjacencyOp_apply_choose {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphAdjacencyOp G d hG u x = ∑ y ∈ (hG x).choose, u y :=
  graphAdjacencyOp_apply_sum G d hG u x (hG x).choose_spec.1

@[simp] theorem graphAdjacencyOp_apply {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphAdjacencyOp G d hG u x = ∑' y : G.neighborSet x, u y := by
  rw [graphAdjacencyOp_apply_choose, tsum_nb_ℂ (hG x).choose_spec.1 fun y ↦ u y]

@[simp] theorem graphVertexLaplacian_apply {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphVertexLaplacian G d hG u x = (d : ℂ) * u x - ∑' y : G.neighborSet x, u y := by
  rw [graphVertexLaplacian_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, graphAdjacencyOp_apply]

theorem graphVertexLaplacian_apply_choose {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphVertexLaplacian G d hG u x = (d : ℂ) * u x - ∑ y ∈ (hG x).choose, u y := by
  rw [graphVertexLaplacian_apply, ← graphAdjacencyOp_apply G d hG u x,
    graphAdjacencyOp_apply_choose]

@[simp] theorem graphSignlessLaplacian_apply {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphSignlessLaplacian G d hG u x = (d : ℂ) * u x + ∑' y : G.neighborSet x, u y := by
  rw [graphSignlessLaplacian_def, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, graphAdjacencyOp_apply]

theorem graphSignlessLaplacian_apply_choose {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    graphSignlessLaplacian G d hG u x = (d : ℂ) * u x + ∑ y ∈ (hG x).choose, u y := by
  rw [graphSignlessLaplacian_apply, ← graphAdjacencyOp_apply G d hG u x,
    graphAdjacencyOp_apply_choose]

/-- Self-adjointness of `graphAdjacencyOp`. -/
theorem isSelfAdjoint_graphAdjacencyOp {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : IsSelfAdjoint (graphAdjacencyOp G d hG) :=
  isSelfAdjoint_schurOp _ _ _ _

private lemma isSelfAdjoint_signedLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (s : ℝ) :
    IsSelfAdjoint ((d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      (s : ℂ) • graphAdjacencyOp G d hG) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_graphAdjacencyOp G d hG) u v
  change ⟪((d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      (s : ℂ) • graphAdjacencyOp G d hG) u, v⟫_ℂ =
    ⟪u, ((d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      (s : ℂ) • graphAdjacencyOp G d hG) v⟫_ℂ
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_natCast, Complex.conj_ofReal]
  rw [show ⟪graphAdjacencyOp G d hG u, v⟫_ℂ = ⟪u, graphAdjacencyOp G d hG v⟫_ℂ from hsym]

/-- Self-adjointness of `graphVertexLaplacian`. -/
theorem isSelfAdjoint_graphVertexLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : IsSelfAdjoint (graphVertexLaplacian G d hG) := by
  rw [show graphVertexLaplacian G d hG =
    (d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      ((-1 : ℝ) : ℂ) • graphAdjacencyOp G d hG by ext u x; simp [graphVertexLaplacian_def,
    sub_eq_add_neg]]
  exact isSelfAdjoint_signedLaplacian G d hG (-1)

/-- Self-adjointness of `graphSignlessLaplacian`. -/
theorem isSelfAdjoint_graphSignlessLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : IsSelfAdjoint (graphSignlessLaplacian G d hG) := by
  rw [show graphSignlessLaplacian G d hG =
    (d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      ((1 : ℝ) : ℂ) • graphAdjacencyOp G d hG by ext u x; simp [graphSignlessLaplacian_def]]
  exact isSelfAdjoint_signedLaplacian G d hG 1

/-- Operator norm bound `‖A_G‖ ≤ d`. -/
theorem opNorm_graphAdjacencyOp_le {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : ‖graphAdjacencyOp G d hG‖ ≤ d :=
  opNorm_schurOp_le_of_forall _ _ _ _ (Nat.cast_nonneg d)
    fun x ↦ (schurDegree_graphAdjKernel G hG x).le

private lemma opNorm_natCast_smul_id_le {V : Type*} (d : ℕ) :
    ‖(d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2)‖ ≤ d :=
  ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun u ↦ by
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_natCast]

/-- Operator norm bound `‖Δ_0‖ ≤ 2 * d`. -/
theorem opNorm_graphVertexLaplacian_le {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : ‖graphVertexLaplacian G d hG‖ ≤ 2 * d := by
  rw [graphVertexLaplacian_def]
  exact (norm_sub_le _ _).trans (add_le_add (opNorm_natCast_smul_id_le d)
    (opNorm_graphAdjacencyOp_le G d hG)) |>.trans_eq (by ring)

/-- Operator norm bound `‖Q_G‖ ≤ 2 * d`. -/
theorem opNorm_graphSignlessLaplacian_le {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : ‖graphSignlessLaplacian G d hG‖ ≤ 2 * d := by
  rw [graphSignlessLaplacian_def]
  exact (norm_add_le _ _).trans (add_le_add (opNorm_natCast_smul_id_le d)
    (opNorm_graphAdjacencyOp_le G d hG)) |>.trans_eq (by ring)

private lemma lp2_norm_sq {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : V, ‖u x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u

private lemma lp2_summable {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun x : V ↦ ‖u x‖ ^ 2) := by
  simpa using (lp.memℓp u).summable (p := (2 : ℝ≥0∞)) (by norm_num)

private lemma mk_lp2_fin {V : Type*} (f : V → ℂ) (s : Finset V) (hf : ∀ x ∉ s, f x = 0) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    summable_of_ne_finset_zero (s := s) fun x hx ↦ by simp [hf x hx]

private lemma tsum_prod_swap {V α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : V × V → α} (hf : Summable f) :
    (∑' x : V, ∑' y : V, f (y, x)) = ∑' x : V, ∑' y : V, f (x, y) := by
  have hs : Summable (fun p : V × V ↦ f (p.2, p.1)) := hf.prod_symm
  rw [← hs.tsum_prod' hs.prod_factor, ← hf.tsum_prod' hf.prod_factor]
  exact (Equiv.prodComm V V).tsum_eq f

private lemma summable_prod_k_sq {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun p : V × V ↦ graphAdjKernel G p.1 p.2 * ‖u p.1‖ ^ 2) := by
  have hr : ∀ x : V, (∑' y : V, graphAdjKernel G x y * ‖u x‖ ^ 2) = (d : ℝ) * ‖u x‖ ^ 2 :=
    fun x ↦ by
      rw [tsum_k_mul hG x (fun _ ↦ ‖u x‖ ^ 2), sum_const, (hG x).choose_spec.2, nsmul_eq_mul]
  exact (summable_prod_of_nonneg fun p ↦
    mul_nonneg (graphAdjKernel_nonneg G p.1 p.2) (sq_nonneg _)).mpr
      ⟨fun x ↦ summable_of_ne_finset_zero (s := (hG x).choose) fun _ hy ↦ by
        rw [graphAdjKernel_of_not_adj fun h ↦ hy ((hG x).choose_spec.1 _ |>.mpr h), zero_mul],
        by simp_rw [hr]; exact (lp2_summable u).mul_left _⟩

private lemma neighbor_tsum_identities {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    ((∑' x : V, (∑' y : G.neighborSet x, (‖u x‖ ^ 2 + ‖u y‖ ^ 2 : ℝ)) / 2) = (d : ℝ) * ‖u‖ ^ 2 ∧
      Summable (fun x : V ↦ (∑' y : G.neighborSet x, (‖u x‖ ^ 2 + ‖u y‖ ^ 2 : ℝ)) / 2)) ∧
      (∑' x : V, ∑' y : G.neighborSet x, starRingEnd ℂ (u x) * u y) =
        ⟪u, graphAdjacencyOp G d hG u⟫_ℂ ∧
      (∑' x : V, ∑' y : G.neighborSet x, starRingEnd ℂ (u y) * u x) =
        ⟪u, graphAdjacencyOp G d hG u⟫_ℂ ∧
      Summable (fun x : V ↦ ∑' y : G.neighborSet x, starRingEnd ℂ (u x) * u y) ∧
      Summable (fun x : V ↦ ∑' y : G.neighborSet x, starRingEnd ℂ (u y) * u x) := by
  have ha := summable_prod_k_sq hG u
  have hb : Summable (fun p : V × V ↦ graphAdjKernel G p.1 p.2 * ‖u p.2‖ ^ 2) :=
    ha.prod_symm.congr fun p ↦ by simp [graphAdjKernel_symm G p.1 p.2]
  have hc : Summable (fun p : V × V ↦
      (graphAdjKernel G p.1 p.2 : ℂ) * (starRingEnd ℂ (u p.1) * u p.2)) := by
    refine Summable.of_norm_bounded ((ha.add ha.prod_symm).div_const 2) fun p ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (graphAdjKernel_nonneg G p.1 p.2), Complex.norm_conj]
    calc graphAdjKernel G p.1 p.2 * (‖u p.1‖ * ‖u p.2‖)
        ≤ graphAdjKernel G p.1 p.2 * ((‖u p.1‖ ^ 2 + ‖u p.2‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u p.1‖ - ‖u p.2‖)])
            (graphAdjKernel_nonneg G p.1 p.2)
      _ = (graphAdjKernel G p.1 p.2 * ‖u p.1‖ ^ 2 +
            graphAdjKernel G p.2 p.1 * ‖u p.2‖ ^ 2) / 2 := by
          rw [graphAdjKernel_symm G p.1 p.2]; ring
  have hcsum : Summable (fun p : V × V ↦
      (graphAdjKernel G p.1 p.2 : ℂ) * (starRingEnd ℂ (u p.2) * u p.1)) :=
    hc.prod_symm.congr fun p ↦ by simp [graphAdjKernel_symm G p.1 p.2]
  have hrow : ∀ x : V, (∑' y : G.neighborSet x, (‖u x‖ ^ 2 + ‖u y‖ ^ 2 : ℝ)) / 2 =
      ((∑' y : V, graphAdjKernel G x y * ‖u x‖ ^ 2) +
        ∑' y : V, graphAdjKernel G x y * ‖u y‖ ^ 2) / 2 := fun x ↦ by
    rw [tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖u x‖ ^ 2 + ‖u y‖ ^ 2,
      tsum_k_mul hG x, tsum_k_mul hG x, ← Finset.sum_add_distrib]
  have hts_a : (∑' x : V, ∑' y : V, graphAdjKernel G x y * ‖u x‖ ^ 2) = (d : ℝ) * ‖u‖ ^ 2 := by
    have hr : ∀ x : V, (∑' y : V, graphAdjKernel G x y * ‖u x‖ ^ 2) = (d : ℝ) * ‖u x‖ ^ 2 :=
      fun x ↦ by
        rw [tsum_k_mul hG x (fun _ ↦ ‖u x‖ ^ 2), sum_const, (hG x).choose_spec.2, nsmul_eq_mul]
    simp_rw [hr, tsum_mul_left, lp2_norm_sq]
  have hts_b : (∑' x : V, ∑' y : V, graphAdjKernel G x y * ‖u y‖ ^ 2) = (d : ℝ) * ‖u‖ ^ 2 := by
    simpa [graphAdjKernel_symm] using (tsum_prod_swap ha).trans hts_a
  have hr1 : ∀ x : V, (∑' y : G.neighborSet x, starRingEnd ℂ (u x) * u y) =
      ∑' y : V, (graphAdjKernel G x y : ℂ) * (starRingEnd ℂ (u x) * u y) := fun x ↦ by
    rw [tsum_nb_ℂ (hG x).choose_spec.1 fun y ↦ starRingEnd ℂ (u x) * u y, tsum_k_mul_ℂ hG x]
  have hr2 : ∀ x : V, (∑' y : G.neighborSet x, starRingEnd ℂ (u y) * u x) =
      ∑' y : V, (graphAdjKernel G x y : ℂ) * (starRingEnd ℂ (u y) * u x) := fun x ↦ by
    rw [tsum_nb_ℂ (hG x).choose_spec.1 fun y ↦ starRingEnd ℂ (u y) * u x, tsum_k_mul_ℂ hG x]
  have hc1 : (∑' x : V, ∑' y : G.neighborSet x, starRingEnd ℂ (u x) * u y) =
      ⟪u, graphAdjacencyOp G d hG u⟫_ℂ := by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun x ↦ ?_
    rw [tsum_nb_ℂ (hG x).choose_spec.1 fun y ↦ starRingEnd ℂ (u x) * u y,
      RCLike.inner_apply, graphAdjacencyOp_apply_choose G d hG u x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨⟨by simp_rw [hrow]; rw [tsum_div_const, ha.prod.tsum_add hb.prod, hts_a, hts_b]; ring,
    by simp_rw [hrow]; exact (ha.prod.add hb.prod).div_const 2⟩, hc1, ?_,
    by simp_rw [hr1]; exact hc.prod, by simp_rw [hr2]; exact hcsum.prod⟩
  simp_rw [hr2]; rw [← hc1]; simp_rw [hr1]
  simpa [graphAdjKernel_symm] using tsum_prod_swap hc

/-- Summability of the signless Laplacian quadratic form summand for `u ∈ ℓ²(V, ℂ)`. -/
theorem IsRegularOfDeg.summable_signlessEnergy {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun x : V ↦ (∑' y : G.neighborSet x, ‖u x + u y‖ ^ 2) / 2) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two) (fun x ↦ ?_)
    ((neighbor_tsum_identities hG u).1.2.mul_left 2)
  rw [tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖u x + u y‖ ^ 2,
    tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖u x‖ ^ 2 + ‖u y‖ ^ 2,
    mul_div_assoc', Finset.mul_sum]
  gcongr with y _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  linarith [sq_nonneg ((u x).re - (u y).re), sq_nonneg ((u x).im - (u y).im)]

private lemma inner_signedLaplacian_eq_energy {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) (s : ℝ) (hs : s ^ 2 = 1) :
    ⟪u, ((d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
        (s : ℂ) • graphAdjacencyOp G d hG) u⟫_ℂ =
      ((∑' x : V, (∑' y : G.neighborSet x, ‖u x + (s : ℂ) * u y‖ ^ 2) / 2 : ℝ) : ℂ) := by
  obtain ⟨⟨hts_ab, hsum_ab⟩, hts_c1, hts_c2, hsum_c1, hsum_c2⟩ := neighbor_tsum_identities hG u
  let uf : V → ℂ := fun x ↦ u x
  have hpt : ∀ x : V, (((∑' y : G.neighborSet x, ‖uf x + (s : ℂ) * uf y‖ ^ 2) / 2 : ℝ) : ℂ) =
      (((∑' y : G.neighborSet x, (‖u x‖ ^ 2 + ‖u y‖ ^ 2 : ℝ)) / 2 : ℝ) : ℂ) +
        (s : ℂ) * (∑' y : G.neighborSet x, starRingEnd ℂ (u x) * u y) / 2 +
        (s : ℂ) * (∑' y : G.neighborSet x, starRingEnd ℂ (u y) * u x) / 2 := fun x ↦ by
    rw [tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖uf x + (s : ℂ) * uf y‖ ^ 2,
      tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖u x‖ ^ 2 + ‖u y‖ ^ 2,
      tsum_nb_ℂ (hG x).choose_spec.1 fun y ↦ starRingEnd ℂ (u x) * u y,
      tsum_nb_ℂ (hG x).choose_spec.1 fun y ↦ starRingEnd ℂ (u y) * u x]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum]
    have hsq : ∀ y : V, ((‖uf x + (s : ℂ) * uf y‖ ^ 2 : ℝ) : ℂ) =
        ((‖u x‖ ^ 2 + ‖u y‖ ^ 2 : ℝ) : ℂ) +
          (s : ℂ) * (starRingEnd ℂ (u x) * u y + starRingEnd ℂ (u y) * u x) := fun y ↦ by
      have h1 : ∀ c : ℂ, ((‖c‖ ^ 2 : ℝ) : ℂ) = c * starRingEnd ℂ c := fun c ↦ by
        rw [Complex.ofReal_pow, Complex.mul_conj']
      have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      rw [Complex.ofReal_add, h1, h1, h1, map_add, map_mul, Complex.conj_ofReal]
      dsimp only [uf]; linear_combination (starRingEnd ℂ (u y) * u y) * hsC
    rw [Finset.sum_congr rfl fun y _ ↦ hsq y, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib]; ring
  rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_tsum]
  change (d : ℂ) * (‖u‖ ^ 2 : ℂ) + (s : ℂ) * ⟪u, graphAdjacencyOp G d hG u⟫_ℂ =
    ∑' x : V, (((∑' y : G.neighborSet x, ‖uf x + (s : ℂ) * uf y‖ ^ 2) / 2 : ℝ) : ℂ)
  simp_rw [hpt]
  have h1 := Complex.summable_ofReal.mpr hsum_ab
  have h2 := (hsum_c1.mul_left (s : ℂ)).div_const 2
  have h3 := (hsum_c2.mul_left (s : ℂ)).div_const 2
  rw [(h1.add h2).tsum_add h3, h1.tsum_add h2, ← Complex.ofReal_tsum, hts_ab,
    tsum_div_const, tsum_div_const, tsum_mul_left, tsum_mul_left, hts_c1, hts_c2]
  push_cast; ring

/-- Quadratic-form identity `⟪u, Δ_0 u⟫_ℂ = graphDirichletEnergy G u`. -/
theorem inner_graphVertexLaplacian_eq_graphDirichletEnergy {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    ⟪u, graphVertexLaplacian G d hG u⟫_ℂ = (graphDirichletEnergy G u : ℂ) := by
  have hop : (d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      ((-1 : ℝ) : ℂ) • graphAdjacencyOp G d hG = graphVertexLaplacian G d hG := by
    ext v x; simp [graphVertexLaplacian_def, sub_eq_add_neg]
  have h := inner_signedLaplacian_eq_energy G d hG u (-1) (by norm_num)
  rw [hop] at h; simpa [graphDirichletEnergy_def, sub_eq_add_neg, neg_one_mul] using h

/-- Quadratic-form identity `⟪u, Q_G u⟫_ℂ = graphSignlessEnergy G u`. -/
theorem inner_graphSignlessLaplacian_eq_graphSignlessEnergy {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    ⟪u, graphSignlessLaplacian G d hG u⟫_ℂ = (graphSignlessEnergy G u : ℂ) := by
  have hop : (d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) 2) +
      ((1 : ℝ) : ℂ) • graphAdjacencyOp G d hG = graphSignlessLaplacian G d hG := by
    ext v x; simp [graphSignlessLaplacian_def]
  have h := inner_signedLaplacian_eq_energy G d hG u 1 (by norm_num)
  rw [hop] at h; simpa [graphSignlessEnergy_def] using h

private lemma isPositive_of_selfAdjoint_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hnn : ∀ u : H, 0 ≤ (⟪u, T u⟫_ℂ).re) : T.IsPositive :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨hsa, fun u ↦ by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa u u
    change 0 ≤ (⟪(T : H →ₗ[ℂ] H) u, u⟫_ℂ).re; rw [hsym]; exact hnn u⟩

/-- The bounded vertex Laplacian `Δ_0` is positive on `ℓ²(V, ℂ)`. -/
theorem isPositive_graphVertexLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : (graphVertexLaplacian G d hG).IsPositive :=
  isPositive_of_selfAdjoint_inner _ (isSelfAdjoint_graphVertexLaplacian G d hG) fun u ↦ by
    rw [inner_graphVertexLaplacian_eq_graphDirichletEnergy G d hG u, Complex.ofReal_re,
      graphDirichletEnergy_def]
    exact tsum_nonneg fun _ ↦ div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two

/-- The bounded signless Laplacian `Q_G` is positive on `ℓ²(V, ℂ)`. -/
theorem isPositive_graphSignlessLaplacian {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) : (graphSignlessLaplacian G d hG).IsPositive :=
  isPositive_of_selfAdjoint_inner _ (isSelfAdjoint_graphSignlessLaplacian G d hG) fun u ↦ by
    rw [inner_graphSignlessLaplacian_eq_graphSignlessEnergy G d hG u, Complex.ofReal_re,
      graphSignlessEnergy_def]
    exact tsum_nonneg fun _ ↦ div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two

private lemma norm_apply_sq_le_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : T.IsPositive)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ‖T‖ ≤ M) (u : H) : ‖T u‖ ^ 2 ≤ M * (⟪u, T u⟫_ℂ).re := by
  set v : H := T u
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.isSelfAdjoint
  have hnn : ∀ x : H, 0 ≤ (⟪T x, x⟫_ℂ).re := hT.re_inner_nonneg_left
  rw [← show ⟪T u, u⟫_ℂ = ⟪u, T u⟫_ℂ from hsym u u]
  by_cases hv : v = 0
  · simp [hv, mul_nonneg hM₀ (hnn u)]
  · have hquad : ∀ t : ℝ,
        0 ≤ (⟪T v, v⟫_ℂ).re * (t * t) + (2 * ‖v‖ ^ 2) * t + (⟪T u, u⟫_ℂ).re := fun t ↦ by
      have h0 := hnn (u + (t : ℂ) • v)
      have huv : ⟪T u, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪v, v⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hvu : ⟪T v, u⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) :=
        (show ⟪T v, u⟫_ℂ = ⟪v, T u⟫_ℂ from hsym v u) ▸ huv
      have hexp : ⟪T (u + (t : ℂ) • v), u + (t : ℂ) • v⟫_ℂ =
          ⟪T u, u⟫_ℂ + ((2 * t * ‖v‖ ^ 2 : ℝ) : ℂ) + ((t ^ 2 : ℝ) : ℂ) * ⟪T v, v⟫_ℂ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
          inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal, huv, hvu]
        push_cast; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0
      linarith
    have hdisc := discrim_le_zero hquad; rw [discrim] at hdisc
    have ha_le : (⟪T v, v⟫_ℂ).re ≤ M * ‖v‖ ^ 2 :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
        nlinarith [T.le_opNorm v, norm_nonneg v, mul_le_mul_of_nonneg_right hM (norm_nonneg v)]))
    exact le_of_mul_le_mul_right (by nlinarith [hnn u] : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤
      (M * (⟪T u, u⟫_ℂ).re) * ‖v‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- Coercivity-squaring bound `‖Δ_0 u‖² ≤ 2 d · graphDirichletEnergy G u`. -/
theorem norm_sq_graphVertexLaplacian_le {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖graphVertexLaplacian G d hG u‖ ^ 2 ≤ (2 * d : ℝ) * graphDirichletEnergy G u := by
  simpa only [inner_graphVertexLaplacian_eq_graphDirichletEnergy, Complex.ofReal_re] using
    norm_apply_sq_le_of_isPositive (graphVertexLaplacian G d hG)
      (isPositive_graphVertexLaplacian G d hG) (by positivity)
      (opNorm_graphVertexLaplacian_le G d hG) u

/-- Coercivity-squaring bound `‖Q_G u‖² ≤ 2 d · graphSignlessEnergy G u`. -/
theorem norm_sq_graphSignlessLaplacian_le {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖graphSignlessLaplacian G d hG u‖ ^ 2 ≤ (2 * d : ℝ) * graphSignlessEnergy G u := by
  simpa only [inner_graphSignlessLaplacian_eq_graphSignlessEnergy, Complex.ofReal_re] using
    norm_apply_sq_le_of_isPositive (graphSignlessLaplacian G d hG)
      (isPositive_graphSignlessLaplacian G d hG) (by positivity)
      (opNorm_graphSignlessLaplacian_le G d hG) u

end GraphOperators

section SpectralRayleigh

private lemma lp_two_nontrivial_iff_nonempty (V : Type*) :
    Nontrivial (lp (fun _ : V ↦ ℂ) 2) ↔ Nonempty V := by
  refine ⟨fun _ ↦ ?_, fun ⟨x₀⟩ ↦ ?_⟩
  · by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Subsingleton (lp (fun _ : V ↦ ℂ) 2) := ⟨fun _ _ ↦ by ext x; exact isEmptyElim x⟩
    exact false_of_nontrivial_of_subsingleton (lp (fun _ : V ↦ ℂ) 2)
  · classical exact ⟨⟨lp.single 2 x₀ (1 : ℂ), 0, fun h0 ↦ by
      simpa [lp.single_apply] using congrArg (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f x₀) h0⟩⟩

private lemma zero_mem_spectrum_iff_re_inner_lt_of_isPositive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : T.IsPositive) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ‖T‖ ≤ M) :
    (0 : ℂ) ∈ spectrum ℂ T ↔
      Nontrivial H ∧ ∀ ε > 0, ∃ u : H, ‖u‖ = 1 ∧ (⟪u, T u⟫_ℂ).re < ε := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT.isSelfAdjoint
  constructor
  · intro hspec; rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hspec
    refine ⟨?_, ?_⟩
    · by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hspec (isUnit_iff_exists.mpr ⟨T,
        ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
        ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩)
    · by_contra hnot; push Not at hnot; rcases hnot with ⟨ε, hε, hmin⟩
      refine hspec (ContinuousLinearMap.isUnit_of_coercive T hε fun z ↦ ?_)
      change ε * ‖z‖ ^ 2 ≤ (⟪T z, z⟫_ℂ).re
      by_cases hz : z = 0
      · subst hz; simp
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hu : ‖(((‖z‖⁻¹ : ℝ) : ℂ) • z)‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
            inv_mul_cancel₀ hpos.ne']
        have hle := hmin _ hu
        rw [show (⟪((‖z‖⁻¹ : ℝ) : ℂ) • z, T (((‖z‖⁻¹ : ℝ) : ℂ) • z)⟫_ℂ).re =
            ‖z‖⁻¹ ^ 2 * (⟪T z, z⟫_ℂ).re by
          rw [show ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ from hsym z z]
          simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring] at hle
        exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq (by field_simp [hpos.ne'])
  · rintro ⟨_, hray⟩
    rw [← (spectrum.isClosed T).closure_eq, Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨u, hu_norm, hu_en⟩ := hray (δ ^ 2 / (M + 1)) (by positivity)
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; linarith
    have hlt_sq : ‖(T - ((0 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2 < (δ * ‖u‖) ^ 2 := by
      rw [Complex.ofReal_zero, zero_smul, sub_zero, hu_norm, mul_one]
      calc ‖T u‖ ^ 2 ≤ M * (⟪u, T u⟫_ℂ).re := norm_apply_sq_le_of_isPositive T hT hM₀ hM u
        _ ≤ (M + 1) * (⟪u, T u⟫_ℂ).re :=
            mul_le_mul_of_nonneg_right (by linarith) (hT.re_inner_nonneg_right u)
        _ < (M + 1) * (δ ^ 2 / (M + 1)) := mul_lt_mul_of_pos_left hu_en (by positivity)
        _ = δ ^ 2 := by field_simp [(by positivity : M + 1 ≠ 0)]
    obtain ⟨μ, hμ_spec, hμ_dist⟩ := hT.isSelfAdjoint.exists_real_mem_spectrum_dist_lt hu_ne
      ((sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (norm_nonneg _))).mp hlt_sq)
    refine ⟨(μ : ℂ), hμ_spec, ?_⟩
    rw [Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa [sub_zero] using hμ_dist

private lemma not_isUnit_neg_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : (¬ IsUnit (-T)) ↔ ¬ IsUnit T := not_congr (IsUnit.neg_iff T)

/-- `0 ∈ spec(Δ_0)` iff `d ∈ spec(A_G)`. -/
theorem zero_mem_spectrum_graphVertexLaplacian_iff_deg_mem_adjacency {V : Type*}
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) ↔
      (d : ℂ) ∈ spectrum ℂ (graphAdjacencyOp G d hG) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, map_zero, zero_sub, not_isUnit_neg_clm,
    Algebra.algebraMap_eq_smul_one, graphVertexLaplacian_def]; rfl

/-- `2d ∈ spec(Δ_0)` iff `0 ∈ spec(Q_G)`. -/
theorem two_mul_deg_mem_spectrum_vertex_iff_zero_mem_signless {V : Type*}
    (G : SimpleGraph V) (d : ℕ) (hG : IsRegularOfDeg G d) :
    ((2 * d : ℝ) : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) ↔
      (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, map_zero, zero_sub, not_isUnit_neg_clm,
    Algebra.algebraMap_eq_smul_one, show ((2 * d : ℝ) : ℂ) • (1 : _ →L[ℂ] _) -
      graphVertexLaplacian G d hG = graphSignlessLaplacian G d hG by
    ext u x; simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, graphVertexLaplacian_apply,
      graphSignlessLaplacian_apply]; push_cast; ring]

/-- `0 ∈ spec(Q_G)` iff `-d ∈ spec(A_G)`. -/
theorem neg_deg_mem_spectrum_adjacency_iff {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) ↔
      (-(d : ℝ) : ℂ) ∈ spectrum ℂ (graphAdjacencyOp G d hG) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, map_zero, zero_sub, not_isUnit_neg_clm,
    Algebra.algebraMap_eq_smul_one, show (-(d : ℝ) : ℂ) • (1 : _ →L[ℂ] _) -
      graphAdjacencyOp G d hG = -graphSignlessLaplacian G d hG by
    ext u x; simp only [sub_apply, neg_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub,
      lp.coeFn_neg, lp.coeFn_smul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      graphAdjacencyOp_apply, graphSignlessLaplacian_apply]; push_cast; ring,
    not_isUnit_neg_clm]

/-- Rayleigh criterion for `0 ∈ spec(Δ_0)`. -/
theorem zero_mem_spectrum_graphVertexLaplacian_iff_rayleigh {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) ↔
      Nonempty V ∧ ∀ ε > 0, ∃ u : lp (fun _ : V ↦ ℂ) 2,
        ‖u‖ = 1 ∧ graphDirichletEnergy G u < ε := by
  rw [zero_mem_spectrum_iff_re_inner_lt_of_isPositive (graphVertexLaplacian G d hG)
    (isPositive_graphVertexLaplacian G d hG) (by positivity)
    (opNorm_graphVertexLaplacian_le G d hG), lp_two_nontrivial_iff_nonempty]
  simp_rw [inner_graphVertexLaplacian_eq_graphDirichletEnergy G d hG, Complex.ofReal_re]

/-- Rayleigh criterion for `0 ∈ spec(Q_G)`. -/
theorem zero_mem_spectrum_graphSignlessLaplacian_iff_rayleigh {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) ↔
      Nonempty V ∧ ∀ ε > 0, ∃ u : lp (fun _ : V ↦ ℂ) 2,
        ‖u‖ = 1 ∧ graphSignlessEnergy G u < ε := by
  rw [zero_mem_spectrum_iff_re_inner_lt_of_isPositive (graphSignlessLaplacian G d hG)
    (isPositive_graphSignlessLaplacian G d hG) (by positivity)
    (opNorm_graphSignlessLaplacian_le G d hG), lp_two_nontrivial_iff_nonempty]
  simp_rw [inner_graphSignlessLaplacian_eq_graphSignlessEnergy G d hG, Complex.ofReal_re]

/-- If `0 ∈ spec(Q_G)` then `0 ∈ spec(Δ_0)` (via `v x = ‖u x‖`). -/
theorem zero_mem_spectrum_vertex_of_signless {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (hG : IsRegularOfDeg G d) :
    (0 : ℂ) ∈ spectrum ℂ (graphSignlessLaplacian G d hG) →
      (0 : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) := by
  rw [zero_mem_spectrum_graphSignlessLaplacian_iff_rayleigh,
    zero_mem_spectrum_graphVertexLaplacian_iff_rayleigh]
  rintro ⟨hne, hray⟩; refine ⟨hne, fun ε hε ↦ ?_⟩
  obtain ⟨u, hu_norm, hu_en⟩ := hray ε hε
  have hv_mem : Memℓp (fun x : V ↦ (‖u x‖ : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] using lp2_summable u
  let v : lp (fun _ : V ↦ ℂ) 2 := ⟨fun x ↦ (‖u x‖ : ℂ), hv_mem⟩
  have hv_norm : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, lp2_norm_sq, show ∑' x : V, ‖v x‖ ^ 2 = ∑' x : V, ‖u x‖ ^ 2 from
      tsum_congr fun x ↦ by simp [v], ← lp2_norm_sq, hu_norm, one_pow])
  refine ⟨v, hv_norm, ((hG.summable_dirichletEnergy v).tsum_le_tsum (fun x ↦ ?_)
    (hG.summable_signlessEnergy u)).trans_lt hu_en⟩
  rw [tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖v x - v y‖ ^ 2,
    tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖u x + u y‖ ^ 2]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ pow_le_pow_left₀
    (norm_nonneg _) ?_ 2) zero_le_two
  rw [show v x - v y = ((‖u x‖ - ‖u y‖ : ℝ) : ℂ) by simp [v], Complex.norm_real,
    Real.norm_eq_abs, show u x + u y = u x - (-u y) by ring]
  simpa only [norm_neg] using abs_norm_sub_norm_le (u x) (-u y)

end SpectralRayleigh

section DiscreteCheeger

private lemma sum_fin_ite_le_lt_sub {m : ℕ} (s : Fin (m + 1) ↪o ℝ) (a b : Fin (m + 1)) :
    (∑ i : Fin m, if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then
        s i.succ - s i.castSucc else 0) = max (s b - s a) 0 := by
  let f : ℕ → ℝ := fun k ↦ if hk : k ≤ m then s ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hterm : ∀ i : Fin m, s i.succ - s i.castSucc = f ((i : ℕ) + 1) - f (i : ℕ) := fun i ↦ by
    simp only [f, Nat.succ_le_of_lt i.isLt, i.isLt.le, ↓reduceDIte]; rfl
  simp_rw [hterm, Fin.sum_univ_eq_sum_range
    (fun k ↦ if (a : ℕ) ≤ k ∧ k < (b : ℕ) then f (k + 1) - f k else 0) m]
  by_cases hab : (a : ℕ) < (b : ℕ)
  · rw [max_eq_left (sub_pos.mpr (s.strictMono hab)).le, ← Finset.sum_filter,
      show (Finset.range m).filter (fun k ↦ (a : ℕ) ≤ k ∧ k < (b : ℕ)) =
        Finset.Ico (a : ℕ) (b : ℕ) from by
        have hb := b.isLt; ext k; simp only [mem_filter, mem_range, mem_Ico]; omega]
    have hsp := Finset.sum_range_add_sum_Ico (fun k ↦ f (k + 1) - f k) hab.le
    simp only [Finset.sum_range_sub f, f, Nat.le_of_lt_succ a.isLt,
      Nat.le_of_lt_succ b.isLt, ↓reduceDIte] at hsp; linarith
  · rw [max_eq_right (sub_nonpos.mpr (s.monotone (Fin.le_def.mpr (not_lt.mp hab))))]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ by omega

private lemma exists_finset_boundary_lt_of_fin_support {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset V) (u₀ : V → ℂ) (hsupp : ∀ x, x ∉ S → u₀ x = 0)
    (hpos : 0 < ∑ x ∈ S, ‖u₀ x‖ ^ 2)
    (hen : (∑' x : V, (∑' y : G.neighborSet x, ‖u₀ x - u₀ y‖ ^ 2) / 2) <
      (δ ^ 2 / (2 * (d : ℝ))) * ∑ x ∈ S, ‖u₀ x‖ ^ 2) :
    ∃ Ω : Finset V, Ω.Nonempty ∧
      ((innerVertexBoundaryFinset G Ω).card : ℝ) < δ * (Ω.card : ℝ) := by
  classical
  let nb : V → Finset V := fun x ↦ (hG x).choose
  have hnb_mem : ∀ x y, y ∈ nb x ↔ G.Adj x y := fun x y ↦ (hG x).choose_spec.1 y
  have hnb_card : ∀ x, (nb x).card = d := fun x ↦ (hG x).choose_spec.2
  let f : V → ℝ := fun x ↦ ‖u₀ x‖; let g : V → ℝ := fun x ↦ (f x) ^ 2
  let T : Finset V := S ∪ S.biUnion nb
  have hST : S ⊆ T := Finset.subset_union_left
  have hnb_T : ∀ x ∈ S, ∀ y ∈ nb x, y ∈ T := fun x hx y hy ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sq_nonneg _
  have hg_supp : ∀ x, x ∉ S → g x = 0 := fun x hx ↦ by simp [g, f, hsupp x hx]
  have hadj_sym : ∀ F : V → V → ℝ, (∀ x y, g x = 0 → g y = 0 → F x y = 0) →
      ∑ x ∈ T, ∑ y ∈ nb x, F x y = ∑ x ∈ T, ∑ y ∈ nb x, F y x := by
    have hrew : ∀ F : V → V → ℝ, (∀ x y, g x = 0 → g y = 0 → F x y = 0) →
        ∑ x ∈ T, ∑ y ∈ nb x, F x y = ∑ x ∈ T, ∑ y ∈ T, (if G.Adj x y then F x y else 0) :=
      fun F hF0 ↦ Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_subset Finset.inter_subset_left (fun y hy hnot ↦ hF0 x y
          (hg_supp x fun h ↦ hnot (Finset.mem_inter.mpr ⟨hy, hnb_T x h y hy⟩))
          (hg_supp y fun h ↦ hnot (Finset.mem_inter.mpr ⟨hy, hST h⟩))), ← Finset.sum_filter]
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_inter, hnb_mem x y]; tauto
    intro F hF0
    rw [hrew F hF0, hrew (fun x y ↦ F y x) fun x y hx hy ↦ hF0 y x hy hx, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [G.adj_comm]
  have hE_sum : (∑' x : V, (∑' y : G.neighborSet x, ‖u₀ x - u₀ y‖ ^ 2) / 2) =
      (∑ x ∈ T, ∑ y ∈ nb x, ‖u₀ x - u₀ y‖ ^ 2) / 2 := by
    simp_rw [fun x : V ↦ tsum_neighborSet_eq_sum (hnb_mem x) fun y ↦ ‖u₀ x - u₀ y‖ ^ 2]
    rw [tsum_eq_sum (s := T) fun x hx ↦ by
      rw [Finset.sum_eq_zero fun y hy ↦ by
        simp [hsupp x fun h ↦ hx (hST h),
          hsupp y fun h ↦ hx (hnb_T y h x ((hnb_mem y x).mpr ((hnb_mem x y).mp hy).symm))],
        zero_div], ← Finset.sum_div]
  have hsum_g_T : ∑ x ∈ T, g x = ∑ x ∈ S, g x :=
    (Finset.sum_subset hST fun x _ hx ↦ hg_supp x hx).symm
  have hsum_nb_g : ∑ x ∈ T, ∑ y ∈ nb x, g y = (d : ℝ) * ∑ x ∈ S, g x := by
    rw [hadj_sym (fun _ y ↦ g y) fun _ _ _ hy ↦ hy]
    simp_rw [Finset.sum_const, hnb_card, nsmul_eq_mul, ← Finset.mul_sum, hsum_g_T]
  have hcs_sq : (∑ x ∈ T, ∑ y ∈ nb x, |g x - g y|) ^ 2 ≤ 8 * (d : ℝ) *
      (∑' x : V, (∑' y : G.neighborSet x, ‖u₀ x - u₀ y‖ ^ 2) / 2) * ∑ x ∈ S, g x := by
    have hR1 : ∑ p ∈ T.sigma nb, |f p.1 - f p.2| ^ 2 ≤
        2 * ∑' x : V, (∑' y : G.neighborSet x, ‖u₀ x - u₀ y‖ ^ 2) / 2 := by
      simp_rw [sq_abs]; rw [← Finset.sum_sigma' T nb fun x y ↦ (f x - f y) ^ 2, hE_sum,
        mul_div_cancel₀ _ two_ne_zero]
      exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        simpa [f, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_norm_sub_norm_le (u₀ x) (u₀ y)) 2
    have hR2 : ∑ p ∈ T.sigma nb, (f p.1 + f p.2) ^ 2 ≤ 4 * (d : ℝ) * ∑ x ∈ S, g x := by
      rw [← Finset.sum_sigma' T nb fun x y ↦ (f x + f y) ^ 2]
      refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
        show (f x + f y) ^ 2 ≤ 2 * g x + 2 * g y by
          simp only [g]; linarith [sq_nonneg (f x - f y)]).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_nb_g, Finset.sum_const, hnb_card,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_g_T]; ring
    rw [Finset.sum_sigma' T nb fun x y ↦ |g x - g y|, Finset.sum_congr rfl fun p _ ↦
      show |g p.1 - g p.2| = |f p.1 - f p.2| * (f p.1 + f p.2) by
        rw [show g p.1 - g p.2 = (f p.1 - f p.2) * (f p.1 + f p.2) by simp [g]; ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      ((mul_le_mul hR1 hR2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hmax_sym : ∑ x ∈ T, ∑ y ∈ nb x, max (g x - g y) 0 =
      (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ nb x, |g x - g y| := by
    have hswap := hadj_sym (fun x y ↦ max (g x - g y) 0) fun _ _ hx hy ↦ by simp [hx, hy]
    have hadd : ∑ x ∈ T, ∑ y ∈ nb x, (max (g x - g y) 0 + max (g y - g x) 0) =
        ∑ x ∈ T, ∑ y ∈ nb x, |g x - g y| := Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by
        rcases le_total (g x) (g y) with hxy | hxy
        · rw [max_eq_right (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy), zero_add,
            abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
        · rw [max_eq_left (sub_nonneg.mpr hxy), max_eq_right (sub_nonpos.mpr hxy), add_zero,
            abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h2 : 2 * ∑ x ∈ T, ∑ y ∈ nb x, max (g x - g y) 0 = ∑ x ∈ T, ∑ y ∈ nb x, |g x - g y| := by
      rw [two_mul]; nth_rw 2 [hswap]; simp_rw [← Finset.sum_add_distrib, hadd]
    linarith
  let vals : Finset ℝ := insert 0 (S.image g)
  have h0_vals : (0 : ℝ) ∈ vals := Finset.mem_insert_self 0 _
  have hg_vals : ∀ x : V, g x ∈ vals := fun x ↦ by
    by_cases hx : x ∈ S
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hx)
    · rw [hg_supp x hx]; exact h0_vals
  let m : ℕ := vals.card - 1
  have hm : vals.card = m + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨0, h0_vals⟩)).symm
  let s : Fin (m + 1) ↪o ℝ := vals.orderEmbOfFin hm
  have hs_inj : ∀ r ∈ vals, ∃ j : Fin (m + 1), s j = r := fun r hr ↦
    (Finset.range_orderEmbOfFin vals hm).symm.subset hr
  have hs0 : s 0 = 0 := by
    obtain ⟨j₀, hj₀⟩ := hs_inj 0 h0_vals
    have hge : 0 ≤ s 0 := by
      rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem vals hm 0) with h | h
      · exact h.ge
      · rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; exact hx ▸ hg_nn x
    linarith [s.monotone (Fin.zero_le j₀)]
  let w : Fin m → ℝ := fun i ↦ s i.succ - s i.castSucc
  have hw_pos : ∀ i : Fin m, 0 < w i := fun i ↦
    sub_pos.mpr (s.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _)))
  let Ω : Fin m → Finset V := fun i ↦ S.filter fun x ↦ s i.castSucc < g x
  have hΩ_ne : ∀ i : Fin m, (Ω i).Nonempty := fun i ↦ by
    have hlt : s i.castSucc < s i.succ := s.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
    have hpos_i : 0 < s i.succ := lt_of_le_of_lt (hs0 ▸ s.monotone (Fin.zero_le _)) hlt
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem vals hm i.succ) with h | h
    · linarith
    · rcases Finset.mem_image.mp h with ⟨x, hxS, hxg⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxg ▸ hlt⟩⟩
  have hvol : ∑ i : Fin m, w i * ((Ω i).card : ℝ) = ∑ x ∈ S, g x := by
    rw [Finset.sum_congr rfl fun i _ ↦ show w i * ((Ω i).card : ℝ) =
      ∑ x ∈ S, (if s i.castSucc < g x then w i else 0) by
        rw [← Finset.sum_filter]; change w i * ((Ω i).card : ℝ) = ∑ _x ∈ Ω i, w i
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm], Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨jx, hjx⟩ := hs_inj (g x) (hg_vals x)
    have hcond : ∀ i : Fin m, (s i.castSucc < g x) ↔
        ((0 : Fin (m + 1)) : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ) :=
      fun i ↦ by rw [← hjx, s.lt_iff_lt, Fin.lt_def]; simp
    rw [Finset.sum_congr rfl fun i _ ↦ if_congr (hcond i) rfl rfl,
      sum_fin_ite_le_lt_sub s 0 jx, hs0, hjx, sub_zero, max_eq_left (hg_nn x)]
  have hstep : ∀ i : Fin m, ((innerVertexBoundaryFinset G (Ω i)).card : ℝ) ≤
      ∑ x ∈ T, ∑ y ∈ nb x, (if g y ≤ s i.castSucc ∧ s i.castSucc < g x then (1 : ℝ) else 0) :=
    fun i ↦ by
      have hsubT : innerVertexBoundaryFinset G (Ω i) ⊆ T := fun x hx ↦
        hST (Finset.mem_filter.mp (mem_innerVertexBoundaryFinset.mp hx).1).1
      refine (show ((innerVertexBoundaryFinset G (Ω i)).card : ℝ) =
          ∑ _x ∈ innerVertexBoundaryFinset G (Ω i), (1 : ℝ) by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]).trans_le ((Finset.sum_le_sum fun x hx ↦ ?_
        ).trans (Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
      obtain ⟨hxΩ, y, hyΩ, hxy⟩ := mem_innerVertexBoundaryFinset.mp hx
      have hy_le : g y ≤ s i.castSucc := by
        by_cases hyS : y ∈ S
        · exact not_lt.mp fun hlt ↦ hyΩ (Finset.mem_filter.mpr ⟨hyS, hlt⟩)
        · rw [hg_supp y hyS, ← hs0]; exact s.monotone (Fin.zero_le _)
      exact (show (1 : ℝ) = if g y ≤ s i.castSucc ∧ s i.castSucc < g x then 1 else 0 by
        simp [hy_le, (Finset.mem_filter.mp hxΩ).2]).trans_le (Finset.single_le_sum
          (f := fun z ↦ if g z ≤ s i.castSucc ∧ s i.castSucc < g x then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) ((hnb_mem x y).mpr hxy))
  have hbdry : ∑ i : Fin m, w i * ((innerVertexBoundaryFinset G (Ω i)).card : ℝ) ≤
      ∑ x ∈ T, ∑ y ∈ nb x, max (g x - g y) 0 := by
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hstep i) (hw_pos i).le).trans_eq ?_
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
    obtain ⟨jx, hjx⟩ := hs_inj (g x) (hg_vals x)
    obtain ⟨jy, hjy⟩ := hs_inj (g y) (hg_vals y)
    have hcond : ∀ i : Fin m, (g y ≤ s i.castSucc ∧ s i.castSucc < g x) ↔
        ((jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ)) := fun i ↦ by
      rw [← hjx, ← hjy, s.le_iff_le, s.lt_iff_lt, Fin.le_def, Fin.lt_def]; rfl
    rw [Finset.sum_congr rfl fun i _ ↦ if_congr (hcond i) rfl rfl,
      sum_fin_ite_le_lt_sub s jy jx, hjx, hjy]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum_g_pos : 0 < ∑ x ∈ S, g x := hpos
  have hrhs_sq : ((1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ nb x, |g x - g y|) ^ 2 <
      (δ * ∑ x ∈ S, g x) ^ 2 := by
    calc ((1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ nb x, |g x - g y|) ^ 2
        = (1 / 4 : ℝ) * (∑ x ∈ T, ∑ y ∈ nb x, |g x - g y|) ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * (8 * (d : ℝ) *
            (∑' x : V, (∑' y : G.neighborSet x, ‖u₀ x - u₀ y‖ ^ 2) / 2) * ∑ x ∈ S, g x) := by
          gcongr
      _ = 2 * (d : ℝ) * (∑' x : V, (∑' y : G.neighborSet x, ‖u₀ x - u₀ y‖ ^ 2) / 2) *
            ∑ x ∈ S, g x := by ring
      _ < 2 * (d : ℝ) * ((δ ^ 2 / (2 * (d : ℝ))) * ∑ x ∈ S, g x) * ∑ x ∈ S, g x := by gcongr
      _ = (δ * ∑ x ∈ S, g x) ^ 2 := by field_simp [hd_pos.ne']
  have hstrict : ∑ i : Fin m, w i * ((innerVertexBoundaryFinset G (Ω i)).card : ℝ) <
      ∑ i : Fin m, w i * (δ * ((Ω i).card : ℝ)) := by
    calc ∑ i : Fin m, w i * ((innerVertexBoundaryFinset G (Ω i)).card : ℝ)
        ≤ (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ nb x, |g x - g y| := hmax_sym ▸ hbdry
      _ < δ * ∑ x ∈ S, g x := (sq_lt_sq₀ (by positivity) (by positivity)).mp hrhs_sq
      _ = ∑ i : Fin m, w i * (δ * ((Ω i).card : ℝ)) := by
          rw [← hvol, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  by_contra hnone; push Not at hnone
  linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (hnone (Ω i) (hΩ_ne i)) (hw_pos i).le]

private lemma cheeger_forward {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (hAmen : IsGraphAmenable G) :
    (0 : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) := by
  classical
  rw [zero_mem_spectrum_graphVertexLaplacian_iff_rayleigh]
  obtain ⟨Ω₀, hne₀, _⟩ := id hAmen; refine ⟨(hne₀ 0).nonempty, fun ε hε ↦ ?_⟩
  obtain ⟨Ω, hΩne, hΩlt⟩ := hAmen.exists_finset_lt (ε := ε / ((d : ℝ) + 1)) (by positivity)
  have hcard_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩne.card_pos
  let c : ℝ := (Real.sqrt (Ω.card : ℝ))⁻¹
  have hc_sq : c ^ 2 = (Ω.card : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hcard_pos.le]
  let u_fn : V → ℂ := fun x ↦ if x ∈ Ω then (c : ℂ) else 0
  let u : lp (fun _ : V ↦ ℂ) 2 := ⟨u_fn, mk_lp2_fin u_fn Ω fun x hx ↦ by simp [u_fn, hx]⟩
  have hu_norm : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, lp2_norm_sq, tsum_eq_sum (s := Ω) fun x hx ↦ by simp [u, u_fn, hx],
      Finset.sum_congr rfl fun x hx ↦ show ‖u x‖ ^ 2 = c ^ 2 by
        simp [u, u_fn, hx, Complex.norm_real, Real.norm_eq_abs, sq_abs],
      sum_const, nsmul_eq_mul, hc_sq, mul_inv_cancel₀ hcard_pos.ne'])
  let nb : V → Finset V := fun x ↦ (hG x).choose
  have hnb_mem : ∀ x y, y ∈ nb x ↔ G.Adj x y := fun x y ↦ (hG x).choose_spec.1 y
  have hnb_card : ∀ x, (nb x).card = d := fun x ↦ (hG x).choose_spec.2
  let B : Finset V := innerVertexBoundaryFinset G Ω
  have hrow_le : ∀ x : V, ∑ y ∈ nb x, ‖u x - u y‖ ^ 2 ≤
      (if x ∈ B then (d : ℝ) * c ^ 2 else 0) + ∑ z ∈ B, (if x ∈ nb z then c ^ 2 else 0) :=
    fun x ↦ by
      refine ((Finset.sum_le_sum fun y hy ↦ show ‖u x - u y‖ ^ 2 ≤
          (if x ∈ B then c ^ 2 else 0) + ∑ z ∈ B, (if z = y then c ^ 2 else 0) from ?_).trans_eq
          Finset.sum_add_distrib).trans_eq ?_
      · have hadj : G.Adj x y := (hnb_mem x y).mp hy
        by_cases hx : x ∈ Ω <;> by_cases hyΩ : y ∈ Ω
        · rw [show ‖u x - u y‖ ^ 2 = 0 by simp [u, u_fn, hx, hyΩ]]; positivity
        · have hxB : x ∈ B := mem_innerVertexBoundaryFinset.mpr ⟨hx, y, hyΩ, hadj⟩
          rw [show ‖u x - u y‖ ^ 2 = c ^ 2 by
            simp [u, u_fn, hx, hyΩ, Complex.norm_real, Real.norm_eq_abs, sq_abs],
            ite_eq_left_iff.mpr fun h ↦ absurd hxB h]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
        · have hyB : y ∈ B := mem_innerVertexBoundaryFinset.mpr ⟨hyΩ, x, hx, hadj.symm⟩
          rw [show ‖u x - u y‖ ^ 2 = c ^ 2 by
            simp [u, u_fn, hx, hyΩ, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
          exact le_add_of_nonneg_of_le (by positivity) (by
            rw [Finset.sum_ite_eq']
            exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ absurd hyB h).symm)
        · rw [show ‖u x - u y‖ ^ 2 = 0 by simp [u, u_fn, hx, hyΩ]]; positivity
      · congr 1
        · by_cases hxB : x ∈ B <;> simp [hxB, sum_const, hnb_card x, nsmul_eq_mul]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_ite_eq]; congr 1
          exact propext (by rw [hnb_mem z x, hnb_mem x z, G.adj_comm])
  have hsum1 : Summable (fun x : V ↦ if x ∈ B then (d : ℝ) * c ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := B) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hsum2 : Summable (fun x : V ↦ ∑ z ∈ B, (if x ∈ nb z then c ^ 2 else 0)) :=
    summable_sum fun z _ ↦
      summable_of_ne_finset_zero (s := nb z) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hts1 : (∑' x : V, if x ∈ B then (d : ℝ) * c ^ 2 else 0) =
      (B.card : ℝ) * (d : ℝ) * c ^ 2 := by
    rw [tsum_eq_sum (s := B) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hts2 : (∑' x : V, ∑ z ∈ B, (if x ∈ nb z then c ^ 2 else 0)) =
      (B.card : ℝ) * (d : ℝ) * c ^ 2 := by
    rw [Summable.tsum_finsetSum fun z _ ↦
      summable_of_ne_finset_zero (s := nb z) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      Finset.sum_congr rfl fun z _ ↦ show (∑' x : V, if x ∈ nb z then c ^ 2 else 0) =
        (d : ℝ) * c ^ 2 by
        rw [tsum_eq_sum (s := nb z) fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        simp [Finset.sum_const, hnb_card z, nsmul_eq_mul], sum_const, nsmul_eq_mul]; ring
  have hen_le : graphDirichletEnergy G u ≤ (d : ℝ) * (B.card : ℝ) / (Ω.card : ℝ) := by
    rw [graphDirichletEnergy_def]
    refine ((hG.summable_dirichletEnergy u).tsum_le_tsum (fun x ↦ by
      rw [tsum_neighborSet_eq_sum (hnb_mem x) fun y ↦ ‖u x - u y‖ ^ 2]
      exact div_le_div_of_nonneg_right (hrow_le x) zero_le_two)
      ((hsum1.add hsum2).div_const 2)).trans_eq ?_
    rw [tsum_div_const, hsum1.tsum_add hsum2, hts1, hts2, hc_sq]; ring
  refine ⟨u, hu_norm, hen_le.trans_lt ?_⟩
  calc (d : ℝ) * (B.card : ℝ) / (Ω.card : ℝ)
      ≤ (d : ℝ) * ((ε / ((d : ℝ) + 1)) * (Ω.card : ℝ)) / (Ω.card : ℝ) := by gcongr
    _ = ((d : ℝ) / ((d : ℝ) + 1)) * ε := by field_simp [hcard_pos.ne']
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := one_mul ε

private lemma graphDirichletEnergy_sub_le {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (u r : lp (fun _ : V ↦ ℂ) 2) :
    graphDirichletEnergy G (u - r) ≤
      2 * graphDirichletEnergy G u + 2 * graphDirichletEnergy G r := by
  rw [graphDirichletEnergy_def, graphDirichletEnergy_def, graphDirichletEnergy_def]
  have hpt : ∀ x : V, (∑' y : G.neighborSet x, ‖(u - r) x - (u - r) y‖ ^ 2) / 2 ≤
      2 * ((∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2) +
        2 * ((∑' y : G.neighborSet x, ‖r x - r y‖ ^ 2) / 2) := fun x ↦ by
    rw [tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖(u - r) x - (u - r) y‖ ^ 2,
      tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖u x - u y‖ ^ 2,
      tsum_neighborSet_eq_sum (hG x).choose_spec.1 fun y ↦ ‖r x - r y‖ ^ 2,
      mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) zero_le_two
    rw [show (u - r) x - (u - r) y = (u x - u y) - (r x - r y) by
      simp only [lp.coeFn_sub, Pi.sub_apply]; ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg ((u x).re - (u y).re + ((r x).re - (r y).re)),
      sq_nonneg ((u x).im - (u y).im + ((r x).im - (r y).im))]
  have hsu := (hG.summable_dirichletEnergy u).mul_left 2
  have hsr := (hG.summable_dirichletEnergy r).mul_left 2
  exact ((hG.summable_dirichletEnergy (u - r)).tsum_le_tsum hpt (hsu.add hsr)).trans_eq
    (by rw [hsu.tsum_add hsr, tsum_mul_left, tsum_mul_left])

private lemma cheeger_backward {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (hspec : (0 : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG)) :
    IsGraphAmenable G := by
  classical
  rcases (zero_mem_spectrum_graphVertexLaplacian_iff_rayleigh G d hG).mp hspec with ⟨⟨x₀⟩, hray⟩
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨fun _ ↦ {x₀}, fun _ ↦ Finset.singleton_nonempty x₀, ?_⟩
    have hbdry : innerVertexBoundaryFinset G ({x₀} : Finset V) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        obtain ⟨_, y, _, hadj⟩ := mem_innerVertexBoundaryFinset.mp hx
        have hm : y ∈ (hG x).choose := (hG x).choose_spec.1 y |>.mpr hadj
        rw [Finset.card_eq_zero.mp (hG x).choose_spec.2] at hm; exact Finset.notMem_empty y hm
    simp [hbdry]
  · have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
    have hex_lt : ∀ δ > 0, ∃ Ω : Finset V, Ω.Nonempty ∧
        ((innerVertexBoundaryFinset G Ω).card : ℝ) < δ * (Ω.card : ℝ) := fun δ hδ ↦ by
      let ε : ℝ := δ ^ 2 / (2 * (d : ℝ)); have hε : 0 < ε := by positivity
      obtain ⟨u, hu_norm, hu_en⟩ := hray (ε / 8) (by positivity)
      let η : ℝ := min (1 / 2) (ε / (16 * (d : ℝ) + 1))
      have hη : 0 < η := lt_min (by norm_num) (by positivity)
      have htend : Filter.Tendsto (fun s : Finset V ↦ ∑ x ∈ s, ‖u x‖ ^ 2)
          Filter.atTop (nhds 1) := by
        have h := (lp2_summable u).hasSum; rwa [← lp2_norm_sq, hu_norm, one_pow] at h
      obtain ⟨S, hS⟩ := (htend.eventually (Ioi_mem_nhds (sub_lt_self 1 hη))).exists
      let u₀_fn : V → ℂ := fun x ↦ if x ∈ S then u x else 0
      let u₀ : lp (fun _ : V ↦ ℂ) 2 := ⟨u₀_fn, mk_lp2_fin u₀_fn S fun x hx ↦ by simp [u₀_fn, hx]⟩
      let r : lp (fun _ : V ↦ ℂ) 2 := u - u₀
      have hr_norm_sq : ‖r‖ ^ 2 = 1 - ∑ x ∈ S, ‖u x‖ ^ 2 := by
        have hadd : ∑' x : V, ‖u x‖ ^ 2 = ∑' x : V, (‖u₀ x‖ ^ 2 + ‖r x‖ ^ 2) :=
          tsum_congr fun x ↦ by
            by_cases hx : x ∈ S
            · have hr0 : r x = 0 := by change u x - u₀_fn x = 0; simp [u₀_fn, hx]
              simp [u₀, u₀_fn, hx, hr0]
            · have hru : r x = u x := by change u x - u₀_fn x = u x; simp [u₀_fn, hx]
              simp [u₀, u₀_fn, hx, hru]
        have hu₀_sq : ‖u₀‖ ^ 2 = ∑ x ∈ S, ‖u x‖ ^ 2 := by
          rw [lp2_norm_sq, tsum_eq_sum (s := S) fun x hx ↦ by simp [u₀, u₀_fn, hx]]
          exact Finset.sum_congr rfl fun x hx ↦ by simp [u₀, u₀_fn, hx]
        rw [← lp2_norm_sq, hu_norm, one_pow, (lp2_summable u₀).tsum_add (lp2_summable r),
          ← lp2_norm_sq, ← lp2_norm_sq, hu₀_sq] at hadd; linarith
      have hr_en : graphDirichletEnergy G r ≤ 2 * (d : ℝ) * ‖r‖ ^ 2 := by
        rw [← Complex.ofReal_re (graphDirichletEnergy G r),
          ← inner_graphVertexLaplacian_eq_graphDirichletEnergy G d hG r]
        exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
          nlinarith [(graphVertexLaplacian G d hG).le_opNorm r, norm_nonneg r,
            mul_le_mul_of_nonneg_right (opNorm_graphVertexLaplacian_le G d hG) (norm_nonneg r)]))
      have hr_en_lt : 2 * graphDirichletEnergy G r < ε / 4 := by
        have hlt : ‖r‖ ^ 2 < η := by rw [hr_norm_sq]; linarith
        have hη2 : η ≤ ε / (16 * (d : ℝ) + 1) := min_le_right _ _
        calc 2 * graphDirichletEnergy G r ≤ 4 * (d : ℝ) * ‖r‖ ^ 2 := by linarith
          _ ≤ 4 * (d : ℝ) * (ε / (16 * (d : ℝ) + 1)) := by gcongr; exact hlt.le.trans hη2
          _ < ε / 4 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity : 0 < 16 * (d : ℝ) + 1)
                (by positivity)]; nlinarith
      have hη1 : η ≤ 1 / 2 := min_le_left _ _
      have hhalf : 1 / 2 < ∑ x ∈ S, ‖u x‖ ^ 2 := by linarith
      have hsum_eq : ∑ x ∈ S, ‖u₀_fn x‖ ^ 2 = ∑ x ∈ S, ‖u x‖ ^ 2 :=
        Finset.sum_congr rfl fun x hx ↦ by simp [u₀_fn, hx]
      have hu₀_en_lt : graphDirichletEnergy G u₀ < ε * ∑ x ∈ S, ‖u₀_fn x‖ ^ 2 := by
        rw [hsum_eq, show u₀ = u - r by ext x; simp [r]]
        calc graphDirichletEnergy G (u - r)
            ≤ 2 * graphDirichletEnergy G u + 2 * graphDirichletEnergy G r :=
              graphDirichletEnergy_sub_le hG u r
          _ < 2 * (ε / 8) + ε / 4 := add_lt_add (by linarith) hr_en_lt
          _ = ε * (1 / 2) := by ring
          _ < ε * ∑ x ∈ S, ‖u x‖ ^ 2 := mul_lt_mul_of_pos_left hhalf hε
      exact exists_finset_boundary_lt_of_fin_support hG hd1 hδ S u₀_fn
        (fun x hx ↦ by simp [u₀_fn, hx]) (by rw [hsum_eq]; linarith)
        (by simpa only [graphDirichletEnergy_def, u₀] using hu₀_en_lt)
    let Ω : ℕ → Finset V := fun R ↦ (hex_lt (1 / ((R : ℝ) + 1)) (by positivity)).choose
    have hΩ_ne : ∀ R, (Ω R).Nonempty :=
      fun R ↦ (hex_lt (1 / ((R : ℝ) + 1)) (by positivity)).choose_spec.1
    refine ⟨Ω, hΩ_ne, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity) fun R ↦ ?_⟩
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr (hΩ_ne R).card_pos)).mpr
      (hex_lt (1 / ((R : ℝ) + 1)) (by positivity)).choose_spec.2).le

/-- Discrete Cheeger equivalence: `G` is amenable iff `0 ∈ spec(Δ_0)`. -/
theorem isGraphAmenable_iff_zero_mem_spectrum_vertexLaplacian {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) :
    IsGraphAmenable G ↔ (0 : ℂ) ∈ spectrum ℂ (graphVertexLaplacian G d hG) :=
  ⟨cheeger_forward hG, cheeger_backward hG⟩

/-- Discrete Cheeger equivalence (adjacency form): `G` is amenable iff `d ∈ spec(A_G)`. -/
theorem isGraphAmenable_iff_deg_mem_spectrum_adjacency {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (hG : IsRegularOfDeg G d) :
    IsGraphAmenable G ↔ (d : ℂ) ∈ spectrum ℂ (graphAdjacencyOp G d hG) :=
  (isGraphAmenable_iff_zero_mem_spectrum_vertexLaplacian G d hG).trans
    (zero_mem_spectrum_graphVertexLaplacian_iff_deg_mem_adjacency G d hG)

/-- Intended-domain witness on `squareLatticeGraph`: `0 ∈ spec(Δ_0)`. -/
theorem zero_mem_spectrum_graphVertexLaplacian_squareLatticeGraph :
    (0 : ℂ) ∈ spectrum ℂ
      (graphVertexLaplacian squareLatticeGraph 4 isRegularOfDeg_squareLatticeGraph) :=
  (isGraphAmenable_iff_zero_mem_spectrum_vertexLaplacian squareLatticeGraph 4
    isRegularOfDeg_squareLatticeGraph).mp isGraphAmenable_squareLatticeGraph

/-- Intended-domain witness on `squareLatticeGraph`: `4 ∈ spec(A_G)`. -/
theorem four_mem_spectrum_graphAdjacencyOp_squareLatticeGraph :
    (4 : ℂ) ∈ spectrum ℂ
      (graphAdjacencyOp squareLatticeGraph 4 isRegularOfDeg_squareLatticeGraph) := by
  simpa using (isGraphAmenable_iff_deg_mem_spectrum_adjacency squareLatticeGraph 4
    isRegularOfDeg_squareLatticeGraph).mp isGraphAmenable_squareLatticeGraph

end DiscreteCheeger
end Papers.arxiv_2510_15546
