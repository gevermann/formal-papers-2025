module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2510_16278.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Column-Row Cones and Their Affine Dimension

Formalization of Section 6 (`\label{sec:cr-cones}`, up to `\label{ejem:crcone-362}`) of *On the
computation of Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278`) under standard
Lean axioms.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{sec:cr-cones}` & `\label{obse:cr-prop}` (1)–(3): `crConvexCone`, `convex_crCone`,
  `isClosed_crCone`, `convex_crPolytope`, `isCompact_crPolytope`, `isPolytope_crPolytope`,
  `transpose3LinearEquiv`, `extendTensor3`, `isFace_extendTensor3_crCone`,
  `crCone_eq_image_extendTensor3_of_mul_lt`.
* `\label{prop:primer-nivel}` & `\label{ecua:primer-nivel}`: `firstLevel_isAntiDiagConst`,
  `firstLevel_apply_eq_diagEntry`.
* `\label{prop:dim-crcone}` & `\label{ejem:crcone-362}`: `affineDim_crCone`,
  `exampleCone362Witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### Vanishing characterizations, convex cone structure, and polytopality -/

section ConeAndPolytopeStructure

/-- Entrywise characterization of column vanishing on `matCol X`. -/
theorem matrixColVanish_matCol_iff {p q r : ℕ} {R : Type*} [Zero R] {X : Tensor3 p q r R} :
    MatrixColVanish (matCol X) ↔
      ∀ (k : Fin r) (i : Fin p) (j : Fin q), p * (k.1 + 1) < i.1 + j.1 + 1 → X k i j = 0 := by
  rw [matrixColVanish_iff]; refine ⟨fun h k i j _ ↦ ?_, fun h u j _ ↦ ?_⟩
  · have : p * r = p * k.rev.1 + p * (k.1 + 1) := by
      rw [← Nat.mul_add, show k.rev.1 + (k.1 + 1) = r by simp [Fin.val_rev]]
    have := val_levelBlockIdx k i; have := i.isLt
    simpa [matCol_levelBlockIdx] using h (levelBlockIdx k i) j (by omega)
  · have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ absurd u.isLt (by simp [h0])
    have hr := Nat.div_lt_of_lt_mul u.isLt; have := Nat.div_add_mod u.1 p
    have := Nat.mul_le_mul_left p hr.le
    have : p * ((Fin.rev ⟨u.1 / p, hr⟩).1 + 1) = p * r - p * (u.1 / p) := by
      rw [show (Fin.rev ⟨u.1 / p, hr⟩).1 + 1 = r - u.1 / p by simp [Fin.val_rev]; omega,
        Nat.mul_sub_left_distrib]
    rw [matCol_apply]; exact h _ _ j (by dsimp only; omega)

/-- Entrywise characterization of row vanishing on `matRow X`. -/
theorem matrixRowVanish_matRow_iff {p q r : ℕ} {R : Type*} [Zero R] {X : Tensor3 p q r R} :
    MatrixRowVanish (matRow X) ↔
      ∀ (k : Fin r) (i : Fin p) (j : Fin q), q * (k.1 + 1) < i.1 + j.1 + 1 → X k i j = 0 := by
  rw [matrixRowVanish_iff_colVanish_transpose, transpose_matRow, matrixColVanish_matCol_iff]
  exact ⟨fun h k i j _ ↦ transpose3_apply X k j i ▸ h k j i (by omega),
    fun h k j i _ ↦ transpose3_apply X k j i ▸ h k i j (by omega)⟩

/-- Entrywise characterization of `SatisfiesVanishing X`. -/
theorem satisfiesVanishing_iff_entries {p q r : ℕ} {R : Type*} [Zero R] {X : Tensor3 p q r R} :
    SatisfiesVanishing X ↔
      (∀ (k : Fin r) (i : Fin p) (j : Fin q), p * (k.1 + 1) < i.1 + j.1 + 1 → X k i j = 0) ∧
      (∀ (k : Fin r) (i : Fin p) (j : Fin q), q * (k.1 + 1) < i.1 + j.1 + 1 → X k i j = 0) := by
  rw [satisfiesVanishing_iff, matrixColVanish_matCol_iff, matrixRowVanish_matRow_iff]

/-- The zero tensor belongs to `crCone p q r`. -/
theorem zero_mem_crCone (p q r : ℕ) : (0 : Tensor3 p q r ℝ) ∈ crCone p q r := by
  refine mem_crCone_iff.mpr ⟨fun _ _ _ ↦ le_rfl, satisfiesVanishing_iff_entries.mpr
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩, ?_, ?_⟩ <;> simp [satisfiesColIneq_iff,
      matrixColIneq_iff, matCol_apply, satisfiesRowIneq_iff, matrixRowIneq_iff, matRow_apply]

private lemma add_smul_colIneq {p q r : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {X Y : Tensor3 p q r ℝ} (hX : SatisfiesColIneq X) (hY : SatisfiesColIneq Y) :
    SatisfiesColIneq (a • X + b • Y) := by
  rw [satisfiesColIneq_iff, matrixColIneq_iff] at hX hY ⊢; intro j hj i h1 h2
  simpa [matCol_apply, Finset.sum_add_distrib, smul_eq_mul, ← Finset.mul_sum] using add_le_add
    (mul_le_mul_of_nonneg_left (hX j hj i h1 h2) ha)
    (mul_le_mul_of_nonneg_left (hY j hj i h1 h2) hb)

private lemma add_smul_mem_crCone {p q r : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {X Y : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) (hY : Y ∈ crCone p q r) :
    a • X + b • Y ∈ crCone p q r := by
  rcases mem_crCone_iff.mp hX with ⟨hX0, hXv, hXc, hXr⟩
  rcases mem_crCone_iff.mp hY with ⟨hY0, hYv, hYc, hYr⟩
  rw [satisfiesVanishing_iff_entries] at hXv hYv
  have htr : transpose3 (a • X + b • Y) = a • transpose3 X + b • transpose3 Y := by
    ext k j i; simp [transpose3_apply]
  refine mem_crCone_iff.mpr ⟨fun k i j ↦ add_nonneg (mul_nonneg ha (hX0 k i j))
    (mul_nonneg hb (hY0 k i j)), satisfiesVanishing_iff_entries.mpr
      ⟨fun k i j h ↦ by simp [hXv.1 k i j h, hYv.1 k i j h],
       fun k i j h ↦ by simp [hXv.2 k i j h, hYv.2 k i j h]⟩, add_smul_colIneq ha hb hXc hYc,
    satisfiesRowIneq_iff_colIneq_transpose3.mpr (htr ▸ add_smul_colIneq ha hb
      (satisfiesRowIneq_iff_colIneq_transpose3.mp hXr)
      (satisfiesRowIneq_iff_colIneq_transpose3.mp hYr))⟩

/-- `crCone p q r` is closed under addition and nonnegative scalar multiplication. -/
theorem add_mem_crCone {p q r : ℕ} {X Y : Tensor3 p q r ℝ}
    (hX : X ∈ crCone p q r) (hY : Y ∈ crCone p q r) : X + Y ∈ crCone p q r := by
  simpa using add_smul_mem_crCone zero_le_one zero_le_one hX hY

theorem smul_mem_crCone {p q r : ℕ} {c : ℝ} (hc : 0 ≤ c) {X : Tensor3 p q r ℝ}
    (hX : X ∈ crCone p q r) : c • X ∈ crCone p q r := by
  simpa using add_smul_mem_crCone hc le_rfl hX (zero_mem_crCone p q r)

/-- `crCone p q r` packaged as a `ConvexCone ℝ (Tensor3 p q r ℝ)`. -/
@[expose] def crConvexCone (p q r : ℕ) : ConvexCone ℝ (Tensor3 p q r ℝ) where
  carrier := crCone p q r; smul_mem' _ hc _ hx := smul_mem_crCone hc.le hx
  add_mem' _ hx _ hy := add_mem_crCone hx hy

theorem coe_crConvexCone (p q r : ℕ) :
    (crConvexCone p q r : Set (Tensor3 p q r ℝ)) = crCone p q r := rfl
@[simp, grind =] theorem mem_crConvexCone_iff {p q r : ℕ} {X : Tensor3 p q r ℝ} :
    X ∈ crConvexCone p q r ↔ X ∈ crCone p q r := Iff.rfl
theorem pointed_crConvexCone (p q r : ℕ) : (crConvexCone p q r).Pointed := zero_mem_crCone p q r
theorem salient_crConvexCone (p q r : ℕ) : (crConvexCone p q r).Salient := fun X hX hne hneg ↦ by
  rw [mem_crConvexCone_iff, mem_crCone_iff] at hX hneg; apply hne; ext k i j
  have := hX.1 k i j; have : 0 ≤ -X k i j := hneg.1 k i j; change X k i j = 0; linarith
/-- `crCone p q r` is a convex set in `Tensor3 p q r ℝ`. -/
theorem convex_crCone (p q r : ℕ) : Convex ℝ (crCone p q r) := (crConvexCone p q r).convex

private noncomputable def tensor3PiEquiv (p q r : ℕ) :
    Tensor3 p q r ℝ ≃ₗ[ℝ] (Fin r × Fin p × Fin q → ℝ) where
  toFun X x := X x.1 x.2.1 x.2.2; invFun v k := Matrix.of fun i j ↦ v (k, i, j)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma continuous_tensor3PiEquiv (p q r : ℕ) : Continuous (tensor3PiEquiv p q r) :=
  continuous_pi fun x ↦ Continuous.matrix_elem
    (continuous_apply (A := fun _ : Fin r ↦ Matrix (Fin p) (Fin q) ℝ) x.1) x.2.1 x.2.2

private lemma isPoly_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {v : E | ∀ i : ι, L i v ≤ c i} := by
  convert TauCeti.isConvexPolyhedron_setOf_forall fun i ↦
    { toAffineMap := ⟨fun v ↦ L i v - c i, L i, fun _ _ ↦ by simp [vadd_eq_add]; ring⟩
      cont := (L i).continuous_of_finiteDimensional.sub continuous_const } using 1; ext v; simp

private lemma isPoly_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {v : E | ∀ i : ι, L i v = c i} := by
  convert (isPoly_le L c).inter (isPoly_le (-L) (-c)) using 1
  ext v; simp [le_antisymm_iff, forall_and]

private lemma isPoly_pi_crCone (p q r : ℕ) :
    TauCeti.IsConvexPolyhedron ((tensor3PiEquiv p q r).symm ⁻¹' crCone p q r) := by
  let E := Fin r × Fin p × Fin q → ℝ; let e := tensor3PiEquiv p q r
  let P := {x : Fin r × Fin p × Fin q //
    p * (x.1.1 + 1) < x.2.1.1 + x.2.2.1 + 1 ∨ q * (x.1.1 + 1) < x.2.1.1 + x.2.2.1 + 1}
  let eSwap : E →ₗ[ℝ] (Fin r × Fin q × Fin p → ℝ) :=
    ⟨⟨fun v x ↦ v (x.1, x.2.2, x.2.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let colP (p' q' : ℕ) (u : Fin (p' * r)) (j : Fin q') : (Fin r × Fin p' × Fin q' → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (Fin.rev ⟨u.1 / p', Nat.div_lt_of_lt_mul u.isLt⟩,
      ⟨u.1 % p', Nat.mod_lt u.1 (Nat.pos_of_ne_zero fun hp ↦ absurd u.isLt (by simp [hp]))⟩, j)
  let piCol (p' q' : ℕ) (u : {u : Fin q' × Fin (p' * r) //
      u.1.1 + 1 < min (p' * r) q' ∧ 1 ≤ u.2.1 ∧ u.2.1 + u.1.1 < p' * r}) :=
    (∑ k ∈ Finset.univ.filter (fun k : Fin (p' * r) ↦ u.1.2.1 ≤ k.1 + 1 ∧
        k.1 + u.1.1.1 + 1 < p' * r),
      colP p' q' k ⟨u.1.1.1 + 1, lt_of_lt_of_le u.2.1 (Nat.min_le_right _ _)⟩) -
    ∑ k ∈ Finset.univ.filter (fun k : Fin (p' * r) ↦ u.1.2.1 ≤ k.1 ∧ k.1 + u.1.1.1 < p' * r),
      colP p' q' k ⟨u.1.1.1, Nat.lt_of_succ_lt (lt_of_lt_of_le u.2.1 (Nat.min_le_right _ _))⟩
  have hpi (p' q' : ℕ) (v : Fin r × Fin p' × Fin q' → ℝ) :
      SatisfiesColIneq ((tensor3PiEquiv p' q' r).symm v) ↔ ∀ u, piCol p' q' u v ≤ 0 := by
    rw [satisfiesColIneq_iff, matrixColIneq_iff]
    simp only [piCol, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, colP,
      LinearMap.proj_apply, sub_nonpos, matCol_apply]
    exact ⟨fun h u ↦ h u.1.1.1 u.2.1 u.1.2.1 u.2.2.1 u.2.2.2, fun h j hj i h1 h2 ↦
      h ⟨(⟨j, Nat.lt_of_succ_lt (lt_of_lt_of_le hj (Nat.min_le_right _ _))⟩, ⟨i, by omega⟩),
        hj, h1, h2⟩⟩
  have hC : TauCeti.IsConvexPolyhedron {v : E | SatisfiesColIneq (e.symm v)} := by
    convert isPoly_le (piCol p q) 0 using 1; ext v; exact hpi p q v
  have hR : TauCeti.IsConvexPolyhedron {v : E | SatisfiesRowIneq (e.symm v)} := by
    convert isPoly_le (fun u ↦ (piCol q p u).comp eSwap) 0 using 1; ext v
    have htr : transpose3 (e.symm v) = (tensor3PiEquiv q p r).symm (eSwap v) := by
      ext k j i; rw [transpose3_apply]; rfl
    simp only [Set.mem_ofPred_eq]; rw [satisfiesRowIneq_iff_colIneq_transpose3, htr, hpi q p]; simp
  convert (isPoly_le (fun x ↦ -(LinearMap.proj x : E →ₗ[ℝ] ℝ)) 0).inter
    ((isPoly_eq (fun x : P ↦ (LinearMap.proj x.1 : E →ₗ[ℝ] ℝ)) 0).inter (hC.inter hR)) using 1
  ext v; simp only [Set.mem_preimage, mem_crCone_iff, satisfiesVanishing_iff_entries,
    Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.neg_apply, LinearMap.proj_apply,
    Pi.zero_apply, neg_nonpos]
  exact ⟨fun ⟨hnn, ⟨hv1, hv2⟩, hc, hr⟩ ↦ ⟨fun x ↦ hnn x.1 x.2.1 x.2.2,
      fun x ↦ x.2.elim (hv1 _ _ _) (hv2 _ _ _), hc, hr⟩, fun ⟨hnn, hv, hc, hr⟩ ↦
    ⟨fun k i j ↦ hnn (k, i, j), ⟨fun k i j h ↦ hv ⟨_, Or.inl h⟩, fun k i j h ↦ hv ⟨_, Or.inr h⟩⟩,
      hc, hr⟩⟩

private lemma isPoly_pi_marginal {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) : TauCeti.IsConvexPolyhedron
      ((tensor3PiEquiv p q r).symm ⁻¹' marginalAffineSpaceOf rowSum colSum levSum) := by
  let L : Fin p ⊕ Fin q ⊕ Fin r → (Fin r × Fin p × Fin q → ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun i ↦ ∑ k, ∑ j, LinearMap.proj (k, i, j)) (Sum.elim
      (fun j ↦ ∑ k, ∑ i, LinearMap.proj (k, i, j)) (fun k ↦ ∑ i, ∑ j, LinearMap.proj (k, i, j)))
  convert isPoly_eq L (Sum.elim rowSum (Sum.elim colSum levSum)) using 1; ext v
  simp only [Set.mem_preimage, mem_marginalAffineSpaceOf_iff, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, L, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, funext_iff,
    rowMarginal_apply, colMarginal_apply, levelMarginal_apply]; rfl

private lemma isClosed_of_pi_isPoly {p q r : ℕ} {S : Set (Tensor3 p q r ℝ)}
    (h : TauCeti.IsConvexPolyhedron ((tensor3PiEquiv p q r).symm ⁻¹' S)) : IsClosed S :=
  (show S = tensor3PiEquiv p q r ⁻¹' ((tensor3PiEquiv p q r).symm ⁻¹' S) by ext; simp) ▸
    h.isClosed.preimage (continuous_tensor3PiEquiv p q r)

/-- `crCone p q r` is closed in `Tensor3 p q r ℝ`. -/
theorem isClosed_crCone (p q r : ℕ) : IsClosed (crCone p q r) :=
  isClosed_of_pi_isPoly (isPoly_pi_crCone p q r)

/-- `marginalAffineSpaceOf` is convex and closed. -/
theorem convex_marginalAffineSpaceOf {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) : Convex ℝ (marginalAffineSpaceOf rowSum colSum levSum) := by
  rw [show marginalAffineSpaceOf rowSum colSum levSum = (tensor3PiEquiv p q r).toLinearMap ⁻¹'
    ((tensor3PiEquiv p q r).symm ⁻¹' marginalAffineSpaceOf rowSum colSum levSum) by ext; simp]
  exact (isPoly_pi_marginal rowSum colSum levSum).convex.linear_preimage _

theorem isClosed_marginalAffineSpaceOf {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) : IsClosed (marginalAffineSpaceOf rowSum colSum levSum) :=
  isClosed_of_pi_isPoly (isPoly_pi_marginal rowSum colSum levSum)

/-- `crPolytope lam mu tau` is convex, closed, compact, and a `Convex.IsPolytope`. -/
theorem convex_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Convex ℝ (crPolytope lam mu tau) :=
  (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tau) ▸ (marginalAffineSpace_def _ _ _) ▸
    (convex_marginalAffineSpaceOf _ _ _).inter (convex_crCone _ _ _)

theorem isClosed_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    IsClosed (crPolytope lam mu tau) :=
  (crPolytope_eq_marginalAffineSpace_inter_crCone lam mu tau) ▸ (marginalAffineSpace_def _ _ _) ▸
    (isClosed_marginalAffineSpaceOf _ _ _).inter (isClosed_crCone _ _ _)

theorem isCompact_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    IsCompact (crPolytope lam mu tau) := by
  refine (isCompact_univ_pi fun _ ↦ (isCompact_Icc (a := (0 : ℝ)) (b := n)).matrix
    ).of_isClosed_subset (isClosed_crPolytope lam mu tau) fun X hX k _ i j ↦ ?_
  rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
    mem_marginalAffineSpace_iff, mem_crCone_iff] at hX
  have h0 := hX.2.1; have := Finset.single_le_sum (fun j' _ ↦ h0 k i j') (Finset.mem_univ j)
  have : ∑ j', X k i j' ≤ rowMarginal X i := by
    rw [rowMarginal_apply]
    exact Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ h0 k' i j')
      (Finset.mem_univ k)
  have : (partVec lam i : ℝ) ≤ n := by exact_mod_cast (Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq (sum_partVec lam)
  exact ⟨h0 k i j, by linarith [congrFun hX.1.1 i]⟩

theorem isPolytope_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Convex.IsPolytope (crPolytope lam mu tau) := by
  by_cases hne : (crPolytope lam mu tau).Nonempty
  · let e := tensor3PiEquiv lam.parts.card mu.parts.card r
    have hQp : TauCeti.IsConvexPolyhedron (e '' crPolytope lam mu tau) := by
      rw [show e '' crPolytope lam mu tau = e.symm ⁻¹' crPolytope lam mu tau from
        Set.ext fun v ↦ ⟨fun ⟨_, h, hv⟩ ↦ by subst hv; simpa using h,
          fun h ↦ ⟨_, h, e.apply_symm_apply _⟩⟩,
        crPolytope_eq_marginalAffineSpace_inter_crCone, marginalAffineSpace_def, Set.preimage_inter]
      exact (isPoly_pi_marginal _ _ _).inter (isPoly_pi_crCone _ _ _)
    have hP := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne.image e,
      (isCompact_crPolytope lam mu tau).image (continuous_tensor3PiEquiv _ _ _), hQp⟩).2
    rw [show crPolytope lam mu tau = e.symm.toLinearMap '' (e '' crPolytope lam mu tau) by
      ext; simp]; exact hP.image_linearMap e.symm.toLinearMap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Convex.isPolytope_empty

end ConeAndPolytopeStructure

/-! ### Transposition symmetry, first-level anti-diagonal structure, and face embeddings -/

section FirstLevelAndRemarks

private lemma affineDim_image_vadd_injective_linearMap {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (b : F) (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (S : Set E) :
    Convex.affineDim ((fun x ↦ b + f x) '' S) = Convex.affineDim S := by
  have hspan : vectorSpan ℝ ((fun x ↦ b + f x) '' S) = (vectorSpan ℝ S).map f := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext z
    simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
        ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by rw [map_sub, ← h]; abel⟩,
      fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
        ⟨b + f x, ⟨x, hx, rfl⟩, b + f y, ⟨y, hy, rfl⟩, by rw [← h, map_sub]; abel⟩⟩
  rw [Convex.affineDim_def, Convex.affineDim_def, hspan]
  exact (Submodule.equivMapOfInjective f hf (vectorSpan ℝ S)).finrank_eq.symm

private lemma affineDim_image_injective_linearMap {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (S : Set E) :
    Convex.affineDim (f '' S) = Convex.affineDim S := by
  simpa using affineDim_image_vadd_injective_linearMap 0 f hf S

private lemma div_mod_mul_add {a m n : ℕ} (hm : 0 < m) (hn : n < m) :
    (m * a + n) / m = a ∧ (m * a + n) % m = n :=
  ⟨by rw [Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr hn), Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn]⟩

/-- Levelwise transposition as an $R$-linear equivalence (`obse:cr-prop` (1)). -/
@[expose] def transpose3LinearEquiv (p q r : ℕ) (R : Type*) [Semiring R] :
    Tensor3 p q r R ≃ₗ[R] Tensor3 q p r R where
  toFun := transpose3; invFun := transpose3
  left_inv := transpose3_transpose3; right_inv := transpose3_transpose3
  map_add' _ _ := by ext; simp [transpose3_apply]
  map_smul' _ _ := by ext; simp [transpose3_apply]

@[simp, grind =] theorem transpose3LinearEquiv_apply {p q r : ℕ} {R : Type*} [Semiring R]
    (X : Tensor3 p q r R) : transpose3LinearEquiv p q r R X = transpose3 X := rfl
@[simp, grind =] theorem transpose3LinearEquiv_symm_apply {p q r : ℕ} {R : Type*} [Semiring R]
    (X : Tensor3 q p r R) : (transpose3LinearEquiv p q r R).symm X = transpose3 X := rfl

/-- `transpose3LinearEquiv` maps `crCone p q r` onto `crCone q p r` with equal affine dim. -/
theorem image_transpose3LinearEquiv_crCone (p q r : ℕ) :
    transpose3LinearEquiv p q r ℝ '' crCone p q r = crCone q p r := by
  ext Y; simp only [Set.mem_image, transpose3LinearEquiv_apply]
  exact ⟨fun ⟨X, hX, h⟩ ↦ h ▸ mem_crCone_transpose3_iff.mpr hX,
    fun hY ↦ ⟨transpose3 Y, mem_crCone_transpose3_iff.mpr hY, transpose3_transpose3 Y⟩⟩

theorem affineDim_crCone_swap (p q r : ℕ) :
    Convex.affineDim (crCone p q r) = Convex.affineDim (crCone q p r) := by
  rw [← image_transpose3LinearEquiv_crCone p q r]
  exact (affineDim_image_injective_linearMap _ (transpose3LinearEquiv p q r ℝ).injective _).symm

/-- Levelwise transposition exchanges `crPolytope lam mu tau` and `crPolytope mu lam tau`. -/
theorem mem_crPolytope_transpose3_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    transpose3 X ∈ crPolytope mu lam tau ↔ X ∈ crPolytope lam mu tau := by
  rw [crPolytope_eq_marginalAffineSpace_inter_crCone,
    crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_marginalAffineSpace_iff, mem_marginalAffineSpace_iff, mem_crCone_transpose3_iff,
    rowMarginal_transpose3, colMarginal_transpose3, levelMarginal_transpose3]; tauto

theorem image_transpose3LinearEquiv_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) :
    transpose3LinearEquiv lam.parts.card mu.parts.card r ℝ '' crPolytope lam mu tau =
      crPolytope mu lam tau := by
  ext Y; simp only [Set.mem_image, transpose3LinearEquiv_apply]
  exact ⟨fun ⟨X, hX, h⟩ ↦ h ▸ mem_crPolytope_transpose3_iff.mpr hX,
    fun hY ↦ ⟨transpose3 Y, mem_crPolytope_transpose3_iff.mpr hY, transpose3_transpose3 Y⟩⟩

private lemma mul_pred_add_self {m r : ℕ} (hr : 0 < r) : m * (r - 1) + m = m * r := by
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]

private lemma sum_filter_blockZero {m r : ℕ} (hr : 0 < r) {lo hi : ℕ} (hhi : hi ≤ m)
    (g : Fin (m * r) → ℝ) (f : ℕ → ℝ) (hg : ∀ a : Fin m, g (levelBlockIdx ⟨0, hr⟩ a) = f a.1) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin (m * r) ↦
        m * (r - 1) + lo ≤ u.1 ∧ u.1 < m * (r - 1) + hi), g u) = ∑ a ∈ Finset.Ico lo hi, f a := by
  have := mul_pred_add_self (m := m) hr
  have hr0 : (⟨0, hr⟩ : Fin r).rev.1 = r - 1 := by simp [Fin.val_rev]
  refine Finset.sum_bij (fun u _ ↦ (u.1 - m * (r - 1) : ℕ))
    (fun _ hu ↦ Finset.mem_Ico.mpr (by simp only [Finset.mem_filter] at hu; omega))
    (fun _ hu₁ _ hu₂ h ↦ Fin.ext (by simp only [Finset.mem_filter] at hu₁ hu₂; omega))
    (fun a ha ↦ ⟨levelBlockIdx ⟨0, hr⟩ ⟨a, by have := Finset.mem_Ico.mp ha; omega⟩,
      by have := Finset.mem_Ico.mp ha
         simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_levelBlockIdx, hr0]; omega,
      by simp [val_levelBlockIdx]⟩)
    (fun u hu ↦ by simp only [Finset.mem_filter] at hu; conv_lhs => rw [show u =
      levelBlockIdx ⟨0, hr⟩ ⟨u.1 - m * (r - 1), by omega⟩ from
        Fin.ext (by simp [val_levelBlockIdx]; omega), hg])

/-- **First-level anti-diagonal constancy (`prop:primer-nivel`)**: for $p \le q$ and $r > 0$,
the first level matrix $X^{(1)}$ of any $X \in \mathrm{CR}(p, q; r)$ satisfies
`IsAntiDiagConstMatrix (X ⟨0, hr⟩)`. -/
theorem firstLevel_isAntiDiagConst_of_le {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) : IsAntiDiagConstMatrix (X ⟨0, hr⟩) := by
  rcases mem_crCone_iff.mp hX with ⟨_, hXv, hXc, hXr⟩
  simp only [satisfiesVanishing_iff_entries, satisfiesColIneq_iff, matrixColIneq_iff,
    satisfiesRowIneq_iff, matrixRowIneq_iff] at hXv hXc hXr
  let E (i j : ℕ) : ℝ := if h : i < p ∧ j < q then X ⟨0, hr⟩ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hpr := mul_pred_add_self (m := p) hr; have hqr := mul_pred_add_self (m := q) hr
  have hcol j a (hj : j + 1 < p) (ha1 : 1 ≤ a) (ha2 : a + j < p) :
      ∑ k ∈ Finset.Ico (a - 1) (p - 1 - j), E k (j + 1) ≤ ∑ k ∈ Finset.Ico a (p - j), E k j := by
    rw [← sum_filter_blockZero hr (lo := a - 1) (by omega : p - 1 - j ≤ p)
        (matCol X · ⟨j + 1, by omega⟩) (E · (j + 1))
        (fun u ↦ by simp [matCol_levelBlockIdx, E, u.isLt, (by omega : j + 1 < q)]),
      ← sum_filter_blockZero hr (lo := a) (by omega : p - j ≤ p) (matCol X · ⟨j, by omega⟩)
        (E · j) (fun u ↦ by simp [matCol_levelBlockIdx, E, u.isLt, (by omega : j < q)])]
    convert hXc j (lt_min (by have := Nat.le_mul_of_pos_right p hr; omega) (by omega))
      (p * (r - 1) + a) (by omega) (by omega) using 2 <;>
      exact Finset.filter_congr fun _ _ ↦ by omega
  have hrow i b (hi : i + 1 < p) (hb1 : 1 ≤ b) (hb2 : b + i < p) :
      ∑ l ∈ Finset.Ico (b - 1) (p - 1 - i), E (i + 1) l ≤ ∑ l ∈ Finset.Ico b (p - i), E i l := by
    have hs i₀ lo len lim (hi₀ : i₀ < p) (hlen : len ≤ p) (hlim : len + lim ≤ q)
        (hp_le : p ≤ i₀ + len) : (∑ l ∈ Finset.univ.filter (fun l : Fin (q * r) ↦
          q * (r - 1) + lo ≤ l.1 ∧ l.1 + lim < q * r), matRow X ⟨i₀, hi₀⟩ l) =
            ∑ l ∈ Finset.Ico lo len, E i₀ l := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun l : Fin (q * r) ↦
            q * (r - 1) + lo ≤ l.1 ∧ l.1 < q * (r - 1) + len)
          (fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega)
          (fun l hl hlT ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hlT
            rw [show l = levelBlockIdx ⟨0, hr⟩ ⟨l.1 - q * (r - 1), by omega⟩ from
              Fin.ext (by simp [val_levelBlockIdx]; omega), matRow_levelBlockIdx]
            exact hXv.1 ⟨0, hr⟩ ⟨i₀, hi₀⟩ ⟨l.1 - q * (r - 1), by omega⟩ (by dsimp; omega))]
      exact sum_filter_blockZero hr (hlen.trans hpq) (matRow X ⟨i₀, hi₀⟩) (E i₀)
        (fun v ↦ by simp [matRow_levelBlockIdx, E, hi₀, v.isLt])
    rw [← hs (i + 1) (b - 1) (p - 1 - i) (i + 1) hi (by omega) (by omega) (by omega),
      ← hs i b (p - i) i (by omega) (by omega) (by omega) (by omega)]
    convert hXr i (lt_min hi (by have := Nat.le_mul_of_pos_right q hr; omega))
      (q * (r - 1) + b) (by omega) (by omega) using 2; exact Finset.filter_congr fun _ _ ↦ by omega
  have hdiag : ∀ m d : ℕ, d < p → p - 1 - d = m → ∀ i j, i + j = d → E i j = E 0 d := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro d hd _ i j hij
      have hswap a b (h1 : d < a + b + 1) (h2 : a + b + 1 < p) : E a (b + 1) = E (a + 1) b :=
        (ih (p - 1 - (a + b + 1)) (by omega) (a + b + 1) h2 rfl a (b + 1) rfl).trans
          (ih (p - 1 - (a + b + 1)) (by omega) (a + b + 1) h2 rfl (a + 1) b (by omega)).symm
      have hstep : ∀ s t : ℕ, t ≤ d → s = d - t → E (d - t) t = E 0 d := by
        intro s; induction s with
        | zero => intro t ht _; rw [show t = d by omega, Nat.sub_self]
        | succ s ihs =>
          intro t ht _; have h1 := hcol t (d - t) (by omega) (by omega) (by omega)
          have h2 := hrow (d - t - 1) (t + 1) (by omega) (by omega) (by omega)
          have hsc : ∑ k ∈ Finset.Ico (d - t) (p - 1 - t), E k (t + 1) =
              ∑ k ∈ Finset.Ico (d - t + 1) (p - t), E k t := by
            rw [show p - t = p - 1 - t + 1 by omega, ← Finset.sum_Ico_add (E · t) (d - t) _ 1]
            exact Finset.sum_congr rfl fun k hk ↦ by
              have := Finset.mem_Ico.mp hk; rw [add_comm 1 k]; exact hswap k t (by omega) (by omega)
          have hsr : ∑ l ∈ Finset.Ico (t + 1) (p - 1 - (d - t - 1)), E (d - t) l =
              ∑ l ∈ Finset.Ico (t + 2) (p - (d - t - 1)), E (d - t - 1) l := by
            rw [show t + 2 = t + 1 + 1 by omega,
              show p - (d - t - 1) = p - 1 - (d - t - 1) + 1 by omega,
              ← Finset.sum_Ico_add (E (d - t - 1)) (t + 1) _ 1]
            exact Finset.sum_congr rfl fun l hl ↦ by
              have := Finset.mem_Ico.mp hl
              rw [show d - t = d - t - 1 + 1 by omega, add_comm 1 l]
              exact (hswap _ l (by omega) (by omega)).symm
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : d - t - 1 < p - 1 - t),
            Finset.sum_eq_sum_Ico_succ_bot (by omega : d - t < p - t)] at h1
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t + 1 - 1 < p - 1 - (d - t - 1)),
            Finset.sum_eq_sum_Ico_succ_bot (by omega : t + 1 < p - (d - t - 1))] at h2
          have ⟨hA, hB⟩ : (d - t - 1 + 1 = d - t) ∧ (d - t - 1 = d - (t + 1)) := by omega
          rw [hA, hsc, hB] at h1; rw [show t + 1 - 1 = t by omega, hA, hsr, hB] at h2
          rw [show E (d - t) t = E (d - (t + 1)) (t + 1) by linarith]
          exact ihs (t + 1) (by omega) (by omega)
      have hres := hstep (d - j) j (by omega) rfl; rwa [show d - j = i by omega] at hres
  rw [isAntiDiagConstMatrix_iff]
  refine ⟨fun i j hlt ↦ hXv.1 ⟨0, hr⟩ i j (by dsimp; omega), fun i₁ i₂ j₁ j₂ hsum hlt ↦ ?_⟩
  have hlt' : i₁.1 + j₁.1 < p := lt_of_lt_of_le hlt (Nat.min_le_left p q)
  rw [show X ⟨0, hr⟩ i₁ j₁ = E i₁.1 j₁.1 by simp [E, i₁.isLt, j₁.isLt],
    show X ⟨0, hr⟩ i₂ j₂ = E i₂.1 j₂.1 by simp [E, i₂.isLt, j₂.isLt]]
  exact (hdiag (p - 1 - (i₁.1 + j₁.1)) (i₁.1 + j₁.1) hlt' rfl i₁.1 j₁.1 rfl).trans
    (hdiag (p - 1 - (i₁.1 + j₁.1)) (i₁.1 + j₁.1) hlt' rfl i₂.1 j₂.1 hsum.symm).symm

/-- First-level anti-diagonal constancy for arbitrary `p, q` and `0 < r`. -/
theorem firstLevel_isAntiDiagConst {p q r : ℕ} (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) : IsAntiDiagConstMatrix (X ⟨0, hr⟩) := by
  by_cases hpq : p ≤ q
  · exact firstLevel_isAntiDiagConst_of_le hpq hr hX
  · have htr : transpose3 X ⟨0, hr⟩ = (X ⟨0, hr⟩)ᵀ := by ext; simp [transpose3_apply]
    rw [← isAntiDiagConstMatrix_transpose_iff, ← htr]
    exact firstLevel_isAntiDiagConst_of_le (by omega) hr (mem_crCone_transpose3_iff.mpr hX)

/-- Explicit `diagEntry` representation of $X^{(1)}$ (`ecua:primer-nivel`) when $p \le q, r > 0$. -/
theorem firstLevel_apply_eq_diagEntry {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) (i : Fin p) (j : Fin q) :
    X ⟨0, hr⟩ i j = if i.1 + j.1 < p then diagEntry X (i.1 + j.1) else 0 := by
  have hanti := firstLevel_isAntiDiagConst_of_le hpq hr hX; split_ifs with hlt
  · rw [diagEntry_of_lt X hr hlt (lt_of_lt_of_le hlt hpq)]
    exact hanti.eq_of_add_eq (by dsimp; omega)
  · exact (isAntiDiagConstMatrix_iff.mp hanti).1 i j (by omega)

/-- Zero-extension linear map `extendTensor3 : Tensor3 p q r ℝ →ₗ[ℝ] Tensor3 p' q' r' ℝ`
(`obse:cr-prop` (2)). -/
@[expose] def extendTensor3 {p q r p' q' r' : ℕ} (_hp : p ≤ p') (_hq : q ≤ q') (_hr : r ≤ r') :
    Tensor3 p q r ℝ →ₗ[ℝ] Tensor3 p' q' r' ℝ where
  toFun X k' := Matrix.of fun i' j' ↦ if h : k'.1 < r ∧ i'.1 < p ∧ j'.1 < q then
    X ⟨k'.1, h.1⟩ ⟨i'.1, h.2.1⟩ ⟨j'.1, h.2.2⟩ else 0
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> simp

@[simp, grind =] theorem extendTensor3_apply {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (X : Tensor3 p q r ℝ) (k' : Fin r') (i' : Fin p') (j' : Fin q') :
    extendTensor3 hp hq hr X k' i' j' = if h : k'.1 < r ∧ i'.1 < p ∧ j'.1 < q then
      X ⟨k'.1, h.1⟩ ⟨i'.1, h.2.1⟩ ⟨j'.1, h.2.2⟩ else 0 := rfl

theorem extendTensor3_apply_of_lt {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (X : Tensor3 p q r ℝ) (k : Fin r) (i : Fin p) (j : Fin q) :
    extendTensor3 hp hq hr X ⟨k.1, lt_of_lt_of_le k.isLt hr⟩
      ⟨i.1, lt_of_lt_of_le i.isLt hp⟩ ⟨j.1, lt_of_lt_of_le j.isLt hq⟩ = X k i j := by
  simp [k.isLt, i.isLt, j.isLt]

theorem extendTensor3_apply_of_not {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (X : Tensor3 p q r ℝ) {k' : Fin r'} {i' : Fin p'} {j' : Fin q'}
    (hnot : r ≤ k'.1 ∨ p ≤ i'.1 ∨ q ≤ j'.1) : extendTensor3 hp hq hr X k' i' j' = 0 :=
  (extendTensor3_apply hp hq hr X k' i' j').trans (dite_eq_right_iff.mpr fun h ↦ by omega)

theorem extendTensor3_injective {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    Function.Injective (extendTensor3 hp hq hr) := fun _ _ h ↦ by
  ext k i j; simpa [extendTensor3_apply_of_lt] using congrFun (congrFun (congrFun h
    ⟨k.1, lt_of_lt_of_le k.isLt hr⟩) ⟨i.1, lt_of_lt_of_le i.isLt hp⟩)
    ⟨j.1, lt_of_lt_of_le j.isLt hq⟩

private lemma transpose3_extendTensor3 {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (X : Tensor3 p q r ℝ) :
    transpose3 (extendTensor3 hp hq hr X) = extendTensor3 hq hp hr (transpose3 X) := by
  ext; simp only [transpose3_apply, extendTensor3_apply]; split_ifs <;> first | rfl | omega

private lemma mem_crCone_of_zero {p q r : ℕ} (h0 : p = 0 ∨ q = 0 ∨ r = 0)
    (X : Tensor3 p q r ℝ) : X ∈ crCone p q r := by
  have hz (k : Fin r) (i : Fin p) (j : Fin q) : False := by
    rcases h0 with rfl | rfl | rfl <;> exact Fin.elim0 (by assumption)
  exact mem_crCone_iff.mpr ⟨fun k i j ↦ (hz k i j).elim,
    satisfiesVanishing_iff_entries.mpr ⟨fun k i j _ ↦ (hz k i j).elim,
      fun k i j _ ↦ (hz k i j).elim⟩,
    by rcases h0 with rfl | rfl | rfl <;> simp [satisfiesColIneq_iff, matrixColIneq_iff],
    by rcases h0 with rfl | rfl | rfl <;> simp [satisfiesRowIneq_iff, matrixRowIneq_iff]⟩

private lemma extendTensor3_eq_zero_of_zero {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') (h0 : p = 0 ∨ q = 0 ∨ r = 0) (X : Tensor3 p q r ℝ) :
    extendTensor3 hp hq hr X = 0 := by
  ext k' i' j'; rw [extendTensor3_apply]; split_ifs with h
  · rcases h0 with rfl | rfl | rfl <;> omega
  · rfl

private lemma matCol_eq_zero_of_mul_le {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (hvan : MatrixColVanish (matCol X)) (u : Fin (p * r)) (j : Fin q)
    (hle : p * r ≤ u.1 + j.1) : matCol X u j = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ absurd u.isLt (by simp [h0])
  have hr := Nat.div_lt_of_lt_mul u.isLt; have := Nat.div_add_mod u.1 p
  have : p * r = p * (u.1 / p) + p * (r - u.1 / p) := by rw [← Nat.mul_add]; congr 1; omega
  rw [matCol_apply]; refine (matrixColVanish_matCol_iff.mp hvan) _ _ j ?_
  simp only [Fin.val_rev]; rw [show r - (u.1 / p + 1) + 1 = r - u.1 / p by omega]; omega

private lemma sum_filter_matCol_drop_ub {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (hvan : MatrixColVanish (matCol X)) (P : Fin (p * r) → Prop) [DecidablePred P]
    {j : ℕ} (hj : j < q) :
    (∑ u ∈ Finset.univ.filter (fun u ↦ P u ∧ u.1 + j < p * r), matCol X u ⟨j, hj⟩) =
      ∑ u ∈ Finset.univ.filter P, matCol X u ⟨j, hj⟩ :=
  Finset.sum_subset (fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.1⟩) fun u hu hnu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hnu
    exact matCol_eq_zero_of_mul_le hvan u ⟨j, hj⟩ (not_lt.mp (hnu hu))

private def colTailSum {p q r : ℕ} (X : Tensor3 p q r ℝ) (k₀ i₀ j : ℕ) : ℝ :=
  ∑ k : Fin r, ∑ i : Fin p,
    if k.1 < k₀ ∨ (k.1 = k₀ ∧ i₀ ≤ i.1) then if hj : j < q then X k i ⟨j, hj⟩ else 0 else 0

private lemma colTailSum_mono_i₀ {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (h0 : ∀ k i j, 0 ≤ X k i j) {k₀ i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    colTailSum X k₀ i₂ j ≤ colTailSum X k₀ i₁ j :=
  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
    split_ifs <;> first | exact le_rfl | exact h0 _ _ _ | omega

private lemma levelBlockIdx_injective {m r : ℕ} :
    Function.Injective (fun x : Fin r × Fin m ↦ levelBlockIdx x.1 x.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h; have hm := Nat.zero_lt_of_lt i₁.isLt
  have hv : m * k₁.rev.1 + i₁.1 = m * k₂.rev.1 + i₂.1 := by
    simpa [val_levelBlockIdx] using congrArg Fin.val h
  have h₁ := div_mod_mul_add (a := k₁.rev.1) hm i₁.isLt
  have h₂ := div_mod_mul_add (a := k₂.rev.1) hm i₂.isLt
  exact Prod.ext (Fin.rev_inj.mp (Fin.ext (by rw [← h₁.1, hv, h₂.1])))
    (Fin.ext (by rw [← h₁.2, hv, h₂.2]))

private lemma le_levelBlockIdx_iff {p r : ℕ} (k₀ k : Fin r) (i₀ i : Fin p) {d : ℕ} (hd : d ≤ 1) :
    (levelBlockIdx k₀ i₀).1 + d ≤ (levelBlockIdx k i).1 ↔
      k.1 < k₀.1 ∨ (k.1 = k₀.1 ∧ i₀.1 + d ≤ i.1) := by
  simp only [val_levelBlockIdx, Fin.val_rev]
  rcases lt_trichotomy k.1 k₀.1 with h | h | h
  · have := Nat.mul_le_mul_left p (show r - (k₀.1 + 1) + 1 ≤ r - (k.1 + 1) by omega)
    rw [Nat.mul_add_one] at this; have := i₀.isLt; exact iff_of_true (by omega) (Or.inl h)
  · simp [h, add_assoc]
  · have := Nat.mul_le_mul_left p (show r - (k.1 + 1) + 1 ≤ r - (k₀.1 + 1) by omega)
    rw [Nat.mul_add_one] at this; have := i.isLt; exact iff_of_false (by omega) (by omega)

private lemma sum_filter_matCol_levelBlockIdx {p q r : ℕ} (X : Tensor3 p q r ℝ)
    (k₀ : Fin r) (i₀ : Fin p) {j : ℕ} (hj : j < q) {d : ℕ} (hd : d ≤ 1) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦ (levelBlockIdx k₀ i₀).1 + d ≤ u.1),
      matCol X u ⟨j, hj⟩) = colTailSum X k₀.1 (i₀.1 + d) j := by
  let P (x : Fin r × Fin p) : Prop := x.1.1 < k₀.1 ∨ (x.1.1 = k₀.1 ∧ i₀.1 + d ≤ x.2.1)
  have hbij : (∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦
        (levelBlockIdx k₀ i₀).1 + d ≤ u.1), matCol X u ⟨j, hj⟩) =
      ∑ x ∈ Finset.univ.filter P, X x.1 x.2 ⟨j, hj⟩ := by
    symm; refine Finset.sum_bij (fun x _ ↦ levelBlockIdx x.1 x.2)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (le_levelBlockIdx_iff k₀ x.1 i₀ x.2 hd).mpr (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ levelBlockIdx_injective h) (fun u hu ↦ by
        let x : Fin r × Fin p := (Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩,
          ⟨u.1 % p, Nat.mod_lt u.1 (Nat.zero_lt_of_lt i₀.isLt)⟩)
        have hx : levelBlockIdx x.1 x.2 = u :=
          Fin.ext (by simp [x, val_levelBlockIdx, Nat.div_add_mod])
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (le_levelBlockIdx_iff k₀ x.1 i₀ x.2 hd).mp (by simpa [hx] using
            (Finset.mem_filter.mp hu).2)⟩, hx⟩)
      fun x _ ↦ (matCol_levelBlockIdx X x.1 x.2 ⟨j, hj⟩).symm
  rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [hj]

private lemma satisfiesColIneq_iff_colTailSum {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : MatrixColVanish (matCol X)) :
    SatisfiesColIneq X ↔ ∀ (j : ℕ), j + 1 < q → ∀ (k₀ : Fin r) (i₀ : Fin p),
      colTailSum X k₀.1 i₀.1 (j + 1) ≤ colTailSum X k₀.1 (i₀.1 + 1) j := by
  have htail : SatisfiesColIneq X ↔ ∀ (j : ℕ) (hj : j + 1 < q) (a : ℕ),
      (∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦ a ≤ u.1), matCol X u ⟨j + 1, hj⟩) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦ a + 1 ≤ u.1),
        matCol X u ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    rw [satisfiesColIneq_iff, matrixColIneq_iff]
    refine ⟨fun hc j hj a ↦ ?_, fun ht j hj i h1 h2 ↦ ?_⟩
    · by_cases hlt : a + (j + 1) < p * r ∧ j + 1 < p * r
      · have hci := hc j (lt_min hlt.2 hj) (a + 1) (Nat.succ_pos _) (by omega)
        simp only [Nat.add_assoc, Nat.add_le_add_iff_right] at hci
        rwa [sum_filter_matCol_drop_ub hvan _ hj,
          sum_filter_matCol_drop_ub hvan _ (Nat.lt_of_succ_lt hj)] at hci
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u hu ↦
          matCol_eq_zero_of_mul_le hvan u ⟨j + 1, hj⟩
            (by have := (Finset.mem_filter.mp hu).2; dsimp; omega)))
          (Finset.sum_nonneg fun _ _ ↦ by rw [matCol_apply]; exact h0 _ _ _)
    · have hj1 := lt_of_lt_of_le hj (Nat.min_le_right _ _); have h := ht j hj1 (i - 1)
      rw [← sum_filter_matCol_drop_ub hvan _ hj1,
        ← sum_filter_matCol_drop_ub hvan _ (Nat.lt_of_succ_lt hj1)] at h
      convert h using 2 <;> exact Finset.filter_congr fun u _ ↦ by omega
  rw [htail]; refine ⟨fun ht j hj k₀ i₀ ↦ ?_, fun h j hj a ↦ ?_⟩
  · have h1 := ht j hj (levelBlockIdx k₀ i₀).1
    rwa [← Nat.add_zero (levelBlockIdx k₀ i₀).1,
      sum_filter_matCol_levelBlockIdx X k₀ i₀ hj (d := 0) zero_le_one, Nat.add_zero,
      sum_filter_matCol_levelBlockIdx X k₀ i₀ (Nat.lt_of_succ_lt hj) (d := 1) le_rfl] at h1
  · by_cases ha : a < p * r
    · have hp : 0 < p := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at ha
      let k₀ := Fin.rev ⟨a / p, Nat.div_lt_of_lt_mul ha⟩; let i₀ : Fin p := ⟨a % p, Nat.mod_lt a hp⟩
      have heq : (levelBlockIdx k₀ i₀).1 = a := by simp [k₀, i₀, val_levelBlockIdx, Nat.div_add_mod]
      have hL := sum_filter_matCol_levelBlockIdx X k₀ i₀ hj (d := 0) zero_le_one
      have hR := sum_filter_matCol_levelBlockIdx X k₀ i₀ (Nat.lt_of_succ_lt hj) (d := 1) le_rfl
      simp only [Nat.add_zero, heq] at hL hR; rw [hL, hR]; exact h j hj k₀ i₀
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; omega))
        (Finset.sum_nonneg fun _ _ ↦ by rw [matCol_apply]; exact h0 _ _ _)

private lemma colTailSum_step_of_colIneq {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : MatrixColVanish (matCol X)) (hc : SatisfiesColIneq X)
    {j : ℕ} (hj : j + 1 < q) (k₀ i₀ : ℕ) :
    colTailSum X k₀ i₀ (j + 1) ≤ colTailSum X k₀ (i₀ + 1) j := by
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp [colTailSum]
  rcases Nat.eq_zero_or_pos r with rfl | hr; · simp [colTailSum]
  have hct := (satisfiesColIneq_iff_colTailSum h0 hvan).mp hc j hj
  by_cases hk : k₀ < r
  · by_cases hi : i₀ < p
    · exact hct ⟨k₀, hk⟩ ⟨i₀, hi⟩
    · have hge (a c : ℕ) (ha : p ≤ a) :
          colTailSum X k₀ a c = if k₀ = 0 then 0 else colTailSum X (k₀ - 1) 0 c := by
        split_ifs with h0'
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
            have := i.isLt; simp [h0', show ¬(a ≤ i.1) by omega]
        · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            have := i.isLt; simp [show (k.1 < k₀ ∨ (k.1 = k₀ ∧ a ≤ i.1)) ↔
              (k.1 < k₀ - 1 ∨ (k.1 = k₀ - 1 ∧ 0 ≤ i.1)) by omega]
      rw [hge i₀ (j + 1) (not_lt.mp hi), hge (i₀ + 1) j (by omega)]; split_ifs with h0'
      · exact le_rfl
      · exact (hct ⟨k₀ - 1, by omega⟩ ⟨0, hp⟩).trans (colTailSum_mono_i₀ h0 (Nat.zero_le _))
  · have htop (a c : ℕ) : colTailSum X k₀ a c = colTailSum X (r - 1) 0 c :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        have := k.isLt; simp [show k.1 < k₀ by omega, show k.1 < r - 1 ∨ k.1 = r - 1 by omega]
    rw [htop i₀ (j + 1), htop (i₀ + 1) j]
    exact (hct ⟨r - 1, Nat.sub_lt hr one_pos⟩ ⟨0, hp⟩).trans (colTailSum_mono_i₀ h0 (Nat.zero_le _))

private lemma sum_fin_lt_ite {m m' : ℕ} (hm : m ≤ m') (f : Fin m → ℝ) :
    (∑ x' : Fin m', if hx : x'.1 < m then f ⟨x'.1, hx⟩ else 0) = ∑ x : Fin m, f x := by
  let g (n : ℕ) : ℝ := if hn : n < m then f ⟨n, hn⟩ else 0
  rw [Fin.sum_univ_eq_sum_range g m']
  refine (Finset.sum_subset (Finset.range_mono hm) fun i _ hni ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.not.mp hni)).symm.trans ?_
  rw [← Fin.sum_univ_eq_sum_range g m]
  exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left_of_eq_true (eq_true x.isLt)

private lemma colTailSum_extendTensor3 {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (X : Tensor3 p q r ℝ)
    (k₀ i₀ : ℕ) {j : ℕ} (hj : j < q) :
    colTailSum (extendTensor3 hp hq hr X) k₀ i₀ j = colTailSum X k₀ i₀ j := by
  simp only [colTailSum, dite_eq_left_of_eq_true (eq_true hj),
    dite_eq_left_of_eq_true (eq_true (lt_of_lt_of_le hj hq)), extendTensor3_apply]
  have h1 (k' : Fin r') :
      (∑ i' : Fin p', if k'.1 < k₀ ∨ (k'.1 = k₀ ∧ i₀ ≤ i'.1) then
        if h : k'.1 < r ∧ i'.1 < p ∧ j < q then X ⟨k'.1, h.1⟩ ⟨i'.1, h.2.1⟩ ⟨j, h.2.2⟩
        else 0 else 0) = if hk : k'.1 < r then ∑ i : Fin p,
        if k'.1 < k₀ ∨ (k'.1 = k₀ ∧ i₀ ≤ i.1) then X ⟨k'.1, hk⟩ i ⟨j, hj⟩ else 0 else 0 := by
    by_cases hk : k'.1 < r
    · rw [dite_eq_left_of_eq_true (eq_true hk), ← sum_fin_lt_ite hp]
      exact Finset.sum_congr rfl fun i' _ ↦ by by_cases hi : i'.1 < p <;> simp [hk, hi, hj]
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs with _ h <;> first | rfl | exact absurd h.1 hk
  simp_rw [h1]
  exact sum_fin_lt_ite hr
    (fun k ↦ ∑ i : Fin p, if k.1 < k₀ ∨ (k.1 = k₀ ∧ i₀ ≤ i.1) then X k i ⟨j, hj⟩ else 0)

private lemma colVanish_of_extendTensor3_mem_crCone {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') {X : Tensor3 p q r ℝ}
    (hY : extendTensor3 hp hq hr X ∈ crCone p' q' r') : MatrixColVanish (matCol X) := by
  let Y := extendTensor3 hp hq hr X; rcases mem_crCone_iff.mp hY with ⟨hY0, hYv, hYc, _⟩
  rw [satisfiesVanishing_iff_entries] at hYv
  have hYtail := (satisfiesColIneq_iff_colTailSum hY0
    (satisfiesVanishing_iff.mp (mem_crCone_iff.mp hY).2.1).1).mp hYc
  have hYe := extendTensor3_apply_of_lt hp hq hr X
  have hk_ind : ∀ k : ℕ, ∀ hk : k < r, ∀ d i : ℕ, ∀ hi : i < p, p - 1 - i = d →
      ∀ j : Fin q, p * (k + 1) < i + j.1 + 1 → X ⟨k, hk⟩ ⟨i, hi⟩ j = 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ihk =>
      rcases k with _ | k
      · intro hk _ i hi _ j hlt; have ha := firstLevel_isAntiDiagConst (lt_of_lt_of_le hk hr) hY
        rw [← hYe ⟨0, hk⟩ ⟨i, hi⟩ j]
        by_cases hmin' : min p' q' < i + j.1 + 1
        · exact (isAntiDiagConstMatrix_iff.mp ha).1 ⟨i, lt_of_lt_of_le hi hp⟩
            ⟨j.1, lt_of_lt_of_le j.isLt hq⟩ hmin'
        · have hij_min : i + j.1 < min p' q' := by omega
          rw [Nat.mul_one] at hlt
          rw [ha.eq_of_add_eq (i₁ := ⟨i, lt_of_lt_of_le hi hp⟩)
            (j₁ := ⟨j.1, lt_of_lt_of_le j.isLt hq⟩)
            (i₂ := ⟨i + j.1, lt_of_lt_of_le hij_min (Nat.min_le_left p' q')⟩)
            (j₂ := ⟨0, lt_of_lt_of_le j.pos hq⟩) rfl]
          exact extendTensor3_apply_of_not hp hq hr X (Or.inr (Or.inl (by dsimp; omega)))
      · intro hk d; induction d using Nat.strongRecOn with
        | ind d ihd =>
          intro i hi _ j hlt; change p * (k + 2) < i + j.1 + 1 at hlt
          by_cases hYv' : p' * (k + 2) < i + j.1 + 1
          · exact (hYe ⟨k + 1, hk⟩ ⟨i, hi⟩ j) ▸ hYv.1 ⟨k + 1, lt_of_lt_of_le hk hr⟩
              ⟨i, lt_of_lt_of_le hi hp⟩ ⟨j.1, lt_of_lt_of_le j.isLt hq⟩ hYv'
          · have : p * (k + 1) + p = p * (k + 2) := Nat.mul_succ p _
            have hj0 : 0 < j.1 := by
              by_contra h0; have : p * 2 ≤ p * (k + 2) := Nat.mul_le_mul_left p (by omega); omega
            have hci := hYtail (j.1 - 1) (by omega) ⟨k + 1, lt_of_lt_of_le hk hr⟩
              ⟨i, lt_of_lt_of_le hi hp⟩
            rw [colTailSum_extendTensor3 hp hq hr X (k + 1) (i + 1) (by omega : j.1 - 1 < q),
              colTailSum_extendTensor3 hp hq hr X (k + 1) i (by omega : j.1 - 1 + 1 < q)] at hci
            have hR0 : colTailSum X (k + 1) (i + 1) (j.1 - 1) = 0 := by
              refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
              split_ifs with hla hjq
              · rcases hla with hl | ⟨hl, _⟩
                · have := Nat.mul_le_mul_left p (by omega : l.1 + 1 ≤ k + 1)
                  exact ihk l.1 hl l.isLt (p - 1 - a.1) a.1 a.isLt rfl ⟨j.1 - 1, hjq⟩
                    (by dsimp; omega)
                · exact (congrArg (X · a ⟨j.1 - 1, hjq⟩) (Fin.ext hl)).trans (ihd (p - 1 - a.1)
                    (by omega) a.1 a.isLt rfl ⟨j.1 - 1, hjq⟩
                    (by change p * (k + 2) < _; dsimp; omega))
              all_goals rfl
            rw [hR0] at hci
            have hX0' (l : Fin r) (a : Fin p) : 0 ≤ X l a ⟨j.1 - 1 + 1, by omega⟩ :=
              hYe l a ⟨j.1 - 1 + 1, by omega⟩ ▸ hY0 _ _ _
            have hnn (l : Fin r) : 0 ≤ ∑ a : Fin p,
                if l.1 < k + 1 ∨ (l.1 = k + 1 ∧ i ≤ a.1) then
                  if hj : j.1 - 1 + 1 < q then X l a ⟨j.1 - 1 + 1, hj⟩ else 0 else 0 :=
              Finset.sum_nonneg fun a _ ↦ by
                split_ifs <;> [exact hX0' l a; exact le_rfl; exact le_rfl]
            have hz1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hnn l).mp
              (le_antisymm hci (Finset.sum_nonneg fun l _ ↦ hnn l)) ⟨k + 1, hk⟩ (Finset.mem_univ _)
            have hz2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ by
              split_ifs <;> [exact hX0' _ a; exact le_rfl; exact le_rfl]).mp hz1 ⟨i, hi⟩
              (Finset.mem_univ _)
            simp only [lt_self_iff_false, true_and, le_refl, or_true, ↓reduceIte,
              dite_eq_left_of_eq_true (eq_true (by omega : j.1 - 1 + 1 < q))] at hz2
            exact (congrArg (X ⟨k + 1, hk⟩ ⟨i, hi⟩) (Fin.ext (by dsimp; omega))).symm.trans hz2
  rw [matrixColVanish_matCol_iff]
  exact fun k i j hlt ↦ hk_ind k.1 k.isLt (p - 1 - i.1) i.1 i.isLt rfl j hlt

private lemma colCond_extendTensor3_of_mem {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q')
    (hr : r ≤ r') {X : Tensor3 p q r ℝ} (h0 : ∀ k i j, 0 ≤ X k i j)
    (hvanX : MatrixColVanish (matCol X)) (hcX : SatisfiesColIneq X) :
    MatrixColVanish (matCol (extendTensor3 hp hq hr X)) ∧
      SatisfiesColIneq (extendTensor3 hp hq hr X) := by
  let Y := extendTensor3 hp hq hr X
  have hY0 : ∀ k' i' j', 0 ≤ Y k' i' j' := fun k' i' j' ↦ by
    simp only [Y, extendTensor3_apply]; split_ifs <;> [exact h0 _ _ _; exact le_rfl]
  have hvanY : MatrixColVanish (matCol Y) := by
    rw [matrixColVanish_matCol_iff]; intro k' i' j' hlt
    dsimp only [Y]; rw [extendTensor3_apply]; split_ifs with h
    · exact (matrixColVanish_matCol_iff.mp hvanX) ⟨k'.1, h.1⟩ ⟨i'.1, h.2.1⟩ ⟨j'.1, h.2.2⟩
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hlt)
    · rfl
  refine ⟨hvanY, (satisfiesColIneq_iff_colTailSum hY0 hvanY).mpr fun j hj k₀ i₀ ↦ ?_⟩
  by_cases hjq : j + 1 < q
  · rw [colTailSum_extendTensor3 hp hq hr X _ _ hjq,
      colTailSum_extendTensor3 hp hq hr X _ _ (Nat.lt_of_succ_lt hjq)]
    exact colTailSum_step_of_colIneq h0 hvanX hcX hjq k₀.1 i₀.1
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact hY0 _ _ _; exact le_rfl; exact le_rfl])
    dsimp only [Y]; split_ifs
    · exact extendTensor3_apply_of_not hp hq hr X (Or.inr (Or.inr (by dsimp; omega)))
    · rfl

/-- Zero extension `extendTensor3` preserves membership in `crCone` (`obse:cr-prop` (2)). -/
theorem mem_crCone_extendTensor3_iff {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') {X : Tensor3 p q r ℝ} :
    extendTensor3 hp hq hr X ∈ crCone p' q' r' ↔ X ∈ crCone p q r := by
  by_cases h0 : p = 0 ∨ q = 0 ∨ r = 0
  · rw [extendTensor3_eq_zero_of_zero _ _ _ h0]
    exact iff_of_true (zero_mem_crCone _ _ _) (mem_crCone_of_zero h0 X)
  let Y := extendTensor3 hp hq hr X
  have hnn : (∀ k' i' j', 0 ≤ Y k' i' j') ↔ ∀ k i j, 0 ≤ X k i j :=
    ⟨fun h k i j ↦ extendTensor3_apply_of_lt hp hq hr X k i j ▸ h _ _ _, fun h k' i' j' ↦ by
      simp only [Y, extendTensor3_apply]; split_ifs <;> [exact h _ _ _; exact le_rfl]⟩
  have hback {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
      {Z : Tensor3 a b c ℝ} (hZ0 : ∀ k i j, 0 ≤ Z k i j)
      (hEZ : extendTensor3 ha hb hc Z ∈ crCone a' b' c') :
      MatrixColVanish (matCol Z) ∧ SatisfiesColIneq Z := by
    have hcv := colVanish_of_extendTensor3_mem_crCone ha hb hc hEZ; have hE := mem_crCone_iff.mp hEZ
    have hcE := (satisfiesColIneq_iff_colTailSum hE.1
      (satisfiesVanishing_iff.mp hE.2.1).1).mp hE.2.2.1
    refine ⟨hcv, (satisfiesColIneq_iff_colTailSum hZ0 hcv).mpr fun j hj k₀ i₀ ↦ ?_⟩
    have hci := hcE j (lt_of_lt_of_le hj hb) ⟨k₀.1, lt_of_lt_of_le k₀.isLt hc⟩
      ⟨i₀.1, lt_of_lt_of_le i₀.isLt ha⟩
    rwa [colTailSum_extendTensor3 ha hb hc Z _ _ hj,
      colTailSum_extendTensor3 ha hb hc Z _ _ (Nat.lt_of_succ_lt hj)] at hci
  refine ⟨fun hY ↦ ?_, fun hX ↦ ?_⟩
  · have h0' := hnn.mp (mem_crCone_iff.mp hY).1
    have ⟨hcv, hXc⟩ := hback hp hq hr h0' hY
    have ⟨hcvT, hXcT⟩ := hback hq hp hr (Z := transpose3 X)
      (fun k j i ↦ by rw [transpose3_apply]; exact h0' k i j)
      (by rw [← transpose3_extendTensor3]; exact mem_crCone_transpose3_iff.mpr hY)
    rw [← transpose_matRow] at hcvT
    exact mem_crCone_iff.mpr ⟨h0', satisfiesVanishing_iff.mpr
      ⟨hcv, matrixRowVanish_iff_colVanish_transpose.mpr hcvT⟩, hXc,
      satisfiesRowIneq_iff_colIneq_transpose3.mpr hXcT⟩
  · rcases mem_crCone_iff.mp hX with ⟨hX0, hXv, hXc, _⟩
    have ⟨hcvY, hYc⟩ := colCond_extendTensor3_of_mem hp hq hr hX0
      (satisfiesVanishing_iff.mp hXv).1 hXc
    have hXT := mem_crCone_iff.mp (mem_crCone_transpose3_iff.mpr hX)
    have ⟨hcvYT, hYcT⟩ := colCond_extendTensor3_of_mem hq hp hr hXT.1
      (satisfiesVanishing_iff.mp hXT.2.1).1 hXT.2.2.1
    rw [← transpose3_extendTensor3 hp hq hr X] at hcvYT hYcT; rw [← transpose_matRow] at hcvYT
    exact mem_crCone_iff.mpr ⟨hnn.mpr hX0, satisfiesVanishing_iff.mpr
      ⟨hcvY, matrixRowVanish_iff_colVanish_transpose.mpr hcvYT⟩, hYc,
      satisfiesRowIneq_iff_colIneq_transpose3.mpr hYcT⟩

theorem image_extendTensor3_crCone {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    extendTensor3 hp hq hr '' crCone p q r =
      Set.range (extendTensor3 hp hq hr) ∩ crCone p' q' r' := by
  ext Y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨X, hX, hXY⟩ ↦ ⟨⟨X, hXY⟩, hXY ▸ (mem_crCone_extendTensor3_iff hp hq hr).mpr hX⟩,
    fun ⟨⟨X, hXY⟩, hY⟩ ↦ ⟨X, (mem_crCone_extendTensor3_iff hp hq hr).mp (hXY ▸ hY), hXY⟩⟩

theorem range_extendTensor3_inter_crCone_eq {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    Set.range (extendTensor3 hp hq hr) ∩ crCone p' q' r' =
      {Y ∈ crCone p' q' r' | ∀ k i j, r ≤ k.1 ∨ p ≤ i.1 ∨ q ≤ j.1 → Y k i j = 0} := by
  ext Y; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨X, hXY⟩, hY⟩ ↦
      ⟨hY, fun k i j hnot ↦ hXY ▸ extendTensor3_apply_of_not hp hq hr X hnot⟩,
    fun ⟨hY, hzero⟩ ↦ ⟨⟨fun k ↦ Matrix.of fun i j ↦ Y ⟨k.1, lt_of_lt_of_le k.isLt hr⟩
      ⟨i.1, lt_of_lt_of_le i.isLt hp⟩ ⟨j.1, lt_of_lt_of_le j.isLt hq⟩, by
      ext k' i' j'; rw [extendTensor3_apply]; split_ifs <;>
        [rfl; exact (hzero k' i' j' (by omega)).symm]⟩, hY⟩⟩

/-- The embedded image of `crCone p q r` under `extendTensor3` is a face of `crCone p' q' r'`. -/
theorem isFace_extendTensor3_crCone {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    Convex.IsFace (crCone p' q' r') (Set.range (extendTensor3 hp hq hr) ∩ crCone p' q' r') := by
  rw [range_extendTensor3_inter_crCone_eq hp hq hr]; intro _
  let S : Finset (Fin r' × Fin p' × Fin q') :=
    Finset.univ.filter fun x ↦ r ≤ x.1.1 ∨ p ≤ x.2.1.1 ∨ q ≤ x.2.2.1
  let outsidePi : (Fin r' × Fin p' × Fin q' → ℝ) →ₗ[ℝ] ℝ := -∑ x ∈ S, LinearMap.proj x
  let outsideSum := outsidePi.comp (tensor3PiEquiv p' q' r').toLinearMap
  have hYeq (W : Tensor3 p' q' r' ℝ) : outsideSum W = -∑ x ∈ S, W x.1 x.2.1 x.2.2 := by
    simp only [outsideSum, outsidePi, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.proj_apply]; rfl
  refine ⟨⟨outsideSum, outsidePi.continuous_of_finiteDimensional.comp
    (continuous_tensor3PiEquiv p' q' r')⟩, ?_⟩; ext Y
  simp only [Set.mem_ofPred_eq, ContinuousLinearMap.coe_mk']
  refine ⟨fun ⟨hY, hzero⟩ ↦ ⟨hY, fun Z hZ ↦ ?_⟩, fun ⟨hY, hmax⟩ ↦ ⟨hY, fun k i j hnot ↦ ?_⟩⟩
  · change outsideSum Z ≤ outsideSum Y
    rw [hYeq, hYeq, Finset.sum_eq_zero fun x hx ↦ hzero _ _ _ (Finset.mem_filter.mp hx).2,
      neg_zero, neg_nonpos]
    exact Finset.sum_nonneg fun x _ ↦ (mem_crCone_iff.mp hZ).1 x.1 x.2.1 x.2.2
  · have h0' : (0 : ℝ) ≤ -∑ x ∈ S, Y x.1 x.2.1 x.2.2 := by
      have : outsideSum 0 = 0 := map_zero outsideSum; rw [← hYeq]; exact this ▸ hmax 0
        (zero_mem_crCone p' q' r')
    have hnn : ∀ x ∈ S, 0 ≤ Y x.1 x.2.1 x.2.2 := fun x _ ↦ (mem_crCone_iff.mp hY).1 x.1 x.2.1 x.2.2
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm (by linarith)
      (Finset.sum_nonneg hnn)) (k, i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)

/-- If $p r < q$, then every column $j \ge p r$ of $X \in \mathrm{CR}(p, q; r)$ vanishes
(`obse:cr-prop` (3)). -/
theorem col_eq_zero_of_mul_lt {p q r : ℕ} {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r)
    (k : Fin r) (i : Fin p) {j : Fin q} (hj : p * r ≤ j.1) : X k i j = 0 :=
  (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX).2.1).1 k i j
    (by have := Nat.mul_le_mul_left p (by omega : k.1 + 1 ≤ r); omega)

theorem last_col_eq_zero_of_mul_lt {p q r : ℕ} {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r)
    (hpq : p * r < q) (k : Fin r) (i : Fin p) :
    X k i ⟨q - 1, Nat.sub_lt (Nat.zero_lt_of_lt hpq) zero_lt_one⟩ = 0 :=
  col_eq_zero_of_mul_lt hX k i (by dsimp; omega)

/-- When $p r < q$, `extendTensor3` gives a linear bijection from `crCone p (q - 1) r` onto
`crCone p q r` (`obse:cr-prop` (3)). -/
theorem crCone_eq_image_extendTensor3_of_mul_lt {p q r : ℕ} (hpq : p * r < q) :
    extendTensor3 (le_refl p) (Nat.sub_le q 1) (le_refl r) '' crCone p (q - 1) r =
      crCone p q r := by
  ext Y; refine ⟨fun ⟨X, hX, hXY⟩ ↦ hXY ▸ (mem_crCone_extendTensor3_iff _ _ _).mpr hX, fun hY ↦ ?_⟩
  let X : Tensor3 p (q - 1) r ℝ := fun k ↦ Matrix.of fun i j ↦
    Y k i ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le q 1)⟩
  have hXY : extendTensor3 (le_refl p) (Nat.sub_le q 1) (le_refl r) X = Y := by
    ext k i j; rw [extendTensor3_apply]; split_ifs <;>
      [rfl; exact (col_eq_zero_of_mul_lt hY k i (by omega)).symm]
  exact ⟨X, (mem_crCone_extendTensor3_iff (le_refl p) (Nat.sub_le q 1) (le_refl r)).mp
    (hXY.symm ▸ hY), hXY⟩

theorem affineDim_crCone_eq_of_mul_lt {p q r : ℕ} (hpq : p * r < q) :
    Convex.affineDim (crCone p q r) = Convex.affineDim (crCone p (q - 1) r) := by
  rw [← crCone_eq_image_extendTensor3_of_mul_lt hpq]
  exact affineDim_image_injective_linearMap _ (extendTensor3_injective _ _ _) _

end FirstLevelAndRemarks

private lemma affineDim_le_of_subset_vadd_range {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (X₀ : F) (f : E →ₗ[ℝ] F) (S : Set F) (hS : S ⊆ {Y | ∃ v, Y = X₀ + f v}) :
    Convex.affineDim S ≤ Module.finrank ℝ E := by
  have hle : vectorSpan ℝ S ≤ LinearMap.range f := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨X, hX, Y, hY, rfl⟩
    obtain ⟨v₁, rfl⟩ := hS hX; obtain ⟨v₂, rfl⟩ := hS hY
    exact ⟨v₁ - v₂, by simp only [vsub_eq_sub, map_sub]; abel⟩
  rw [Convex.affineDim_def]; exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le f)

/-! ### Dimension of column-row cones and Example 6.4 -/

section ConeDimensionAndExample

/-- Free coordinate positions of `crCone p q r` for $p \le q \le p r$: entries with
$i + j < p(k + 1)$ and $i = 0$ when $k = 0$. -/
@[expose] def isFreeConePos (p _q _r : ℕ) (x : Fin _r × Fin p × Fin _q) : Prop :=
  x.2.1.1 + x.2.2.1 < p * (x.1.1 + 1) ∧ (x.1.1 = 0 → x.2.1.1 = 0)

instance instDecidablePredIsFreeConePos (p q r : ℕ) : DecidablePred (isFreeConePos p q r) :=
  fun _ ↦ inferInstanceAs (Decidable (_ < _ ∧ (_ → _)))
theorem isFreeConePos_def (p q r : ℕ) (x : Fin r × Fin p × Fin q) :
    isFreeConePos p q r x =
      (x.2.1.1 + x.2.2.1 < p * (x.1.1 + 1) ∧ (x.1.1 = 0 → x.2.1.1 = 0)) := rfl
@[simp, grind =] theorem isFreeConePos_iff {p q r : ℕ} {x : Fin r × Fin p × Fin q} :
    isFreeConePos p q r x ↔
      x.2.1.1 + x.2.2.1 < p * (x.1.1 + 1) ∧ (x.1.1 = 0 → x.2.1.1 = 0) := Iff.rfl

private lemma card_fin_lt_eq_choose_two (m : ℕ) :
    (Finset.univ.filter (fun z : Fin m × Fin m ↦ z.1.1 < z.2.1)).card = m.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hrow (b : Fin m) : (∑ a : Fin m, if a.1 < b.1 then 1 else 0) = b.1 := by
    rw [← Finset.card_filter]; exact (Finset.card_bij (fun a _ ↦ a.1)
      (fun _ ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun a ha ↦ ⟨⟨a, lt_trans (Finset.mem_range.mp ha) b.isLt⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩).trans (Finset.card_range b.1)
  simp_rw [hrow]; rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ a), Finset.sum_range_id,
    Nat.choose_two_right]

/-- The number of free cone positions equals $p q r - \binom{p}{2} - \binom{q}{2}$ when
$0 < p$ and $p \le q \le p r$. -/
theorem card_isFreeConePos {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqpr : q ≤ p * r) :
    Fintype.card {x : Fin r × Fin p × Fin q // isFreeConePos p q r x} =
      p * q * r - p.choose 2 - q.choose 2 := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqpr; omega
  let Sf := Finset.univ.filter (fun x : Fin r × Fin p × Fin q ↦ isFreeConePos p q r x)
  let Sv := Finset.univ.filter (fun x : Fin r × Fin p × Fin q ↦ p * (x.1.1 + 1) ≤ x.2.1.1 + x.2.2.1)
  let Sd := Finset.univ.filter (fun x : Fin r × Fin p × Fin q ↦
    x.1.1 = 0 ∧ 0 < x.2.1.1 ∧ x.2.1.1 + x.2.2.1 < p)
  have hsum : Sf.card + Sv.card + Sd.card = p * q * r := by
    have h1 : Disjoint Sf Sv := Finset.disjoint_filter.mpr fun _ _ h _ ↦ by
      rw [isFreeConePos_iff] at h; omega
    have h2 : Disjoint (Sf ∪ Sv) Sd := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Sf, Sv, Sd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isFreeConePos_iff] at hx1 hx2
      rcases hx1 with h | h <;> [exact absurd (h.2 hx2.1) (by omega); (simp [hx2.1] at h; omega)]
    have hu : (Sf ∪ Sv) ∪ Sd = Finset.univ := by
      ext x; simp only [Sf, Sv, Sd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isFreeConePos_iff]; by_cases hx0 : x.1.1 = 0 <;> simp [hx0] <;> omega
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hu,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]; ring
  have hvan : Sv.card = q.choose 2 := by
    rw [← card_fin_lt_eq_choose_two q]; refine Finset.card_bij
      (fun x _ ↦ (⟨min (p * x.1.1 + (p - 1 - x.2.1.1)) (q - 1), by omega⟩, x.2.2))
      (fun x hx ↦ by simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                     have := x.2.1.isLt; have := x.2.2.isLt; rw [Nat.mul_add_one] at hx; omega)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [Sv, Finset.mem_filter] at hx₁ hx₂
        have := x₁.2.1.isLt; have := x₁.2.2.isLt; have := x₂.2.1.isLt; have := x₂.2.2.isLt
        rw [Nat.mul_add_one] at hx₁ hx₂
        have h1 := congrArg (fun z ↦ z.1.1) h; have h2 := congrArg Prod.snd h; dsimp at h1
        rw [min_eq_left (by omega), min_eq_left (by omega)] at h1
        have hdm₁ := div_mod_mul_add (a := x₁.1.1) hp (by omega : p - 1 - x₁.2.1.1 < p)
        have hdm₂ := div_mod_mul_add (a := x₂.1.1) hp (by omega : p - 1 - x₂.2.1.1 < p)
        have : p - 1 - x₁.2.1.1 = p - 1 - x₂.2.1.1 := by have := congrArg (· % p) h1; omega
        exact Prod.ext (Fin.ext (by rw [← hdm₁.1, h1, hdm₂.1])) (Prod.ext (Fin.ext (by omega)) h2))
      (fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have := Nat.div_add_mod z.1.1 p; have := Nat.mod_lt z.1.1 hp; have := z.2.isLt
        refine ⟨(⟨z.1.1 / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_le (lt_trans hz z.2.isLt) hqpr)⟩,
          ⟨p - 1 - z.1.1 % p, by omega⟩, z.2), ?_, Prod.ext (Fin.ext (by dsimp; omega)) rfl⟩
        simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]; rw [Nat.mul_add_one]; omega)
  have hdiag : Sd.card = p.choose 2 := by
    rw [← card_fin_lt_eq_choose_two p]; refine Finset.card_bij
      (fun x _ ↦ (⟨min x.2.2.1 (p - 1), by omega⟩, ⟨min (x.2.1.1 + x.2.2.1) (p - 1), by omega⟩))
      (fun x hx ↦ by simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [Sd, Finset.mem_filter] at hx₁ hx₂
        have h1 := congrArg (fun z ↦ z.1.1) h; have h2 := congrArg (fun z ↦ z.2.1) h
        dsimp at h1 h2; rw [min_eq_left (by omega), min_eq_left (by omega)] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext h1)))
      (fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨(⟨0, hr⟩, ⟨z.2.1 - z.1.1, by omega⟩, ⟨z.1.1, lt_of_lt_of_le z.1.isLt hpq⟩),
          by simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩)
  rw [Fintype.card_subtype]; change Sf.card = _; omega

/-- Linear map reconstructing a `Tensor3 p q r ℝ` from free cone coordinates. -/
@[expose] def coneCoordsToTensor (p q r : ℕ) :
    ({x : Fin r × Fin p × Fin q // isFreeConePos p q r x} → ℝ) →ₗ[ℝ] Tensor3 p q r ℝ where
  toFun v k := Matrix.of fun i j ↦
    if hk : k.1 = 0 then if hij : i.1 + j.1 < p then if hq : i.1 + j.1 < q then
      v ⟨(k, ⟨0, i.pos⟩, ⟨i.1 + j.1, hq⟩), ⟨by simp [hk, hij], fun _ ↦ rfl⟩⟩ else 0 else 0
    else if hvan : i.1 + j.1 < p * (k.1 + 1) then
      v ⟨(k, i, j), ⟨hvan, fun hk0 ↦ absurd hk0 hk⟩⟩ else 0
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> simp

@[simp, grind =] theorem coneCoordsToTensor_apply (p q r : ℕ)
    (v : {x : Fin r × Fin p × Fin q // isFreeConePos p q r x} → ℝ) (k : Fin r) (i : Fin p)
    (j : Fin q) :
    coneCoordsToTensor p q r v k i j =
      if hk : k.1 = 0 then if hij : i.1 + j.1 < p then if hq : i.1 + j.1 < q then
        v ⟨(k, ⟨0, i.pos⟩, ⟨i.1 + j.1, hq⟩), ⟨by simp [hk, hij], fun _ ↦ rfl⟩⟩ else 0 else 0
      else if hvan : i.1 + j.1 < p * (k.1 + 1) then
        v ⟨(k, i, j), ⟨hvan, fun hk0 ↦ absurd hk0 hk⟩⟩ else 0 := rfl

theorem coneCoordsToTensor_injective {p q r : ℕ} (hpq : p ≤ q) :
    Function.Injective (coneCoordsToTensor p q r) := by
  intro v₁ v₂ h; ext ⟨⟨k, i, j⟩, hx⟩; have he := congrFun (congrFun (congrFun h k) i) j
  rw [isFreeConePos_iff] at hx; rw [coneCoordsToTensor_apply, coneCoordsToTensor_apply] at he
  by_cases hk : k.1 = 0
  · have hi := hx.2 hk; change i.1 = 0 at hi; have hij : i.1 + j.1 < p := by simpa [hk] using hx.1
    have hq := lt_of_lt_of_le hij hpq
    simp only [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hij),
      dite_eq_left_of_eq_true (eq_true hq)] at he
    have hidx : (⟨(k, ⟨0, i.pos⟩, ⟨i.1 + j.1, hq⟩), ⟨by simp [hk, hij], fun _ ↦ rfl⟩⟩ :
        {x // isFreeConePos p q r x}) = ⟨(k, i, j), hx⟩ :=
      Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext hi.symm) (Fin.ext (by simp [hi]))))
    simpa [hidx] using he
  · simpa [hk, hx.1] using he

theorem crCone_subset_range_coneCoordsToTensor {p q r : ℕ} (hpq : p ≤ q) :
    crCone p q r ⊆ Set.range (coneCoordsToTensor p q r) := by
  intro X hX; refine ⟨fun x ↦ X x.1.1 x.1.2.1 x.1.2.2, ?_⟩; ext k i j
  rw [coneCoordsToTensor_apply]; split_ifs with hk hij hq hvan
  · rcases k with ⟨kv, hkv⟩; dsimp at hk; subst hk
    simpa [hij, diagEntry_of_lt X hkv hij hq] using
      (firstLevel_apply_eq_diagEntry hpq hkv hX i j).symm
  · exact absurd (lt_of_lt_of_le hij hpq) hq
  · rcases k with ⟨kv, hkv⟩; dsimp at hk; subst hk
    have h1 := firstLevel_apply_eq_diagEntry hpq hkv hX i j; simp [hij] at h1; exact h1.symm
  · rfl
  · exact ((satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX).2.1).1 k i j
      (by omega)).symm

private lemma colTailSum_le_colTailSum_succ {p q r : ℕ} (hp : 0 < p) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (h0 : ∀ k i j, 0 ≤ X k i j) {j : ℕ} (hj : j + 1 < q)
    (htop : X ⟨0, hr⟩ ⟨p - 1, Nat.sub_lt hp one_pos⟩ ⟨j + 1, hj⟩ = 0)
    (h1 : ∀ (k : Fin r) (i : ℕ) (hi : i + 1 < p),
      X k ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩ ≤ X k ⟨i + 1, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩)
    (h2 : ∀ (k : ℕ) (hk : k + 1 < r),
      X ⟨k + 1, hk⟩ ⟨p - 1, Nat.sub_lt hp one_pos⟩ ⟨j + 1, hj⟩ ≤
        X ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨0, hp⟩ ⟨j, Nat.lt_of_succ_lt hj⟩)
    (k₀ : Fin r) (i₀ : Fin p) :
    colTailSum X k₀.1 i₀.1 (j + 1) ≤ colTailSum X k₀.1 (i₀.1 + 1) j := by
  let S₀ : Finset (Fin r × Fin p) := Finset.univ.filter fun x ↦
    x.1.1 < k₀.1 ∨ (x.1.1 = k₀.1 ∧ i₀.1 ≤ x.2.1)
  have hS (b c : ℕ) (hc : c < q) : colTailSum X k₀.1 b c =
      ∑ x ∈ Finset.univ.filter (fun x : Fin r × Fin p ↦
        x.1.1 < k₀.1 ∨ (x.1.1 = k₀.1 ∧ b ≤ x.2.1)), X x.1 x.2 ⟨c, hc⟩ := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hc]
  rw [hS i₀.1 (j + 1) hj, hS (i₀.1 + 1) j (Nat.lt_of_succ_lt hj)]
  let top : Fin r × Fin p := (⟨0, hr⟩, ⟨p - 1, Nat.sub_lt hp one_pos⟩)
  have htop2 : top.2.1 = p - 1 := rfl
  rw [(Finset.sum_subset (Finset.erase_subset top S₀) fun x hx hnx ↦ by
    obtain rfl : x = top := by_contra fun hne ↦ hnx (Finset.mem_erase.mpr ⟨hne, hx⟩)
    exact htop).symm]
  let step (x : Fin r × Fin p) : Fin r × Fin p :=
    if hi : x.2.1 + 1 < p then (x.1, ⟨x.2.1 + 1, hi⟩)
    else (⟨x.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, ⟨0, hp⟩)
  refine Finset.sum_le_sum_of_injOn step (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
    (fun x hx ↦ ?_) fun _ _ _ ↦ h0 _ _ _
  · simp only [Finset.mem_coe, Finset.mem_erase, ne_eq] at hx₁ hx₂
    have := x₁.2.isLt; have := x₂.2.isLt; dsimp only [step] at h; split_ifs at h with h1' h2'
    · exact Prod.ext (Prod.ext_iff.mp h).1 (Fin.ext (by
        have := congrArg (fun z : Fin r × Fin p ↦ z.2.1) h; dsimp at this; omega))
    · exfalso; have := congrArg (fun z : Fin r × Fin p ↦ z.2.1) h; dsimp at this; omega
    · exfalso; have := congrArg (fun z : Fin r × Fin p ↦ z.2.1) h; dsimp at this; omega
    · have : x₁.1.1 ≠ 0 := fun h0' ↦ hx₁.1 (Prod.ext (Fin.ext h0') (Fin.ext (by omega)))
      have : x₂.1.1 ≠ 0 := fun h0' ↦ hx₂.1 (Prod.ext (Fin.ext h0') (Fin.ext (by omega)))
      have := congrArg (fun z : Fin r × Fin p ↦ z.1.1) h; dsimp at this
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [Finset.mem_erase, S₀, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hx
    have := x.2.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, step]; split_ifs
    · rcases hx.2 with h | ⟨h1', h2'⟩ <;> [exact Or.inl h; exact Or.inr ⟨h1', by dsimp; omega⟩]
    · have : x.1.1 ≠ 0 := fun h0' ↦ hx.1 (Prod.ext (Fin.ext h0') (Fin.ext (by omega)))
      exact Or.inl (by dsimp; omega)
  · simp only [Finset.mem_erase, ne_eq] at hx; have := x.2.isLt; dsimp only [step]; split_ifs
    · exact h1 x.1 x.2.1 _
    · have : x.1.1 ≠ 0 := fun h0' ↦ hx.1 (Prod.ext (Fin.ext h0') (Fin.ext (by omega)))
      have hk' : x.1.1 - 1 + 1 < r := by have := x.1.isLt; omega
      rw [show x.1 = ⟨x.1.1 - 1 + 1, hk'⟩ from Fin.ext (by dsimp; omega),
        show x.2 = ⟨p - 1, Nat.sub_lt hp one_pos⟩ from Fin.ext (by dsimp; omega)]
      exact h2 (x.1.1 - 1) hk'

private noncomputable def crConeCenter (p q r : ℕ) :
    {x : Fin r × Fin p × Fin q // isFreeConePos p q r x} → ℝ :=
  fun x ↦ (if x.1.1.1 = 0 then (q * (r - 1) : ℝ) else 0) +
    (4 * (q - x.1.2.2.1 : ℝ) - 2) / (4 * q + 2 : ℝ)

private lemma crCone_ball_subset_crCone {p q r : ℕ} (hp : 0 < p) (hr : 0 < r) (hpq : p ≤ q) :
    ∀ v ∈ Metric.closedBall (crConeCenter p q r) (1 / (4 * q + 2 : ℝ)),
      coneCoordsToTensor p q r v ∈ crCone p q r := by
  intro v hv; let X := coneCoordsToTensor p q r v
  have hqp : (0 : ℝ) < 4 * q + 2 := by positivity
  let base (k : Fin r) : ℝ := if k.1 = 0 then (q * (r - 1) : ℝ) else 0
  have hbd (x : _) : (4 * (q - x.1.2.2.1 : ℝ) - 3) / (4 * q + 2 : ℝ) ≤ v x - base x.1.1 ∧
      v x - base x.1.1 ≤ (4 * (q - x.1.2.2.1 : ℝ) - 1) / (4 * q + 2 : ℝ) := by
    have ⟨hlo, hhi⟩ := abs_le.mp ((dist_le_pi_dist v _ x).trans (Metric.mem_closedBall.mp hv))
    have hc : crConeCenter p q r x = base x.1.1 + (4 * (q - x.1.2.2.1 : ℝ) - 2) / (4 * q + 2) :=
      rfl
    rw [hc] at hlo hhi; constructor <;> linarith [show (4 * (q - x.1.2.2.1 : ℝ) - 3) / (4 * q + 2) =
      (4 * (q - x.1.2.2.1 : ℝ) - 2) / (4 * q + 2) - 1 / (4 * q + 2) by ring, show
      (4 * (q - x.1.2.2.1 : ℝ) - 1) / (4 * q + 2) =
      (4 * (q - x.1.2.2.1 : ℝ) - 2) / (4 * q + 2) + 1 / (4 * q + 2) by ring]
  have hε0 {k : Fin r} {i : Fin p} {j : Fin q} (h : isFreeConePos p q r (k, i, j)) (hk : k.1 = 0) :
      (q * (r - 1) : ℝ) ≤ v ⟨(k, i, j), h⟩ := by
    have : (j.1 : ℝ) + 1 ≤ q := by exact_mod_cast j.isLt
    have := (hbd ⟨_, h⟩).1; simp only [base, hk, ↓reduceIte] at this
    linarith [div_pos (by linarith : 0 < 4 * (q - j.1 : ℝ) - 3) hqp]
  have hεN {k : Fin r} {i : Fin p} {j : Fin q} (h : isFreeConePos p q r (k, i, j)) (hk : k.1 ≠ 0) :
      0 < v ⟨(k, i, j), h⟩ ∧ v ⟨(k, i, j), h⟩ ≤ 1 := by
    have : (j.1 : ℝ) + 1 ≤ q := by exact_mod_cast j.isLt
    have ⟨h1, h2⟩ := hbd ⟨_, h⟩; simp only [base, hk, ↓reduceIte, sub_zero] at h1 h2
    exact ⟨by linarith [div_pos (by linarith : 0 < 4 * (q - j.1 : ℝ) - 3) hqp],
      by linarith [(div_le_one hqp).mpr (by linarith : 4 * (q - j.1 : ℝ) - 1 ≤ 4 * q + 2)]⟩
  have hεm {k₁ k₂ : Fin r} {i₁ i₂ : Fin p} {j₁ j₂ : Fin q} (h₁ : isFreeConePos p q r (k₁, i₁, j₁))
      (h₂ : isFreeConePos p q r (k₂, i₂, j₂)) (hxy : j₁.1 + 1 = j₂.1) :
      v ⟨(k₂, i₂, j₂), h₂⟩ - base k₂ ≤ v ⟨(k₁, i₁, j₁), h₁⟩ - base k₁ := by
    have hsub : (j₂.1 : ℝ) = (j₁.1 : ℝ) + 1 := by exact_mod_cast hxy.symm
    have h1 := (hbd ⟨_, h₂⟩).2; have h2 := (hbd ⟨_, h₁⟩).1; rw [hsub] at h1
    linarith [div_le_div_of_nonneg_right (by linarith :
      4 * ((q : ℝ) - ((j₁.1 : ℝ) + 1)) - 1 ≤ 4 * (q - j₁.1 : ℝ) - 3) hqp.le]
  have hqr0 : (0 : ℝ) ≤ q * (r - 1) :=
    mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr (by exact_mod_cast hr))
  have hv_nn (x : _) : 0 ≤ v x :=
    if hk : x.1.1.1 = 0 then hqr0.trans (hε0 x.2 hk) else (hεN x.2 hk).1.le
  have hv_diag (k : Fin r) {p₁ p₂ : 0 < p} {j₁ j₂ : Fin q}
      (h1 : isFreeConePos p q r (k, ⟨0, p₁⟩, j₁)) (h2 : isFreeConePos p q r (k, ⟨0, p₂⟩, j₂))
      (hj : j₁.1 = j₂.1) : v ⟨(k, ⟨0, p₁⟩, j₁), h1⟩ ≤ v ⟨(k, ⟨0, p₂⟩, j₂), h2⟩ := by
    obtain rfl : j₁ = j₂ := Fin.ext hj; exact le_rfl
  have hX0 (k : Fin r) (i : Fin p) (j : Fin q) : 0 ≤ X k i j := by
    dsimp only [X]; rw [coneCoordsToTensor_apply]; split_ifs with hk
    exacts [hqr0.trans (hε0 _ hk), le_rfl, le_rfl, (hεN _ hk).1.le, le_rfl]
  have hXv : SatisfiesVanishing X := by
    rw [satisfiesVanishing_iff_entries]
    have hc (k : Fin r) (i : Fin p) (j : Fin q) (h : p * (k.1 + 1) < i.1 + j.1 + 1) :
        X k i j = 0 := by
      dsimp only [X]; rw [coneCoordsToTensor_apply]; split_ifs with hk <;>
        first | rfl | (simp [hk] at h; omega)
    exact ⟨hc, fun k i j h ↦ hc k i j (lt_of_le_of_lt (Nat.mul_le_mul_right _ hpq) h)⟩
  have hXc : SatisfiesColIneq X := by
    rw [satisfiesColIneq_iff_colTailSum hX0 (satisfiesVanishing_iff.mp hXv).1]
    intro j hj k₀ i₀; have hj0 := Nat.lt_of_succ_lt hj
    refine colTailSum_le_colTailSum_succ hp hr hX0 hj ?_ (fun k i hi ↦ ?_) (fun k hk ↦ ?_) k₀ i₀
    · exact (satisfiesVanishing_iff_entries.mp hXv).1 ⟨0, hr⟩ ⟨p - 1, Nat.sub_lt hp one_pos⟩
        ⟨j + 1, hj⟩ (by dsimp; omega)
    · dsimp only [X]; rw [coneCoordsToTensor_apply, coneCoordsToTensor_apply]
      by_cases hk : k.1 = 0
      · simp only [dite_eq_left_of_eq_true (eq_true hk)]; split_ifs <;> first
          | exact le_rfl | exact hv_nn _ | exact hv_diag k _ _ (by dsimp; omega)
          | (dsimp at *; omega)
      · rw [dite_eq_right_of_eq_false (eq_false hk), dite_eq_right_of_eq_false (eq_false hk)]
        split_ifs with hvan₁ hvan₂
        · simpa [base, hk] using hεm (k₁ := k) (i₁ := ⟨i + 1, hi⟩) (j₁ := ⟨j, hj0⟩)
            ⟨hvan₂, fun h ↦ absurd h hk⟩ (k₂ := k) (i₂ := ⟨i, Nat.lt_of_succ_lt hi⟩)
            (j₂ := ⟨j + 1, hj⟩) ⟨hvan₁, fun h ↦ absurd h hk⟩ rfl
        · dsimp at hvan₁ hvan₂; omega
        · exact hv_nn _
        · exact le_rfl
    · dsimp only [X]; rw [coneCoordsToTensor_apply, coneCoordsToTensor_apply]
      have hk1 : (⟨k + 1, hk⟩ : Fin r).1 ≠ 0 := Nat.succ_ne_zero k
      rw [dite_eq_right_of_eq_false (eq_false hk1)]
      by_cases hk₀ : k = 0
      · subst hk₀; simp only [dite_eq_left_of_eq_true rfl]; split_ifs with hvan₁ hij hq
        · have : (1 : ℝ) ≤ q := by exact_mod_cast (lt_of_lt_of_le hp hpq)
          have : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
          exact (hεN _ hk1).2.trans ((by nlinarith : (1 : ℝ) ≤ q * (r - 1)).trans (hε0 _ rfl))
        all_goals first | exact le_rfl | exact hv_nn _ | (dsimp at *; omega)
      · have hm1 : p * (k + 1) + p = p * (k + 1 + 1) := (Nat.mul_succ p (k + 1)).symm
        rw [dite_eq_right_of_eq_false (eq_false hk₀)]; split_ifs with hvan₁ hvan₂
        · simpa [base, hk1, hk₀] using hεm (k₁ := ⟨k, Nat.lt_of_succ_lt hk⟩) (i₁ := ⟨0, hp⟩)
            (j₁ := ⟨j, hj0⟩) ⟨hvan₂, fun h ↦ absurd h hk₀⟩ (k₂ := ⟨k + 1, hk⟩)
            (i₂ := ⟨p - 1, Nat.sub_lt hp one_pos⟩) (j₂ := ⟨j + 1, hj⟩)
            ⟨hvan₁, fun h ↦ absurd h hk1⟩ rfl
        · dsimp at hvan₁ hvan₂; omega
        · exact hv_nn _
        · exact le_rfl
  have hXr : SatisfiesRowIneq X := by
    rw [satisfiesRowIneq_iff_colIneq_transpose3, satisfiesColIneq_iff_colTailSum
      (fun k j i ↦ by rw [transpose3_apply]; exact hX0 k i j)
      (satisfiesVanishing_iff.mp (satisfiesVanishing_transpose3_iff.mpr hXv)).1]
    intro i hi k₀ j₀; have hi0 := Nat.lt_of_succ_lt hi; have hq : 0 < q := lt_of_lt_of_le hp hpq
    have htr0 (a b : ℕ) (hb : b < p) : colTailSum (transpose3 X) 0 a b =
        ∑ j : Fin q, if a ≤ j.1 then X ⟨0, hr⟩ ⟨b, hb⟩ j else 0 := by
      simp only [colTailSum, Nat.not_lt_zero, false_or, ite_and,
        dite_eq_left_of_eq_true (eq_true hb), transpose3_apply]
      rw [Finset.sum_eq_single ⟨0, hr⟩ (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hrow0 (a : ℕ) :
        colTailSum (transpose3 X) 0 a (i + 1) ≤ colTailSum (transpose3 X) 0 (a + 1) i := by
      rw [htr0 a (i + 1) hi, htr0 (a + 1) i hi0]
      let S₁ := Finset.univ.filter (fun j : Fin q ↦ a ≤ j.1 ∧ i + 1 + j.1 < p)
      have hS₁ : (∑ j : Fin q, if a ≤ j.1 then X ⟨0, hr⟩ ⟨i + 1, hi⟩ j else 0) =
          ∑ j ∈ S₁, X ⟨0, hr⟩ ⟨i + 1, hi⟩ j := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases ha : a ≤ j.1 <;> by_cases hij : i + 1 + j.1 < p <;>
          simp only [ha, hij, and_self, ↓reduceIte, and_false, false_and]
        exact (satisfiesVanishing_iff_entries.mp hXv).1 ⟨0, hr⟩ ⟨i + 1, hi⟩ j (by dsimp; omega)
      rw [hS₁]
      let step (j : Fin q) : Fin q := if h : j.1 + 1 < q then ⟨j.1 + 1, h⟩ else j
      refine Finset.sum_le_sum_of_injOn step ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
        fun _ _ _ ↦ by split_ifs <;> [exact hX0 _ _ _; exact le_rfl]
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have h1 : j₁.1 + 1 < q := lt_of_lt_of_le (by omega) hpq
        have h2 : j₂.1 + 1 < q := lt_of_lt_of_le (by omega) hpq
        simp only [step, dite_eq_left_of_eq_true (eq_true h1),
          dite_eq_left_of_eq_true (eq_true h2), Fin.ext_iff] at h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj1 : j.1 + 1 < q := lt_of_lt_of_le (by omega) hpq
        have hstep : step j = ⟨j.1 + 1, hj1⟩ := dite_eq_left_of_eq_true (eq_true hj1)
        rw [hstep, ite_eq_left_iff.mpr fun h ↦ by dsimp at h; omega]
        dsimp only [X]; simp only [coneCoordsToTensor_apply, ↓reduceDIte,
          show i + 1 + j.1 < p from hj.2, show i + (j.1 + 1) < p by omega,
          lt_of_lt_of_le hj.2 hpq, lt_of_lt_of_le (by omega : i + (j.1 + 1) < p) hpq]
        exact le_of_eq (congrArg v (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Fin.ext (by ring))))))
    by_cases hk0 : k₀.1 = 0
    · rw [hk0]; exact hrow0 j₀.1
    · have hL : colTailSum (transpose3 X) k₀.1 j₀.1 (i + 1) ≤
          (∑ j : Fin q, X ⟨0, hr⟩ ⟨i + 1, hi⟩ j) +
            ∑ _k ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), ∑ _j : Fin q, (1 : ℝ) := by
        rw [colTailSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))]
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ by
            simp only [dite_eq_left_of_eq_true (eq_true hi), transpose3_apply]
            split_ifs <;> [exact le_rfl; exact hX0 _ _ _])
          (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j _ ↦ by
            have hkne : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
            have hle1 : X k ⟨i + 1, hi⟩ j ≤ 1 := by
              dsimp only [X]
              rw [coneCoordsToTensor_apply, dite_eq_right_of_eq_false (eq_false hkne)]
              split_ifs <;> [exact (hεN _ hkne).2; exact zero_le_one]
            simp only [dite_eq_left_of_eq_true (eq_true hi), transpose3_apply]
            split_ifs <;> [exact hle1; exact zero_le_one])
      have hL1 : ∑ j : Fin q, X ⟨0, hr⟩ ⟨i + 1, hi⟩ j ≤
          ∑ j : Fin q, if 1 ≤ j.1 then X ⟨0, hr⟩ ⟨i, hi0⟩ j else 0 := by
        have h0 := hrow0 0; rw [htr0 0 (i + 1) hi, htr0 1 i hi0] at h0; simpa [Nat.zero_le] using h0
      have hL2 : (∑ _k ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), ∑ _j : Fin q, (1 : ℝ)) ≤
          X ⟨0, hr⟩ ⟨i, hi0⟩ ⟨0, hq⟩ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub hr, Nat.cast_one]
        dsimp only [X]; simp only [coneCoordsToTensor_apply, Nat.add_zero, ↓reduceDIte, hi0,
          lt_of_lt_of_le hi0 hpq]
        rw [mul_comm]; exact hε0 (k := ⟨0, hr⟩) _ rfl
      have hsum : (∑ j : Fin q, if 1 ≤ j.1 then X ⟨0, hr⟩ ⟨i, hi0⟩ j else 0) +
          X ⟨0, hr⟩ ⟨i, hi0⟩ ⟨0, hq⟩ = ∑ j : Fin q, X ⟨0, hr⟩ ⟨i, hi0⟩ j := by
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'; simp [Fin.sum_univ_succ, add_comm]
      have hR : ∑ j : Fin q, X ⟨0, hr⟩ ⟨i, hi0⟩ j ≤
          colTailSum (transpose3 X) k₀.1 (j₀.1 + 1) i := by
        rw [colTailSum]
        refine (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs <;> first | exact le_rfl | (rw [transpose3_apply]; exact hX0 _ _ _))
          (Finset.mem_univ (⟨0, hr⟩ : Fin r))).trans'
          (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by simp [Nat.pos_of_ne_zero hk0, hi0]))
      exact (hL.trans (add_le_add hL1 hL2)).trans (hsum.le.trans hR)
  exact mem_crCone_iff.mpr ⟨hX0, hXv, hXc, hXr⟩

/-- **Dimension of the column-row cone (`prop:dim-crcone`)** for $0 < p$, $0 < r$, and
$p \le q \le p r$: $\dim \mathrm{CR}(p, q; r) = p q r - \binom{p}{2} - \binom{q}{2}$. -/
theorem affineDim_crCone_of_le {p q r : ℕ} (hp : 0 < p) (hr : 0 < r) (hpq : p ≤ q)
    (hqpr : q ≤ p * r) : Convex.affineDim (crCone p q r) = p * q * r - p.choose 2 - q.choose 2 := by
  refine le_antisymm ((affineDim_le_of_subset_vadd_range 0 (coneCoordsToTensor p q r) (crCone p q r)
      fun Y hY ↦ let ⟨v, hv⟩ := crCone_subset_range_coneCoordsToTensor hpq hY; ⟨v, by simp [hv]⟩
      ).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, card_isFreeConePos hp hpq hqpr])) ?_
  have hdim : Convex.affineDim (coneCoordsToTensor p q r ''
      Metric.closedBall (crConeCenter p q r) (1 / (4 * q + 2 : ℝ))) =
      p * q * r - p.choose 2 - q.choose 2 := by
    rw [affineDim_image_injective_linearMap _ (coneCoordsToTensor_injective hpq),
      Convex.affineDim_closedBall_eq_finrank _ (div_pos zero_lt_one (by positivity)),
      Module.finrank_fintype_fun_eq_card, card_isFreeConePos hp hpq hqpr]
  exact hdim ▸ Convex.affineDim_mono fun _ ⟨_, hv, h⟩ ↦ h ▸ crCone_ball_subset_crCone hp hr hpq _ hv

/-- General dimension formula for `crCone p q r` valid for all $p, q, r \in \mathbb{N}$ via
transposition symmetry and redundant-column reduction (`obse:cr-prop` (1), (3),
`prop:dim-crcone`). -/
theorem affineDim_crCone (p q r : ℕ) :
    Convex.affineDim (crCone p q r) =
      let p₀ := min p q; let q₀ := min (max p q) (p₀ * r)
      p₀ * q₀ * r - p₀.choose 2 - q₀.choose 2 := by
  by_cases hpos : 0 < p ∧ 0 < q ∧ 0 < r
  · rcases hpos with ⟨hp, hq, hr⟩
    have hred (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : Convex.affineDim (crCone a b r) =
        a * min b (a * r) * r - a.choose 2 - (min b (a * r)).choose 2 := by
      by_cases hle : b ≤ a * r
      · rw [min_eq_left hle]; exact affineDim_crCone_of_le ha hr hab hle
      · have hgt : a * r < b := Nat.lt_of_not_ge hle; rw [min_eq_right hgt.le]
        have hstep : ∀ d b' : ℕ, a * r ≤ b' → b' - a * r = d →
            Convex.affineDim (crCone a b' r) = Convex.affineDim (crCone a (a * r) r) := by
          intro d; induction d with
          | zero => intro b' _ _; rw [show b' = a * r by omega]
          | succ d ih =>
            intro b' _ _; rw [affineDim_crCone_eq_of_mul_lt (by omega : a * r < b')]
            exact ih (b' - 1) (by omega) (by omega)
        rw [hstep (b - a * r) b hgt.le rfl]
        exact affineDim_crCone_of_le ha hr (Nat.le_mul_of_pos_right a hr) le_rfl
    by_cases hpq : p ≤ q
    · simpa [min_eq_left hpq, max_eq_right hpq] using hred p q hp hpq
    · rw [affineDim_crCone_swap p q r]
      simpa [min_eq_right (by omega : q ≤ p), max_eq_left (by omega : q ≤ p)] using
        hred q p hq (by omega)
  · have hsub : (crCone p q r).Subsingleton := fun X _ Y _ ↦ by
      ext k i j; rcases not_and_or.mp hpos with h0 | h0
      · exact Fin.elim0 ⟨i.1, by omega⟩
      · rcases not_and_or.mp h0 with h1 | h2
        · exact Fin.elim0 ⟨j.1, by omega⟩
        · exact Fin.elim0 ⟨k.1, by omega⟩
    rw [Convex.affineDim_eq_zero_iff_subsingleton.mpr hsub]
    rcases not_and_or.mp hpos with h0 | h0
    · simp [Nat.eq_zero_of_not_pos h0]
    · rcases not_and_or.mp h0 with h1 | h2 <;> simp [Nat.eq_zero_of_not_pos (by assumption)]

/-- Explicit witness tensor in $\mathrm{CR}(3, 6; 2)$ (`ejem:crcone-362`). -/
noncomputable def exampleCone362Witness : Tensor3 3 6 2 ℝ :=
  coneCoordsToTensor 3 6 2 (crConeCenter 3 6 2)

theorem exampleCone362Witness_mem_crCone : exampleCone362Witness ∈ crCone 3 6 2 :=
  crCone_ball_subset_crCone (by decide) (by decide) (by decide) _
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / (4 * (6 : ℕ) + 2)))

theorem exampleCone362Witness_entries :
    exampleCone362Witness 0 0 3 = 0 ∧ exampleCone362Witness 0 1 2 = 0 ∧
      exampleCone362Witness 0 2 1 = 0 ∧ exampleCone362Witness 1 1 5 = 0 ∧
      exampleCone362Witness 1 2 4 = 0 ∧
      exampleCone362Witness 0 1 0 = exampleCone362Witness 0 0 1 ∧
      exampleCone362Witness 0 2 0 = exampleCone362Witness 0 0 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [exampleCone362Witness]

theorem affineDim_crCone_three_six_two : Convex.affineDim (crCone 3 6 2) = 18 := by
  rw [affineDim_crCone_of_le (by decide) (by decide) (by decide) (by decide)]; decide

end ConeDimensionAndExample

end Papers.arxiv_2510_16278
