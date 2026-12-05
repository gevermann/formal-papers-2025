module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2504_05026.Multigrid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Uniform Kuhn Triangulation Multigrid Hierarchy and Support-Inclusion Prolongation

This module formalizes the geometric P1 finite element hierarchy on the uniform 2D Kuhn
triangulation of `(0, 1)²` from Sections 3.2 and 4.2 of Martin Eigel, Cosmas Heiß, and Janina E.
Schütte, *Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`):

1. **Kuhn P1 nodal hat functions (`kuhnHat`, `kuhnBasisHat`)**:
   * Exact piecewise-linear formula on the diagonal-split triangulation `uniformTriMesh`,
     identifying `kuhnHat 2 1 1 = FiniteElement.courantHatUnitSquare2Fun`.
   * Exact open-support (`Function.support`) and closed-support (`tsupport`) characterizations.
2. **Dyadic 2D interior grid refinement `n_c ↦ 2 * n_c + 1` and exact support inclusion**:
   * Equivalence between `Function.support (kuhnBasisHat (2 * n_c + 1) j) ⊆ Function.support
     (kuhnBasisHat n_c i)` (and likewise for `tsupport`) and the 7-point stencil condition
     `kuhnSubSupp n_c j i` (`|dx| ≤ 1 ∧ |dy| ≤ 1 ∧ |dx - dy| ≤ 1`).
   * Explicit counterexample showing the anti-diagonal offset `(dx, dy) = (1, -1)` fails support
     inclusion at `vec2 (13 / 16) (3 / 16)`.
3. **2D Kuhn prolongation matrix `kuhnProlongationMatrix` and `kuhnGridHierarchy`**:
   * Proof of `isSubCompatibleProlongation_kuhn`, exact 7-point formulas for
     `kuhnMonotoneRestriction` (`kuhnMonotoneRestriction_eq_max7`) and transpose restriction
     `Pᵀ *ᵥ r`, and obstacle feasibility preservation for `vcmrIter` on `kuhnGridHierarchy`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Matrix Set TopologicalSpace

namespace Papers.arxiv_2504_05026

/-! ### 1. Uniform Kuhn Triangulation P1 Nodal Hat Functions -/

section KuhnHat

open FiniteElement.TaylorHood

/-- Uniform Kuhn P1 nodal hat function centered at `(m₀ / M, m₁ / M) ∈ ℝ²` on the diagonal-split
grid of mesh size `1 / M` (`(u, v) = (M x₀ - m₀, M x₁ - m₁)`). -/
def kuhnHat (M : ℕ) (m₀ m₁ : ℤ) (x : Vec2) : ℝ :=
  let u : ℝ := (M : ℝ) * x 0 - (m₀ : ℝ)
  let v : ℝ := (M : ℝ) * x 1 - (m₁ : ℝ)
  max 0 (1 - max |u| (max |v| |u - v|))

/-- Definitional unfolding of `kuhnHat`. -/
theorem kuhnHat_def (M : ℕ) (m₀ m₁ : ℤ) (x : Vec2) :
    kuhnHat M m₀ m₁ x =
      let u : ℝ := (M : ℝ) * x 0 - (m₀ : ℝ)
      let v : ℝ := (M : ℝ) * x 1 - (m₁ : ℝ)
      max 0 (1 - max |u| (max |v| |u - v|)) := by
  rw [kuhnHat]

/-- Nonnegativity of `kuhnHat`. -/
theorem kuhnHat_nonneg (M : ℕ) (m₀ m₁ : ℤ) (x : Vec2) : 0 ≤ kuhnHat M m₀ m₁ x :=
  le_max_left _ _

/-- Upper bound `kuhnHat M m₀ m₁ x ≤ 1`. -/
theorem kuhnHat_le_one (M : ℕ) (m₀ m₁ : ℤ) (x : Vec2) : kuhnHat M m₀ m₁ x ≤ 1 := by
  rw [kuhnHat_def]
  exact max_le zero_le_one
    (sub_le_self 1 (le_trans (abs_nonneg _) (le_max_left _ _)))

/-- Continuity of `kuhnHat M m₀ m₁` on `Vec2`. -/
theorem continuous_kuhnHat (M : ℕ) (m₀ m₁ : ℤ) : Continuous (kuhnHat M m₀ m₁) := by
  have c0 : Continuous (fun x : Vec2 ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  have c1 : Continuous (fun x : Vec2 ↦ x 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
  have hu : Continuous (fun x : Vec2 ↦ (M : ℝ) * x 0 - (m₀ : ℝ)) :=
    (continuous_const.mul c0).sub continuous_const
  have hv : Continuous (fun x : Vec2 ↦ (M : ℝ) * x 1 - (m₁ : ℝ)) :=
    (continuous_const.mul c1).sub continuous_const
  refine continuous_const.max (continuous_const.sub ?_)
  exact hu.abs.max (hv.abs.max (hu.sub hv).abs)

/-- At its nodal center `(m₀ / M, m₁ / M)` (`M ≠ 0`), `kuhnHat M m₀ m₁` equals `1`. -/
@[simp]
theorem kuhnHat_center {M : ℕ} (hM : M ≠ 0) (m₀ m₁ : ℤ) :
    kuhnHat M m₀ m₁ (vec2 ((m₀ : ℝ) / M) ((m₁ : ℝ) / M)) = 1 := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [kuhnHat_def]
  simp only [vec2_zero, vec2_one, mul_div_cancel₀ _ hMr, sub_self, abs_zero, max_self, sub_zero]
  norm_num

/-- Open support characterization `0 < kuhnHat M m₀ m₁ x ↔ |u| < 1 ∧ |v| < 1 ∧ |u - v| < 1`. -/
theorem kuhnHat_pos_iff (M : ℕ) (m₀ m₁ : ℤ) (x : Vec2) :
    0 < kuhnHat M m₀ m₁ x ↔
      |(M : ℝ) * x 0 - (m₀ : ℝ)| < 1 ∧
      |(M : ℝ) * x 1 - (m₁ : ℝ)| < 1 ∧
      |((M : ℝ) * x 0 - (m₀ : ℝ)) - ((M : ℝ) * x 1 - (m₁ : ℝ))| < 1 := by
  rw [kuhnHat_def]
  simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos, max_lt_iff]

/-- Set-membership characterization of `Function.support (kuhnHat M m₀ m₁)`. -/
theorem mem_support_kuhnHat_iff (M : ℕ) (m₀ m₁ : ℤ) (x : Vec2) :
    x ∈ Function.support (kuhnHat M m₀ m₁) ↔
      |(M : ℝ) * x 0 - (m₀ : ℝ)| < 1 ∧
      |(M : ℝ) * x 1 - (m₁ : ℝ)| < 1 ∧
      |((M : ℝ) * x 0 - (m₀ : ℝ)) - ((M : ℝ) * x 1 - (m₁ : ℝ))| < 1 := by
  have hne_iff : kuhnHat M m₀ m₁ x ≠ 0 ↔ 0 < kuhnHat M m₀ m₁ x :=
    ⟨fun hne ↦ lt_of_le_of_ne (kuhnHat_nonneg M m₀ m₁ x) (Ne.symm hne), ne_of_gt⟩
  rw [Function.mem_support, hne_iff, kuhnHat_pos_iff]

/-- Closed topological support characterization `x ∈ tsupport (kuhnHat M m₀ m₁)` (`M ≠ 0`). -/
theorem mem_tsupport_kuhnHat_iff {M : ℕ} (hM : M ≠ 0) (m₀ m₁ : ℤ) (x : Vec2) :
    x ∈ tsupport (kuhnHat M m₀ m₁) ↔
      |(M : ℝ) * x 0 - (m₀ : ℝ)| ≤ 1 ∧
      |(M : ℝ) * x 1 - (m₁ : ℝ)| ≤ 1 ∧
      |((M : ℝ) * x 0 - (m₀ : ℝ)) - ((M : ℝ) * x 1 - (m₁ : ℝ))| ≤ 1 := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  let S : Set Vec2 :=
    {y | |(M : ℝ) * y 0 - (m₀ : ℝ)| ≤ 1 ∧
      |(M : ℝ) * y 1 - (m₁ : ℝ)| ≤ 1 ∧
      |((M : ℝ) * y 0 - (m₀ : ℝ)) - ((M : ℝ) * y 1 - (m₁ : ℝ))| ≤ 1}
  have hS_closed : IsClosed S := by
    have c0 : Continuous (fun y : Vec2 ↦ y 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
    have c1 : Continuous (fun y : Vec2 ↦ y 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
    have hu : Continuous (fun y : Vec2 ↦ (M : ℝ) * y 0 - (m₀ : ℝ)) :=
      (continuous_const.mul c0).sub continuous_const
    have hv : Continuous (fun y : Vec2 ↦ (M : ℝ) * y 1 - (m₁ : ℝ)) :=
      (continuous_const.mul c1).sub continuous_const
    exact (isClosed_le hu.abs continuous_const).inter
      ((isClosed_le hv.abs continuous_const).inter
        (isClosed_le (hu.sub hv).abs continuous_const))
  constructor
  · intro hx
    have hsub : Function.support (kuhnHat M m₀ m₁) ⊆ S := by
      intro y hy
      rw [mem_support_kuhnHat_iff] at hy
      exact ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    exact closure_minimal hsub hS_closed hx
  · rintro ⟨hu, hv, huv⟩
    let x0 : Vec2 := vec2 ((m₀ : ℝ) / M) ((m₁ : ℝ) / M)
    let seq : ℕ → Vec2 := fun k ↦
      (1 - ((k : ℝ) + 2)⁻¹) • x + ((k : ℝ) + 2)⁻¹ • x0
    have hseq_mem : ∀ k : ℕ, seq k ∈ Function.support (kuhnHat M m₀ m₁) := by
      intro k
      rw [mem_support_kuhnHat_iff]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have ht_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr hk_pos
      have ht_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hs_pos : 0 < 1 - ((k : ℝ) + 2)⁻¹ := sub_pos.mpr ht_lt
      have hs_lt : 1 - ((k : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 ht_pos
      have hu_seq : (M : ℝ) * seq k 0 - (m₀ : ℝ) =
          (1 - ((k : ℝ) + 2)⁻¹) * ((M : ℝ) * x 0 - (m₀ : ℝ)) := by
        simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x0, vec2_zero]
        field_simp [hMr]
        ring
      have hv_seq : (M : ℝ) * seq k 1 - (m₁ : ℝ) =
          (1 - ((k : ℝ) + 2)⁻¹) * ((M : ℝ) * x 1 - (m₁ : ℝ)) := by
        simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x0, vec2_one]
        field_simp [hMr]
        ring
      have huv_seq : ((M : ℝ) * seq k 0 - (m₀ : ℝ)) - ((M : ℝ) * seq k 1 - (m₁ : ℝ)) =
          (1 - ((k : ℝ) + 2)⁻¹) *
            (((M : ℝ) * x 0 - (m₀ : ℝ)) - ((M : ℝ) * x 1 - (m₁ : ℝ))) := by
        rw [hu_seq, hv_seq]
        ring
      rw [huv_seq, hu_seq, hv_seq, abs_mul, abs_mul, abs_mul, abs_of_pos hs_pos]
      refine ⟨?_, ?_, ?_⟩
      · exact (mul_le_of_le_one_right hs_pos.le hu).trans_lt hs_lt
      · exact (mul_le_of_le_one_right hs_pos.le hv).trans_lt hs_lt
      · exact (mul_le_of_le_one_right hs_pos.le huv).trans_lt hs_lt
    have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds x) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • x) Filter.atTop
          (nhds ((1 - (0 : ℝ)) • x)) :=
        (tendsto_const_nhds.sub hinv_tendsto).smul tendsto_const_nhds
      have h2 : Filter.Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹) • x0) Filter.atTop
          (nhds ((0 : ℝ) • x0)) :=
        hinv_tendsto.smul tendsto_const_nhds
      simpa using h1.add h2
    exact mem_closure_of_tendsto hseq_tendsto (Filter.Eventually.of_forall hseq_mem)

/-- Exact identification of `kuhnHat 2 1 1` with the central Courant nodal hat function
`FiniteElement.courantHatUnitSquare2Fun`. -/
theorem kuhnHat_2_1_1_eq_courantHat :
    kuhnHat 2 1 1 = FiniteElement.courantHatUnitSquare2Fun := by
  ext x
  rw [kuhnHat_def, FiniteElement.courantHatUnitSquare2Fun_def]
  simp only [Nat.cast_ofNat, Int.cast_one]
  set a : ℝ := 2 * x 0 - 1
  set b : ℝ := 2 * x 1 - 1
  have hab : a - b = 2 * x 0 - 2 * x 1 := by
    dsimp only [a, b]
    ring
  have hinner :
      min (min (2 * x 0) (2 * x 1))
        (min (min (2 - 2 * x 0) (2 - 2 * x 1))
          (min (1 - 2 * x 0 + 2 * x 1) (1 + 2 * x 0 - 2 * x 1))) =
      1 - max |a| (max |b| |a - b|) := by
    let M := min (min (2 * x 0) (2 * x 1))
      (min (min (2 - 2 * x 0) (2 - 2 * x 1))
        (min (1 - 2 * x 0 + 2 * x 1) (1 + 2 * x 0 - 2 * x 1)))
    have hM1 : M ≤ 2 * x 0 := (min_le_left _ _).trans (min_le_left _ _)
    have hM2 : M ≤ 2 * x 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hM3 : M ≤ 2 - 2 * x 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hM4 : M ≤ 2 - 2 * x 1 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hM5 : M ≤ 1 - 2 * x 0 + 2 * x 1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hM6 : M ≤ 1 + 2 * x 0 - 2 * x 1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    change M = 1 - max |a| (max |b| |a - b|)
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
    · have ha1 : -a ≤ max |a| (max |b| |a - b|) :=
        (neg_le_abs a).trans (le_max_left _ _)
      have ha2 : a ≤ max |a| (max |b| |a - b|) :=
        (le_abs_self a).trans (le_max_left _ _)
      have hb1 : -b ≤ max |a| (max |b| |a - b|) :=
        (neg_le_abs b).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hb2 : b ≤ max |a| (max |b| |a - b|) :=
        (le_abs_self b).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hab1 : -(a - b) ≤ max |a| (max |b| |a - b|) :=
        (neg_le_abs (a - b)).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hab2 : a - b ≤ max |a| (max |b| |a - b|) :=
        (le_abs_self (a - b)).trans ((le_max_right _ _).trans (le_max_right _ _))
      refine le_min (le_min ?_ ?_) (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;> linarith
  rw [hinner]

end KuhnHat

/-! ### 2. Dyadic 2D Refinement `n_c ↦ 2 * n_c + 1` and Exact Support Inclusion -/

section DyadicSupportAndProlongation

open FiniteElement.TaylorHood

/-- Interior vertex `( (p.1 + 1)/(n + 1), (p.2 + 1)/(n + 1) ) ∈ (0, 1)²` on the uniform
`(n + 1) × (n + 1)` grid. -/
noncomputable def kuhnNode (n : ℕ) (p : Fin n × Fin n) : Vec2 :=
  vec2 (((p.1.1 : ℝ) + 1) / ((n : ℝ) + 1)) (((p.2.1 : ℝ) + 1) / ((n : ℝ) + 1))

/-- Definitional unfolding of `kuhnNode`. -/
theorem kuhnNode_def (n : ℕ) (p : Fin n × Fin n) :
    kuhnNode n p =
      vec2 (((p.1.1 : ℝ) + 1) / ((n : ℝ) + 1)) (((p.2.1 : ℝ) + 1) / ((n : ℝ) + 1)) := by
  rw [kuhnNode]

/-- Basis nodal hat function `λ_idx` on the uniform `(n + 1) × (n + 1)` Kuhn triangulation,
indexed by interior grid coordinates `idx : Fin (n * n)`. -/
def kuhnBasisHat (n : ℕ) (idx : Fin (n * n)) : Vec2 → ℝ :=
  let p := finProdFinEquiv.symm idx
  kuhnHat (n + 1) ((p.1.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1)

/-- Definitional unfolding of `kuhnBasisHat`. -/
theorem kuhnBasisHat_def (n : ℕ) (idx : Fin (n * n)) :
    kuhnBasisHat n idx =
      let p := finProdFinEquiv.symm idx
      kuhnHat (n + 1) ((p.1.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1) := by
  rw [kuhnBasisHat]

/-- Dyadic offset pair `(dx, dy)` between fine interior index `j` and coarse interior index `i`
(`dx = j₀ - (2 i₀ + 1)`, `dy = j₁ - (2 i₁ + 1)`). -/
def kuhnOffset (n_c : ℕ) (j : Fin ((2 * n_c + 1) * (2 * n_c + 1)))
    (i : Fin (n_c * n_c)) : ℤ × ℤ :=
  let pf := finProdFinEquiv.symm j
  let pc := finProdFinEquiv.symm i
  ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1), (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1))

/-- Definitional unfolding of `kuhnOffset`. -/
theorem kuhnOffset_def (n_c : ℕ) (j : Fin ((2 * n_c + 1) * (2 * n_c + 1)))
    (i : Fin (n_c * n_c)) :
    kuhnOffset n_c j i =
      let pf := finProdFinEquiv.symm j
      let pc := finProdFinEquiv.symm i
      ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1), (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) := by
  rw [kuhnOffset]

/-- Exact support-inclusion relation on the 2D uniform Kuhn dyadic refinement
`n_c ↦ 2 * n_c + 1`: `|dx| ≤ 1 ∧ |dy| ≤ 1 ∧ |dx - dy| ≤ 1` (the 7-point stencil). -/
def kuhnSubSupp (n_c : ℕ) (j : Fin ((2 * n_c + 1) * (2 * n_c + 1)))
    (i : Fin (n_c * n_c)) : Prop :=
  let d := kuhnOffset n_c j i
  |d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧ |d.1 - d.2| ≤ 1

/-- Definitional unfolding of `kuhnSubSupp`. -/
theorem kuhnSubSupp_def (n_c : ℕ) (j : Fin ((2 * n_c + 1) * (2 * n_c + 1)))
    (i : Fin (n_c * n_c)) :
    kuhnSubSupp n_c j i ↔
      let d := kuhnOffset n_c j i
      |d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧ |d.1 - d.2| ≤ 1 :=
  Iff.rfl

/-- Every coarse interior node `i` has a fine child `j = (2 * i₀ + 1, 2 * i₁ + 1)` satisfying
`kuhnSubSupp n_c j i`. -/
theorem kuhnSubSupp_nonempty (n_c : ℕ) (i : Fin (n_c * n_c)) :
    ∃ j : Fin ((2 * n_c + 1) * (2 * n_c + 1)), kuhnSubSupp n_c j i := by
  let pc := finProdFinEquiv.symm i
  let pf : Fin (2 * n_c + 1) × Fin (2 * n_c + 1) :=
    (⟨2 * pc.1.1 + 1, by omega⟩, ⟨2 * pc.2.1 + 1, by omega⟩)
  refine ⟨finProdFinEquiv pf, ?_⟩
  rw [kuhnSubSupp_def, kuhnOffset_def, Equiv.symm_apply_apply]
  change |(((2 * pc.1.1 + 1 : ℕ) : ℤ) - (2 * (pc.1.1 : ℤ) + 1))| ≤ 1 ∧
    |(((2 * pc.2.1 + 1 : ℕ) : ℤ) - (2 * (pc.2.1 : ℤ) + 1))| ≤ 1 ∧
    |((((2 * pc.1.1 + 1 : ℕ) : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
      (((2 * pc.2.1 + 1 : ℕ) : ℤ) - (2 * (pc.2.1 : ℤ) + 1)))| ≤ 1
  push_cast
  norm_num

private lemma kuhnBasisHat_fine_coord_rel (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) (x : Vec2) :
    let d := kuhnOffset n_c j i
    let pf := finProdFinEquiv.symm j
    let pc := finProdFinEquiv.symm i
    (((2 * n_c + 1 + 1 : ℕ) : ℝ) * x 0 - (((pf.1.1 : ℤ) + 1 : ℤ) : ℝ) =
      2 * (((n_c + 1 : ℕ) : ℝ) * x 0 - (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ)) - (d.1 : ℝ)) ∧
    (((2 * n_c + 1 + 1 : ℕ) : ℝ) * x 1 - (((pf.2.1 : ℤ) + 1 : ℤ) : ℝ) =
      2 * (((n_c + 1 : ℕ) : ℝ) * x 1 - (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ)) - (d.2 : ℝ)) := by
  dsimp only [kuhnOffset]
  push_cast
  constructor <;> ring

private lemma kuhnSubSupp_of_fine_center_in_coarse (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c))
    (h : kuhnNode (2 * n_c + 1) (finProdFinEquiv.symm j) ∈
      Function.support (kuhnBasisHat n_c i)) :
    kuhnSubSupp n_c j i := by
  rw [kuhnBasisHat_def, mem_support_kuhnHat_iff] at h
  set pf := finProdFinEquiv.symm j
  set pc := finProdFinEquiv.symm i
  set d := kuhnOffset n_c j i
  have hM : ((2 * n_c + 1 : ℕ) : ℝ) + 1 = 2 * (((n_c : ℕ) : ℝ) + 1) := by
    push_cast
    ring
  have hM_ne : ((n_c : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hu : ((n_c + 1 : ℕ) : ℝ) * kuhnNode (2 * n_c + 1) pf 0 -
      (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ) = (d.1 : ℝ) / 2 := by
    rw [kuhnNode, vec2_zero, Nat.cast_add, Nat.cast_one, hM]
    dsimp only [d, kuhnOffset, pf, pc]
    push_cast
    field_simp [hM_ne]
    ring
  have hv : ((n_c + 1 : ℕ) : ℝ) * kuhnNode (2 * n_c + 1) pf 1 -
      (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ) = (d.2 : ℝ) / 2 := by
    rw [kuhnNode, vec2_one, Nat.cast_add, Nat.cast_one, hM]
    dsimp only [d, kuhnOffset, pf, pc]
    push_cast
    field_simp [hM_ne]
    ring
  have huv : (((n_c + 1 : ℕ) : ℝ) * kuhnNode (2 * n_c + 1) pf 0 -
      (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ)) -
      (((n_c + 1 : ℕ) : ℝ) * kuhnNode (2 * n_c + 1) pf 1 -
      (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ)) = ((d.1 - d.2 : ℤ) : ℝ) / 2 := by
    rw [hu, hv]
    push_cast
    ring
  obtain ⟨h1, h2, h3⟩ := h
  change |((n_c + 1 : ℕ) : ℝ) * kuhnNode (2 * n_c + 1) pf 0 - (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ)| < 1
    at h1
  change |((n_c + 1 : ℕ) : ℝ) * kuhnNode (2 * n_c + 1) pf 1 - (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ)| < 1
    at h2
  rw [hu] at h1
  rw [hv] at h2
  have h3' : |((d.1 - d.2 : ℤ) : ℝ) / 2| < 1 := by
    simpa only [← huv] using h3
  have hd1 : |d.1| < 2 := by
    have hr : |(d.1 : ℝ)| < 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_one (by norm_num)] at h1
      exact h1
    exact_mod_cast hr
  have hd2 : |d.2| < 2 := by
    have hr : |(d.2 : ℝ)| < 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_one (by norm_num)] at h2
      exact h2
    exact_mod_cast hr
  have hd3 : |d.1 - d.2| < 2 := by
    have hr : |((d.1 - d.2 : ℤ) : ℝ)| < 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_one (by norm_num)] at h3'
      exact h3'
    exact_mod_cast hr
  rw [kuhnSubSupp_def]
  dsimp only [d] at hd1 hd2 hd3 ⊢
  rw [abs_lt] at hd1 hd2 hd3
  simp only [abs_le]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Exact characterization of open support inclusion on the 2D Kuhn dyadic refinement
`n_c ↦ 2 * n_c + 1`:
`Function.support (kuhnBasisHat (2 * n_c + 1) j) ⊆ Function.support (kuhnBasisHat n_c i) ↔
  kuhnSubSupp n_c j i`. -/
theorem support_kuhnBasisHat_subset_iff (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) :
    Function.support (kuhnBasisHat (2 * n_c + 1) j) ⊆ Function.support (kuhnBasisHat n_c i) ↔
      kuhnSubSupp n_c j i := by
  constructor
  · intro hsub
    apply kuhnSubSupp_of_fine_center_in_coarse
    apply hsub
    rw [kuhnBasisHat_def, kuhnNode_def, Function.mem_support]
    have hc := kuhnHat_center (Nat.succ_ne_zero (2 * n_c + 1))
      (((finProdFinEquiv.symm j).1.1 : ℤ) + 1) (((finProdFinEquiv.symm j).2.1 : ℤ) + 1)
    push_cast at hc ⊢
    exact ne_of_eq_of_ne hc one_ne_zero
  · intro hsupp x hx
    rw [kuhnBasisHat_def, mem_support_kuhnHat_iff] at hx ⊢
    obtain ⟨hd1, hd2, hd3⟩ := hsupp
    obtain ⟨hr0, hr1⟩ := kuhnBasisHat_fine_coord_rel n_c j i x
    set u_c : ℝ := ((n_c + 1 : ℕ) : ℝ) * x 0 -
      ((((finProdFinEquiv.symm i).1.1 : ℤ) + 1 : ℤ) : ℝ)
    set v_c : ℝ := ((n_c + 1 : ℕ) : ℝ) * x 1 -
      ((((finProdFinEquiv.symm i).2.1 : ℤ) + 1 : ℤ) : ℝ)
    have hdx_le : |((kuhnOffset n_c j i).1 : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast hd1
    have hdy_le : |((kuhnOffset n_c j i).2 : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast hd2
    have hdz_le : |(((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast hd3
    have hfx1 : |2 * u_c - ((kuhnOffset n_c j i).1 : ℝ)| < 1 := by
      simpa only [← hr0] using hx.1
    have hfx2 : |2 * v_c - ((kuhnOffset n_c j i).2 : ℝ)| < 1 := by
      simpa only [← hr1] using hx.2.1
    have hfx3 : |2 * (u_c - v_c) -
        (((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)| < 1 := by
      have heq : (2 * (u_c - v_c) -
          (((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)) =
          (2 * u_c - ((kuhnOffset n_c j i).1 : ℝ)) -
            (2 * v_c - ((kuhnOffset n_c j i).2 : ℝ)) := by
        push_cast
        ring
      rw [heq, ← hr0, ← hr1]
      exact hx.2.2
    have hu_lt : |u_c| < 1 := by
      have htri : |2 * u_c| ≤ |2 * u_c - ((kuhnOffset n_c j i).1 : ℝ)| +
          |((kuhnOffset n_c j i).1 : ℝ)| := by
        calc
          |2 * u_c| = |(2 * u_c - ((kuhnOffset n_c j i).1 : ℝ)) +
              ((kuhnOffset n_c j i).1 : ℝ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hv_lt : |v_c| < 1 := by
      have htri : |2 * v_c| ≤ |2 * v_c - ((kuhnOffset n_c j i).2 : ℝ)| +
          |((kuhnOffset n_c j i).2 : ℝ)| := by
        calc
          |2 * v_c| = |(2 * v_c - ((kuhnOffset n_c j i).2 : ℝ)) +
              ((kuhnOffset n_c j i).2 : ℝ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have huv_lt : |u_c - v_c| < 1 := by
      have htri : |2 * (u_c - v_c)| ≤
          |2 * (u_c - v_c) -
            (((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)| +
          |(((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)| := by
        calc
          |2 * (u_c - v_c)| = |(2 * (u_c - v_c) -
              (((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)) +
              (((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)| := by
            push_cast
            ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    exact ⟨hu_lt, hv_lt, huv_lt⟩

/-- Exact characterization of closed topological support inclusion `tsupport (λ_j^f) ⊆
tsupport (λ_i^c)` on the 2D Kuhn dyadic refinement `n_c ↦ 2 * n_c + 1`. -/
theorem tsupport_kuhnBasisHat_subset_iff (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) :
    tsupport (kuhnBasisHat (2 * n_c + 1) j) ⊆ tsupport (kuhnBasisHat n_c i) ↔
      kuhnSubSupp n_c j i := by
  constructor
  · intro hsub
    by_contra hnot
    let pf := finProdFinEquiv.symm j
    let pc := finProdFinEquiv.symm i
    let d := kuhnOffset n_c j i
    have hnot' : ¬ (|d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧ |d.1 - d.2| ≤ 1) := hnot
    have hM : ((2 * n_c + 1 : ℕ) : ℝ) + 1 = 2 * (((n_c : ℕ) : ℝ) + 1) := by
      push_cast
      ring
    have hM_ne : ((n_c : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hMf_ne : ((2 * n_c + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    let sgn : ℤ → ℝ := fun z ↦ if 0 ≤ z then (1 / 4 : ℝ) else (-1 / 4 : ℝ)
    let δ₀ : ℝ := sgn d.1
    let δ₁ : ℝ := if |d.1| ≤ 1 ∧ |d.2| ≤ 1 then -sgn (d.1 - d.2) else sgn d.2
    have hδ₀_abs : |δ₀| = 1 / 4 := by
      dsimp only [δ₀, sgn]
      split_ifs <;> norm_num
    have hδ₁_abs : |δ₁| = 1 / 4 := by
      dsimp only [δ₁, sgn]
      split_ifs <;> norm_num
    let x : Vec2 :=
      vec2 ((((pf.1.1 : ℤ) + 1 : ℝ) + δ₀) / ((2 * n_c + 1 + 1 : ℕ) : ℝ))
           ((((pf.2.1 : ℤ) + 1 : ℝ) + δ₁) / ((2 * n_c + 1 + 1 : ℕ) : ℝ))
    have hx_fine : x ∈ tsupport (kuhnBasisHat (2 * n_c + 1) j) := by
      apply subset_closure
      rw [kuhnBasisHat_def, mem_support_kuhnHat_iff]
      have hx0 : ((2 * n_c + 1 + 1 : ℕ) : ℝ) * x 0 - (((pf.1.1 : ℤ) + 1 : ℤ) : ℝ) = δ₀ := by
        simp only [x, vec2_zero]
        push_cast
        field_simp [hMf_ne]
        ring
      have hx1 : ((2 * n_c + 1 + 1 : ℕ) : ℝ) * x 1 - (((pf.2.1 : ℤ) + 1 : ℤ) : ℝ) = δ₁ := by
        simp only [x, vec2_one]
        push_cast
        field_simp [hMf_ne]
        ring
      change |((2 * n_c + 1 + 1 : ℕ) : ℝ) * x 0 - (((pf.1.1 : ℤ) + 1 : ℤ) : ℝ)| < 1 ∧ _
      rw [hx0, hx1]
      refine ⟨by linarith [hδ₀_abs], by linarith [hδ₁_abs], ?_⟩
      calc
        |δ₀ - δ₁| ≤ |δ₀| + |δ₁| := abs_sub _ _
        _ = 1 / 2 := by linarith [hδ₀_abs, hδ₁_abs]
        _ < 1 := by norm_num
    have hx_coarse := hsub hx_fine
    rw [kuhnBasisHat_def, mem_tsupport_kuhnHat_iff (Nat.succ_ne_zero n_c)] at hx_coarse
    have huc : ((n_c + 1 : ℕ) : ℝ) * x 0 - (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ) =
        ((d.1 : ℝ) + δ₀) / 2 := by
      dsimp only [x]
      rw [vec2_zero, show ((2 * n_c + 1 + 1 : ℕ) : ℝ) = 2 * ((n_c + 1 : ℕ) : ℝ) by
        push_cast; ring]
      dsimp only [d, kuhnOffset, pf, pc]
      push_cast
      field_simp [hM_ne]
      ring
    have hvc : ((n_c + 1 : ℕ) : ℝ) * x 1 - (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ) =
        ((d.2 : ℝ) + δ₁) / 2 := by
      dsimp only [x]
      rw [vec2_one, show ((2 * n_c + 1 + 1 : ℕ) : ℝ) = 2 * ((n_c + 1 : ℕ) : ℝ) by
        push_cast; ring]
      dsimp only [d, kuhnOffset, pf, pc]
      push_cast
      field_simp [hM_ne]
      ring
    obtain ⟨hc0, hc1, hc2⟩ := hx_coarse
    change |((n_c + 1 : ℕ) : ℝ) * x 0 - (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ)| ≤ 1 at hc0
    change |((n_c + 1 : ℕ) : ℝ) * x 1 - (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ)| ≤ 1 at hc1
    rw [huc] at hc0
    rw [hvc] at hc1
    by_cases hd1 : |d.1| ≤ 1
    · by_cases hd2 : |d.2| ≤ 1
      · have hd3 : ¬ (|d.1 - d.2| ≤ 1) := fun h ↦ hnot' ⟨hd1, hd2, h⟩
        rw [abs_le] at hd1 hd2 hd3
        have hd3' : d.1 - d.2 ≤ -2 ∨ 2 ≤ d.1 - d.2 := by omega
        have hδ₁_val : δ₁ = -sgn (d.1 - d.2) :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨abs_le.mpr hd1, abs_le.mpr hd2⟩ h
        have hcomb : (((n_c + 1 : ℕ) : ℝ) * x 0 - (((pc.1.1 : ℤ) + 1 : ℤ) : ℝ)) -
            (((n_c + 1 : ℕ) : ℝ) * x 1 - (((pc.2.1 : ℤ) + 1 : ℤ) : ℝ)) =
            ((d.1 - d.2 : ℤ) : ℝ) / 2 + (δ₀ - δ₁) / 2 := by
          rw [huc, hvc]
          push_cast
          ring
        rw [hcomb] at hc2
        rcases hd3' with hneg | hpos
        · have hdz : ((d.1 - d.2 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast hneg
          have hδ₀_val : δ₀ = -1 / 4 := by
            dsimp only [δ₀, sgn]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
          have hsgn : δ₁ = 1 / 4 := by
            rw [hδ₁_val]
            dsimp only [sgn]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega]
            norm_num
          have habs := le_trans (by linarith : 1 + 1 / 4 ≤ -(((d.1 - d.2 : ℤ) : ℝ) / 2 +
            (δ₀ - δ₁) / 2)) (le_trans (neg_le_abs _) hc2)
          linarith
        · have hdz : (2 : ℝ) ≤ ((d.1 - d.2 : ℤ) : ℝ) := by exact_mod_cast hpos
          have hδ₀_val : δ₀ = 1 / 4 := by
            dsimp only [δ₀, sgn]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ d.1) h
          have hsgn : δ₁ = -1 / 4 := by
            rw [hδ₁_val]
            dsimp only [sgn]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ d.1 - d.2) h]
            norm_num
          have habs := le_trans (by linarith : 1 + 1 / 4 ≤ ((d.1 - d.2 : ℤ) : ℝ) / 2 +
            (δ₀ - δ₁) / 2) (le_trans (le_abs_self _) hc2)
          linarith
      · rw [abs_le] at hd2
        have hd2' : d.2 ≤ -2 ∨ 2 ≤ d.2 := by omega
        have hδ₁_val : δ₁ = sgn d.2 :=
          ite_eq_right_iff.mpr fun h ↦ absurd (abs_le.mp h.2) hd2
        rcases hd2' with hneg | hpos
        · have hd2r : (d.2 : ℝ) ≤ -2 := by exact_mod_cast hneg
          have h1 : δ₁ = -1 / 4 := by
            rw [hδ₁_val]
            dsimp only [sgn]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
          have hle : (9 / 8 : ℝ) ≤ -(((d.2 : ℝ) + δ₁) / 2) := by linarith
          linarith [le_trans hle (le_trans (neg_le_abs _) hc1)]
        · have hd2r : (2 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast hpos
          have h1 : δ₁ = 1 / 4 := by
            rw [hδ₁_val]
            dsimp only [sgn]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ d.2) h
          have hle : (9 / 8 : ℝ) ≤ ((d.2 : ℝ) + δ₁) / 2 := by linarith
          linarith [le_trans hle (le_trans (le_abs_self _) hc1)]
    · rw [abs_le] at hd1
      have hd1' : d.1 ≤ -2 ∨ 2 ≤ d.1 := by omega
      rcases hd1' with hneg | hpos
      · have hd1r : (d.1 : ℝ) ≤ -2 := by exact_mod_cast hneg
        have h1 : δ₀ = -1 / 4 := by
          dsimp only [δ₀, sgn]
          exact ite_eq_right_iff.mpr fun h ↦ by omega
        have hle : (9 / 8 : ℝ) ≤ -(((d.1 : ℝ) + δ₀) / 2) := by linarith
        linarith [le_trans hle (le_trans (neg_le_abs _) hc0)]
      · have hd1r : (2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast hpos
        have h1 : δ₀ = 1 / 4 := by
          dsimp only [δ₀, sgn]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ d.1) h
        have hle : (9 / 8 : ℝ) ≤ ((d.1 : ℝ) + δ₀) / 2 := by linarith
        linarith [le_trans hle (le_trans (le_abs_self _) hc0)]
  · intro hsupp
    exact closure_mono ((support_kuhnBasisHat_subset_iff n_c j i).mpr hsupp)

/-- Explicit witness that the anti-diagonal fine neighbor `(dx, dy) = (1, -1)` at `vec2 (13/16)
(3/16)` lies inside `Function.support` of fine hat `(2, 0)` on `n_f = 3`, yet outside `tsupport`
of coarse hat `(0, 0)` on `n_c = 1`. -/
theorem kuhn_antidiagonal_not_subSupp_witness :
    let i : Fin (1 * 1) := finProdFinEquiv (0, 0)
    let j : Fin (3 * 3) := finProdFinEquiv (⟨2, by decide⟩, ⟨0, by decide⟩)
    kuhnOffset 1 j i = (1, -1) ∧
    ¬ kuhnSubSupp 1 j i ∧
    vec2 (13 / 16 : ℝ) (3 / 16) ∈ Function.support (kuhnBasisHat 3 j) ∧
    vec2 (13 / 16 : ℝ) (3 / 16) ∉ tsupport (kuhnBasisHat 1 i) := by
  intro i j
  have hoff : kuhnOffset 1 j i = (1, -1) := by
    simp [kuhnOffset, i, j]
  have hnot : ¬ kuhnSubSupp 1 j i := by
    rw [kuhnSubSupp_def, hoff]
    norm_num
  have hfin : vec2 (13 / 16 : ℝ) (3 / 16) ∈ Function.support (kuhnBasisHat 3 j) := by
    rw [kuhnBasisHat_def, mem_support_kuhnHat_iff]
    simp only [j, Equiv.symm_apply_apply, vec2_zero, vec2_one]
    norm_num
  have hcoarse : vec2 (13 / 16 : ℝ) (3 / 16) ∉ tsupport (kuhnBasisHat 1 i) := by
    rw [kuhnBasisHat_def, mem_tsupport_kuhnHat_iff (by norm_num)]
    simp only [i, Equiv.symm_apply_apply, vec2_zero, vec2_one]
    norm_num
  exact ⟨hoff, hnot, hfin, hcoarse⟩

/-- Prolongation matrix `P : Matrix (Fin ((2 * n_c + 1)^2)) (Fin (n_c^2)) ℝ` evaluating coarse
Kuhn basis hat functions `kuhnBasisHat n_c i` at fine interior nodes `kuhnNode (2 * n_c + 1) j`. -/
noncomputable def kuhnProlongationMatrix (n_c : ℕ) :
    Matrix (Fin ((2 * n_c + 1) * (2 * n_c + 1))) (Fin (n_c * n_c)) ℝ :=
  Matrix.of fun j i ↦ kuhnBasisHat n_c i (kuhnNode (2 * n_c + 1) (finProdFinEquiv.symm j))

/-- Entrywise formula for `kuhnProlongationMatrix n_c j i` in terms of `kuhnOffset n_c j i`. -/
theorem kuhnProlongationMatrix_apply_eq (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) :
    kuhnProlongationMatrix n_c j i =
      let d := kuhnOffset n_c j i
      max 0 (1 - max |(d.1 : ℝ) / 2| (max |(d.2 : ℝ) / 2| |((d.1 - d.2 : ℤ) : ℝ) / 2|)) := by
  dsimp only [kuhnProlongationMatrix, Matrix.of_apply, kuhnBasisHat, kuhnHat, kuhnNode,
    kuhnOffset]
  have hM : ((2 * n_c + 1 : ℕ) : ℝ) + 1 = 2 * (((n_c : ℕ) : ℝ) + 1) := by
    push_cast
    ring
  have hM_ne : ((n_c : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  simp only [vec2_zero, vec2_one]
  rw [hM]
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
  have hu : ((n_c : ℝ) + 1) * ((((finProdFinEquiv.symm j).1.1 : ℝ) + 1) /
      (2 * ((n_c : ℝ) + 1))) - (((finProdFinEquiv.symm i).1.1 : ℤ) + 1 : ℝ) =
      ((((finProdFinEquiv.symm j).1.1 : ℤ) -
        (2 * ((finProdFinEquiv.symm i).1.1 : ℤ) + 1) : ℤ) : ℝ) / 2 := by
    push_cast
    field_simp [hM_ne]
    ring
  have hv : ((n_c : ℝ) + 1) * ((((finProdFinEquiv.symm j).2.1 : ℝ) + 1) /
      (2 * ((n_c : ℝ) + 1))) - (((finProdFinEquiv.symm i).2.1 : ℤ) + 1 : ℝ) =
      ((((finProdFinEquiv.symm j).2.1 : ℤ) -
        (2 * ((finProdFinEquiv.symm i).2.1 : ℤ) + 1) : ℤ) : ℝ) / 2 := by
    push_cast
    field_simp [hM_ne]
    ring
  have huv : ((((finProdFinEquiv.symm j).1.1 : ℤ) -
        (2 * ((finProdFinEquiv.symm i).1.1 : ℤ) + 1) : ℤ) : ℝ) / 2 -
      ((((finProdFinEquiv.symm j).2.1 : ℤ) -
        (2 * ((finProdFinEquiv.symm i).2.1 : ℤ) + 1) : ℤ) : ℝ) / 2 =
      ((((finProdFinEquiv.symm j).1.1 : ℤ) - (2 * ((finProdFinEquiv.symm i).1.1 : ℤ) + 1) -
        (((finProdFinEquiv.symm j).2.1 : ℤ) -
          (2 * ((finProdFinEquiv.symm i).2.1 : ℤ) + 1)) : ℤ) : ℝ) / 2 := by
    push_cast
    ring
  rw [hu, hv, huv]

/-- Nonnegativity of all entries of `kuhnProlongationMatrix`. -/
theorem kuhnProlongationMatrix_nonneg (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) :
    0 ≤ kuhnProlongationMatrix n_c j i :=
  kuhnHat_nonneg _ _ _ _

/-- Exact positivity iff support inclusion for `kuhnProlongationMatrix`:
`0 < kuhnProlongationMatrix n_c j i ↔ kuhnSubSupp n_c j i`. -/
theorem kuhnProlongationMatrix_pos_iff (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) :
    0 < kuhnProlongationMatrix n_c j i ↔ kuhnSubSupp n_c j i := by
  constructor
  · intro hpos
    exact kuhnSubSupp_of_fine_center_in_coarse n_c j i
      (Function.mem_support.mpr hpos.ne')
  · intro hsupp
    rw [kuhnProlongationMatrix_apply_eq]
    obtain ⟨hd1, hd2, hd3⟩ := hsupp
    have h1 : |(kuhnOffset n_c j i).1| ≤ (1 : ℤ) := hd1
    have h2 : |(kuhnOffset n_c j i).2| ≤ (1 : ℤ) := hd2
    have h3 : |(kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2| ≤ (1 : ℤ) := hd3
    have h1r : |((kuhnOffset n_c j i).1 : ℝ) / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |((kuhnOffset n_c j i).1 : ℝ)| ≤ 1 := by exact_mod_cast h1
      linarith
    have h2r : |((kuhnOffset n_c j i).2 : ℝ) / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |((kuhnOffset n_c j i).2 : ℝ)| ≤ 1 := by exact_mod_cast h2
      linarith
    have h3r : |(((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ) / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |(((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast h3
      linarith
    have hmax : max |((kuhnOffset n_c j i).1 : ℝ) / 2|
        (max |((kuhnOffset n_c j i).2 : ℝ) / 2|
          |(((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ) / 2|) ≤ 1 / 2 :=
      max_le h1r (max_le h2r h3r)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Exact stencil value of `kuhnProlongationMatrix n_c j i`: `1` at `(0, 0)`, `1/2` at the 6
non-zero neighbors in `kuhnSubSupp`, and `0` elsewhere. -/
theorem kuhnProlongationMatrix_eq_of_offsets (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c)) :
    kuhnProlongationMatrix n_c j i =
      let d := kuhnOffset n_c j i
      if d = (0, 0) then 1
      else if |d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧ |d.1 - d.2| ≤ 1 then (1 / 2 : ℝ)
      else 0 := by
  by_cases h0 : kuhnOffset n_c j i = (0, 0)
  · rw [kuhnProlongationMatrix_apply_eq, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    by_cases hs : kuhnSubSupp n_c j i
    · have hs' : |(kuhnOffset n_c j i).1| ≤ 1 ∧ |(kuhnOffset n_c j i).2| ≤ 1 ∧
          |(kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2| ≤ 1 := hs
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h, kuhnProlongationMatrix_apply_eq]
      obtain ⟨hd1, hd2, hd3⟩ := hs'
      have hne : (kuhnOffset n_c j i).1 ≠ 0 ∨ (kuhnOffset n_c j i).2 ≠ 0 := by
        by_contra! h
        exact h0 (Prod.ext h.1 h.2)
      have hmax_eq : max |((kuhnOffset n_c j i).1 : ℝ) / 2|
          (max |((kuhnOffset n_c j i).2 : ℝ) / 2|
            |(((kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2 : ℤ) : ℝ) / 2|) = 1 / 2 := by
        refine le_antisymm ?_ ?_
        · refine max_le ?_ (max_le ?_ ?_)
          all_goals
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hle : ∀ z : ℤ, |z| ≤ 1 → |(z : ℝ)| ≤ 1 := fun z hz ↦ by exact_mod_cast hz
          · linarith [hle _ hd1]
          · linarith [hle _ hd2]
          · linarith [hle _ hd3]
        · rcases hne with h1 | h2
          · refine le_trans ?_ (le_max_left _ _)
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1_abs : (1 : ℤ) ≤ |(kuhnOffset n_c j i).1| := by
              rcases lt_or_ge (kuhnOffset n_c j i).1 0 with hlt | hge
              · rw [abs_of_neg hlt]; omega
              · rw [abs_of_nonneg hge]; omega
            have : (1 : ℝ) ≤ |((kuhnOffset n_c j i).1 : ℝ)| := by exact_mod_cast h1_abs
            linarith
          · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h2_abs : (1 : ℤ) ≤ |(kuhnOffset n_c j i).2| := by
              rcases lt_or_ge (kuhnOffset n_c j i).2 0 with hlt | hge
              · rw [abs_of_neg hlt]; omega
              · rw [abs_of_nonneg hge]; omega
            have : (1 : ℝ) ≤ |((kuhnOffset n_c j i).2 : ℝ)| := by exact_mod_cast h2_abs
            linarith
      dsimp only
      rw [hmax_eq]
      norm_num
    · have hnot : ¬ (|(kuhnOffset n_c j i).1| ≤ 1 ∧ |(kuhnOffset n_c j i).2| ≤ 1 ∧
          |(kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2| ≤ 1) := hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hle0 : kuhnProlongationMatrix n_c j i ≤ 0 := by
        by_contra! hgt
        exact hs ((kuhnProlongationMatrix_pos_iff n_c j i).mp hgt)
      exact le_antisymm hle0 (kuhnProlongationMatrix_nonneg n_c j i)

private lemma kuhnProlongationMatrix_row_sum_le_one (n_c : ℕ)
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) :
    ∑ i : Fin (n_c * n_c), kuhnProlongationMatrix n_c j i ≤ 1 := by
  let pf := finProdFinEquiv.symm j
  let q₀ := pf.1.1 / 2
  let q₁ := pf.2.1 / 2
  let r₀ := pf.1.1 % 2
  let r₁ := pf.2.1 % 2
  have hj₀ : pf.1.1 = 2 * q₀ + r₀ := (Nat.div_add_mod _ 2).symm
  have hj₁ : pf.2.1 = 2 * q₁ + r₁ := (Nat.div_add_mod _ 2).symm
  have hr₀ : r₀ = 0 ∨ r₀ = 1 := Nat.mod_two_eq_zero_or_one pf.1.1
  have hr₁ : r₁ = 0 ∨ r₁ = 1 := Nat.mod_two_eq_zero_or_one pf.2.1
  have hsum_split : ∀ (S : Finset (Fin (n_c * n_c))),
      (∀ i : Fin (n_c * n_c), i ∉ S → kuhnProlongationMatrix n_c j i = 0) →
      ∑ i : Fin (n_c * n_c), kuhnProlongationMatrix n_c j i =
        ∑ i ∈ S, kuhnProlongationMatrix n_c j i := fun S hzero ↦
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hzero i hi).symm
  rcases hr₀ with hr0 | hr0 <;> rcases hr₁ with hr1 | hr1
  · -- (0, 0): at most (q₀ - 1, q₁ - 1) and (q₀, q₁) with weight ≤ 1/2 each
    let S : Finset (Fin (n_c * n_c)) :=
      Finset.univ.filter fun i ↦
        let pc := finProdFinEquiv.symm i
        (pc.1.1 = q₀ ∧ pc.2.1 = q₁) ∨ (pc.1.1 + 1 = q₀ ∧ pc.2.1 + 1 = q₁)
    have hzero : ∀ i : Fin (n_c * n_c), i ∉ S → kuhnProlongationMatrix n_c j i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < kuhnProlongationMatrix n_c j i :=
        lt_of_le_of_ne (kuhnProlongationMatrix_nonneg n_c j i) (Ne.symm hne)
      obtain ⟨hd1, hd2, hd3⟩ := (kuhnProlongationMatrix_pos_iff n_c j i).mp hpos
      rw [abs_le] at hd1 hd2 hd3
      set pc := finProdFinEquiv.symm i
      change -1 ≤ (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ∧
        (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ≤ 1 at hd1
      change -1 ≤ (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ∧
        (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ≤ 1 at hd2
      change -1 ≤ ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ∧
        ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ≤ 1 at hd3
      have hmem : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        change (pc.1.1 = q₀ ∧ pc.2.1 = q₁) ∨ (pc.1.1 + 1 = q₀ ∧ pc.2.1 + 1 = q₁)
        omega
      exact hi hmem
    have hcard : S.card ≤ 2 := by
      have hsub : S ⊆
          (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
            (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁) ∪
          (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
            (finProdFinEquiv.symm i).1.1 + 1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 + 1 = q₁) := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      have hc1 : (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
          (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (ha.1.trans hb.1.symm))
          (Fin.ext (ha.2.trans hb.2.symm)))
      have hc2 : (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
          (finProdFinEquiv.symm i).1.1 + 1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 + 1 = q₁).card ≤
          1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hle_half : ∀ i : Fin (n_c * n_c), kuhnProlongationMatrix n_c j i ≤ 1 / 2 := by
      intro i
      rw [kuhnProlongationMatrix_eq_of_offsets]
      have hne0 : kuhnOffset n_c j i ≠ (0, 0) := by
        intro heq
        have h1 : (pf.1.1 : ℤ) - (2 * ((finProdFinEquiv.symm i).1.1 : ℤ) + 1) = 0 :=
          congrArg Prod.fst heq
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
      split_ifs <;> norm_num
    rw [hsum_split S hzero]
    calc
      ∑ i ∈ S, kuhnProlongationMatrix n_c j i
        ≤ ∑ _i ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle_half i
      _ = (S.card : ℝ) * (1 / 2 : ℝ) := by simp
      _ ≤ (2 : ℝ) * (1 / 2 : ℝ) := by gcongr; exact_mod_cast hcard
      _ = 1 := by norm_num
  · -- (0, 1): at most (q₀ - 1, q₁) and (q₀, q₁) with weight ≤ 1/2 each
    let S : Finset (Fin (n_c * n_c)) :=
      Finset.univ.filter fun i ↦
        let pc := finProdFinEquiv.symm i
        (pc.1.1 = q₀ ∧ pc.2.1 = q₁) ∨ (pc.1.1 + 1 = q₀ ∧ pc.2.1 = q₁)
    have hzero : ∀ i : Fin (n_c * n_c), i ∉ S → kuhnProlongationMatrix n_c j i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < kuhnProlongationMatrix n_c j i :=
        lt_of_le_of_ne (kuhnProlongationMatrix_nonneg n_c j i) (Ne.symm hne)
      obtain ⟨hd1, hd2, hd3⟩ := (kuhnProlongationMatrix_pos_iff n_c j i).mp hpos
      rw [abs_le] at hd1 hd2 hd3
      set pc := finProdFinEquiv.symm i
      change -1 ≤ (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ∧
        (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ≤ 1 at hd1
      change -1 ≤ (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ∧
        (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ≤ 1 at hd2
      change -1 ≤ ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ∧
        ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ≤ 1 at hd3
      have hmem : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        change (pc.1.1 = q₀ ∧ pc.2.1 = q₁) ∨ (pc.1.1 + 1 = q₀ ∧ pc.2.1 = q₁)
        omega
      exact hi hmem
    have hcard : S.card ≤ 2 := by
      have hsub : S ⊆
          (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
            (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁) ∪
          (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
            (finProdFinEquiv.symm i).1.1 + 1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁) := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      have hc1 : (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
          (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (ha.1.trans hb.1.symm))
          (Fin.ext (ha.2.trans hb.2.symm)))
      have hc2 : (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
          (finProdFinEquiv.symm i).1.1 + 1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (by omega))
          (Fin.ext (ha.2.trans hb.2.symm)))
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hle_half : ∀ i : Fin (n_c * n_c), kuhnProlongationMatrix n_c j i ≤ 1 / 2 := by
      intro i
      rw [kuhnProlongationMatrix_eq_of_offsets]
      have hne0 : kuhnOffset n_c j i ≠ (0, 0) := by
        intro heq
        have h1 : (pf.1.1 : ℤ) - (2 * ((finProdFinEquiv.symm i).1.1 : ℤ) + 1) = 0 :=
          congrArg Prod.fst heq
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
      split_ifs <;> norm_num
    rw [hsum_split S hzero]
    calc
      ∑ i ∈ S, kuhnProlongationMatrix n_c j i
        ≤ ∑ _i ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle_half i
      _ = (S.card : ℝ) * (1 / 2 : ℝ) := by simp
      _ ≤ (2 : ℝ) * (1 / 2 : ℝ) := by gcongr; exact_mod_cast hcard
      _ = 1 := by norm_num
  · -- (1, 0): at most (q₀, q₁ - 1) and (q₀, q₁) with weight ≤ 1/2 each
    let S : Finset (Fin (n_c * n_c)) :=
      Finset.univ.filter fun i ↦
        let pc := finProdFinEquiv.symm i
        (pc.1.1 = q₀ ∧ pc.2.1 = q₁) ∨ (pc.1.1 = q₀ ∧ pc.2.1 + 1 = q₁)
    have hzero : ∀ i : Fin (n_c * n_c), i ∉ S → kuhnProlongationMatrix n_c j i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < kuhnProlongationMatrix n_c j i :=
        lt_of_le_of_ne (kuhnProlongationMatrix_nonneg n_c j i) (Ne.symm hne)
      obtain ⟨hd1, hd2, hd3⟩ := (kuhnProlongationMatrix_pos_iff n_c j i).mp hpos
      rw [abs_le] at hd1 hd2 hd3
      set pc := finProdFinEquiv.symm i
      change -1 ≤ (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ∧
        (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ≤ 1 at hd1
      change -1 ≤ (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ∧
        (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ≤ 1 at hd2
      change -1 ≤ ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ∧
        ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ≤ 1 at hd3
      have hmem : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        change (pc.1.1 = q₀ ∧ pc.2.1 = q₁) ∨ (pc.1.1 = q₀ ∧ pc.2.1 + 1 = q₁)
        omega
      exact hi hmem
    have hcard : S.card ≤ 2 := by
      have hsub : S ⊆
          (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
            (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁) ∪
          (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
            (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 + 1 = q₁) := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      have hc1 : (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
          (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (ha.1.trans hb.1.symm))
          (Fin.ext (ha.2.trans hb.2.symm)))
      have hc2 : (Finset.univ.filter fun i : Fin (n_c * n_c) ↦
          (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 + 1 = q₁).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (ha.1.trans hb.1.symm))
          (Fin.ext (by omega)))
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hle_half : ∀ i : Fin (n_c * n_c), kuhnProlongationMatrix n_c j i ≤ 1 / 2 := by
      intro i
      rw [kuhnProlongationMatrix_eq_of_offsets]
      have hne0 : kuhnOffset n_c j i ≠ (0, 0) := by
        intro heq
        have h2 : (pf.2.1 : ℤ) - (2 * ((finProdFinEquiv.symm i).2.1 : ℤ) + 1) = 0 :=
          congrArg Prod.snd heq
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
      split_ifs <;> norm_num
    rw [hsum_split S hzero]
    calc
      ∑ i ∈ S, kuhnProlongationMatrix n_c j i
        ≤ ∑ _i ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle_half i
      _ = (S.card : ℝ) * (1 / 2 : ℝ) := by simp
      _ ≤ (2 : ℝ) * (1 / 2 : ℝ) := by gcongr; exact_mod_cast hcard
      _ = 1 := by norm_num
  · -- (1, 1): at most (q₀, q₁) with weight ≤ 1
    let S : Finset (Fin (n_c * n_c)) :=
      Finset.univ.filter fun i ↦
        (finProdFinEquiv.symm i).1.1 = q₀ ∧ (finProdFinEquiv.symm i).2.1 = q₁
    have hzero : ∀ i : Fin (n_c * n_c), i ∉ S → kuhnProlongationMatrix n_c j i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < kuhnProlongationMatrix n_c j i :=
        lt_of_le_of_ne (kuhnProlongationMatrix_nonneg n_c j i) (Ne.symm hne)
      obtain ⟨hd1, hd2, hd3⟩ := (kuhnProlongationMatrix_pos_iff n_c j i).mp hpos
      rw [abs_le] at hd1 hd2 hd3
      set pc := finProdFinEquiv.symm i
      change -1 ≤ (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ∧
        (pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1) ≤ 1 at hd1
      change -1 ≤ (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ∧
        (pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1) ≤ 1 at hd2
      change -1 ≤ ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ∧
        ((pf.1.1 : ℤ) - (2 * (pc.1.1 : ℤ) + 1)) -
        ((pf.2.1 : ℤ) - (2 * (pc.2.1 : ℤ) + 1)) ≤ 1 at hd3
      have hmem : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        change pc.1.1 = q₀ ∧ pc.2.1 = q₁
        omega
      exact hi hmem
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (ha.1.trans hb.1.symm))
        (Fin.ext (ha.2.trans hb.2.symm)))
    rw [hsum_split S hzero]
    calc
      ∑ i ∈ S, kuhnProlongationMatrix n_c j i
        ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ kuhnHat_le_one _ _ _ _
      _ = (S.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard

/-- The uniform 2D Kuhn prolongation matrix `kuhnProlongationMatrix n_c` satisfies
`IsSubCompatibleProlongation` with the exact geometric support-inclusion relation
`kuhnSubSupp n_c`. -/
theorem isSubCompatibleProlongation_kuhn (n_c : ℕ) :
    IsSubCompatibleProlongation (kuhnProlongationMatrix n_c) (kuhnSubSupp n_c) :=
  ⟨kuhnProlongationMatrix_nonneg n_c,
    kuhnProlongationMatrix_row_sum_le_one n_c,
    fun j i hpos ↦ (kuhnProlongationMatrix_pos_iff n_c j i).mp hpos⟩

end DyadicSupportAndProlongation

/-! ### 3. 7-Point Monotone Restriction, Transpose Restriction, and `kuhnGridHierarchy` -/

section KuhnHierarchy

/-- 2D Kuhn monotone restriction operator `R_ℓ^{\max} : Fin ((2 n_c + 1)^2) → ℝ` → `Fin (n_c^2) → ℝ`
taking the maximum over the 7 support-included fine neighbors `kuhnSubSupp n_c j i`. -/
noncomputable def kuhnMonotoneRestriction (n_c : ℕ) :
    (Fin ((2 * n_c + 1) * (2 * n_c + 1)) → ℝ) → (Fin (n_c * n_c) → ℝ) :=
  monotoneRestriction (kuhnSubSupp n_c) (kuhnSubSupp_nonempty n_c)

/-- Exact 7-point formula for `kuhnMonotoneRestriction` at coarse interior coordinate `(oh, ow)`:
the maximum over `(kh, kw) ∈ {(0,0), (0,1), (1,0), (1,1), (1,2), (2,1), (2,2)}` evaluated at fine
grid coordinate `(2 * oh + kh, 2 * ow + kw)` (excluding the anti-diagonal corners `(2, 0)` and
`(0, 2)`). -/
theorem kuhnMonotoneRestriction_eq_max7 (n_c : ℕ)
    (u : Fin ((2 * n_c + 1) * (2 * n_c + 1)) → ℝ) (oh ow : Fin n_c) :
    let idx : Fin 3 → Fin 3 → Fin ((2 * n_c + 1) * (2 * n_c + 1)) := fun kh kw ↦
      finProdFinEquiv (⟨2 * oh.1 + kh.1, by omega⟩, ⟨2 * ow.1 + kw.1, by omega⟩)
    kuhnMonotoneRestriction n_c u (finProdFinEquiv (oh, ow)) =
      max (u (idx 0 0))
        (max (u (idx 0 1))
          (max (u (idx 1 0))
            (max (u (idx 1 1))
              (max (u (idx 1 2))
                (max (u (idx 2 1)) (u (idx 2 2))))))) := by
  intro idx
  have hsub : ∀ kh kw : Fin 3,
      (kuhnSubSupp n_c (idx kh kw) (finProdFinEquiv (oh, ow)) ↔
        (kh.1 = 0 ∧ kw.1 = 0) ∨ (kh.1 = 0 ∧ kw.1 = 1) ∨ (kh.1 = 1 ∧ kw.1 = 0) ∨
        (kh.1 = 1 ∧ kw.1 = 1) ∨ (kh.1 = 1 ∧ kw.1 = 2) ∨ (kh.1 = 2 ∧ kw.1 = 1) ∨
        (kh.1 = 2 ∧ kw.1 = 2)) := by
    intro kh kw
    simp only [kuhnSubSupp_def, kuhnOffset, idx, Equiv.symm_apply_apply, abs_le]
    omega
  have hmem : ∀ j : Fin ((2 * n_c + 1) * (2 * n_c + 1)),
      kuhnSubSupp n_c j (finProdFinEquiv (oh, ow)) →
      j = idx 0 0 ∨ j = idx 0 1 ∨ j = idx 1 0 ∨ j = idx 1 1 ∨
      j = idx 1 2 ∨ j = idx 2 1 ∨ j = idx 2 2 := by
    intro j hj
    rw [kuhnSubSupp_def] at hj
    dsimp only [kuhnOffset] at hj
    simp only [Equiv.symm_apply_apply, abs_le] at hj
    have hj_eq : j = finProdFinEquiv (finProdFinEquiv.symm j) :=
      (Equiv.apply_symm_apply finProdFinEquiv j).symm
    obtain ⟨hd1, hd2, hd3⟩ := hj
    set pf := finProdFinEquiv.symm j
    have h1 : pf.1.1 = 2 * oh.1 ∨ pf.1.1 = 2 * oh.1 + 1 ∨ pf.1.1 = 2 * oh.1 + 2 := by omega
    have h2 : pf.2.1 = 2 * ow.1 ∨ pf.2.1 = 2 * ow.1 + 1 ∨ pf.2.1 = 2 * ow.1 + 2 := by omega
    have hdiag : ¬ (pf.1.1 = 2 * oh.1 ∧ pf.2.1 = 2 * ow.1 + 2) ∧
        ¬ (pf.1.1 = 2 * oh.1 + 2 ∧ pf.2.1 = 2 * ow.1) := by omega
    rw [hj_eq]
    rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
    · exact Or.inl (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb)))
    · exact Or.inr (Or.inl (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb))))
    · exact absurd ⟨ha, hb⟩ hdiag.1
    · exact Or.inr (Or.inr (Or.inl
        (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb)))))))
    · exact absurd ⟨ha, hb⟩ hdiag.2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (congrArg finProdFinEquiv (Prod.ext (Fin.ext ha) (Fin.ext hb))))))))
  refine le_antisymm ?_ ?_
  · rw [kuhnMonotoneRestriction, monotoneRestriction_le_iff]
    intro j hj
    rcases hmem j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  · refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
    · exact le_monotoneRestriction_of_subSupp u ((hsub 0 0).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact le_monotoneRestriction_of_subSupp u ((hsub 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact le_monotoneRestriction_of_subSupp u
        ((hsub 1 0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact le_monotoneRestriction_of_subSupp u
        ((hsub 1 1).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact le_monotoneRestriction_of_subSupp u
        ((hsub 1 2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact le_monotoneRestriction_of_subSupp u
        ((hsub 2 1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · exact le_monotoneRestriction_of_subSupp u
        ((hsub 2 2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))

/-- Exact 7-point weighted-restriction formula for `(kuhnProlongationMatrix n_c)ᵀ *ᵥ r` at
coarse interior index `(oh, ow)`. -/
theorem transpose_kuhnProlongationMatrix_mulVec_apply (n_c : ℕ)
    (r : Fin ((2 * n_c + 1) * (2 * n_c + 1)) → ℝ) (oh ow : Fin n_c) :
    let idx : Fin 3 → Fin 3 → Fin ((2 * n_c + 1) * (2 * n_c + 1)) := fun kh kw ↦
      finProdFinEquiv (⟨2 * oh.1 + kh.1, by omega⟩, ⟨2 * ow.1 + kw.1, by omega⟩)
    ((kuhnProlongationMatrix n_c)ᵀ *ᵥ r) (finProdFinEquiv (oh, ow)) =
      r (idx 1 1) +
        (1 / 2 : ℝ) * (r (idx 0 0) + r (idx 0 1) + r (idx 1 0) +
          r (idx 1 2) + r (idx 2 1) + r (idx 2 2)) := by
  intro idx
  let S : Finset (Fin ((2 * n_c + 1) * (2 * n_c + 1))) :=
    {idx 1 1, idx 0 0, idx 0 1, idx 1 0, idx 1 2, idx 2 1, idx 2 2}
  have hzero : ∀ j : Fin ((2 * n_c + 1) * (2 * n_c + 1)), j ∉ S →
      kuhnProlongationMatrix n_c j (finProdFinEquiv (oh, ow)) * r j = 0 := by
    intro j hj
    have hnot : ¬ kuhnSubSupp n_c j (finProdFinEquiv (oh, ow)) := by
      intro hsupp
      rw [kuhnSubSupp_def] at hsupp
      dsimp only [kuhnOffset] at hsupp
      simp only [Equiv.symm_apply_apply, abs_le] at hsupp
      obtain ⟨hd1, hd2, hd3⟩ := hsupp
      set pf := finProdFinEquiv.symm j
      have hj_eq : j = finProdFinEquiv pf := (Equiv.apply_symm_apply finProdFinEquiv j).symm
      have h1 : pf.1.1 = 2 * oh.1 ∨ pf.1.1 = 2 * oh.1 + 1 ∨ pf.1.1 = 2 * oh.1 + 2 := by omega
      have h2 : pf.2.1 = 2 * ow.1 ∨ pf.2.1 = 2 * ow.1 + 1 ∨ pf.2.1 = 2 * ow.1 + 2 := by omega
      have hdiag : ¬ (pf.1.1 = 2 * oh.1 ∧ pf.2.1 = 2 * ow.1 + 2) ∧
          ¬ (pf.1.1 = 2 * oh.1 + 2 ∧ pf.2.1 = 2 * ow.1) := by omega
      have hmem_pair : ∀ kh kw : Fin 3,
          pf.1.1 = 2 * oh.1 + kh.1 → pf.2.1 = 2 * ow.1 + kw.1 →
          finProdFinEquiv pf = idx kh kw := by
        intro kh kw hkh hkw
        exact congrArg finProdFinEquiv (Prod.ext (Fin.ext hkh) (Fin.ext hkw))
      apply hj
      rw [hj_eq]
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
      · exact Or.inr (Or.inl (hmem_pair 0 0 ha hb))
      · exact Or.inr (Or.inr (Or.inl (hmem_pair 0 1 ha hb)))
      · exact absurd ⟨ha, hb⟩ hdiag.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hmem_pair 1 0 ha hb))))
      · exact Or.inl (hmem_pair 1 1 ha hb)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmem_pair 1 2 ha hb)))))
      · exact absurd ⟨ha, hb⟩ hdiag.2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmem_pair 2 1 ha hb))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmem_pair 2 2 ha hb))))))
    have hle : kuhnProlongationMatrix n_c j (finProdFinEquiv (oh, ow)) = 0 :=
      le_antisymm (by_contra fun hgt ↦ hnot ((kuhnProlongationMatrix_pos_iff _ _ _).mp
        (lt_of_le_of_ne (kuhnProlongationMatrix_nonneg _ _ _) (Ne.symm (not_le.mp hgt |>.ne')))))
        (kuhnProlongationMatrix_nonneg _ _ _)
    rw [hle, zero_mul]
  have hP_val : ∀ kh kw : Fin 3,
      (kh = 1 ∧ kw = 1 →
        kuhnProlongationMatrix n_c (idx kh kw) (finProdFinEquiv (oh, ow)) = 1) ∧
      ((kh, kw) ∈ ({(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)} : Set (Fin 3 × Fin 3)) →
        kuhnProlongationMatrix n_c (idx kh kw) (finProdFinEquiv (oh, ow)) = 1 / 2) := by
    intro kh kw
    rw [kuhnProlongationMatrix_eq_of_offsets]
    simp only [kuhnOffset, idx, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · intro hmem
      have hne0 : (((2 * oh.1 + kh.1 : ℕ) : ℤ) - (2 * (oh.1 : ℤ) + 1),
          ((2 * ow.1 + kw.1 : ℕ) : ℤ) - (2 * (ow.1 : ℤ) + 1)) ≠ (0, 0) := by
        rcases hmem with h | h | h | h | h | h <;> cases h <;>
          (intro heq; have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega)
      have hsten : |((2 * oh.1 + kh.1 : ℕ) : ℤ) - (2 * (oh.1 : ℤ) + 1)| ≤ 1 ∧
          |((2 * ow.1 + kw.1 : ℕ) : ℤ) - (2 * (ow.1 : ℤ) + 1)| ≤ 1 ∧
          |(((2 * oh.1 + kh.1 : ℕ) : ℤ) - (2 * (oh.1 : ℤ) + 1)) -
            (((2 * ow.1 + kw.1 : ℕ) : ℤ) - (2 * (ow.1 : ℤ) + 1))| ≤ 1 := by
        rcases hmem with h | h | h | h | h | h <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
          (simp only [abs_le, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hsten hnot]
  have h_inj : ∀ a b c d : Fin 3, idx a b = idx c d → a = c ∧ b = d := by
    intro a b c d heq
    have hpair := finProdFinEquiv.injective heq
    have hf1 := congrArg (fun p ↦ p.1.1) hpair
    have hf2 := congrArg (fun p ↦ p.2.1) hpair
    dsimp only [idx] at hf1 hf2
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rw [mulVec, dotProduct]
  simp only [transpose_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hzero j hj]
  have hn11 : idx 1 1 ∉ ({idx 0 0, idx 0 1, idx 1 0, idx 1 2, idx 2 1, idx 2 2} :
      Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h) <;> obtain ⟨ha, hb⟩ := h_inj _ _ _ _ h <;> contradiction
  have hn00 : idx 0 0 ∉ ({idx 0 1, idx 1 0, idx 1 2, idx 2 1, idx 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h) <;> obtain ⟨ha, hb⟩ := h_inj _ _ _ _ h <;> contradiction
  have hn01 : idx 0 1 ∉ ({idx 1 0, idx 1 2, idx 2 1, idx 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> obtain ⟨ha, hb⟩ := h_inj _ _ _ _ h <;> contradiction
  have hn10 : idx 1 0 ∉ ({idx 1 2, idx 2 1, idx 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> obtain ⟨ha, hb⟩ := h_inj _ _ _ _ h <;> contradiction
  have hn12 : idx 1 2 ∉ ({idx 2 1, idx 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> obtain ⟨ha, hb⟩ := h_inj _ _ _ _ h <;> contradiction
  have hn21 : idx 2 1 ∉ ({idx 2 2} : Finset _) := by
    simp only [Finset.mem_singleton]
    intro h
    obtain ⟨ha, hb⟩ := h_inj _ _ _ _ h
    contradiction
  simp only [S]
  rw [Finset.sum_insert hn11, Finset.sum_insert hn00, Finset.sum_insert hn01,
    Finset.sum_insert hn10, Finset.sum_insert hn12, Finset.sum_insert hn21,
    Finset.sum_singleton]
  rw [(hP_val 1 1).1 ⟨rfl, rfl⟩,
    (hP_val 0 0).2 (by simp),
    (hP_val 0 1).2 (by simp),
    (hP_val 1 0).2 (by simp),
    (hP_val 1 2).2 (by simp),
    (hP_val 2 1).2 (by simp),
    (hP_val 2 2).2 (by simp)]
  ring

/-- Interior grid width `n_ℓ = 2^ℓ * (n₀ + 1) - 1` at multigrid level `ℓ` starting from coarsest
interior width `n₀`. -/
@[expose] def kuhnLevelDim (n₀ ℓ : ℕ) : ℕ :=
  2 ^ ℓ * (n₀ + 1) - 1

/-- Base level `kuhnLevelDim n₀ 0 = n₀`. -/
@[simp]
theorem kuhnLevelDim_zero (n₀ : ℕ) : kuhnLevelDim n₀ 0 = n₀ := by
  simp [kuhnLevelDim]

/-- Dyadic recurrence `kuhnLevelDim n₀ (ℓ + 1) = 2 * kuhnLevelDim n₀ ℓ + 1`. -/
@[simp]
theorem kuhnLevelDim_succ (n₀ ℓ : ℕ) :
    kuhnLevelDim n₀ (ℓ + 1) = 2 * kuhnLevelDim n₀ ℓ + 1 := by
  have hpos : 0 < 2 ^ ℓ * (n₀ + 1) := Nat.mul_pos (Nat.two_pow_pos ℓ) (Nat.succ_pos n₀)
  rw [kuhnLevelDim, kuhnLevelDim, pow_succ', mul_assoc]
  omega

/-- Concrete 2D uniform Kuhn dyadic `MultigridHierarchy L` starting from coarsest interior grid
`n₀ × n₀`. -/
@[expose] noncomputable def kuhnGridHierarchy (n₀ L : ℕ) : MultigridHierarchy L where
  N ℓ := kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1
  P ℓ :=
    (congrArg
      (fun m ↦ Matrix (Fin (m * m)) (Fin (kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1)) ℝ)
      (kuhnLevelDim_succ n₀ ℓ.1)).symm ▸
      kuhnProlongationMatrix (kuhnLevelDim n₀ ℓ.1)
  R ℓ :=
    (congrArg
      (fun m ↦ (Fin (m * m) → ℝ) → Fin (kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1) → ℝ)
      (kuhnLevelDim_succ n₀ ℓ.1)).symm ▸
      kuhnMonotoneRestriction (kuhnLevelDim n₀ ℓ.1)

/-- Prolongation matrix at level `ℓ` of `kuhnGridHierarchy n₀ L`. -/
theorem kuhnGridHierarchy_P_apply (n₀ L : ℕ) (ℓ : Fin L) :
    (kuhnGridHierarchy n₀ L).P ℓ =
      (congrArg
        (fun m ↦ Matrix (Fin (m * m)) (Fin (kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1)) ℝ)
        (kuhnLevelDim_succ n₀ ℓ.1)).symm ▸
        kuhnProlongationMatrix (kuhnLevelDim n₀ ℓ.1) := by
  rfl

/-- Monotone restriction at level `ℓ` of `kuhnGridHierarchy n₀ L`. -/
theorem kuhnGridHierarchy_R_apply (n₀ L : ℕ) (ℓ : Fin L) :
    (kuhnGridHierarchy n₀ L).R ℓ =
      (congrArg
        (fun m ↦ (Fin (m * m) → ℝ) → Fin (kuhnLevelDim n₀ ℓ.1 * kuhnLevelDim n₀ ℓ.1) → ℝ)
        (kuhnLevelDim_succ n₀ ℓ.1)).symm ▸
        kuhnMonotoneRestriction (kuhnLevelDim n₀ ℓ.1) := by
  rfl

/-- The concrete 2D uniform Kuhn `MultigridHierarchy` satisfies `IsSubMonotoneCompatible`. -/
theorem isSubMonotoneCompatible_kuhnGridHierarchy (n₀ L : ℕ) :
    (kuhnGridHierarchy n₀ L).IsSubMonotoneCompatible := by
  intro ℓ
  dsimp only [kuhnGridHierarchy]
  let n_c := kuhnLevelDim n₀ ℓ.1
  let hN : kuhnLevelDim n₀ ℓ.succ.1 = 2 * n_c + 1 := kuhnLevelDim_succ n₀ ℓ.1
  let subSupp : Fin (kuhnLevelDim n₀ ℓ.succ.1 * kuhnLevelDim n₀ ℓ.succ.1) →
      Fin (n_c * n_c) → Prop :=
    hN.symm ▸ kuhnSubSupp n_c
  have hNonempty : ∀ i : Fin (n_c * n_c),
      ∃ j : Fin (kuhnLevelDim n₀ ℓ.succ.1 * kuhnLevelDim n₀ ℓ.succ.1), subSupp j i := by
    have aux : ∀ (m : ℕ) (hm : m = 2 * n_c + 1) (i : Fin (n_c * n_c)),
        ∃ j : Fin (m * m), (hm.symm ▸ kuhnSubSupp n_c) j i := by
      rintro _ rfl
      exact kuhnSubSupp_nonempty n_c
    exact aux _ hN
  have hP : ∀ (m : ℕ) (hm : m = 2 * n_c + 1),
      IsSubCompatibleProlongation
        ((congrArg (fun k ↦ Matrix (Fin (k * k)) (Fin (n_c * n_c)) ℝ) hm).symm ▸
          kuhnProlongationMatrix n_c)
        (hm.symm ▸ kuhnSubSupp n_c) := by
    rintro _ rfl
    exact isSubCompatibleProlongation_kuhn n_c
  have hR : ∀ (m : ℕ) (hm : m = 2 * n_c + 1),
      ((congrArg (fun k ↦ (Fin (k * k) → ℝ) → (Fin (n_c * n_c) → ℝ)) hm).symm ▸
        kuhnMonotoneRestriction n_c) =
        monotoneRestriction (hm.symm ▸ kuhnSubSupp n_c) (hm.symm ▸ kuhnSubSupp_nonempty n_c) := by
    rintro _ rfl
    rfl
  exact ⟨subSupp, hNonempty, hP _ hN, hR _ hN⟩

/-- Obstacle admissibility preservation of `vcmrIter` on `kuhnGridHierarchy n₀ L`. -/
theorem vcmrIter_kuhn_feasible (n₀ L m k k₀ : ℕ) (ω : ℝ) (ℓ : Fin (L + 1))
    (u f : Fin ((kuhnGridHierarchy n₀ L).N ℓ) → ℝ)
    (A : Matrix (Fin ((kuhnGridHierarchy n₀ L).N ℓ))
      (Fin ((kuhnGridHierarchy n₀ L).N ℓ)) ℝ)
    (obs : Fin ((kuhnGridHierarchy n₀ L).N ℓ) → ℝ)
    (hu : ∀ j, obs j ≤ u j) (j : Fin ((kuhnGridHierarchy n₀ L).N ℓ)) :
    obs j ≤ vcmrIter (kuhnGridHierarchy n₀ L) m k k₀ ω ℓ u f A obs j :=
  vcmrIter_feasible_of_subCompatible (isSubMonotoneCompatible_kuhnGridHierarchy n₀ L)
    m k k₀ ω ℓ u f A obs hu j

end KuhnHierarchy

end Papers.arxiv_2504_05026
