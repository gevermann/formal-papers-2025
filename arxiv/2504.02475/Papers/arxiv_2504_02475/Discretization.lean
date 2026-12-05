module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Topology.PL.Interval
public import Papers.arxiv_2504_02475.TimeDiscretization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space Discretization and Fully Discrete Scheme

Formalization of Section 3.2 (`\subsection{Space discretization}`) of David Hötten,
Jenny Niebsch, Ronny Ramlau, and Walter Zulehner, *"Heat Conduction with Phase Change in
Permafrost Modules of Vegetation Models"* (`arXiv:2504.02475v1`).

## Main declarations

- `SpatialMesh`, `SpatialMesh.elemSize`, `SpatialMesh.elemOpen`, `hatBasis`, `hatBasis_node`,
  `continuous_hatBasis`, `sum_hatBasis_eq_one`, `hatBasis_eq_on_elem`,
  `hasDerivAt_hatBasis_elem`: 1D spatial mesh and global `P₁` nodal hat basis (`lines 249–271`).
- `p1Expand`, `p1ZeroExpand`, `interpVh`, `interpVh_node`, `p1Expand_eq_of_node_eq`: finite
  element expansions in `V_h` and `V_{0,h}` and nodal interpolation `Π_h` (`lines 259–281`).
- `lumpedInner`, `lumpedInner_eq_trapezoid`, `lumpedInner_comm`, `lumpedInner_self_nonneg`,
  `lumpedInner_self_pos_of_ne_zero`: lumped discrete `L²` inner product `(·, ·)_h`
  (`eq:discrete_inner_prod`, Lemma on line 293).
- `DiscreteSoilData`, `elemThermalCond`, `spatialThermalCond`, `discreteEnthalpyTemp`,
  `IsFullyDiscreteStep`, `sampleSpatialMesh`, `sampleDiscreteSoilData`,
  `samplePermafrost_fullyDiscreteStep_nonempty`: discrete parameters, fully discrete problem
  (`eq:space_time_discretized`, `eq:fully_discr_beta`), and non-vacuity witnesses.

## Source correspondence

- Space discretization (`\subsection{Space discretization}`, `eq:discrete_inner_prod`,
  `Fully Discrete Problem`, `eq:space_time_discretized`, `eq:fully_discr_beta`,
  `eq:ass_data_k`, `eq:def_ki`, `eq:ass_data_stor`):
  `main.tex` (lines 246–352).
-/

@[expose] public section

namespace Papers.arxiv_2504_02475

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

private lemma cont_intervalIntegrable {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

/-! ### 3. Spatial Mesh, `P₁` Hat Basis, `V_h` / `V_{0,h}`, and Interpolation `Π_h` -/

/-- Spatial finite element subdivision `0 = x₀ < x₁ < ⋯ < x_κ = D` of `(0, D)` into `κ > 0`
elements (`lines 249–257`). -/
@[ext]
structure SpatialMesh (κ : ℕ) where
  /-- Positivity of the number of elements `κ`. -/
  hκ : 0 < κ
  /-- Maximum depth `D` of the soil column. -/
  D : ℝ
  /-- Positivity of the soil column depth `D`. -/
  hD : 0 < D
  /-- Mesh node coordinates `x₀, x₁, …, x_κ`. -/
  x : Fin (κ + 1) → ℝ
  /-- Left boundary node `x₀ = 0`. -/
  hx0 : x 0 = 0
  /-- Right boundary node `x_κ = D`. -/
  hxD : x (Fin.last κ) = D
  /-- Strict monotonicity `x₀ < x₁ < ⋯ < x_κ`. -/
  hx_mono : StrictMono x

namespace SpatialMesh

/-- Element size `h_k := x_k - x_{k-1}` on the `k`-th element (`line 255`). -/
def elemSize {κ : ℕ} (m : SpatialMesh κ) (k : Fin κ) : ℝ := m.x k.succ - m.x k.castSucc

/-- Definitional unfolding of `SpatialMesh.elemSize`. -/
theorem elemSize_def {κ : ℕ} (m : SpatialMesh κ) (k : Fin κ) :
    m.elemSize k = m.x k.succ - m.x k.castSucc := rfl

/-- Strict positivity `h_k > 0` of every element size. -/
theorem elemSize_pos {κ : ℕ} (m : SpatialMesh κ) (k : Fin κ) : 0 < m.elemSize k :=
  sub_pos.mpr (m.hx_mono k.castSucc_lt_succ)

/-- The element sizes sum to the column depth `D`. -/
theorem sum_elemSize_eq_D {κ : ℕ} (m : SpatialMesh κ) :
    ∑ k : Fin κ, m.elemSize k = m.D := by
  let a : ℕ → ℝ := fun r ↦ if hr : r < κ + 1 then m.x ⟨r, hr⟩ else m.D
  have ha : ∀ r (hr : r < κ + 1), a r = m.x ⟨r, hr⟩ := fun r hr ↦ dite_eq_left hr
  have hsum : ∑ r ∈ Finset.range κ, (a (r + 1) - a r) = a κ - a 0 := Finset.sum_range_sub a κ
  rw [ha κ (by omega), ha 0 (by omega)] at hsum
  have h0 : (⟨0, by omega⟩ : Fin (κ + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨κ, by omega⟩ : Fin (κ + 1)) = Fin.last κ := Fin.ext rfl
  rw [h0, hlast, m.hx0, m.hxD, sub_zero] at hsum
  let fe : ℕ → ℝ := fun r ↦ if hr : r < κ then m.elemSize ⟨r, hr⟩ else 0
  have hfe : (∑ k : Fin κ, m.elemSize k) = ∑ k : Fin κ, fe k.val :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [fe]; rw [dite_eq_left k.isLt]
  rw [hfe, Fin.sum_univ_eq_sum_range fe κ, ← hsum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  dsimp only [fe]
  rw [dite_eq_left hr, elemSize_def, ha (r + 1) (by omega), ha r (by omega)]; rfl

/-- Open mesh element `T_k := (x_{k-1}, x_k)` (`line 251`). -/
def elemOpen {κ : ℕ} (m : SpatialMesh κ) (k : Fin κ) : Set ℝ := Ioo (m.x k.castSucc) (m.x k.succ)

/-- Closed mesh element `[x_{k-1}, x_k]`. -/
def elemClosed {κ : ℕ} (m : SpatialMesh κ) (k : Fin κ) : Set ℝ := Icc (m.x k.castSucc) (m.x k.succ)

/-- Distinct open elements `T_j` and `T_k` are disjoint. -/
theorem disjoint_elemOpen {κ : ℕ} (m : SpatialMesh κ) {j k : Fin κ} (hjk : j ≠ k) :
    Disjoint (m.elemOpen j) (m.elemOpen k) := by
  rw [Set.disjoint_left]
  intro t htj htk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hle : m.x j.succ ≤ m.x k.castSucc :=
      m.hx_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
    linarith [htj.2, htk.1]
  · have hle : m.x k.succ ≤ m.x j.castSucc :=
      m.hx_mono.monotone (Fin.le_iff_val_le_val.mpr (by simp; omega))
    linarith [htk.2, htj.1]

/-- Node sequence reindexed to `Fin ((κ - 1) + 2)` for interval-subdivision interoperability. -/
def subdivNodes {κ : ℕ} (m : SpatialMesh κ) : Fin ((κ - 1) + 2) → ℝ :=
  fun r ↦ m.x ⟨r.val, by have := m.hκ; omega⟩

end SpatialMesh

private lemma strictMono_subdivNodes {κ : ℕ} (m : SpatialMesh κ) :
    StrictMono m.subdivNodes := fun _ _ h ↦ m.hx_mono (Fin.lt_def.mpr h)

private lemma subdivNodes_zero {κ : ℕ} (m : SpatialMesh κ) : m.subdivNodes 0 = 0 := by
  have h0 : (⟨(0 : Fin ((κ - 1) + 2)).val, by have := m.hκ; omega⟩ : Fin (κ + 1)) = 0 := Fin.ext rfl
  rw [SpatialMesh.subdivNodes, h0, m.hx0]

private lemma subdivNodes_last {κ : ℕ} (m : SpatialMesh κ) :
    m.subdivNodes (Fin.last ((κ - 1) + 1)) = m.D := by
  have hl : (⟨(Fin.last ((κ - 1) + 1)).val, by have := m.hκ; omega⟩ : Fin (κ + 1)) =
      Fin.last κ := by
    ext; simp only [Fin.val_last]; have := m.hκ; omega
  rw [SpatialMesh.subdivNodes, hl, m.hxD]

/-- Every point `t ∈ [0, D]` belongs to some closed element `[x_{k-1}, x_k]`. -/
theorem SpatialMesh.mem_Icc_zero_D_iff_exists_elemClosed {κ : ℕ} (m : SpatialMesh κ) {t : ℝ} :
    t ∈ Icc 0 m.D ↔ ∃ k : Fin κ, t ∈ m.elemClosed k := by
  constructor
  · intro ht
    have hsub : Order.IsIntervalSubdivision m.subdivNodes 0 m.D :=
      Order.isIntervalSubdivision_iff.mpr
        ⟨(strictMono_subdivNodes m).monotone, subdivNodes_zero m, subdivNodes_last m⟩
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos (κ - 1)), mem_iUnion] at ht
    obtain ⟨r, hr⟩ := ht
    exact ⟨⟨r.val, by have := m.hκ; omega⟩, hr⟩
  · rintro ⟨k, hk⟩
    exact ⟨(m.hx0 ▸ m.hx_mono.monotone (Fin.zero_le k.castSucc)).trans hk.1,
      hk.2.trans (m.hxD ▸ m.hx_mono.monotone (Fin.le_last k.succ))⟩

/-- Nodal `P₁` Lagrange hat basis function `φ_i` (`lines 267–271`), piecewise linear on each
element `[x_{k-1}, x_k]` with `φ_i(x_j) = δ_{ij}` and continuously extended by constants outside
`[0, D]`. -/
noncomputable def hatBasis {κ : ℕ} (m : SpatialMesh κ) (i : Fin (κ + 1)) (t : ℝ) : ℝ :=
  TauCeti.polygonalInterp m.subdivNodes
    (Pi.single (⟨i.val, by have := m.hκ; omega⟩ : Fin ((κ - 1) + 2)) (1 : ℝ)) t

/-- Definitional unfolding of `hatBasis`. -/
theorem hatBasis_def {κ : ℕ} (m : SpatialMesh κ) (i : Fin (κ + 1)) (t : ℝ) :
    hatBasis m i t =
      TauCeti.polygonalInterp m.subdivNodes
        (Pi.single (⟨i.val, by have := m.hκ; omega⟩ : Fin ((κ - 1) + 2)) (1 : ℝ)) t := rfl

/-- Kronecker-delta nodal property `φ_i(x_j) = δ_{ij}` (`eq` on line 269). -/
theorem hatBasis_node {κ : ℕ} (m : SpatialMesh κ) (i j : Fin (κ + 1)) :
    hatBasis m i (m.x j) = if i = j then 1 else 0 := by
  let j' : Fin ((κ - 1) + 2) := ⟨j.val, by have := m.hκ; omega⟩
  have hxj : m.x j = m.subdivNodes j' := rfl
  rw [hatBasis_def, hxj, TauCeti.polygonalInterp_node (strictMono_subdivNodes m), Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    have hself : j' = ⟨i.val, by have := m.hκ; omega⟩ := Fin.ext rfl
    simp [hself]
  · have hne : j' ≠ ⟨i.val, by have := m.hκ; omega⟩ :=
      fun h ↦ hij (Fin.ext (congrArg Fin.val h).symm)
    simp [hij, hne]

/-- Global continuity of every nodal hat basis function `φ_i` on `ℝ`. -/
theorem continuous_hatBasis {κ : ℕ} (m : SpatialMesh κ) (i : Fin (κ + 1)) :
    Continuous (hatBasis m i) :=
  TauCeti.continuous_polygonalInterp (strictMono_subdivNodes m) _

/-- Explicit affine formula for `hatBasis m i` on the closed element `[x_{j-1}, x_j]`. -/
theorem hatBasis_eq_on_elem {κ : ℕ} (m : SpatialMesh κ) (i : Fin (κ + 1)) (j : Fin κ)
    {t : ℝ} (ht : t ∈ m.elemClosed j) :
    hatBasis m i t =
      (if j.castSucc = i then 1 else 0) +
        ((t - m.x j.castSucc) / m.elemSize j) *
          ((if j.succ = i then 1 else 0) - (if j.castSucc = i then 1 else 0)) := by
  let i' : Fin ((κ - 1) + 2) := ⟨i.val, by have := m.hκ; omega⟩
  let j' : Fin ((κ - 1) + 1) := ⟨j.val, by have := m.hκ; omega⟩
  have ht' : t ∈ Icc (m.subdivNodes j'.castSucc) (m.subdivNodes j'.succ) := ht
  rw [hatBasis_def,
    TauCeti.polygonalInterp_eq_secantAffineMap (strictMono_subdivNodes m) _ j' ht',
    TauCeti.secantAffineMap_apply]
  have heq0 :
      (Pi.single (M := fun _ ↦ ℝ) i' (1 : ℝ)) j'.castSucc = if j.castSucc = i then 1 else 0 := by
    rw [Pi.single_apply]; congr 1
    exact propext ⟨fun h ↦ by ext; exact congrArg (Fin.val : Fin ((κ - 1) + 2) → ℕ) h,
      fun h ↦ by ext; exact congrArg (Fin.val : Fin (κ + 1) → ℕ) h⟩
  have heq1 :
      (Pi.single (M := fun _ ↦ ℝ) i' (1 : ℝ)) j'.succ = if j.succ = i then 1 else 0 := by
    rw [Pi.single_apply]; congr 1
    exact propext ⟨fun h ↦ by ext; exact congrArg (Fin.val : Fin ((κ - 1) + 2) → ℕ) h,
      fun h ↦ by ext; exact congrArg (Fin.val : Fin (κ + 1) → ℕ) h⟩
  rw [heq0, heq1]
  change (if j.castSucc = i then 1 else 0) +
    ((m.elemSize j)⁻¹ * (t - m.x j.castSucc)) •
      ((if j.succ = i then 1 else 0) - (if j.castSucc = i then 1 else 0)) = _
  rw [smul_eq_mul, inv_mul_eq_div]

/-- Partition of unity `∑ i, φ_i(t) = 1` on `[0, D]`. -/
theorem sum_hatBasis_eq_one {κ : ℕ} (m : SpatialMesh κ) {t : ℝ} (ht : t ∈ Icc 0 m.D) :
    ∑ i : Fin (κ + 1), hatBasis m i t = 1 := by
  obtain ⟨j, hj⟩ := (m.mem_Icc_zero_D_iff_exists_elemClosed).mp ht
  have hsum : ∑ i : Fin (κ + 1), hatBasis m i t =
      hatBasis m j.castSucc t + hatBasis m j.succ t := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j.castSucc, j.succ} : Finset (Fin (κ + 1))))]
    · exact Finset.sum_pair Fin.castSucc_lt_succ.ne
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hatBasis_eq_on_elem m i j hj]; simp [Ne.symm hi.1, Ne.symm hi.2]
  rw [hsum, hatBasis_eq_on_elem m j.castSucc j hj, hatBasis_eq_on_elem m j.succ j hj]
  simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']

/-- Elementwise constant derivative `((if j.succ = i then 1 else 0) - (if j.castSucc = i then 1
else 0)) / h_j` of `hatBasis m i` on the open element `T_j = (x_{j-1}, x_j)`. -/
theorem hasDerivAt_hatBasis_elem {κ : ℕ} (m : SpatialMesh κ) (i : Fin (κ + 1)) (j : Fin κ)
    {t : ℝ} (ht : t ∈ m.elemOpen j) :
    HasDerivAt (hatBasis m i)
      (((if j.succ = i then 1 else 0) - (if j.castSucc = i then 1 else 0)) / m.elemSize j) t := by
  let a : ℝ := if j.castSucc = i then 1 else 0
  let b : ℝ := (if j.succ = i then 1 else 0) - a
  have hd : HasDerivAt (fun s : ℝ ↦ a + ((s - m.x j.castSucc) / m.elemSize j) * b)
      (b / m.elemSize j) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - m.x j.castSucc) / m.elemSize j)
        (1 / m.elemSize j) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const (m.x j.castSucc)).div_const (m.elemSize j)
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm] using (h1.mul_const b).const_add a
  exact hd.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      hatBasis_eq_on_elem m i j (Ioo_subset_Icc_self hs)

/-- Expansion `∑ i, c_i φ_i(t)` in the `P₁` finite element space `V_h` (`lines 259–271`). -/
noncomputable def p1Expand {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (κ + 1), c i * hatBasis m i t

/-- Definitional unfolding of `p1Expand`. -/
theorem p1Expand_def {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) (t : ℝ) :
    p1Expand m c t = ∑ i : Fin (κ + 1), c i * hatBasis m i t := rfl

/-- Nodal evaluation `p1Expand m c (m.x j) = c j`. -/
theorem p1Expand_node {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) (j : Fin (κ + 1)) :
    p1Expand m c (m.x j) = c j := by
  rw [p1Expand_def, Finset.sum_eq_single j]
  · simp [hatBasis_node]
  · intro i _ hij; simp [hatBasis_node, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Global continuity of any `V_h` expansion `p1Expand m c`. -/
theorem continuous_p1Expand {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) :
    Continuous (p1Expand m c) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_hatBasis m i)

/-- Explicit affine formula for `p1Expand m c` on the closed element `[x_{j-1}, x_j]`. -/
theorem p1Expand_eq_on_elem {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) (j : Fin κ)
    {t : ℝ} (ht : t ∈ m.elemClosed j) :
    p1Expand m c t =
      c j.castSucc + ((t - m.x j.castSucc) / m.elemSize j) * (c j.succ - c j.castSucc) := by
  have hsum : ∑ i : Fin (κ + 1), c i * hatBasis m i t =
      c j.castSucc * hatBasis m j.castSucc t + c j.succ * hatBasis m j.succ t := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j.castSucc, j.succ} : Finset (Fin (κ + 1))))]
    · exact Finset.sum_pair Fin.castSucc_lt_succ.ne
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hatBasis_eq_on_elem m i j ht]; simp [Ne.symm hi.1, Ne.symm hi.2]
  rw [p1Expand_def, hsum, hatBasis_eq_on_elem m j.castSucc j ht,
    hatBasis_eq_on_elem m j.succ j ht]
  simp only [ite_true, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne', ite_false]; ring

/-- Elementwise constant derivative `(c j.succ - c j.castSucc) / m.elemSize j` of `p1Expand m c`
on `elemOpen m j`. -/
theorem hasDerivAt_p1Expand_elem {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) (j : Fin κ)
    {t : ℝ} (ht : t ∈ m.elemOpen j) :
    HasDerivAt (p1Expand m c) ((c j.succ - c j.castSucc) / m.elemSize j) t := by
  have hd : HasDerivAt
      (fun s : ℝ ↦ c j.castSucc + ((s - m.x j.castSucc) / m.elemSize j) * (c j.succ - c j.castSucc))
      ((c j.succ - c j.castSucc) / m.elemSize j) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - m.x j.castSucc) / m.elemSize j)
        (1 / m.elemSize j) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const (m.x j.castSucc)).div_const (m.elemSize j)
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm] using
      (h1.mul_const (c j.succ - c j.castSucc)).const_add (c j.castSucc)
  exact hd.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      p1Expand_eq_on_elem m c j (Ioo_subset_Icc_self hs)

/-- Uniqueness of nodal coefficients for `V_h` functions: if `p1Expand m c₁` and `p1Expand m c₂`
agree at all mesh nodes, then `c₁ = c₂`. -/
theorem p1Expand_coeffs_eq_of_node_eq {κ : ℕ} (m : SpatialMesh κ) {c₁ c₂ : Fin (κ + 1) → ℝ}
    (h : ∀ j : Fin (κ + 1), p1Expand m c₁ (m.x j) = p1Expand m c₂ (m.x j)) :
    c₁ = c₂ := by
  ext j; have hj := h j; rwa [p1Expand_node, p1Expand_node] at hj

/-- Uniqueness in `V_h` (`line 290`): two functions in `V_h` agreeing at all nodes are equal. -/
theorem p1Expand_eq_of_node_eq {κ : ℕ} (m : SpatialMesh κ) {c₁ c₂ : Fin (κ + 1) → ℝ}
    (h : ∀ j : Fin (κ + 1), p1Expand m c₁ (m.x j) = p1Expand m c₂ (m.x j)) :
    p1Expand m c₁ = p1Expand m c₂ := by rw [p1Expand_coeffs_eq_of_node_eq m h]

/-- Expansion `∑ i : Fin κ, c_i φ_{i+1}(t)` in the homogeneous-Dirichlet `P₁` subspace
`V_{0,h} = {v ∈ V_h | v(0) = 0}` (`lines 263–271`). -/
noncomputable def p1ZeroExpand {κ : ℕ} (m : SpatialMesh κ) (c : Fin κ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin κ, c i * hatBasis m i.succ t

/-- Definitional unfolding of `p1ZeroExpand`. -/
theorem p1ZeroExpand_def {κ : ℕ} (m : SpatialMesh κ) (c : Fin κ → ℝ) (t : ℝ) :
    p1ZeroExpand m c t = ∑ i : Fin κ, c i * hatBasis m i.succ t := rfl

/-- Every function in `V_{0,h}` vanishes at the left boundary `x = 0`. -/
theorem p1ZeroExpand_zero_node {κ : ℕ} (m : SpatialMesh κ) (c : Fin κ → ℝ) :
    p1ZeroExpand m c 0 = 0 := by
  have hx : p1ZeroExpand m c (m.x 0) = 0 := by
    rw [p1ZeroExpand_def]
    exact Finset.sum_eq_zero (M := ℝ) fun i _ ↦ by simp [hatBasis_node, Fin.succ_ne_zero]
  rwa [m.hx0] at hx

/-- Nodal evaluation `p1ZeroExpand m c (m.x j.succ) = c j` at interior/right nodes. -/
theorem p1ZeroExpand_succ_node {κ : ℕ} (m : SpatialMesh κ) (c : Fin κ → ℝ) (j : Fin κ) :
    p1ZeroExpand m c (m.x j.succ) = c j := by
  rw [p1ZeroExpand_def, Finset.sum_eq_single j]
  · simp [hatBasis_node]
  · intro i _ hij; simp [hatBasis_node, Fin.succ_injective κ |>.ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Embedding of `V_{0,h}` into `V_h` by prepending `0` at node `x₀ = 0`. -/
theorem p1ZeroExpand_eq_p1Expand {κ : ℕ} (m : SpatialMesh κ) (c : Fin κ → ℝ) :
    p1ZeroExpand m c = p1Expand m (Fin.cons (0 : ℝ) c) := by
  ext t; rw [p1ZeroExpand_def, p1Expand_def, Fin.sum_univ_succ]; simp

/-- Global continuity of any `V_{0,h}` expansion `p1ZeroExpand m c`. -/
theorem continuous_p1ZeroExpand {κ : ℕ} (m : SpatialMesh κ) (c : Fin κ → ℝ) :
    Continuous (p1ZeroExpand m c) := by
  rw [p1ZeroExpand_eq_p1Expand]; exact continuous_p1Expand m (Fin.cons (0 : ℝ) c)

/-- The `V_h`-interpolation operator `Π_h(f) := ∑ i, f(x_i) φ_i` (Definition on line 276). -/
noncomputable def interpVh {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) : ℝ → ℝ :=
  p1Expand m (fun i ↦ f (m.x i))

/-- Definitional unfolding of `interpVh`. -/
theorem interpVh_def {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) :
    interpVh m f = p1Expand m (fun i ↦ f (m.x i)) := rfl

/-- Pointwise evaluation formula for `interpVh m f`. -/
theorem interpVh_apply {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) (t : ℝ) :
    interpVh m f t = ∑ i : Fin (κ + 1), f (m.x i) * hatBasis m i t := rfl

/-- Nodal interpolation property `Π_h(f)(x_j) = f(x_j)` (`line 290`). -/
@[simp]
theorem interpVh_node {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) (j : Fin (κ + 1)) :
    interpVh m f (m.x j) = f (m.x j) := p1Expand_node m (fun i ↦ f (m.x i)) j

/-- Global continuity of `interpVh m f` on `ℝ`. -/
theorem continuous_interpVh {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) :
    Continuous (interpVh m f) := continuous_p1Expand m _

/-- `interpVh m` acts as the identity on `V_h`. -/
theorem interpVh_p1Expand {κ : ℕ} (m : SpatialMesh κ) (c : Fin (κ + 1) → ℝ) :
    interpVh m (p1Expand m c) = p1Expand m c :=
  p1Expand_eq_of_node_eq m fun j ↦ by simp [p1Expand_node]

/-- Exact element integral of `Π_h(f)` on `[x_{j-1}, x_j]` via the trapezoid rule (`line 305`). -/
theorem integral_interpVh_elem {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) (j : Fin κ) :
    (∫ t in m.x j.castSucc..m.x j.succ, interpVh m f t) =
      (m.elemSize j / 2) * (f (m.x j.castSucc) + f (m.x j.succ)) := by
  let a : ℝ := m.x j.castSucc
  let b : ℝ := m.x j.succ
  let h : ℝ := m.elemSize j
  let ya : ℝ := f a
  let yb : ℝ := f b
  have hh : h ≠ 0 := (m.elemSize_pos j).ne'
  have hcongr : ∀ t ∈ uIcc a b, interpVh m f t = ya + ((t - a) / h) * (yb - ya) := by
    intro t ht; rw [uIcc_of_le (m.hx_mono j.castSucc_lt_succ).le] at ht
    exact p1Expand_eq_on_elem m (fun i ↦ f (m.x i)) j ht
  let F : ℝ → ℝ := fun t ↦ ya * (t - a) + ((t - a) ^ 2 / (2 * h)) * (yb - ya)
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt F (ya + ((t - a) / h) * (yb - ya)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ ya * (s - a)) ya t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ya
    have hquad : HasDerivAt (fun s : ℝ ↦ ((s - a) ^ 2 / (2 * h)) * (yb - ya))
        (((t - a) / h) * (yb - ya)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) ((2 : ℕ) * (t - a) ^ (2 - 1) * 1) t :=
          ((hasDerivAt_id t).sub_const a).pow 2
        convert h1 using 1; norm_num
      refine ((hp.div_const (2 * h)).mul_const (yb - ya)).congr_deriv ?_
      field_simp [hh]
    exact hlin.add hquad
  have hcont : Continuous fun t ↦ ya + ((t - a) / h) * (yb - ya) := by fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_intervalIntegrable hcont a b)]
  dsimp only [F, h, SpatialMesh.elemSize]
  change ya * (b - a) + ((b - a) ^ 2 / (2 * (b - a))) * (yb - ya) -
    (ya * (a - a) + ((a - a) ^ 2 / (2 * (b - a))) * (yb - ya)) =
    ((b - a) / 2) * (ya + yb)
  have hba : b - a ≠ 0 := hh
  field_simp [hba]; ring

/-! ### 4. Lumped Discrete Inner Product, Discrete Soil Data, and Fully Discrete Problem -/

/-- Lumped discrete `L²` inner product `(f, g)_h := ∫_0^D Π_h(f g) dx` (`eq:discrete_inner_prod`,
Lemma on line 293). -/
noncomputable def lumpedInner {κ : ℕ} (m : SpatialMesh κ) (f g : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..m.D, interpVh m (fun y ↦ f y * g y) t

/-- Definitional unfolding of `lumpedInner`. -/
theorem lumpedInner_def {κ : ℕ} (m : SpatialMesh κ) (f g : ℝ → ℝ) :
    lumpedInner m f g = ∫ t in (0 : ℝ)..m.D, interpVh m (fun y ↦ f y * g y) t := rfl

/-- Exact composite trapezoid formula for `(f, g)_h` (`eq:discrete_inner_prod`, line 303). -/
theorem lumpedInner_eq_trapezoid {κ : ℕ} (m : SpatialMesh κ) (f g : ℝ → ℝ) :
    lumpedInner m f g =
      ∑ i : Fin κ, (m.elemSize i / 2) *
        (f (m.x i.castSucc) * g (m.x i.castSucc) + f (m.x i.succ) * g (m.x i.succ)) := by
  let h : ℝ → ℝ := interpVh m (fun y ↦ f y * g y)
  have hc : Continuous h := continuous_interpVh m _
  let a : ℕ → ℝ := fun r ↦ if hr : r < κ + 1 then m.x ⟨r, hr⟩ else m.D
  have ha : ∀ r (hr : r < κ + 1), a r = m.x ⟨r, hr⟩ := fun r hr ↦ dite_eq_left hr
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := h) (n := κ)
    fun r hr ↦ by rw [ha r (by omega), ha (r + 1) (by omega)]; exact cont_intervalIntegrable hc _ _
  rw [ha 0 (by omega), ha κ (by omega)] at hsum
  have h0 : (⟨0, by omega⟩ : Fin (κ + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨κ, by omega⟩ : Fin (κ + 1)) = Fin.last κ := Fin.ext rfl
  rw [h0, hlast, m.hx0, m.hxD] at hsum
  let ft : ℕ → ℝ := fun r ↦ if hr : r < κ then
    m.elemSize ⟨r, hr⟩ / 2 *
      (f (m.x (⟨r, hr⟩ : Fin κ).castSucc) * g (m.x (⟨r, hr⟩ : Fin κ).castSucc) +
        f (m.x (⟨r, hr⟩ : Fin κ).succ) * g (m.x (⟨r, hr⟩ : Fin κ).succ)) else 0
  have hft :
      (∑ i : Fin κ, (m.elemSize i / 2) *
        (f (m.x i.castSucc) * g (m.x i.castSucc) + f (m.x i.succ) * g (m.x i.succ))) =
      ∑ i : Fin κ, ft i.val :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [ft]; rw [dite_eq_left i.isLt]
  rw [lumpedInner_def, ← hsum, hft, Fin.sum_univ_eq_sum_range ft κ]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr; dsimp only [ft]; rw [dite_eq_left hr]
  have heq : (∫ t in a r..a (r + 1), h t) =
      ∫ t in m.x (⟨r, hr⟩ : Fin κ).castSucc..m.x (⟨r, hr⟩ : Fin κ).succ,
        interpVh m (fun y ↦ f y * g y) t := by
    rw [ha r (by omega), ha (r + 1) (by omega)]; rfl
  rw [heq, integral_interpVh_elem]

/-- Symmetry `(f, g)_h = (g, f)_h` of the lumped inner product. -/
theorem lumpedInner_comm {κ : ℕ} (m : SpatialMesh κ) (f g : ℝ → ℝ) :
    lumpedInner m f g = lumpedInner m g f := by simp_rw [lumpedInner_eq_trapezoid, mul_comm]

/-- Left additivity `(f₁ + f₂, g)_h = (f₁, g)_h + (f₂, g)_h`. -/
theorem lumpedInner_add_left {κ : ℕ} (m : SpatialMesh κ) (f₁ f₂ g : ℝ → ℝ) :
    lumpedInner m (f₁ + f₂) g = lumpedInner m f₁ g + lumpedInner m f₂ g := by
  simp_rw [lumpedInner_eq_trapezoid, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right additivity `(f, g₁ + g₂)_h = (f, g₁)_h + (f, g₂)_h`. -/
theorem lumpedInner_add_right {κ : ℕ} (m : SpatialMesh κ) (f g₁ g₂ : ℝ → ℝ) :
    lumpedInner m f (g₁ + g₂) = lumpedInner m f g₁ + lumpedInner m f g₂ := by
  rw [lumpedInner_comm, lumpedInner_add_left, lumpedInner_comm m g₁, lumpedInner_comm m g₂]

/-- Left scalar homogeneity `(r • f, g)_h = r * (f, g)_h`. -/
theorem lumpedInner_smul_left {κ : ℕ} (m : SpatialMesh κ) (r : ℝ) (f g : ℝ → ℝ) :
    lumpedInner m (r • f) g = r * lumpedInner m f g := by
  simp_rw [lumpedInner_eq_trapezoid, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right scalar homogeneity `(f, r • g)_h = r * (f, g)_h`. -/
theorem lumpedInner_smul_right {κ : ℕ} (m : SpatialMesh κ) (r : ℝ) (f g : ℝ → ℝ) :
    lumpedInner m f (r • g) = r * lumpedInner m f g := by
  rw [lumpedInner_comm, lumpedInner_smul_left, lumpedInner_comm]

/-- Nonnegativity `(f, f)_h ≥ 0` of the lumped inner product. -/
theorem lumpedInner_self_nonneg {κ : ℕ} (m : SpatialMesh κ) (f : ℝ → ℝ) :
    0 ≤ lumpedInner m f f := by
  rw [lumpedInner_eq_trapezoid]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (half_pos (m.elemSize_pos i)).le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- Strict positive definiteness `(v, v)_h > 0` for any nonzero `v ∈ V_h` (`line 305`). -/
theorem lumpedInner_self_pos_of_ne_zero {κ : ℕ} (m : SpatialMesh κ) {c : Fin (κ + 1) → ℝ}
    (hc : p1Expand m c ≠ 0) :
    0 < lumpedInner m (p1Expand m c) (p1Expand m c) := by
  have hc_ne : ∃ j : Fin (κ + 1), c j ≠ 0 := by
    by_contra hall; push Not at hall; apply hc; ext t; simp [p1Expand_def, hall]
  obtain ⟨j, hj⟩ := hc_ne
  rw [lumpedInner_eq_trapezoid]
  have hterm_nonneg : ∀ i : Fin κ,
      0 ≤ (m.elemSize i / 2) *
        (p1Expand m c (m.x i.castSucc) * p1Expand m c (m.x i.castSucc) +
          p1Expand m c (m.x i.succ) * p1Expand m c (m.x i.succ)) := fun i ↦
    mul_nonneg (half_pos (m.elemSize_pos i)).le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  by_cases hjlt : j.val < κ
  · let i₀ : Fin κ := ⟨j.val, hjlt⟩
    refine Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hcast : i₀.castSucc = j := Fin.ext rfl
    simp only [hcast, p1Expand_node]
    exact mul_pos (half_pos (m.elemSize_pos i₀))
      (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hj) (mul_self_nonneg _))
  · have hjeq : j.val = κ := by omega
    let i₀ : Fin κ := ⟨κ - 1, by have := m.hκ; omega⟩
    refine Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hsucc : i₀.succ = j := by ext; simp only [i₀, Fin.val_succ]; have := m.hκ; omega
    simp only [hsucc, p1Expand_node]
    exact mul_pos (half_pos (m.elemSize_pos i₀))
      (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hj))

/-- Discrete spatially heterogeneous soil parameters on a `κ`-element mesh: elementwise
constant thermal conductivities `k_f, k_m, k_u : Fin κ → ℝ` and nodal volumetric heat capacities
and latent heat `c_f, c_u, L : Fin (κ + 1) → ℝ` (`lines 322–346`). -/
@[ext]
structure DiscreteSoilData (κ : ℕ) where
  /-- Elementwise frozen thermal conductivity `k_i^f`. -/
  k_f : Fin κ → ℝ
  /-- Elementwise mushy-zone thermal conductivity `k_i^m`. -/
  k_m : Fin κ → ℝ
  /-- Elementwise unfrozen thermal conductivity `k_i^u`. -/
  k_u : Fin κ → ℝ
  /-- Nodal frozen volumetric heat capacity `c_i^f`. -/
  c_f : Fin (κ + 1) → ℝ
  /-- Nodal unfrozen volumetric heat capacity `c_i^u`. -/
  c_u : Fin (κ + 1) → ℝ
  /-- Nodal volumetric latent heat of fusion `L_i`. -/
  L : Fin (κ + 1) → ℝ
  /-- Strict positivity of `k_f` on every element. -/
  hk_f : ∀ j : Fin κ, 0 < k_f j
  /-- Strict positivity of `k_m` on every element. -/
  hk_m : ∀ j : Fin κ, 0 < k_m j
  /-- Strict positivity of `k_u` on every element. -/
  hk_u : ∀ j : Fin κ, 0 < k_u j
  /-- Strict positivity of `c_f` at every node. -/
  hc_f : ∀ i : Fin (κ + 1), 0 < c_f i
  /-- Strict positivity of `c_u` at every node. -/
  hc_u : ∀ i : Fin (κ + 1), 0 < c_u i
  /-- Strict positivity of `L` at every node. -/
  hL : ∀ i : Fin (κ + 1), 0 < L i

/-- Elementwise phase-dependent thermal conductivity `k_j(u)` on element `T_j` (`eq:def_ki`). -/
noncomputable def elemThermalCond {κ : ℕ} (d : DiscreteSoilData κ) (j : Fin κ) (u : ℝ) : ℝ :=
  thermalCond (d.k_f j) (d.k_m j) (d.k_u j) u

/-- Definitional unfolding of `elemThermalCond`. -/
theorem elemThermalCond_def {κ : ℕ} (d : DiscreteSoilData κ) (j : Fin κ) (u : ℝ) :
    elemThermalCond d j u = thermalCond (d.k_f j) (d.k_m j) (d.k_u j) u := rfl

/-- Strict positivity of `elemThermalCond d j u` for every element `j` and temperature `u`. -/
theorem elemThermalCond_pos {κ : ℕ} (d : DiscreteSoilData κ) (j : Fin κ) (u : ℝ) :
    0 < elemThermalCond d j u := thermalCond_pos (d.hk_f j) (d.hk_m j) (d.hk_u j)

/-- Spatially piecewise-constant discrete thermal conductivity `k(u, x)` (`lines 335–338`),
equal to `elemThermalCond d j u` on each open element `T_j = (x_{j-1}, x_j)`. -/
noncomputable def spatialThermalCond {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (u x : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin κ, x ∈ m.elemOpen j then elemThermalCond d (Classical.choose h) u else 0

/-- On each open element `T_j`, `spatialThermalCond m d u x` equals `elemThermalCond d j u`. -/
theorem spatialThermalCond_eq_of_mem_elemOpen {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (u : ℝ) {j : Fin κ} {x : ℝ} (hx : x ∈ m.elemOpen j) :
    spatialThermalCond m d u x = elemThermalCond d j u := by
  classical
  have hex : ∃ k : Fin κ, x ∈ m.elemOpen k := ⟨j, hx⟩
  rw [spatialThermalCond, dite_eq_left hex]
  congr 1
  by_contra hne
  exact Set.disjoint_left.mp (m.disjoint_elemOpen hne) (Classical.choose_spec hex) hx

/-- Discrete enthalpy-to-temperature map `β_h(e, x)` built from the piecewise-linear storage
fields `c_f, c_u, L ∈ V_h` (`lines 343–346`). -/
noncomputable def discreteEnthalpyTemp {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (e x : ℝ) : ℝ :=
  enthalpyTemp (p1Expand m d.c_f x) (p1Expand m d.c_u x) (p1Expand m d.L x) e

/-- At any mesh node `x_i`, `discreteEnthalpyTemp m d e (x_i)` uses the nodal parameters
`d.c_f i`, `d.c_u i`, and `d.L i`. -/
@[simp]
theorem discreteEnthalpyTemp_node {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (e : ℝ) (i : Fin (κ + 1)) :
    discreteEnthalpyTemp m d e (m.x i) = enthalpyTemp (d.c_f i) (d.c_u i) (d.L i) e := by
  simp [discreteEnthalpyTemp, p1Expand_node]

/-- Fully discrete space-time stepping problem (`eq:space_time_discretized`,
`eq:fully_discr_beta`, lines 309–319): given `θ ∈ [0, 1]`, `Δt > 0`, and nodal vectors
`(η_prev, γ_prev)` satisfying `u^n(0) = s^n` and `u^n = Π_h(β(e^n))`, `(η_next, γ_next)` solves
the fully discrete step if `u^{n+1}(0) = s^{n+1}`, `u^{n+1} = Π_h(β(e^{n+1}))`, and the
lumped discrete variational identity holds for all `φ ∈ V_{0,h}`. -/
def IsFullyDiscreteStep {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev γ_prev η_next γ_next : Fin (κ + 1) → ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ 0 < Δt ∧
    p1Expand m γ_prev 0 = s_prev ∧
    p1Expand m γ_prev =
      interpVh m (fun x ↦ discreteEnthalpyTemp m d (p1Expand m η_prev x) x) ∧
    p1Expand m γ_next 0 = s_next ∧
    p1Expand m γ_next =
      interpVh m (fun x ↦ discreteEnthalpyTemp m d (p1Expand m η_next x) x) ∧
    ∀ c_φ : Fin κ → ℝ,
      let e_prev := p1Expand m η_prev
      let u_prev := p1Expand m γ_prev
      let e_next := p1Expand m η_next
      let u_next := p1Expand m γ_next
      let φ := p1ZeroExpand m c_φ
      lumpedInner m (fun x ↦ (e_next x - e_prev x) / Δt) φ =
        - ∫ x in (0 : ℝ)..m.D,
          ((1 - θ) * spatialThermalCond m d (u_prev x) x * deriv u_prev x +
            θ * spatialThermalCond m d (u_next x) x * deriv u_next x) * deriv φ x

/-! ### 5. Non-Vacuity Witnesses -/

/-- Concrete 2-element permafrost mesh on `[0, 13]` with interface node at `x₁ = 3`. -/
noncomputable def sampleSpatialMesh : SpatialMesh 2 where
  hκ := by norm_num
  D := 13
  hD := by norm_num
  x := ![0, 3, 13]
  hx0 := rfl
  hxD := rfl
  hx_mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num

/-- Concrete 2-layer heterogeneous permafrost parameter set on `sampleSpatialMesh` with distinct
top-layer and bottom-layer conductivities and heat capacities. -/
noncomputable def sampleDiscreteSoilData : DiscreteSoilData 2 :=
  { k_f := ![2.2, 1.8], k_m := ![1.4, 1.1], k_u := ![0.6, 0.5],
    c_f := ![1900000, 1750000, 1600000], c_u := ![2900000, 2650000, 2400000],
    L := ![150000000, 120000000, 90000000],
    hk_f := fun j ↦ by fin_cases j <;> norm_num, hk_m := fun j ↦ by fin_cases j <;> norm_num,
    hk_u := fun j ↦ by fin_cases j <;> norm_num, hc_f := fun i ↦ by fin_cases i <;> norm_num,
    hc_u := fun i ↦ by fin_cases i <;> norm_num, hL := fun i ↦ by fin_cases i <;> norm_num }

@[simp]
theorem sampleSpatialMesh_x : sampleSpatialMesh.x = ![0, 3, 13] := rfl

@[simp]
theorem sampleDiscreteSoilData_k_f : sampleDiscreteSoilData.k_f = ![2.2, 1.8] := rfl

@[simp]
theorem sampleDiscreteSoilData_c_f :
    sampleDiscreteSoilData.c_f = ![1900000, 1750000, 1600000] := rfl

/-- Non-vacuity check: the lumped discrete inner product on `sampleSpatialMesh` is strictly
positive on the nonzero basis function `φ₁`. -/
theorem sampleSpatialMesh_lumpedInner_pos :
    0 < lumpedInner sampleSpatialMesh
      (p1Expand sampleSpatialMesh ![0, 1, 0]) (p1Expand sampleSpatialMesh ![0, 1, 0]) := by
  refine lumpedInner_self_pos_of_ne_zero sampleSpatialMesh fun h0 ↦ ?_
  have h1 := congr_fun h0 (sampleSpatialMesh.x 1)
  rw [p1Expand_node] at h1; norm_num at h1

/-- Non-vacuity check: `IsFullyDiscreteStep` is jointly inhabited on `sampleSpatialMesh` and
`sampleDiscreteSoilData` by a steady mushy-zone state (`u ≡ 0`, `e_i = L_i / 2`). -/
theorem samplePermafrost_fullyDiscreteStep_nonempty :
    ∃ η γ, IsFullyDiscreteStep sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 0 0 η γ η γ := by
  let η : Fin 3 → ℝ := ![75000000, 60000000, 45000000]
  let γ : Fin 3 → ℝ := ![0, 0, 0]
  have hconst : p1Expand sampleSpatialMesh γ =
      interpVh sampleSpatialMesh
        (fun x ↦ discreteEnthalpyTemp sampleSpatialMesh sampleDiscreteSoilData
          (p1Expand sampleSpatialMesh η x) x) := by
    refine p1Expand_eq_of_node_eq sampleSpatialMesh fun j ↦ ?_
    simp only [discreteEnthalpyTemp_node, p1Expand_node]
    fin_cases j <;>
      · dsimp only [η, γ, sampleDiscreteSoilData]
        rw [enthalpyTemp_of_pos_of_lt (by norm_num) (by norm_num)]; norm_num
  refine ⟨η, γ, by norm_num, by norm_num, by norm_num,
    by rw [← sampleSpatialMesh.hx0, p1Expand_node]; rfl, hconst,
    by rw [← sampleSpatialMesh.hx0, p1Expand_node]; rfl, hconst, fun c_φ ↦ ?_⟩
  dsimp only
  have hlhs : lumpedInner sampleSpatialMesh
      (fun x ↦ (p1Expand sampleSpatialMesh η x - p1Expand sampleSpatialMesh η x) / 1)
      (p1ZeroExpand sampleSpatialMesh c_φ) = 0 := by
    simp_rw [sub_self, zero_div, lumpedInner_eq_trapezoid]; simp
  have hu_zero : p1Expand sampleSpatialMesh γ = 0 := by
    ext x; have hall : ∀ i : Fin 3, γ i = 0 := fun i ↦ by fin_cases i <;> rfl
    simp [p1Expand_def, hall]
  have hrhs : (∫ x in (0 : ℝ)..sampleSpatialMesh.D,
      ((1 - (1 / 2 : ℝ)) * spatialThermalCond sampleSpatialMesh sampleDiscreteSoilData
          (p1Expand sampleSpatialMesh γ x) x * deriv (p1Expand sampleSpatialMesh γ) x +
        (1 / 2 : ℝ) * spatialThermalCond sampleSpatialMesh sampleDiscreteSoilData
          (p1Expand sampleSpatialMesh γ x) x * deriv (p1Expand sampleSpatialMesh γ) x) *
        deriv (p1ZeroExpand sampleSpatialMesh c_φ) x) = 0 := by simp [hu_zero]
  rw [hlhs, hrhs, neg_zero]

end Papers.arxiv_2504_02475
