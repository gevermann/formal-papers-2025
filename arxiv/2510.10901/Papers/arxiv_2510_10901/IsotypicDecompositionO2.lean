module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.IsotypicDecompositionO2Base

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Papers.arxiv_2510_10901.Z2BrouwerParity

/-!
# Orthogonal Completeness of $O(2)$-Isotypic Decomposition and `eq:degree_T`

This module establishes:
- Section 3: Orthogonal completeness of the isotypic decomposition
  $V = V_0 \oplus V_- \oplus \bigoplus_{m \in \mathcal{M}(V)} W_m$
  (`iSup_isotypicComponents_eq_top`), pairwise orthogonality of all components, and active folded
  frequency set `activeFoldedFreqs V`;
- Section 4: `degO2_neg_ball_detRepSpace` ($\deg_{O(2)}(-\mathrm{id}, B(\mathcal{V}_-)) =
  \deg_{\mathcal{V}_-}$), the linear equivariant degree product formula `eq:degree_T`
  (`degO2_equivariantCLE_ball_eq`, `main.tex:383-414`), and its involutivity in $A(O(2))$
  (`degO2_equivariantCLE_ball_mul_self`).
-/

public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real
open scoped RealInnerProductSpace
open scoped Papers.arxiv_2510_10901

/-! ### 3. Orthogonal completeness and active folded frequencies -/

section Completeness

/-- `trivialIsotypicComponent V` and `detIsotypicComponent V` are orthogonal. -/
theorem trivialIsotypicComponent_isOrtho_det {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    (horth : IsOrthogonalO2Rep V) :
    trivialIsotypicComponent V ⟂ detIsotypicComponent V := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  exact inner_plus_minus_eq_zero horth
    ((mem_trivialIsotypicComponent_iff.mp hu) kappa)
    (mem_detIsotypicComponent_iff.mp hw).2

/-- `so2FixedSubspace V = trivialIsotypicComponent V ⊔ detIsotypicComponent V`. -/
theorem so2FixedSubspace_eq_sup {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] :
    so2FixedSubspace V = trivialIsotypicComponent V ⊔ detIsotypicComponent V := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro v hv
    have hv_so2 : ∀ g ∈ SO2, g • v = v := mem_so2FixedSubspace_iff.mp hv
    have hkap_so2 : ∀ g ∈ SO2, g • (kappa • v) = kappa • v := by
      intro g hg
      obtain ⟨z, rfl⟩ := exists_rotHom_eq_of_mem_SO2 hg
      have hzk : rotHom z * kappa = kappa * rotHom z⁻¹ := by rw [kappa_mul_rot, inv_inv]
      rw [← mul_smul, hzk, mul_smul, hv_so2 _ (rotHom_mem_SO2 _)]
    have hplus : (1 / 2 : ℝ) • (v + kappa • v) ∈ trivialIsotypicComponent V := by
      rw [mem_trivialIsotypicComponent_iff]
      intro g
      rw [smul_comm]
      congr 1
      rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [smul_add, hv_so2 _ (rotHom_mem_SO2 z), hkap_so2 _ (rotHom_mem_SO2 z)]
      · rw [mul_smul, smul_add, ← mul_smul, kappa_mul_self, one_smul, add_comm,
          smul_add, hv_so2 _ (rotHom_mem_SO2 z), hkap_so2 _ (rotHom_mem_SO2 z)]
    have hminus : (1 / 2 : ℝ) • (v - kappa • v) ∈ detIsotypicComponent V := by
      rw [mem_detIsotypicComponent_iff]
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rw [smul_comm, smul_sub, hv_so2 g hg, hkap_so2 g hg]
      · rw [smul_comm, smul_sub, ← mul_smul, kappa_mul_self, one_smul, ← smul_neg, neg_sub]
    have hsum : (1 / 2 : ℝ) • (v + kappa • v) + (1 / 2 : ℝ) • (v - kappa • v) = v := by
      rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
      norm_num
    rw [← hsum]
    exact Submodule.add_mem (trivialIsotypicComponent V ⊔ detIsotypicComponent V)
      (Submodule.mem_sup_left hplus) (Submodule.mem_sup_right hminus)
  · intro v hv
    rw [mem_so2FixedSubspace_iff]
    intro g _
    exact (mem_trivialIsotypicComponent_iff.mp hv) g
  · intro v hv
    rw [mem_so2FixedSubspace_iff]
    exact (mem_detIsotypicComponent_iff.mp hv).1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]

/-- The `0`-eigenspace of `(rotGenerator V) ^ 2` on an orthogonal $O(2)$-representation equals
`so2FixedSubspace V`. -/
theorem eigenspace_rotGenerator_sq_zero (horth : IsOrthogonalO2Rep V) :
    Module.End.eigenspace (rotGenerator V ^ 2) 0 = so2FixedSubspace V := by
  ext v
  rw [Module.End.mem_eigenspace_iff, zero_smul, mem_so2FixedSubspace_iff]
  have hmem : (∀ g ∈ SO2, g • v = v) ↔ v ∈ Dynamics.fixedSubmodule ℝ SO2 V :=
    Dynamics.mem_fixedSubmodule_iff.symm
  rw [hmem, mem_fixedSubmodule_SO2_iff_rotGenerator_eq_zero]
  constructor
  · intro hv2
    have hnorm : -‖rotGenerator V v‖ ^ 2 = 0 := by
      have h1 := inner_rotGenerator_sq_self horth v
      rw [hv2, inner_zero_right] at h1
      exact h1.symm
    have hnorm0 : ‖rotGenerator V v‖ = 0 := by nlinarith [norm_nonneg (rotGenerator V v)]
    exact norm_eq_zero.mp hnorm0
  · intro hv
    change rotGenerator V (rotGenerator V v) = 0
    rw [hv, map_zero]

/-- `so2FixedSubspace V` is orthogonal to `foldedIsotypicComponent V m` for every `m : ℕ+`. -/
theorem so2FixedSubspace_isOrtho_folded (horth : IsOrthogonalO2Rep V) (m : ℕ+) :
    so2FixedSubspace V ⟂ foldedIsotypicComponent V m := by
  rw [← eigenspace_rotGenerator_sq_zero horth]
  refine (isSymmetric_rotGenerator_sq V horth).orthogonalFamily_eigenspaces.isOrtho ?_
  intro h
  have h1 : (0 : ℝ) = -((m : ℝ) ^ 2) := h
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr m.pos)
  linarith

/-- Distinct folded isotypic components `foldedIsotypicComponent V m` and
`foldedIsotypicComponent V k` (`m ≠ k`) are orthogonal. -/
theorem foldedIsotypicComponent_isOrtho (horth : IsOrthogonalO2Rep V) {m k : ℕ+} (hmk : m ≠ k) :
    foldedIsotypicComponent V m ⟂ foldedIsotypicComponent V k := by
  refine (isSymmetric_rotGenerator_sq V horth).orthogonalFamily_eigenspaces.isOrtho ?_
  intro h
  have h1 : -((m : ℝ) ^ 2) = -((k : ℝ) ^ 2) := h
  have hm_pos : (0 : ℝ) ≤ (m : ℝ) := (Nat.cast_pos.mpr m.pos).le
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) := (Nat.cast_pos.mpr k.pos).le
  have hsq : (m : ℝ) ^ 2 = (k : ℝ) ^ 2 := neg_inj.mp h1
  have hcast : (m : ℝ) = (k : ℝ) := (sq_eq_sq₀ hm_pos hk_pos).mp hsq
  exact hmk (PNat.coe_injective (Nat.cast_injective hcast))

/-- Every eigenspace of `(rotGenerator V) ^ 2` is contained in
`so2FixedSubspace V ⊔ ⨆ m : ℕ+, foldedIsotypicComponent V m`. -/
private lemma eigenspace_le_so2_sup_folded (horth : IsOrthogonalO2Rep V) (μ : ℝ) :
    Module.End.eigenspace (rotGenerator V ^ 2) μ ≤
      so2FixedSubspace V ⊔ ⨆ m : ℕ+, foldedIsotypicComponent V m := by
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0
    exact Submodule.zero_mem _
  · rw [Module.End.mem_eigenspace_iff] at hv
    rcases exists_pnat_of_eigenvector_rotGenerator_sq horth hv0 hv with rfl | ⟨m, rfl⟩
    · have hv_so2 : v ∈ so2FixedSubspace V := by
        rw [← eigenspace_rotGenerator_sq_zero horth, Module.End.mem_eigenspace_iff]
        exact hv
      exact Submodule.mem_sup_left hv_so2
    · have hv_fold : v ∈ foldedIsotypicComponent V m := by
        rw [mem_foldedIsotypicComponent_iff]
        exact hv
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem m hv_fold)

/-- Global orthogonal completeness:
`trivialIsotypicComponent V ⊔ detIsotypicComponent V ⊔ ⨆ m : ℕ+, foldedIsotypicComponent V m =
  ⊤`. -/
theorem iSup_isotypicComponents_eq_top (horth : IsOrthogonalO2Rep V) :
    trivialIsotypicComponent V ⊔ detIsotypicComponent V ⊔
      (⨆ m : ℕ+, foldedIsotypicComponent V m) = ⊤ := by
  rw [← so2FixedSubspace_eq_sup]
  let S : Submodule ℝ V := so2FixedSubspace V ⊔ ⨆ m : ℕ+, foldedIsotypicComponent V m
  have hle : (⨆ μ : ℝ, Module.End.eigenspace (rotGenerator V ^ 2) μ) ≤ S :=
    iSup_le (eigenspace_le_so2_sup_folded horth)
  have hspec : (⨆ μ : ℝ, Module.End.eigenspace (rotGenerator V ^ 2) μ) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    exact (isSymmetric_rotGenerator_sq V horth).orthogonalComplement_iSup_eigenspaces_eq_bot
  rw [hspec] at hle
  exact top_le_iff.mp hle

end Completeness

/-- Finite set of positive frequencies $m \in \mathbb{N}_+$ containing every $m$ with
`foldedIsotypicComponent V m ≠ ⊥` (using `1` as fallback for zero eigenvalues of
`rotGenerator V ^ 2`). -/
noncomputable def activeFoldedFreqs (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    [ContinuousSMul O2 V] (horth : IsOrthogonalO2Rep V) : Finset ℕ+ := by
  classical
  let hsym := isSymmetric_rotGenerator_sq V horth
  let n := Module.finrank ℝ V
  let evs : Fin n → ℝ := hsym.eigenvalues (rfl : Module.finrank ℝ V = n)
  exact Finset.univ.image fun i : Fin n ↦
    if 0 < (-evs i) then
      let ω := Real.sqrt (-evs i)
      ⟨Nat.floor (ω - 1 / 2) + 1, Nat.succ_pos _⟩
    else ⟨1, Nat.one_pos⟩

section ActiveFreqs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]

private lemma exists_eigenvector_of_folded_ne_bot (horth : IsOrthogonalO2Rep V) (m : ℕ+)
    (hne : foldedIsotypicComponent V m ≠ ⊥) :
    ∃ i : Fin (Module.finrank ℝ V),
      (isSymmetric_rotGenerator_sq V horth).eigenvalues
        (rfl : Module.finrank ℝ V = Module.finrank ℝ V) i = -((m : ℝ) ^ 2) := by
  let hsym := isSymmetric_rotGenerator_sq V horth
  let n := Module.finrank ℝ V
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℝ V = n)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
  by_contra hno
  push Not at hno
  have hv_ortho : ∀ i : Fin n, ⟪(b i : V), v⟫ = 0 := by
    intro i
    let μ := hsym.eigenvalues (rfl : Module.finrank ℝ V = n) i
    have hbi_eig : (rotGenerator V ^ 2) (b i) = μ • b i :=
      hsym.apply_eigenvectorBasis (rfl : Module.finrank ℝ V = n) i
    have hv_eig : (rotGenerator V ^ 2) v = (-((m : ℝ) ^ 2)) • v :=
      mem_foldedIsotypicComponent_iff.mp hv
    have hsym_eq : ⟪(rotGenerator V ^ 2) (b i), v⟫ = ⟪b i, (rotGenerator V ^ 2) v⟫ :=
      hsym (b i) v
    rw [hbi_eig, hv_eig, real_inner_smul_left, real_inner_smul_right] at hsym_eq
    have hdiff : (μ - (-((m : ℝ) ^ 2))) * ⟪b i, v⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hno i))
  have hv_zero : v = 0 := by
    rw [← b.sum_repr' v]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hv_ortho i, zero_smul]
  exact hv0 hv_zero

/-- For any `m : ℕ+`, if `foldedIsotypicComponent V m ≠ ⊥`, then
`m ∈ activeFoldedFreqs V horth`. -/
theorem mem_activeFoldedFreqs_of_ne_bot (horth : IsOrthogonalO2Rep V) {m : ℕ+}
    (hne : foldedIsotypicComponent V m ≠ ⊥) :
    m ∈ activeFoldedFreqs V horth := by
  classical
  obtain ⟨i, hi⟩ := exists_eigenvector_of_folded_ne_bot horth m hne
  rw [activeFoldedFreqs, Finset.mem_image]
  refine ⟨i, Finset.mem_univ i, ?_⟩
  let ev : ℝ := -((isSymmetric_rotGenerator_sq V horth).eigenvalues
    (rfl : Module.finrank ℝ V = Module.finrank ℝ V) i)
  have hneg_ev : ev = (m : ℝ) ^ 2 := by
    dsimp [ev]
    rw [hi, neg_neg]
  have hpos : 0 < ev := by
    rw [hneg_ev]
    exact sq_pos_of_pos (Nat.cast_pos.mpr m.pos)
  change (if 0 < ev then (⟨Nat.floor (Real.sqrt ev - 1 / 2) + 1, Nat.succ_pos _⟩ : ℕ+)
    else (⟨1, Nat.one_pos⟩ : ℕ+)) = m
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos))]
  apply PNat.coe_injective
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := (Nat.cast_pos.mpr m.pos).le
  have hsqrt : Real.sqrt ev = (m : ℝ) := by
    rw [hneg_ev, Real.sqrt_sq hm_nonneg]
  change Nat.floor (Real.sqrt ev - 1 / 2) + 1 = (m : ℕ)
  rw [hsqrt]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
  have hfloor : Nat.floor ((m : ℝ) - 1 / 2) = n := by
    rw [Nat.floor_eq_iff (by linarith)]
    have hn' : (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hn
    constructor <;> linarith
  rw [hfloor, ← Nat.succ_eq_add_one, ← hn]

/-- `foldedIsotypicComponent V m = ⊥` whenever `m ∉ activeFoldedFreqs V horth`. -/
theorem foldedIsotypicComponent_eq_bot_of_notMem (horth : IsOrthogonalO2Rep V) {m : ℕ+}
    (hm : m ∉ activeFoldedFreqs V horth) :
    foldedIsotypicComponent V m = ⊥ := by
  by_contra hne
  exact hm (mem_activeFoldedFreqs_of_ne_bot horth hne)

/-- Completeness restricted to the finite set `activeFoldedFreqs V horth`:
`trivialIsotypicComponent V ⊔ detIsotypicComponent V ⊔
  ⨆ m ∈ activeFoldedFreqs V horth, foldedIsotypicComponent V m = ⊤`. -/
theorem biSup_activeFoldedFreqs_eq_top (horth : IsOrthogonalO2Rep V) :
    trivialIsotypicComponent V ⊔ detIsotypicComponent V ⊔
      (⨆ m ∈ activeFoldedFreqs V horth, foldedIsotypicComponent V m) = ⊤ := by
  have hiSup : (⨆ m : ℕ+, foldedIsotypicComponent V m) =
      ⨆ m ∈ activeFoldedFreqs V horth, foldedIsotypicComponent V m := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ ?_
      by_cases hm : m ∈ activeFoldedFreqs V horth
      · exact le_biSup (fun k ↦ foldedIsotypicComponent V k) hm
      · rw [foldedIsotypicComponent_eq_bot_of_notMem horth hm]
        exact bot_le
    · exact iSup₂_le fun m _ ↦ le_iSup (fun k ↦ foldedIsotypicComponent V k) m
  rw [← hiSup]
  exact iSup_isotypicComponents_eq_top horth

end ActiveFreqs

/-! ### 4. Linear equivariant degree formula `eq:degree_T` and involutivity -/

section LinearEquivariantDegree

/-- Evaluation of `degO2` on `(-id, B(V_-))` (`DetRepSpace`):
$\deg_{O(2)}(-\mathrm{id}, B(\mathcal{V}_-)) = \deg_{\mathcal{V}_-} = (O(2)) - (SO(2))$. -/
theorem degO2_neg_ball_detRepSpace :
    degO2 (fun v : DetRepSpace ↦ -v) (Metric.ball 0 1) = detBasicDegreeO2 := by
  have hadm := isAdmissibleGPair_neg_id_ball detRepSpace_orthogonal
  refine markO2_injective fun oH hoH ↦ ?_
  have hfixed : ∀ H : Subgroup O2,
      fixedBrouwerDegreeO2 hadm.isEquivariant (Metric.ball (0 : DetRepSpace) 1) H =
        (-1 : ℤ) ^ Module.finrank ℝ (Dynamics.fixedSubmodule ℝ H DetRepSpace) := by
    intro H
    have hrest :
        fixedRestrictionO2 hadm.isEquivariant H =
          fun y : Dynamics.fixedSubmodule ℝ H DetRepSpace ↦ -y := rfl
    have hslice :
        fixedSliceO2 (Metric.ball (0 : DetRepSpace) 1) H =
          Metric.ball (0 : Dynamics.fixedSubmodule ℝ H DetRepSpace) 1 := by
      ext y
      rw [mem_fixedSliceO2_iff, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right]
      rfl
    rw [fixedBrouwerDegreeO2_def, hrest, hslice]
    exact brouwerDegree_neg_unit_ball_eq_neg_one_pow_finrank
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · rw [markO2_degO2_top hadm, hfixed ⊤, markO2_detBasicDegreeO2_top]
  · rw [markO2_degO2_SO2 hadm, hfixed SO2, markO2_detBasicDegreeO2_SO2]
  · rw [markO2_degO2_dihedral hadm k, hfixed (dihedralSubgroupO2 k),
      markO2_detBasicDegreeO2_dihedral k]

/-- Any $O(2)$-equivariant continuous linear equivalence `T : V ≃L[ℝ] V` on an orthogonal
$O(2)$-representation $V$ forms an admissible $O(2)$-pair `(T, Metric.ball 0 1)`. -/
theorem isAdmissibleGPair_equivariantCLE_ball {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction O2 V]
    (horth : IsOrthogonalO2Rep V) {T : V ≃L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) :
    Dynamics.IsAdmissibleGPair O2 T (Metric.ball 0 1) := by
  rw [Dynamics.isAdmissibleGPair_iff]
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, hT, T.continuous.continuousOn, ?_⟩
  · rw [PaperLib.MulAction.isInvariantSet_iff]
    intro g x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rwa [horth g x]
  · intro x hx hTx
    rw [frontier_ball (0 : V) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x = 0 := T.injective (by rw [hTx, map_zero])
    rw [hx0, norm_zero] at hx
    norm_num at hx

section EquivariantCLEInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]

omit [FiniteDimensional ℝ V] [ContinuousSMul O2 V] in
theorem mapsTo_trivialIsotypicComponent {T : V →L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) :
    ∀ x ∈ trivialIsotypicComponent V, T x ∈ trivialIsotypicComponent V := by
  intro x hx
  rw [mem_trivialIsotypicComponent_iff] at hx ⊢
  intro g
  rw [← hT g x, hx g]

omit [FiniteDimensional ℝ V] [ContinuousSMul O2 V] in
theorem mapsTo_detIsotypicComponent {T : V →L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) :
    ∀ x ∈ detIsotypicComponent V, T x ∈ detIsotypicComponent V := by
  intro x hx
  rw [mem_detIsotypicComponent_iff] at hx ⊢
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · rw [← hT g x, hx.1 g hg]
  · rw [← hT kappa x, hx.2, map_neg]

theorem mapsTo_foldedIsotypicComponent {T : V →L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) (m : ℕ+) :
    ∀ x ∈ foldedIsotypicComponent V m, T x ∈ foldedIsotypicComponent V m := by
  intro x hx
  rw [mem_foldedIsotypicComponent_iff] at hx ⊢
  rw [← continuousLinearMap_comm_rotGenerator V hT x,
    ← continuousLinearMap_comm_rotGenerator V hT (rotGenerator V x), hx, map_smul]

theorem mapsTo_foldedIsotypicPlus {T : V →L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) (m : ℕ+) :
    ∀ x ∈ foldedIsotypicPlus V m, T x ∈ foldedIsotypicPlus V m := by
  intro x hx
  rw [mem_foldedIsotypicPlus_iff] at hx ⊢
  refine ⟨mapsTo_foldedIsotypicComponent hT m x hx.1, ?_⟩
  rw [← hT kappa x, hx.2]

theorem mapsTo_foldedIsotypicMinus {T : V →L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) (m : ℕ+) :
    ∀ x ∈ foldedIsotypicMinus V m, T x ∈ foldedIsotypicMinus V m := by
  intro x hx
  rw [mem_foldedIsotypicMinus_iff] at hx ⊢
  refine ⟨mapsTo_foldedIsotypicComponent hT m x hx.1, ?_⟩
  rw [← hT kappa x, hx.2, map_neg]

private lemma mapsTo_sup {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : E →ₗ[ℝ] E)
    {S₁ S₂ : Submodule ℝ E} (h₁ : ∀ x ∈ S₁, M x ∈ S₁) (h₂ : ∀ x ∈ S₂, M x ∈ S₂) :
    ∀ x ∈ S₁ ⊔ S₂, M x ∈ S₁ ⊔ S₂ := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem (S₁ ⊔ S₂) (Submodule.mem_sup_left (h₁ u hu))
    (Submodule.mem_sup_right (h₂ v hv))

/-- Determinant of a linear endomorphism `M` on `S₁ ⊔ S₂` when `S₁ ⟂ S₂` and both `S₁, S₂` are
`M`-invariant. -/
private lemma det_sup_of_isOrtho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : E →ₗ[ℝ] E) (S₁ S₂ : Submodule ℝ E) (hortho : S₁ ⟂ S₂)
    (h₁ : ∀ x ∈ S₁, M x ∈ S₁) (h₂ : ∀ x ∈ S₂, M x ∈ S₂) :
    (M.restrict (mapsTo_sup M h₁ h₂)).det =
      (M.restrict h₁).det * (M.restrict h₂).det := by
  let S := S₁ ⊔ S₂
  let S₁' : Submodule ℝ S := S₁.comap S.subtype
  let S₂' : Submodule ℝ S := S₂.comap S.subtype
  have hcompl : IsCompl S₁' S₂' := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext ⟨x, hx⟩
      simp only [S₁', S₂', Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.mem_bot]
      refine ⟨fun hmem ↦ Subtype.ext ?_, fun h0 ↦ ?_⟩
      · have h0 : x ∈ S₁ ⊓ S₂ := hmem
        rw [disjoint_iff.mp hortho.disjoint, Submodule.mem_bot] at h0
        exact h0
      · have hx0 : x = 0 := congrArg Subtype.val h0
        subst hx0
        exact ⟨S₁.zero_mem, S₂.zero_mem⟩
    · rw [codisjoint_iff]
      ext ⟨x, hx⟩
      simp only [Submodule.mem_top, iff_true]
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.add_mem (S₁' ⊔ S₂')
        (Submodule.mem_sup_left (show (⟨u, Submodule.mem_sup_left hu⟩ : S) ∈ S₁' from hu))
        (Submodule.mem_sup_right (show (⟨v, Submodule.mem_sup_right hv⟩ : S) ∈ S₂' from hv))
  let e₁ : S₁ ≃ₗ[ℝ] S₁' :=
    { toFun := fun u ↦ ⟨⟨u.1, Submodule.mem_sup_left u.2⟩, u.2⟩
      invFun := fun u ↦ ⟨u.1.1, u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : S₂ ≃ₗ[ℝ] S₂' :=
    { toFun := fun v ↦ ⟨⟨v.1, Submodule.mem_sup_right v.2⟩, v.2⟩
      invFun := fun v ↦ ⟨v.1.1, v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let Φ : (S₁ × S₂) ≃ₗ[ℝ] S := (e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl S₁' S₂' hcompl)
  have hconj :
      (Φ.toLinearMap ∘ₗ LinearMap.prodMap (M.restrict h₁) (M.restrict h₂) ∘ₗ
        Φ.symm.toLinearMap) =
      M.restrict (mapsTo_sup M h₁ h₂) := by
    ext ⟨x, hx⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have hsymm : Φ.symm ⟨u + v, hx⟩ = (⟨u, hu⟩, ⟨v, hv⟩) := by
      rw [← LinearEquiv.eq_symm_apply]
      rfl
    change (Φ ((M.restrict h₁ (Φ.symm ⟨u + v, hx⟩).1),
        (M.restrict h₂ (Φ.symm ⟨u + v, hx⟩).2)) : E) = M (u + v)
    rw [hsymm]
    change M u + M v = M (u + v)
    exact (map_add M u v).symm
  rw [← hconj, LinearMap.det_conj (LinearMap.prodMap (M.restrict h₁) (M.restrict h₂)) Φ,
    LinearMap.det_prodMap]

private lemma mapsTo_biSup {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : E →ₗ[ℝ] E)
    (F : Finset ℕ+) (P : ℕ+ → Submodule ℝ E)
    (hP : ∀ m : ℕ+, ∀ x ∈ P m, M x ∈ P m) :
    ∀ x ∈ (⨆ m ∈ F, P m), M x ∈ (⨆ m ∈ F, P m) := by
  intro x hx
  have hle : (⨆ m ∈ F, P m) ≤ (⨆ m ∈ F, P m).comap M :=
    iSup₂_le fun m hm y hy ↦ Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm (hP m y hy))
  exact hle hx

/-- Determinant of `M.restrict` on a finite orthogonal supremum `⨆ m ∈ F, P m` of `M`-invariant
subspaces equals the product `∏ m ∈ F, (M.restrict (hP m)).det`. -/
private lemma det_biSup_of_pairwise_isOrtho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : E →ₗ[ℝ] E) (F : Finset ℕ+)
    (P : ℕ+ → Submodule ℝ E) (hortho : ∀ m k : ℕ+, m ≠ k → P m ⟂ P k)
    (hP : ∀ m : ℕ+, ∀ x ∈ P m, M x ∈ P m) :
    (M.restrict (mapsTo_biSup M F P hP)).det = ∏ m ∈ F, (M.restrict (hP m)).det := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hbot : (⨆ m ∈ (∅ : Finset ℕ+), P m) = ⊥ := by simp
    have hsub : Subsingleton (↥(⨆ m ∈ (∅ : Finset ℕ+), P m)) := by
      rw [hbot]
      exact (Submodule.subsingleton_iff ℝ).mp inferInstance
    exact LinearMap.det_eq_one_of_subsingleton _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hbiSup : (⨆ m ∈ insert a s, P m) = P a ⊔ (⨆ m ∈ s, P m) :=
      Finset.iSup_insert a s P
    have hortho_as : P a ⟂ (⨆ m ∈ s, P m) := by
      rw [Submodule.isOrtho_iSup_right]
      intro m
      rw [Submodule.isOrtho_iSup_right]
      intro hm
      exact hortho a m (fun heq ↦ ha (heq ▸ hm))
    let e : ↥(⨆ m ∈ insert a s, P m) ≃ₗ[ℝ] ↥(P a ⊔ ⨆ m ∈ s, P m) :=
      LinearEquiv.ofEq _ _ hbiSup
    have hconj :
        (e.toLinearMap ∘ₗ M.restrict (mapsTo_biSup M (insert a s) P hP) ∘ₗ e.symm.toLinearMap) =
        M.restrict (mapsTo_sup M (hP a) (mapsTo_biSup M s P hP)) := by
      ext ⟨x, hx⟩
      rfl
    have hdet_eq :
        (M.restrict (mapsTo_biSup M (insert a s) P hP)).det =
        (e.toLinearMap ∘ₗ M.restrict (mapsTo_biSup M (insert a s) P hP) ∘ₗ
          e.symm.toLinearMap).det :=
      (LinearMap.det_conj (M.restrict (mapsTo_biSup M (insert a s) P hP)) e).symm
    rw [hdet_eq, hconj,
      det_sup_of_isOrtho M (P a) (⨆ m ∈ s, P m) hortho_as (hP a) (mapsTo_biSup M s P hP), ih]

private lemma foldedIsotypicPlus_isOrtho (horth : IsOrthogonalO2Rep V) {m k : ℕ+} (hmk : m ≠ k) :
    foldedIsotypicPlus V m ⟂ foldedIsotypicPlus V k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  exact (Submodule.isOrtho_iff_inner_eq.mp (foldedIsotypicComponent_isOrtho horth hmk))
    u (mem_foldedIsotypicPlus_iff.mp hu).1 w (mem_foldedIsotypicPlus_iff.mp hw).1

private lemma trivial_isOrtho_biSup_folded (horth : IsOrthogonalO2Rep V) (F : Finset ℕ+) :
    trivialIsotypicComponent V ⟂ (⨆ m ∈ F, foldedIsotypicComponent V m) := by
  rw [Submodule.isOrtho_iSup_right]
  intro m
  rw [Submodule.isOrtho_iSup_right]
  intro _
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  have hu_so2 : u ∈ so2FixedSubspace V := by
    rw [mem_so2FixedSubspace_iff]
    intro g _
    exact (mem_trivialIsotypicComponent_iff.mp hu) g
  exact (Submodule.isOrtho_iff_inner_eq.mp (so2FixedSubspace_isOrtho_folded horth m))
    u hu_so2 w hw

private lemma det_isOrtho_biSup_folded (horth : IsOrthogonalO2Rep V) (F : Finset ℕ+) :
    detIsotypicComponent V ⟂ (⨆ m ∈ F, foldedIsotypicComponent V m) := by
  rw [Submodule.isOrtho_iSup_right]
  intro m
  rw [Submodule.isOrtho_iSup_right]
  intro _
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  have hu_so2 : u ∈ so2FixedSubspace V :=
    mem_so2FixedSubspace_iff.mpr (mem_detIsotypicComponent_iff.mp hu).1
  exact (Submodule.isOrtho_iff_inner_eq.mp (so2FixedSubspace_isOrtho_folded horth m))
    u hu_so2 w hw

private lemma trivial_isOrtho_biSup_foldedPlus (horth : IsOrthogonalO2Rep V) (F : Finset ℕ+) :
    trivialIsotypicComponent V ⟂ (⨆ m ∈ F, foldedIsotypicPlus V m) := by
  rw [Submodule.isOrtho_iSup_right]
  intro m
  rw [Submodule.isOrtho_iSup_right]
  intro _
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  exact (Submodule.isOrtho_iff_inner_eq.mp (trivial_isOrtho_biSup_folded horth {m})) u hu w
    (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self m)
      (mem_foldedIsotypicPlus_iff.mp hw).1))

private lemma sum_decomp_biSup_folded (F : Finset ℕ+) {z : V}
    (hz : z ∈ ⨆ m ∈ F, foldedIsotypicComponent V m) :
    ∃ f : ℕ+ → V, (∀ m, f m ∈ foldedIsotypicComponent V m) ∧ z = ∑ m ∈ F, f m := by
  classical
  let N : Submodule ℝ V :=
    { carrier := {x : V | ∃ f : ℕ+ → V,
        (∀ m, f m ∈ foldedIsotypicComponent V m) ∧ x = ∑ m ∈ F, f m}
      zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨fa, hfa, rfl⟩ ⟨fb, hfb, rfl⟩
        exact ⟨fun m ↦ fa m + fb m, fun m ↦ Submodule.add_mem _ (hfa m) (hfb m),
          Finset.sum_add_distrib.symm⟩
      smul_mem' := by
        rintro c a ⟨fa, hfa, rfl⟩
        refine ⟨fun m ↦ c • fa m, fun m ↦ Submodule.smul_mem _ c (hfa m), ?_⟩
        rw [Finset.smul_sum] }
  have hle : (⨆ m ∈ F, foldedIsotypicComponent V m) ≤ N := by
    refine iSup₂_le fun m hm w hw ↦ ?_
    refine ⟨fun n ↦ if n = m then w else 0, fun n ↦ ?_, by simp [hm]⟩
    dsimp only
    split_ifs with hnm
    · subst hnm; exact hw
    · exact Submodule.zero_mem _
  exact hle hz

private lemma dihedral_mem_folded_fix_eq (horth : IsOrthogonalO2Rep V) (k : ℕ+)
    (F : Finset ℕ+) (f : ℕ+ → V) (hf_mem : ∀ m, f m ∈ foldedIsotypicComponent V m)
    (hkap_z : kappa • (∑ m ∈ F, f m) = ∑ m ∈ F, f m)
    (hz_rot : rotHom (circleGen k) • (∑ m ∈ F, f m) = ∑ m ∈ F, f m)
    {m : ℕ+} (hm : m ∈ F) :
    kappa • f m = f m ∧ rotHom (circleGen k) • f m = f m := by
  have hdiff_kap : (∑ n ∈ F, (kappa • f n - f n)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hkap_z, sub_self]
  have hdiff_rot : (∑ n ∈ F, (rotHom (circleGen k) • f n - f n)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hz_rot, sub_self]
  have hmem_kap : ∀ n : ℕ+, kappa • f n - f n ∈ foldedIsotypicComponent V n := fun n ↦
    Submodule.sub_mem _ (smul_mem_foldedIsotypicComponent (hf_mem n) kappa) (hf_mem n)
  have hmem_rot : ∀ n : ℕ+,
      rotHom (circleGen k) • f n - f n ∈ foldedIsotypicComponent V n := fun n ↦
    Submodule.sub_mem _
      (smul_mem_foldedIsotypicComponent (hf_mem n) (rotHom (circleGen k))) (hf_mem n)
  have hinner_kap : ⟪f m, kappa • f m - f m⟫ = 0 := by
    have h0 : ⟪f m, ∑ n ∈ F, (kappa • f n - f n)⟫ = 0 := by
      rw [hdiff_kap, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase F _ hm] at h0
    have hrest : (∑ n ∈ F.erase m, ⟪f m, kappa • f n - f n⟫) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne : m ≠ n := (Finset.mem_erase.mp hn).1.symm
      exact (Submodule.isOrtho_iff_inner_eq.mp
        (foldedIsotypicComponent_isOrtho horth hne)) (f m) (hf_mem m) _ (hmem_kap n)
    rw [hrest, add_zero] at h0
    exact h0
  have hkap_fm : kappa • f m = f m := by
    have hortho_mk : ⟪kappa • f m - f m, kappa • f m - f m⟫ = 0 := by
      have h1 : ⟪kappa • f m, kappa • f m - f m⟫ = 0 := by
        have hadj : ⟪kappa • f m, kappa • f m - f m⟫ =
            ⟪kappa • (kappa • f m), kappa • (kappa • f m - f m)⟫ := by
          have horth_inner : ∀ a b : V, ⟪kappa • a, kappa • b⟫ = ⟪a, b⟫ := fun a b ↦ by
            rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
              real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
              ← smul_add, horth kappa (a + b), horth kappa a, horth kappa b]
          exact (horth_inner _ _).symm
        rw [hadj, ← mul_smul, kappa_mul_self, one_smul, smul_sub, ← mul_smul, kappa_mul_self,
          one_smul, real_inner_comm]
        have hneg : ⟪f m - kappa • f m, f m⟫ = -⟪f m, kappa • f m - f m⟫ := by
          rw [← neg_sub (kappa • f m) (f m), inner_neg_left, real_inner_comm]
        rw [hneg, hinner_kap, neg_zero]
      rw [inner_sub_left, h1, hinner_kap, sub_zero]
    have hnorm_sq : ‖kappa • f m - f m‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hortho_mk
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (kappa • f m - f m)]))
  have hrot_fm : rotHom (circleGen k) • f m = f m := by
    have hinner_r : ⟪f m, rotHom (circleGen k) • f m - f m⟫ = 0 := by
      have h0 : ⟪f m, ∑ n ∈ F, (rotHom (circleGen k) • f n - f n)⟫ = 0 := by
        rw [hdiff_rot, inner_zero_right]
      rw [inner_sum, ← Finset.add_sum_erase F _ hm] at h0
      have hrest : (∑ n ∈ F.erase m, ⟪f m, rotHom (circleGen k) • f n - f n⟫) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hne : m ≠ n := (Finset.mem_erase.mp hn).1.symm
        exact (Submodule.isOrtho_iff_inner_eq.mp
          (foldedIsotypicComponent_isOrtho horth hne)) (f m) (hf_mem m) _ (hmem_rot n)
      rw [hrest, add_zero] at h0
      exact h0
    have hnorm_eq : ‖rotHom (circleGen k) • f m‖ = ‖f m‖ := horth _ _
    have hsq : ‖rotHom (circleGen k) • f m - f m‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm_eq]
      have h2 : ⟪rotHom (circleGen k) • f m, f m⟫ = ⟪f m, f m⟫ := by
        rw [real_inner_comm]
        have hsub : ⟪f m, rotHom (circleGen k) • f m⟫ - ⟪f m, f m⟫ = 0 := by
          rwa [← inner_sub_right]
        linarith
      rw [h2, real_inner_self_eq_norm_sq]
      ring
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (by nlinarith [norm_nonneg (rotHom (circleGen k) • f m - f m)]))
  exact ⟨hkap_fm, hrot_fm⟩

private lemma folded_not_dvd_fix_eq_zero (horth : IsOrthogonalO2Rep V) {k m : ℕ+}
    (hdvd : ¬ (k : ℕ) ∣ (m : ℕ)) {v : V} (hv : v ∈ foldedIsotypicComponent V m)
    (hrot : rotHom (circleGen k) • v = v) : v = 0 := by
  obtain ⟨Φ, hΦ_eq⟩ := foldedIsotypicComponentEquivPiLp horth m
  have hgx : Φ ⟨rotHom (circleGen k) • v,
      smul_mem_foldedIsotypicComponent hv (rotHom (circleGen k))⟩ =
      rotHom (circleGen k) • Φ ⟨v, hv⟩ :=
    hΦ_eq (rotHom (circleGen k)) ⟨v, hv⟩
  have hsub : (⟨rotHom (circleGen k) • v,
      smul_mem_foldedIsotypicComponent hv (rotHom (circleGen k))⟩ :
      foldedIsotypicComponent V m) = ⟨v, hv⟩ := Subtype.ext hrot
  rw [hsub] at hgx
  have hfix_pi : ∀ i,
      foldedRepO2 m (rotHom (circleGen k)) ((Φ ⟨v, hv⟩) i).toComplex =
        ((Φ ⟨v, hv⟩) i).toComplex := fun i ↦
    congrArg FoldedRepSpace.toComplex (congrArg (fun u ↦ u i) hgx.symm)
  have hzero_pi : Φ ⟨v, hv⟩ = 0 := by
    ext i
    have hfix_i := hfix_pi i
    rw [foldedRepO2_rotHom] at hfix_i
    have hne1 : ((circleGen k ^ (m : ℕ) : Circle) : ℂ) ≠ 1 := fun heq ↦ hdvd <| by
      have hc : circleGen k ^ (m : ℕ) = 1 := Circle.ext heq
      rwa [← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen] at hc
    have hmul : (((circleGen k ^ (m : ℕ) : Circle) : ℂ) - 1) *
        ((Φ ⟨v, hv⟩) i).toComplex = 0 := by
      linear_combination hfix_i
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hsub0 : (⟨v, hv⟩ : foldedIsotypicComponent V m) = 0 :=
    Φ.injective (by rw [hzero_pi, map_zero])
  exact congrArg Subtype.val hsub0

private lemma fixedSubmodule_dihedral_eq (horth : IsOrthogonalO2Rep V) (k : ℕ+) :
    Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) V =
      trivialIsotypicComponent V ⊔
        (⨆ m ∈ (activeFoldedFreqs V horth).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ)),
          foldedIsotypicPlus V m) := by
  let F := activeFoldedFreqs V horth
  let Fk := F.filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ))
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Dynamics.mem_fixedSubmodule_iff] at hx
    have hx_top : x ∈ trivialIsotypicComponent V ⊔ detIsotypicComponent V ⊔
        ⨆ m ∈ F, foldedIsotypicComponent V m := by
      rw [biSup_activeFoldedFreqs_eq_top horth]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    have hkap_x : kappa • (u + w + z) = u + w + z := hx kappa (kappa_mem_dihedralSubgroupO2 k)
    have hkap_u : kappa • u = u := (mem_trivialIsotypicComponent_iff.mp hu) kappa
    have hkap_w : kappa • w = -w := (mem_detIsotypicComponent_iff.mp hw).2
    have hw_zero : w = 0 := by
      have hz_ortho_w : ⟪w, z⟫ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp (det_isOrtho_biSup_folded horth F)) w hw z hz
      have hkap_z : kappa • z ∈ ⨆ m ∈ F, foldedIsotypicComponent V m :=
        mapsTo_biSup (kappaLM V) F (foldedIsotypicComponent V)
          (fun m v hv ↦ smul_mem_foldedIsotypicComponent hv kappa) z hz
      have hkap_z_ortho_w : ⟪w, kappa • z⟫ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp (det_isOrtho_biSup_folded horth F)) w hw (kappa • z)
          hkap_z
      have hinner_w : ⟪w, kappa • (u + w + z)⟫ = ⟪w, u + w + z⟫ := congrArg (⟪w, ·⟫) hkap_x
      have huw : ⟪w, u⟫ = 0 := by
        rw [real_inner_comm]
        exact inner_plus_minus_eq_zero horth hkap_u hkap_w
      rw [smul_add, smul_add, hkap_u, hkap_w, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, huw, inner_neg_right, hkap_z_ortho_w,
        hz_ortho_w, real_inner_self_eq_norm_sq] at hinner_w
      have hnorm0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      exact norm_eq_zero.mp hnorm0
    rw [hw_zero, add_zero] at hkap_x ⊢
    have hkap_z : kappa • z = z := by
      rw [smul_add, hkap_u] at hkap_x
      exact add_left_cancel hkap_x
    have hz_rot : rotHom (circleGen k) • z = z := by
      have hgen : rotHom (circleGen k) ∈ dihedralSubgroupO2 k :=
        rotHom_mem_dihedralSubgroupO2_iff.mpr (by
          rw [← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen])
      have hx_rot : rotHom (circleGen k) • u + rotHom (circleGen k) • z = u + z := by
        have h1 := hx (rotHom (circleGen k)) hgen
        rwa [hw_zero, add_zero, smul_add] at h1
      have hu_rot : rotHom (circleGen k) • u = u := (mem_trivialIsotypicComponent_iff.mp hu) _
      rw [hu_rot] at hx_rot
      exact add_left_cancel hx_rot
    have hz_in_Fk : z ∈ ⨆ m ∈ Fk, foldedIsotypicPlus V m := by
      obtain ⟨f, hf_mem, rfl⟩ := sum_decomp_biSup_folded F hz
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      obtain ⟨hkap_fm, hrot_fm⟩ :=
        dihedral_mem_folded_fix_eq horth k F f hf_mem hkap_z hz_rot hm
      have hplus_m : f m ∈ foldedIsotypicPlus V m :=
        mem_foldedIsotypicPlus_iff.mpr ⟨hf_mem m, hkap_fm⟩
      by_cases hdvd : (k : ℕ) ∣ (m : ℕ)
      · have hm_Fk : m ∈ Fk := Finset.mem_filter.mpr ⟨hm, hdvd⟩
        exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm_Fk hplus_m)
      · have hfm0 : f m = 0 := folded_not_dvd_fix_eq_zero horth hdvd (hf_mem m) hrot_fm
        rw [hfm0]
        exact Submodule.zero_mem _
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hz_in_Fk)
  · refine sup_le (fun u hu g _ ↦ (mem_trivialIsotypicComponent_iff.mp hu) g) ?_
    refine iSup₂_le fun m hm u hu g hg ↦ ?_
    obtain ⟨hcomp, hkap⟩ := mem_foldedIsotypicPlus_iff.mp hu
    have hdvd : (k : ℕ) ∣ (m : ℕ) := (Finset.mem_filter.mp hm).2
    obtain ⟨Φ, hΦ_eq⟩ := foldedIsotypicComponentEquivPiLp horth m
    have hsub : (⟨g • u, smul_mem_foldedIsotypicComponent hcomp g⟩ :
        foldedIsotypicComponent V m) = ⟨u, hcomp⟩ := by
      apply Φ.injective
      rw [hΦ_eq g ⟨u, hcomp⟩]
      ext i
      have hkap_pi : starRingEnd ℂ ((Φ ⟨u, hcomp⟩) i).toComplex =
          ((Φ ⟨u, hcomp⟩) i).toComplex := by
        have h1 := hΦ_eq kappa ⟨u, hcomp⟩
        have hsubk : (⟨kappa • u, smul_mem_foldedIsotypicComponent hcomp kappa⟩ :
            foldedIsotypicComponent V m) = ⟨u, hcomp⟩ := Subtype.ext hkap
        rw [hsubk] at h1
        have h2 := congrArg FoldedRepSpace.toComplex (congrArg (fun v ↦ v i) h1.symm)
        change (foldedRepO2 m kappa ((Φ ⟨u, hcomp⟩) i).toComplex) =
          ((Φ ⟨u, hcomp⟩) i).toComplex at h2
        rw [foldedRepO2_kappa] at h2
        exact h2
      rcases mem_dihedralSubgroupO2_iff.mp hg with ⟨z, hz, rfl | rfl⟩
      · rcases hdvd with ⟨d, hd⟩
        have hzm : z ^ (m : ℕ) = 1 := by rw [hd, pow_mul, hz, one_pow]
        change foldedRepO2 m (rotHom z) ((Φ ⟨u, hcomp⟩) i).toComplex =
          ((Φ ⟨u, hcomp⟩) i).toComplex
        rw [foldedRepO2_rotHom, hzm, Circle.coe_one, one_mul]
      · rcases hdvd with ⟨d, hd⟩
        have hzm : z ^ (m : ℕ) = 1 := by rw [hd, pow_mul, hz, one_pow]
        change foldedRepO2 m (rotHom z * kappa) ((Φ ⟨u, hcomp⟩) i).toComplex =
          ((Φ ⟨u, hcomp⟩) i).toComplex
        rw [foldedRepO2_rotHom_mul_kappa, hzm, Circle.coe_one, one_mul, hkap_pi]
    exact congrArg Subtype.val hsub

omit [ContinuousSMul O2 V] in
/-- Brouwer degree `fixedBrouwerDegreeO2` of `T : V ≃L[ℝ] V` on `Metric.ball 0 1` at `H` equals
`(SignType.sign ((T.toLinearMap.restrict hH).det) : ℤ)`. -/
private lemma fixedBrouwerDegreeO2_equivariantCLE_ball {T : V ≃L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) (H : Subgroup O2)
    (hH : ∀ x ∈ Dynamics.fixedSubmodule ℝ H V, T x ∈ Dynamics.fixedSubmodule ℝ H V) :
    fixedBrouwerDegreeO2 hT (Metric.ball (0 : V) 1) H =
      (SignType.sign (T.toLinearMap.restrict hH).det : ℤ) := by
  let E := Dynamics.fixedSubmodule ℝ H V
  let f : E → E := fixedRestrictionO2 hT H
  let fCLM : E →L[ℝ] E := (T.toLinearMap.restrict hH).toContinuousLinearMap
  have hf_eq : f = fCLM := rfl
  have hslice : fixedSliceO2 (Metric.ball (0 : V) 1) H = Metric.ball (0 : E) 1 := by
    ext y
    rw [mem_fixedSliceO2_iff, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right]
    rfl
  have huniq : ∀ y ∈ closure (Metric.ball (0 : E) 1), f y = 0 → y = 0 := by
    intro y _ hy
    exact Subtype.ext (T.injective (by simpa [f] using congrArg Subtype.val hy))
  have hdet_ne : fCLM.det ≠ 0 := by
    intro h0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at h0
    obtain ⟨y, hy_ker, hy0⟩ := h0
    rw [LinearMap.mem_ker] at hy_ker
    have hy0' : y = 0 :=
      Subtype.ext (T.injective (by simpa [fCLM] using congrArg Subtype.val hy_ker))
    exact hy0 hy0'
  rw [fixedBrouwerDegreeO2_def, hslice]
  exact TauCeti.brouwerDegree_eq_sign_det_of_unique Metric.isOpen_ball Metric.isBounded_ball
    (hf_eq ▸ fCLM.continuous.continuousOn) (Metric.mem_ball_self zero_lt_one)
    (by simp [f]) huniq (hf_eq ▸ fCLM.hasFDerivAt) hdet_ne

omit [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V] in
/-- Sign of the determinant of `(T.toLinearMap.restrict hS).det` equals
`(-1 : ℤ) ^ negRealRootCount (T.toLinearMap.restrict hS).charpoly` for any `T`-invariant
submodule `S`. -/
private lemma sign_det_restrict_eq_neg_one_pow {T : V ≃L[ℝ] V} (S : Submodule ℝ V)
    (hS : ∀ x ∈ S, T x ∈ S) :
    (SignType.sign (T.toLinearMap.restrict hS).det : ℤ) =
      (-1 : ℤ) ^ negRealRootCount (T.toLinearMap.restrict hS).charpoly := by
  have hdet_ne : (T.toLinearMap.restrict hS).det ≠ 0 := by
    intro h0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at h0
    obtain ⟨y, hy_ker, hy0⟩ := h0
    rw [LinearMap.mem_ker] at hy_ker
    have hy0' : y = 0 := Subtype.ext (T.injective (by simpa using congrArg Subtype.val hy_ker))
    exact hy0 hy0'
  exact sign_det_eq_neg_one_pow_negRealRootCount hdet_ne

private lemma sign_prod_restrict_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : E →ₗ[ℝ] E) (F : Finset ℕ+)
    (P : ℕ+ → Submodule ℝ E) (hP : ∀ m : ℕ+, ∀ x ∈ P m, M x ∈ P m)
    (hsign : ∀ m : ℕ+,
      (SignType.sign (M.restrict (hP m)).det : ℤ) =
        (-1 : ℤ) ^ negRealRootCount (M.restrict (hP m)).charpoly) :
    (SignType.sign (∏ m ∈ F, (M.restrict (hP m)).det) : ℤ) =
      ∏ m ∈ F, (-1 : ℤ) ^ negRealRootCount (M.restrict (hP m)).charpoly := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, sign_mul, SignType.coe_mul, hsign a, ih]

private lemma basisO2_pow (n : ℕ) : basisO2 ^ n = basisO2 := by
  induction n with
  | zero => exact pow_zero basisO2
  | succ k ih => rw [pow_succ, ih, basisO2_mul_basisO2]

private lemma markO2_pow {oH : OrbitType O2} (hoH : oH ∈ closedFiniteWeylOrbitTypes)
    (a : BurnsideRingO2) (n : ℕ) :
    markO2 oH (a ^ n) = (markO2 oH a) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact markO2_basisO2 oH
  | succ k ih =>
    rw [pow_succ, pow_succ, markO2_mul hoH, ih]

private lemma markO2_prod {ι : Type*} (s : Finset ι) (f : ι → BurnsideRingO2)
    {oH : OrbitType O2} (hoH : oH ∈ closedFiniteWeylOrbitTypes) :
    markO2 oH (∏ i ∈ s, f i) = ∏ i ∈ s, markO2 oH (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact markO2_basisO2 oH
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, markO2_mul hoH, ih]

/-- **Equation `eq:degree_T` (`main.tex:383-414`)**: for any $O(2)$-equivariant linear isomorphism
`T : V ≃L[ℝ] V` on a finite-dimensional continuous orthogonal $O(2)$-representation $V$,
$$\deg_{O(2)}(T, B(V)) = (-(O(2)))^{\mu_0} \cdot (\deg_{\mathcal{V}_-})^{\mu_-} \cdot
  \prod_{m \in \mathcal{M}(V)} (\deg_{\mathcal{V}_m})^{\mu_m},$$
where $\mu_0, \mu_-, \mu_m$ are the counts `negRealRootCount` of strictly negative real eigenvalues
(with algebraic multiplicity) of $T$ restricted to `trivialIsotypicComponent V`,
`detIsotypicComponent V`, and `foldedIsotypicPlus V m`. -/
theorem degO2_equivariantCLE_ball_eq (horth : IsOrthogonalO2Rep V)
    {T : V ≃L[ℝ] V} (hT : MulAction.IsEquivariant O2 T) :
    degO2 T (Metric.ball 0 1) =
      (-basisO2) ^ negRealRootCount
        (T.toLinearMap.restrict
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly *
      detBasicDegreeO2 ^ negRealRootCount
        (T.toLinearMap.restrict
          (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly *
      ∏ m ∈ activeFoldedFreqs V horth,
        basicDegreeO2 (m : ℕ) ^ negRealRootCount
          (T.toLinearMap.restrict
            (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).charpoly := by
  set μ₀ : ℕ := negRealRootCount
    (T.toLinearMap.restrict
      (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly
  set μ_det : ℕ := negRealRootCount
    (T.toLinearMap.restrict
      (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly
  set μ_folded : ℕ+ → ℕ := fun m : ℕ+ ↦ negRealRootCount
    (T.toLinearMap.restrict
      (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).charpoly
  have hadm := isAdmissibleGPair_equivariantCLE_ball horth hT
  let F := activeFoldedFreqs V horth
  have hsign0 :
      (SignType.sign (T.toLinearMap.restrict
        (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).det : ℤ) =
        (-1 : ℤ) ^ μ₀ :=
    sign_det_restrict_eq_neg_one_pow (trivialIsotypicComponent V)
      (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)
  have hsigndet :
      (SignType.sign (T.toLinearMap.restrict
        (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).det : ℤ) =
        (-1 : ℤ) ^ μ_det :=
    sign_det_restrict_eq_neg_one_pow (detIsotypicComponent V)
      (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)
  have hsignfold : ∀ m : ℕ+,
      (SignType.sign (T.toLinearMap.restrict
        (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).det : ℤ) =
        (-1 : ℤ) ^ μ_folded m := fun m ↦
    sign_det_restrict_eq_neg_one_pow (foldedIsotypicPlus V m)
      (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)
  refine markO2_injective fun oH hoH ↦ ?_
  rw [markO2_mul hoH, markO2_mul hoH, markO2_pow hoH, markO2_pow hoH, map_neg, markO2_basisO2,
    markO2_prod F _ hoH]
  simp_rw [markO2_pow hoH]
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · have hH_top : ∀ x ∈ Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) V,
        T x ∈ Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) V :=
      mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT
    rw [markO2_degO2_top hadm, fixedBrouwerDegreeO2_equivariantCLE_ball hT ⊤ hH_top]
    have hdet_eq : (T.toLinearMap.restrict hH_top).det =
        (T.toLinearMap.restrict
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).det := rfl
    rw [hdet_eq, hsign0, markO2_detBasicDegreeO2_top, finrank_fixedSubmodule_detRepSpace_top,
      pow_zero, one_pow, mul_one]
    have hprod1 : (∏ m ∈ F, markO2 (OrbitType.mk ⊤) (basicDegreeO2 (m : ℕ)) ^ μ_folded m) = 1 := by
      refine Finset.prod_eq_one fun m _ ↦ ?_
      rw [markO2_basicDegreeO2_top, finrank_fixedSubmodule_foldedRepSpace_top, pow_zero, one_pow]
    rw [hprod1, mul_one]
  · have hH_SO2 : ∀ x ∈ Dynamics.fixedSubmodule ℝ SO2 V,
        T x ∈ Dynamics.fixedSubmodule ℝ SO2 V := by
      intro x hx
      rw [Dynamics.mem_fixedSubmodule_iff] at hx ⊢
      intro g hg
      rw [← hT g x, hx g hg]
    rw [markO2_degO2_SO2 hadm, fixedBrouwerDegreeO2_equivariantCLE_ball hT SO2 hH_SO2]
    have hso2_eq : Dynamics.fixedSubmodule ℝ SO2 V =
        trivialIsotypicComponent V ⊔ detIsotypicComponent V :=
      so2FixedSubspace_eq_sup
    let e : ↥(Dynamics.fixedSubmodule ℝ SO2 V) ≃ₗ[ℝ]
        ↥(trivialIsotypicComponent V ⊔ detIsotypicComponent V) :=
      LinearEquiv.ofEq _ _ hso2_eq
    have hconj :
        (e.toLinearMap ∘ₗ T.toLinearMap.restrict hH_SO2 ∘ₗ e.symm.toLinearMap) =
        T.toLinearMap.restrict (mapsTo_sup T.toLinearMap
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)
          (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)) := by
      ext ⟨x, hx⟩
      rfl
    have hdet_SO2 :
        (T.toLinearMap.restrict hH_SO2).det =
          (T.toLinearMap.restrict
            (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).det *
            (T.toLinearMap.restrict
              (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).det := by
      have h1 :
          (T.toLinearMap.restrict hH_SO2).det =
          (e.toLinearMap ∘ₗ T.toLinearMap.restrict hH_SO2 ∘ₗ e.symm.toLinearMap).det :=
        (LinearMap.det_conj (T.toLinearMap.restrict hH_SO2) e).symm
      rw [h1, hconj,
        det_sup_of_isOrtho T.toLinearMap (trivialIsotypicComponent V) (detIsotypicComponent V)
          (trivialIsotypicComponent_isOrtho_det horth)
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)
          (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)]
    rw [hdet_SO2, sign_mul, SignType.coe_mul, hsign0, hsigndet, markO2_detBasicDegreeO2_SO2,
      finrank_fixedSubmodule_detRepSpace_SO2, pow_one]
    have hprod1 :
        (∏ m ∈ F, markO2 (OrbitType.mk SO2) (basicDegreeO2 (m : ℕ)) ^ μ_folded m) = 1 := by
      refine Finset.prod_eq_one fun m _ ↦ ?_
      rw [markO2_basicDegreeO2_SO2, finrank_fixedSubmodule_foldedRepSpace_SO2, pow_zero, one_pow]
    rw [hprod1, mul_one]
  · have hH_Dk : ∀ x ∈ Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) V,
        T x ∈ Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) V := by
      intro x hx
      rw [Dynamics.mem_fixedSubmodule_iff] at hx ⊢
      intro g hg
      rw [← hT g x, hx g hg]
    rw [markO2_degO2_dihedral hadm k,
      fixedBrouwerDegreeO2_equivariantCLE_ball hT (dihedralSubgroupO2 k) hH_Dk]
    let Fk := F.filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ))
    let e : ↥(Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) V) ≃ₗ[ℝ]
        ↥(trivialIsotypicComponent V ⊔ ⨆ m ∈ Fk, foldedIsotypicPlus V m) :=
      LinearEquiv.ofEq _ _ (fixedSubmodule_dihedral_eq horth k)
    have hconj :
        (e.toLinearMap ∘ₗ T.toLinearMap.restrict hH_Dk ∘ₗ e.symm.toLinearMap) =
        T.toLinearMap.restrict (mapsTo_sup T.toLinearMap
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)
          (mapsTo_biSup T.toLinearMap Fk (foldedIsotypicPlus V)
            (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT))) := by
      ext ⟨x, hx⟩
      rfl
    have hdet_Dk :
        (T.toLinearMap.restrict hH_Dk).det =
          (T.toLinearMap.restrict
            (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).det *
            ∏ m ∈ Fk,
              (T.toLinearMap.restrict
                (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).det := by
      have h1 :
          (T.toLinearMap.restrict hH_Dk).det =
          (e.toLinearMap ∘ₗ T.toLinearMap.restrict hH_Dk ∘ₗ e.symm.toLinearMap).det :=
        (LinearMap.det_conj (T.toLinearMap.restrict hH_Dk) e).symm
      rw [h1, hconj,
        det_sup_of_isOrtho T.toLinearMap (trivialIsotypicComponent V)
          (⨆ m ∈ Fk, foldedIsotypicPlus V m)
          (trivial_isOrtho_biSup_foldedPlus horth Fk)
          (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)
          (mapsTo_biSup T.toLinearMap Fk (foldedIsotypicPlus V)
            (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT)),
        det_biSup_of_pairwise_isOrtho T.toLinearMap Fk (foldedIsotypicPlus V)
          (fun m n hmn ↦ foldedIsotypicPlus_isOrtho horth hmn)
          (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT)]
    have hsign_prod :
        (SignType.sign (∏ m ∈ Fk,
            (T.toLinearMap.restrict
              (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).det) : ℤ) =
          ∏ m ∈ Fk, (-1 : ℤ) ^ μ_folded m :=
      sign_prod_restrict_eq T.toLinearMap Fk (foldedIsotypicPlus V)
        (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT) hsignfold
    rw [hdet_Dk, sign_mul, SignType.coe_mul, hsign0, hsign_prod,
      markO2_detBasicDegreeO2_dihedral, finrank_fixedSubmodule_detRepSpace_dihedral, pow_zero,
      one_pow, mul_one]
    congr 1
    have hfold_eq :
        (∏ m ∈ F, markO2 (OrbitType.mk (dihedralSubgroupO2 k)) (basicDegreeO2 (m : ℕ)) ^
            μ_folded m) =
          ∏ m ∈ F, (if (k : ℕ) ∣ (m : ℕ) then (-1 : ℤ) ^ μ_folded m else 1) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [markO2_basicDegreeO2_dihedral, finrank_fixedSubmodule_foldedRepSpace_dihedral]
      split_ifs <;> simp
    rw [hfold_eq, ← Finset.prod_filter]

/-- **Involutivity of linear equivariant degree (`main.tex:413-414`)**:
for any $O(2)$-equivariant linear isomorphism `T : V ≃L[ℝ] V` on a finite-dimensional
continuous orthogonal $O(2)$-representation $V$,
$$\deg_{O(2)}(T, B(V)) \cdot \deg_{O(2)}(T, B(V)) = (O(2)).$$ -/
theorem degO2_equivariantCLE_ball_mul_self (horth : IsOrthogonalO2Rep V)
    {T : V ≃L[ℝ] V} (hT : MulAction.IsEquivariant O2 T) :
    degO2 T (Metric.ball 0 1) * degO2 T (Metric.ball 0 1) = basisO2 := by
  rw [degO2_equivariantCLE_ball_eq horth hT]
  set μ₀ : ℕ := negRealRootCount
    (T.toLinearMap.restrict
      (mapsTo_trivialIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly
  set μ_det : ℕ := negRealRootCount
    (T.toLinearMap.restrict
      (mapsTo_detIsotypicComponent (T := (T : V →L[ℝ] V)) hT)).charpoly
  set μ_folded : ℕ+ → ℕ := fun m : ℕ+ ↦ negRealRootCount
    (T.toLinearMap.restrict
      (mapsTo_foldedIsotypicPlus (T := (T : V →L[ℝ] V)) hT m)).charpoly
  have h0 : (-basisO2) ^ μ₀ * (-basisO2) ^ μ₀ = basisO2 := by
    rw [← mul_pow, neg_mul_neg, basisO2_mul_basisO2, basisO2_pow]
  have hdet : detBasicDegreeO2 ^ μ_det * detBasicDegreeO2 ^ μ_det = basisO2 := by
    rw [← mul_pow, detBasicDegreeO2_mul_self, basisO2_pow]
  have hfold :
      (∏ m ∈ activeFoldedFreqs V horth, basicDegreeO2 (m : ℕ) ^ μ_folded m) *
        (∏ m ∈ activeFoldedFreqs V horth, basicDegreeO2 (m : ℕ) ^ μ_folded m) = basisO2 := by
    rw [← Finset.prod_mul_distrib]
    change (∏ m ∈ activeFoldedFreqs V horth,
      basicDegreeO2 (m : ℕ) ^ μ_folded m * basicDegreeO2 (m : ℕ) ^ μ_folded m) = 1
    refine Finset.prod_eq_one fun m _ ↦ ?_
    rw [← mul_pow, basicDegreeO2_mul_self, basisO2_pow]
    rfl
  calc
    ((-basisO2) ^ μ₀ * detBasicDegreeO2 ^ μ_det *
        ∏ m ∈ activeFoldedFreqs V horth, basicDegreeO2 (m : ℕ) ^ μ_folded m) *
      ((-basisO2) ^ μ₀ * detBasicDegreeO2 ^ μ_det *
        ∏ m ∈ activeFoldedFreqs V horth, basicDegreeO2 (m : ℕ) ^ μ_folded m)
        = ((-basisO2) ^ μ₀ * (-basisO2) ^ μ₀) *
            (detBasicDegreeO2 ^ μ_det * detBasicDegreeO2 ^ μ_det) *
            ((∏ m ∈ activeFoldedFreqs V horth, basicDegreeO2 (m : ℕ) ^ μ_folded m) *
              (∏ m ∈ activeFoldedFreqs V horth, basicDegreeO2 (m : ℕ) ^ μ_folded m)) := by ring
    _ = basisO2 * basisO2 * basisO2 := by rw [h0, hdet, hfold]
    _ = basisO2 := by rw [basisO2_mul_basisO2, basisO2_mul_basisO2]

end EquivariantCLEInvariance

end LinearEquivariantDegree

end Papers.arxiv_2510_10901
