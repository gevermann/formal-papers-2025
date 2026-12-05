module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2509_08296.Symmetrization

/-!
# Ladder Operators and `S_N`-Conjugation Covariance

Formalizes Section 2.4 of Kassahun Betre and Nathan Lewis, *Dynamical Quantum Multigraphs*
(`arXiv:2509.08296v1`):

1. One-particle raising and lowering operators `singleRaise`, `singleLower` on `SingleEdgeSpace D`,
   their matrix entries, anticommutator `{L⁺, L⁻}_{nm} = δ_{nm} (2 - δ_{n0} - δ_{m,D-1})`, and
   commutator `[L⁺, L⁻]_{nm} = δ_{nm} (δ_{m,D-1} - δ_{n0})` (with a counterexample to Eq. 264).
2. Multi-edge raising and lowering operators `dirRaise`, `dirLower`, `undirRaise`, `undirLower`,
   their tensor-factor promotion formula (Eq. 269), commutativity across distinct edges, same-edge
   and distinct-edge (anti)commutator relations (with a counterexample to the off-diagonal
   `δ_{ik} δ_{jl}` factor in Eq. 276), ground states `dirGroundState`, `undirGroundState`,
   basis-state generation (Eqs. 324–326), and `S_N`-conjugation covariance.

## Main declarations

* `singleRaise`, `singleLower`: one-particle raising and lowering operators on `SingleEdgeSpace D`,
  with computational-basis matrix entry and (anti)commutator formulas `singleRaise_matrix_entry`,
  `singleLower_matrix_entry`, `singleAnticomm_matrix_entry`, `singleComm_matrix_entry`.
* `localEdgeOp`: promotion `I ⊗ ⋯ ⊗ A_e ⊗ ⋯ ⊗ I` of a one-particle operator `A` at edge `e` to the
  multi-edge configuration Hilbert space via `edgePiTensorEquiv`.
* `dirRaise_eq_localEdgeOp`, `dirLower_eq_localEdgeOp`, `undirRaise_eq_localEdgeOp`,
  `undirLower_eq_localEdgeOp`: Eq. (269) promotion identities.
* `commute_dirRaise`, `commute_dirLower`, `commute_dirRaise_dirLower`, `dirAnticomm_ne_edge`,
  `dirAnticomm_same_edge_entry`, `dirComm_same_edge_entry`, `undirAnticomm_same_edge_entry`,
  `undirComm_same_edge_entry`, `dirAnticomm_eq276_counterexample`: multi-edge (anti)commutators.
* `dirRaise`, `dirLower`, `undirRaise`, `undirLower`, `dirGroundState`, `undirGroundState`,
  `dirKet_eq_prod_dirRaise_groundState`, `undirKet_eq_prod_undirRaise_groundState`,
  `dirPermOp_conj_dirRaise`, `dirPermOp_conj_dirLower`: multi-edge ladder operators, ground states,
  basis generation, and `S_N`-conjugation covariance.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 2.4
  (lines 235–387, Eqs. 238–384).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

/-- One-particle raising operator `L⁺` on `SingleEdgeSpace D`: maps `|n⟩ ↦ |n+1⟩` for `n < D - 1`
and `|D-1⟩ ↦ 0`. -/
noncomputable def singleRaise (D : ℕ) : Module.End ℂ (SingleEdgeSpace D) where
  toFun v := ∑ n : Fin D,
    if h : n.1 + 1 < D then v.ofLp n • EuclideanSpace.single ⟨n.1 + 1, h⟩ 1 else 0
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' a v := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [smul_smul]

/-- One-particle lowering operator `L⁻` on `SingleEdgeSpace D`: maps `|n⟩ ↦ |n-1⟩` for `n > 0`
and `|0⟩ ↦ 0`. -/
noncomputable def singleLower (D : ℕ) : Module.End ℂ (SingleEdgeSpace D) where
  toFun v := ∑ n : Fin D,
    if 0 < n.1 then v.ofLp n • EuclideanSpace.single ⟨n.1 - 1, Nat.sub_lt_of_lt n.2⟩ 1 else 0
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' a v := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [smul_smul]

@[simp]
theorem singleRaise_ket {D : ℕ} (n : Fin D) :
    singleRaise D (EuclideanSpace.single n 1) =
      if h : n.1 + 1 < D then EuclideanSpace.single ⟨n.1 + 1, h⟩ 1 else 0 := by
  classical
  simp only [singleRaise, LinearMap.coe_mk, AddHom.coe_mk, PiLp.ofLp_single]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ n)).elim

@[simp]
theorem singleLower_ket {D : ℕ} (n : Fin D) :
    singleLower D (EuclideanSpace.single n 1) =
      if 0 < n.1 then EuclideanSpace.single ⟨n.1 - 1, Nat.sub_lt_of_lt n.2⟩ 1 else 0 := by
  classical
  simp only [singleLower, LinearMap.coe_mk, AddHom.coe_mk, PiLp.ofLp_single]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ n)).elim

private theorem inner_single_basis {D : ℕ} (a b : Fin D) :
    inner ℂ (EuclideanSpace.single a (1 : ℂ)) (EuclideanSpace.single b 1) =
      if a = b then (1 : ℂ) else 0 := by
  classical
  simp only [EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- Matrix entries of `singleRaise D` in the computational basis `{|0⟩, ..., |D-1⟩}`:
`⟪|n⟩, L⁺ |m⟩⟫ = 1` if `n = m + 1`, and `0` otherwise. -/
theorem singleRaise_matrix_entry {D : ℕ} (n m : Fin D) :
    inner ℂ (EuclideanSpace.single n 1) (singleRaise D (EuclideanSpace.single m 1)) =
      if n.1 = m.1 + 1 then (1 : ℂ) else 0 := by
  rw [singleRaise_ket]
  by_cases h1 : m.1 + 1 < D
  · simp only [h1, ↓reduceDIte, inner_single_basis]
    by_cases h2 : n.1 = m.1 + 1
    · have heq : n = ⟨m.1 + 1, h1⟩ := by ext; exact h2
      simp only [heq, ↓reduceIte]
    · have hne : n ≠ ⟨m.1 + 1, h1⟩ := fun h ↦ h2 (congrArg Fin.val h)
      simp only [hne, h2, ↓reduceIte]
  · simp only [h1, ↓reduceDIte, inner_zero_right]
    have hne : n.1 ≠ m.1 + 1 := by have := n.isLt; omega
    simp only [hne, ↓reduceIte]

/-- Matrix entries of `singleLower D` in the computational basis `{|0⟩, ..., |D-1⟩}`:
`⟪|n⟩, L⁻ |m⟩⟫ = 1` if `n + 1 = m`, and `0` otherwise. -/
theorem singleLower_matrix_entry {D : ℕ} (n m : Fin D) :
    inner ℂ (EuclideanSpace.single n 1) (singleLower D (EuclideanSpace.single m 1)) =
      if n.1 + 1 = m.1 then (1 : ℂ) else 0 := by
  rw [singleLower_ket]
  by_cases h1 : 0 < m.1
  · simp only [h1, ↓reduceIte, inner_single_basis]
    by_cases h2 : n.1 + 1 = m.1
    · have heq : n = ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩ := by ext; dsimp; omega
      have h3 : m.1 - 1 + 1 = m.1 := by omega
      simp only [heq, h3, ↓reduceIte]
    · have hne : n ≠ ⟨m.1 - 1, Nat.sub_lt_of_lt m.2⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte, inner_zero_right]
    have hne : n.1 + 1 ≠ m.1 := by omega
    simp only [hne, ↓reduceIte]

private theorem singleRaise_singleLower_entry {D : ℕ} (n m : Fin D) :
    inner ℂ (EuclideanSpace.single n 1)
      ((singleRaise D * singleLower D) (EuclideanSpace.single m 1)) =
      if n = m ∧ 0 < m.1 then (1 : ℂ) else 0 := by
  simp only [mul_apply_eq_comp, singleLower_ket]
  have hmD : m.1 < D := m.isLt
  by_cases h1 : 0 < m.1
  · simp only [h1, ↓reduceIte, singleRaise_ket]
    have hlt : m.1 - 1 + 1 < D := by omega
    simp only [hlt, ↓reduceDIte, inner_single_basis]
    by_cases h2 : n = m
    · have heq : m = (⟨m.1 - 1 + 1, hlt⟩ : Fin D) := by ext; dsimp; omega
      rw [← heq]; simp only [h2, ↓reduceIte, and_self]
    · have hne : n ≠ (⟨m.1 - 1 + 1, hlt⟩ : Fin D) := by
        intro heq; apply h2; ext; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [hne, h2, ↓reduceIte, false_and]
  · simp [h1]

private theorem singleLower_singleRaise_entry {D : ℕ} (n m : Fin D) :
    inner ℂ (EuclideanSpace.single n 1)
      ((singleLower D * singleRaise D) (EuclideanSpace.single m 1)) =
      if n = m ∧ m.1 + 1 < D then (1 : ℂ) else 0 := by
  simp only [mul_apply_eq_comp, singleRaise_ket]
  by_cases h1 : m.1 + 1 < D
  · simp only [h1, ↓reduceDIte, singleLower_ket]
    have hpos : 0 < m.1 + 1 := by omega
    simp only [hpos, ↓reduceIte, inner_single_basis]
    by_cases h2 : n = m
    · have heq : m = (⟨m.1 + 1 - 1, Nat.sub_lt_of_lt h1⟩ : Fin D) := by ext; dsimp
      rw [← heq]; simp only [h2, ↓reduceIte, and_self]
    · have hne : n ≠ (⟨m.1 + 1 - 1, Nat.sub_lt_of_lt h1⟩ : Fin D) := by
        intro heq; apply h2; ext; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [hne, h2, ↓reduceIte, false_and]
  · simp [h1]

/-- Anticommutator matrix entries `{L⁺, L⁻}_{nm} = δ_{nm} (2 - δ_{n0} - δ_{m, D-1})`. -/
theorem singleAnticomm_matrix_entry {D : ℕ} (n m : Fin D) :
    inner ℂ (EuclideanSpace.single n 1)
      ((singleRaise D * singleLower D + singleLower D * singleRaise D)
        (EuclideanSpace.single m 1)) =
      if n = m then
        (2 : ℂ) - (if n.1 = 0 then 1 else 0) - (if m.1 = D - 1 then 1 else 0)
      else 0 := by
  simp only [LinearMap.add_apply, inner_add_right, singleRaise_singleLower_entry,
    singleLower_singleRaise_entry]
  by_cases hnm : n = m
  · subst hnm
    cases D with
    | zero => exact Fin.elim0 n
    | succ D' =>
      have hnD : n.1 < D' + 1 := n.isLt
      simp only [↓reduceIte, true_and, Nat.add_sub_cancel]
      by_cases h0 : n.1 = 0 <;> by_cases htop : n.1 = D'
      · have hD : D' = 0 := by omega
        simp [h0, hD]; norm_num
      · have hpos : 0 < D' := by omega
        have hne : 0 ≠ D' := by omega
        simp [h0, hpos, hne]; norm_num
      · have hpos : 0 < D' := by omega
        have hne : D' ≠ 0 := by omega
        simp [htop, hpos, hne]; norm_num
      · have hpos : 0 < n.1 := Nat.pos_of_ne_zero h0
        have hlt : n.1 < D' := by omega
        simp [h0, htop, hpos, hlt]; norm_num
  · simp [hnm]

/-- Commutator matrix entries `[L⁺, L⁻]_{nm} = δ_{nm} (δ_{m, D-1} - δ_{n0})`. -/
theorem singleComm_matrix_entry {D : ℕ} (n m : Fin D) :
    inner ℂ (EuclideanSpace.single n 1)
      ((singleRaise D * singleLower D - singleLower D * singleRaise D)
        (EuclideanSpace.single m 1)) =
      if n = m then
        (if m.1 = D - 1 then (1 : ℂ) else 0) - (if n.1 = 0 then 1 else 0)
      else 0 := by
  simp only [LinearMap.sub_apply, inner_sub_right, singleRaise_singleLower_entry,
    singleLower_singleRaise_entry]
  by_cases hnm : n = m
  · subst hnm
    cases D with
    | zero => exact Fin.elim0 n
    | succ D' =>
      have hnD : n.1 < D' + 1 := n.isLt
      simp only [↓reduceIte, true_and, Nat.add_sub_cancel]
      by_cases h0 : n.1 = 0 <;> by_cases htop : n.1 = D'
      · have hD : D' = 0 := by omega
        simp [h0, hD]
      · have hpos : 0 < D' := by omega
        have hne : 0 ≠ D' := by omega
        simp [h0, hpos, hne]
      · have hpos : 0 < D' := by omega
        have hne : D' ≠ 0 := by omega
        simp [htop, hpos, hne]
      · have hpos : 0 < n.1 := Nat.pos_of_ne_zero h0
        have hlt : n.1 < D' := by omega
        simp [h0, htop, hpos, hlt]
  · simp [hnm]

/-- Concrete witnesses on `D = 2` and `D = 3` verifying `L⁻ |1⟩ ≠ 0` (`L⁻ |0⟩ = 0`),
`⟪|0⟩, L⁺ |1⟩⟫ = 0` (`⟪|1⟩, L⁺ |0⟩⟫ = 1`), `[L⁺, L⁻]_{00} = -1 ≠ +1`, `{L⁺, L⁻}_{01} = 0 ≠ -2`,
and `[L⁺, L⁻]_{01} = 0 ≠ +1`. -/
theorem singleComm_eq264_counterexample :
    singleLower 2 (EuclideanSpace.single (1 : Fin 2) 1) ≠ 0 ∧
    inner ℂ (EuclideanSpace.single (0 : Fin 2) 1)
      (singleRaise 2 (EuclideanSpace.single (1 : Fin 2) 1)) = 0 ∧
    inner ℂ (EuclideanSpace.single (0 : Fin 2) 1)
      ((singleRaise 2 * singleLower 2 - singleLower 2 * singleRaise 2)
        (EuclideanSpace.single (0 : Fin 2) 1)) = -1 ∧
    ((if (0 : Fin 2).1 = 0 then (1 : ℂ) else 0) - if (0 : Fin 2).1 = 2 - 1 then 1 else 0) = 1 ∧
    inner ℂ (EuclideanSpace.single (0 : Fin 2) 1)
      ((singleRaise 2 * singleLower 2 + singleLower 2 * singleRaise 2)
        (EuclideanSpace.single (1 : Fin 2) 1)) = 0 ∧
    (2 * (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) -
      (if (0 : Fin 2).1 = 0 then 1 else 0) -
      (if (1 : Fin 2).1 = 2 - 1 then 1 else 0)) = -2 ∧
    inner ℂ (EuclideanSpace.single (0 : Fin 3) 1)
      ((singleRaise 3 * singleLower 3 - singleLower 3 * singleRaise 3)
        (EuclideanSpace.single (1 : Fin 3) 1)) = 0 ∧
    ((if (0 : Fin 3).1 = 0 then (1 : ℂ) else 0) -
      if (1 : Fin 3).1 = 3 - 1 then 1 else 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : SingleEdgeSpace 2 ↦ v.ofLp 0) h
    simp [singleLower_ket] at h0
  · rw [singleRaise_matrix_entry]; norm_num
  · rw [singleComm_matrix_entry, singleAnticomm_matrix_entry, singleComm_matrix_entry]
    norm_num

/-- Promote a single-edge linear operator `A` on `SingleEdgeSpace D` to act on factor `e : E` of
`EuclideanSpace ℂ (E → Fin D)` as `I ⊗ ⋯ ⊗ A_e ⊗ ⋯ ⊗ I`. -/
noncomputable def localEdgeOp {E : Type*} [Fintype E] {D : ℕ} (e : E)
    (A : Module.End ℂ (SingleEdgeSpace D)) :
    Module.End ℂ (EuclideanSpace ℂ (E → Fin D)) where
  toFun ψ := by
    classical
    exact ∑ c : E → Fin D, ∑ m : Fin D,
      (ψ.ofLp c * (A (EuclideanSpace.single (c e) 1)).ofLp m) •
        EuclideanSpace.single (Function.update c e m) 1
  map_add' ψ₁ ψ₂ := by
    classical
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [PiLp.add_apply, add_mul, add_smul]
  map_smul' a ψ := by
    classical
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_smul]

/-- Action of `localEdgeOp e A` on a computational basis vector `EuclideanSpace.single c 1`. -/
@[simp]
theorem localEdgeOp_single {E : Type*} [Fintype E] [inst : DecidableEq E] {D : ℕ}
    (e : E) (A : Module.End ℂ (SingleEdgeSpace D)) (c : E → Fin D) :
    localEdgeOp e A (EuclideanSpace.single c 1) =
      ∑ m : Fin D, (A (EuclideanSpace.single (c e) 1)).ofLp m •
        EuclideanSpace.single (Function.update c e m) 1 := by
  obtain rfl : inst = Classical.decEq E := Subsingleton.elim _ _
  classical
  simp only [localEdgeOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.ofLp_single]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

/-- Under `edgePiTensorEquiv E D`, `localEdgeOp e A` acts on pure tensors `⨂_i f_i` by applying `A`
to the `e`-th tensor factor and the identity to all other factors. -/
theorem localEdgeOp_edgePiTensorEquiv_tprod {E : Type*} [Fintype E] [inst : DecidableEq E] {D : ℕ}
    (e : E) (A : Module.End ℂ (SingleEdgeSpace D)) (f : E → SingleEdgeSpace D) :
    localEdgeOp e A (edgePiTensorEquiv E D (PiTensorProduct.tprod ℂ f)) =
      edgePiTensorEquiv E D (PiTensorProduct.tprod ℂ (Function.update f e (A (f e)))) := by
  obtain rfl : inst = Classical.decEq E := Subsingleton.elim _ _
  classical
  ext d
  simp only [localEdgeOp, LinearMap.coe_mk, AddHom.coe_mk, edgePiTensorEquiv_tprod]
  have hlhs :
      (∑ c : E → Fin D, ∑ m : Fin D,
        ((∏ i : E, (f i).ofLp (c i)) * (A (EuclideanSpace.single (c e) 1)).ofLp m) •
          EuclideanSpace.single (Function.update c e m) (1 : ℂ)).ofLp d =
      ∑ c : E → Fin D, ∑ m : Fin D,
        if d = Function.update c e m then
          (∏ i : E, (f i).ofLp (c i)) * (A (EuclideanSpace.single (c e) 1)).ofLp m
        else 0 := by
    simp [PiLp.ofLp_single, Pi.single_apply]
  rw [hlhs]
  have hfe : f e = ∑ n : Fin D, (f e).ofLp n • EuclideanSpace.single n (1 : ℂ) := by
    ext n; simp [Pi.single_apply]
  have hAfe : (A (f e)).ofLp (d e) =
      ∑ n : Fin D, (f e).ofLp n * (A (EuclideanSpace.single n 1)).ofLp (d e) := by
    conv_lhs => rw [hfe]
    simp [map_sum, map_smul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have hself : (Function.update f e (A (f e)) e).ofLp (d e) = (A (f e)).ofLp (d e) := by
    rw [Function.update_self]
  have hrest : ∏ i ∈ Finset.univ.erase e, (Function.update f e (A (f e)) i).ofLp (d i) =
      ∏ i ∈ Finset.univ.erase e, (f i).ofLp (d i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hself, hrest, hAfe, Finset.sum_mul]
  have hcollapse : ∀ c : E → Fin D,
      (∑ m : Fin D,
        if d = Function.update c e m then
          (∏ i : E, (f i).ofLp (c i)) * (A (EuclideanSpace.single (c e) 1)).ofLp m
        else 0) =
      if c = Function.update d e (c e) then
        (∏ i : E, (f i).ofLp (c i)) * (A (EuclideanSpace.single (c e) 1)).ofLp (d e)
      else 0 := by
    intro c
    rw [Finset.sum_eq_single (d e)]
    · by_cases hc : c = Function.update d e (c e)
      · have hdc : d = Function.update c e (d e) := by
          funext i; by_cases hi : i = e
          · subst hi; simp
          · have hci := congrFun hc i; simpa [hi] using hci.symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdc).elim, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
      · have hndc : d ≠ Function.update c e (d e) := by
          intro hdc; apply hc; funext i; by_cases hi : i = e
          · subst hi; simp
          · have hdi := congrFun hdc i; simpa [hi] using hdi.symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hndc h).elim, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
    · intro m _ hm
      have hnd : d ≠ Function.update c e m := by
        intro hd; exact hm (by simpa using (congrFun hd e).symm)
      simp [hnd]
    · intro h; exact (h (Finset.mem_univ (d e))).elim
  simp_rw [hcollapse]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij'
    (fun n _ ↦ Function.update d e n)
    (fun c _ ↦ c e)
    (fun n _ ↦ by simp)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun n _ ↦ by simp)
    (fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hc.symm)
    (fun n _ ↦ ?_)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [Function.update_self]
  have hrest2 : ∏ i ∈ Finset.univ.erase e, (f i).ofLp (Function.update d e n i) =
      ∏ i ∈ Finset.univ.erase e, (f i).ofLp (d i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest2]
  ring

/-- Multi-edge raising operator `L⁺_{ij}` on `DirQuantumSpace N D` (Eq. 281). -/
noncomputable def dirRaise {N D : ℕ} (e : DirEdge N) : Module.End ℂ (DirQuantumSpace N D) where
  toFun ψ := ∑ c : DirMultigraphConfig N D,
    if h : (c e).1 + 1 < D then
      ψ.ofLp c • dirKet (Function.update c e ⟨(c e).1 + 1, h⟩)
    else 0
  map_add' ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' a ψ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [smul_smul]

/-- Multi-edge lowering operator `L⁻_{ij}` on `DirQuantumSpace N D` (Eq. 287). -/
noncomputable def dirLower {N D : ℕ} (e : DirEdge N) : Module.End ℂ (DirQuantumSpace N D) where
  toFun ψ := ∑ c : DirMultigraphConfig N D,
    if 0 < (c e).1 then
      ψ.ofLp c • dirKet (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩)
    else 0
  map_add' ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' a ψ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [smul_smul]

@[simp]
theorem dirRaise_dirKet {N D : ℕ} (e : DirEdge N) (c : DirMultigraphConfig N D) :
    dirRaise e (dirKet c) =
      if h : (c e).1 + 1 < D then dirKet (Function.update c e ⟨(c e).1 + 1, h⟩) else 0 := by
  classical
  simp only [dirRaise, LinearMap.coe_mk, AddHom.coe_mk, dirKet_ofLp]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

@[simp]
theorem dirLower_dirKet {N D : ℕ} (e : DirEdge N) (c : DirMultigraphConfig N D) :
    dirLower e (dirKet c) =
      if 0 < (c e).1 then
        dirKet (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩)
      else 0 := by
  classical
  simp only [dirLower, LinearMap.coe_mk, AddHom.coe_mk, dirKet_ofLp]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

/-- Multi-edge raising operator `L⁺_e` on `UndirQuantumSpace N D` (`ℋ^S_MG` and `ℋ^A_MG`,
Eq. 296). -/
noncomputable def undirRaise {N D : ℕ} (e : UndirEdge N) :
    Module.End ℂ (UndirQuantumSpace N D) where
  toFun ψ := ∑ c : UndirMultigraphConfig N D,
    if h : (c e).1 + 1 < D then
      ψ.ofLp c • undirKet (Function.update c e ⟨(c e).1 + 1, h⟩)
    else 0
  map_add' ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' a ψ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [smul_smul]

/-- Multi-edge lowering operator `L⁻_e` on `UndirQuantumSpace N D` (`ℋ^S_MG` and `ℋ^A_MG`,
Eq. 303). -/
noncomputable def undirLower {N D : ℕ} (e : UndirEdge N) :
    Module.End ℂ (UndirQuantumSpace N D) where
  toFun ψ := ∑ c : UndirMultigraphConfig N D,
    if 0 < (c e).1 then
      ψ.ofLp c • undirKet (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩)
    else 0
  map_add' ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [add_smul]
  map_smul' a ψ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp [smul_smul]

@[simp]
theorem undirRaise_undirKet {N D : ℕ} (e : UndirEdge N) (c : UndirMultigraphConfig N D) :
    undirRaise e (undirKet c) =
      if h : (c e).1 + 1 < D then undirKet (Function.update c e ⟨(c e).1 + 1, h⟩) else 0 := by
  classical
  simp only [undirRaise, LinearMap.coe_mk, AddHom.coe_mk, undirKet_ofLp]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

@[simp]
theorem undirLower_undirKet {N D : ℕ} (e : UndirEdge N) (c : UndirMultigraphConfig N D) :
    undirLower e (undirKet c) =
      if 0 < (c e).1 then
        undirKet (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩)
      else 0 := by
  classical
  simp only [undirLower, LinearMap.coe_mk, AddHom.coe_mk, undirKet_ofLp]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

/-- Tensor-product promotion Eq. (269) for `dirRaise`: `L⁺_e = I ⊗ ⋯ ⊗ L⁺_e ⊗ ⋯ ⊗ I`. -/
theorem dirRaise_eq_localEdgeOp {N D : ℕ} (e : DirEdge N) :
    (dirRaise e : Module.End ℂ (DirQuantumSpace N D)) = localEdgeOp e (singleRaise D) := by
  classical
  refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  rw [dirRaise_dirKet, dirKet_def, localEdgeOp_single, singleRaise_ket]
  by_cases h : (b e).1 + 1 < D
  · simp only [h, ↓reduceDIte, PiLp.ofLp_single]
    rw [Finset.sum_eq_single ⟨(b e).1 + 1, h⟩]
    · simp [dirKet_def]
    · intro m _ hm; simp [hm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp [h]

/-- Tensor-product promotion Eq. (269) for `dirLower`: `L⁻_e = I ⊗ ⋯ ⊗ L⁻_e ⊗ ⋯ ⊗ I`. -/
theorem dirLower_eq_localEdgeOp {N D : ℕ} (e : DirEdge N) :
    (dirLower e : Module.End ℂ (DirQuantumSpace N D)) = localEdgeOp e (singleLower D) := by
  classical
  refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  rw [dirLower_dirKet, dirKet_def (c := b), localEdgeOp_single, singleLower_ket]
  by_cases h : 0 < (b e).1
  · simp only [h, ↓reduceIte, PiLp.ofLp_single]
    rw [Finset.sum_eq_single ⟨(b e).1 - 1, Nat.sub_lt_of_lt (b e).2⟩]
    · simp [dirKet_def]
    · intro m _ hm; simp [hm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp [h]

/-- Tensor-product promotion Eq. (269) for `undirRaise`: `L⁺_e = I ⊗ ⋯ ⊗ L⁺_e ⊗ ⋯ ⊗ I`. -/
theorem undirRaise_eq_localEdgeOp {N D : ℕ} (e : UndirEdge N) :
    (undirRaise e : Module.End ℂ (UndirQuantumSpace N D)) = localEdgeOp e (singleRaise D) := by
  classical
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  rw [undirRaise_undirKet, undirKet_def (c := b), localEdgeOp_single, singleRaise_ket]
  by_cases h : (b e).1 + 1 < D
  · simp only [h, ↓reduceDIte, PiLp.ofLp_single]
    rw [Finset.sum_eq_single ⟨(b e).1 + 1, h⟩]
    · simp [undirKet_def]
    · intro m _ hm; simp [hm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp [h]

/-- Tensor-product promotion Eq. (269) for `undirLower`: `L⁻_e = I ⊗ ⋯ ⊗ L⁻_e ⊗ ⋯ ⊗ I`. -/
theorem undirLower_eq_localEdgeOp {N D : ℕ} (e : UndirEdge N) :
    (undirLower e : Module.End ℂ (UndirQuantumSpace N D)) = localEdgeOp e (singleLower D) := by
  classical
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  rw [undirLower_undirKet, undirKet_def (c := b), localEdgeOp_single, singleLower_ket]
  by_cases h : 0 < (b e).1
  · simp only [h, ↓reduceIte, PiLp.ofLp_single]
    rw [Finset.sum_eq_single ⟨(b e).1 - 1, Nat.sub_lt_of_lt (b e).2⟩]
    · simp [undirKet_def]
    · intro m _ hm; simp [hm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp [h]

/-- Raising operators on directed edges commute (`[L⁺_{ij}, L⁺_{kl}] = 0`, Eq. 274). -/
theorem commute_dirRaise {N D : ℕ} (e₁ e₂ : DirEdge N) :
    Commute (dirRaise e₁ : Module.End ℂ (DirQuantumSpace N D)) (dirRaise e₂) := by
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  · refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
    simp only [mul_apply_eq_comp, dirRaise_dirKet]
    by_cases h2 : (b e₂).1 + 1 < D <;> by_cases h1 : (b e₁).1 + 1 < D
    · simp only [h2, h1, ↓reduceDIte, dirRaise_dirKet, Function.update_of_ne heq,
        Function.update_of_ne (Ne.symm heq)]
      rw [Function.update_comm heq]
    · simp only [h2, h1, ↓reduceDIte, dirRaise_dirKet, Function.update_of_ne heq, map_zero]
    · simp only [h2, h1, ↓reduceDIte, dirRaise_dirKet, Function.update_of_ne (Ne.symm heq),
        map_zero]
    · simp [h1, h2]

/-- Lowering operators on directed edges commute (`[L⁻_{ij}, L⁻_{kl}] = 0`, Eq. 274). -/
theorem commute_dirLower {N D : ℕ} (e₁ e₂ : DirEdge N) :
    Commute (dirLower e₁ : Module.End ℂ (DirQuantumSpace N D)) (dirLower e₂) := by
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  · refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
    simp only [mul_apply_eq_comp, dirLower_dirKet]
    by_cases h2 : 0 < (b e₂).1 <;> by_cases h1 : 0 < (b e₁).1
    · simp only [h2, h1, ↓reduceIte, dirLower_dirKet, Function.update_of_ne heq,
        Function.update_of_ne (Ne.symm heq)]
      rw [Function.update_comm heq]
    · simp only [h2, h1, ↓reduceIte, dirLower_dirKet, Function.update_of_ne heq, map_zero]
    · simp only [h2, h1, ↓reduceIte, dirLower_dirKet, Function.update_of_ne (Ne.symm heq),
        map_zero]
    · simp [h1, h2]

/-- Raising and lowering operators on distinct directed edges commute (`[L⁺_{e₁}, L⁻_{e₂}] = 0` for
`e₁ ≠ e₂`, Eq. 275). -/
theorem commute_dirRaise_dirLower {N D : ℕ} {e₁ e₂ : DirEdge N} (hne : e₁ ≠ e₂) :
    Commute (dirRaise e₁ : Module.End ℂ (DirQuantumSpace N D)) (dirLower e₂) := by
  refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp only [mul_apply_eq_comp, dirRaise_dirKet, dirLower_dirKet]
  by_cases h2 : 0 < (b e₂).1 <;> by_cases h1 : (b e₁).1 + 1 < D
  · simp only [h2, h1, ↓reduceIte, ↓reduceDIte, dirRaise_dirKet, dirLower_dirKet,
      Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
    rw [Function.update_comm hne]
  · simp only [h2, h1, ↓reduceIte, ↓reduceDIte, dirRaise_dirKet, Function.update_of_ne hne,
      map_zero]
  · simp only [h2, h1, ↓reduceIte, ↓reduceDIte, dirLower_dirKet,
      Function.update_of_ne (Ne.symm hne), map_zero]
  · simp [h1, h2]

/-- Raising operators on distinct undirected edges commute (`[L⁺_e₁, L⁺_e₂] = 0`, Eq. 274). -/
theorem commute_undirRaise {N D : ℕ} (e₁ e₂ : UndirEdge N) :
    Commute (undirRaise e₁ : Module.End ℂ (UndirQuantumSpace N D)) (undirRaise e₂) := by
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  · refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
    simp only [mul_apply_eq_comp, undirRaise_undirKet]
    by_cases h2 : (b e₂).1 + 1 < D <;> by_cases h1 : (b e₁).1 + 1 < D
    · simp only [h2, h1, ↓reduceDIte, undirRaise_undirKet, Function.update_of_ne heq,
        Function.update_of_ne (Ne.symm heq)]
      rw [Function.update_comm heq]
    · simp only [h2, h1, ↓reduceDIte, undirRaise_undirKet, Function.update_of_ne heq, map_zero]
    · simp only [h2, h1, ↓reduceDIte, undirRaise_undirKet, Function.update_of_ne (Ne.symm heq),
        map_zero]
    · simp [h1, h2]

/-- Lowering operators on distinct undirected edges commute (`[L⁻_e₁, L⁻_e₂] = 0`, Eq. 274). -/
theorem commute_undirLower {N D : ℕ} (e₁ e₂ : UndirEdge N) :
    Commute (undirLower e₁ : Module.End ℂ (UndirQuantumSpace N D)) (undirLower e₂) := by
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  · refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
    simp only [mul_apply_eq_comp, undirLower_undirKet]
    by_cases h2 : 0 < (b e₂).1 <;> by_cases h1 : 0 < (b e₁).1
    · simp only [h2, h1, ↓reduceIte, undirLower_undirKet, Function.update_of_ne heq,
        Function.update_of_ne (Ne.symm heq)]
      rw [Function.update_comm heq]
    · simp only [h2, h1, ↓reduceIte, undirLower_undirKet, Function.update_of_ne heq, map_zero]
    · simp only [h2, h1, ↓reduceIte, undirLower_undirKet, Function.update_of_ne (Ne.symm heq),
        map_zero]
    · simp [h1, h2]

/-- Raising and lowering operators on distinct undirected edges commute (`[L⁺_e₁, L⁻_e₂] = 0` for
`e₁ ≠ e₂`, Eq. 275). -/
theorem commute_undirRaise_undirLower {N D : ℕ} {e₁ e₂ : UndirEdge N} (hne : e₁ ≠ e₂) :
    Commute (undirRaise e₁ : Module.End ℂ (UndirQuantumSpace N D)) (undirLower e₂) := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp only [mul_apply_eq_comp, undirRaise_undirKet, undirLower_undirKet]
  by_cases h2 : 0 < (b e₂).1 <;> by_cases h1 : (b e₁).1 + 1 < D
  · simp only [h2, h1, ↓reduceIte, ↓reduceDIte, undirRaise_undirKet, undirLower_undirKet,
      Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
    rw [Function.update_comm hne]
  · simp only [h2, h1, ↓reduceIte, ↓reduceDIte, undirRaise_undirKet, Function.update_of_ne hne,
      map_zero]
  · simp only [h2, h1, ↓reduceIte, ↓reduceDIte, undirLower_undirKet,
      Function.update_of_ne (Ne.symm hne), map_zero]
  · simp [h1, h2]

/-- For distinct directed edges `e₁ ≠ e₂`, `{L⁺_{e₁}, L⁻_{e₂}} = 2 L⁺_{e₁} L⁻_{e₂}` (repaired
off-diagonal case of Eq. 276). -/
theorem dirAnticomm_ne_edge {N D : ℕ} {e₁ e₂ : DirEdge N} (hne : e₁ ≠ e₂) :
    (dirRaise e₁ : Module.End ℂ (DirQuantumSpace N D)) * dirLower e₂ + dirLower e₂ * dirRaise e₁ =
      (2 : ℂ) • (dirRaise e₁ * dirLower e₂) := by
  rw [(commute_dirRaise_dirLower hne).eq, two_smul]

/-- For distinct undirected edges `e₁ ≠ e₂`, `{L⁺_{e₁}, L⁻_{e₂}} = 2 L⁺_{e₁} L⁻_{e₂}`. -/
theorem undirAnticomm_ne_edge {N D : ℕ} {e₁ e₂ : UndirEdge N} (hne : e₁ ≠ e₂) :
    (undirRaise e₁ : Module.End ℂ (UndirQuantumSpace N D)) * undirLower e₂ +
        undirLower e₂ * undirRaise e₁ =
      (2 : ℂ) • (undirRaise e₁ * undirLower e₂) := by
  rw [(commute_undirRaise_undirLower hne).eq, two_smul]

private theorem update_eq_update_iff {E α : Type*} [DecidableEq E]
    (f : E → α) (e : E) (a b : α) :
    Function.update f e a = Function.update f e b ↔ a = b :=
  ⟨fun h ↦ by simpa using congrArg (fun g ↦ g e) h, fun h ↦ by rw [h]⟩

private theorem anticomm_diag_cases {D : ℕ} (n : Fin D) :
    (if 0 < n.1 then (1 : ℂ) else 0) + (if n.1 + 1 < D then (1 : ℂ) else 0) =
      (2 : ℂ) - (if n.1 = 0 then 1 else 0) - (if n.1 = D - 1 then 1 else 0) := by
  cases D with
  | zero => exact Fin.elim0 n
  | succ D' =>
    have hnD : n.1 < D' + 1 := n.isLt
    simp only [Nat.add_sub_cancel]
    by_cases h0 : n.1 = 0 <;> by_cases htop : n.1 = D'
    · have hD : D' = 0 := by omega
      simp [h0, hD]; norm_num
    · have hpos : 0 < D' := by omega
      have hne : 0 ≠ D' := by omega
      simp [h0, hpos, hne]; norm_num
    · have hpos : 0 < D' := by omega
      have hne : D' ≠ 0 := by omega
      simp [htop, hpos, hne]; norm_num
    · have hpos : 0 < n.1 := Nat.pos_of_ne_zero h0
      have hlt : n.1 < D' := by omega
      simp [h0, htop, hpos, hlt]; norm_num

private theorem comm_diag_cases {D : ℕ} (n : Fin D) :
    (if 0 < n.1 then (1 : ℂ) else 0) - (if n.1 + 1 < D then (1 : ℂ) else 0) =
      (if n.1 = D - 1 then (1 : ℂ) else 0) - (if n.1 = 0 then 1 else 0) := by
  cases D with
  | zero => exact Fin.elim0 n
  | succ D' =>
    have hnD : n.1 < D' + 1 := n.isLt
    simp only [Nat.add_sub_cancel]
    by_cases h0 : n.1 = 0 <;> by_cases htop : n.1 = D'
    · have hD : D' = 0 := by omega
      simp [h0, hD]
    · have hpos : 0 < D' := by omega
      have hne : 0 ≠ D' := by omega
      simp [h0, hpos, hne]
    · have hpos : 0 < D' := by omega
      have hne : D' ≠ 0 := by omega
      simp [htop, hpos, hne]
    · have hpos : 0 < n.1 := Nat.pos_of_ne_zero h0
      have hlt : n.1 < D' := by omega
      simp [h0, htop, hpos, hlt]

private theorem dirRaise_dirLower_same_edge_entry {N D : ℕ} (e : DirEdge N)
    (b : DirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (dirKet (Function.update b e n))
      ((dirRaise e * dirLower e : Module.End ℂ (DirQuantumSpace N D))
        (dirKet (Function.update b e m))) =
      if n = m ∧ 0 < m.1 then (1 : ℂ) else 0 := by
  classical
  simp only [mul_apply_eq_comp, dirLower_dirKet, Function.update_self]
  by_cases hm : 0 < m.1
  · have hlt : m.1 - 1 + 1 < D := by have := m.isLt; omega
    simp only [hm, ↓reduceIte, dirRaise_dirKet, Function.update_self, hlt, ↓reduceDIte,
      Function.update_idem]
    have hupd : Function.update b e ⟨m.1 - 1 + 1, hlt⟩ = Function.update b e m := by
      congr 1; ext; simp; omega
    simp [hupd, update_eq_update_iff]
  · simp [hm]

private theorem dirLower_dirRaise_same_edge_entry {N D : ℕ} (e : DirEdge N)
    (b : DirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (dirKet (Function.update b e n))
      ((dirLower e * dirRaise e : Module.End ℂ (DirQuantumSpace N D))
        (dirKet (Function.update b e m))) =
      if n = m ∧ m.1 + 1 < D then (1 : ℂ) else 0 := by
  classical
  simp only [mul_apply_eq_comp, dirRaise_dirKet, Function.update_self]
  by_cases hm : m.1 + 1 < D
  · have hpos : 0 < m.1 + 1 := by omega
    simp only [hm, ↓reduceDIte, dirLower_dirKet, Function.update_self, hpos, ↓reduceIte,
      Function.update_idem]
    simp [update_eq_update_iff]
  · simp [hm]

/-- Same-edge anticommutator matrix elements on `DirQuantumSpace N D` (repaired Eq. 276):
`{L⁺_e, L⁻_e}_{nm} = δ_{nm} (2 - δ_{n0} - δ_{m, D-1})`. -/
theorem dirAnticomm_same_edge_entry {N D : ℕ} (e : DirEdge N)
    (b : DirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (dirKet (Function.update b e n))
      ((dirRaise e * dirLower e + dirLower e * dirRaise e :
          Module.End ℂ (DirQuantumSpace N D))
        (dirKet (Function.update b e m))) =
      if n = m then
        (2 : ℂ) - (if n.1 = 0 then 1 else 0) - (if m.1 = D - 1 then 1 else 0)
      else 0 := by
  simp only [LinearMap.add_apply, inner_add_right, dirRaise_dirLower_same_edge_entry,
    dirLower_dirRaise_same_edge_entry]
  by_cases hnm : n = m
  · subst hnm; simpa using anticomm_diag_cases n
  · simp [hnm]

/-- Same-edge commutator matrix elements on `DirQuantumSpace N D` (repaired Eq. 275):
`[L⁺_e, L⁻_e]_{nm} = δ_{nm} (δ_{m, D-1} - δ_{n0})`. -/
theorem dirComm_same_edge_entry {N D : ℕ} (e : DirEdge N)
    (b : DirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (dirKet (Function.update b e n))
      ((dirRaise e * dirLower e - dirLower e * dirRaise e :
          Module.End ℂ (DirQuantumSpace N D))
        (dirKet (Function.update b e m))) =
      if n = m then
        (if m.1 = D - 1 then (1 : ℂ) else 0) - (if n.1 = 0 then 1 else 0)
      else 0 := by
  simp only [LinearMap.sub_apply, inner_sub_right, dirRaise_dirLower_same_edge_entry,
    dirLower_dirRaise_same_edge_entry]
  by_cases hnm : n = m
  · subst hnm; simpa using comm_diag_cases n
  · simp [hnm]

private theorem undirRaise_undirLower_same_edge_entry {N D : ℕ} (e : UndirEdge N)
    (b : UndirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (undirKet (Function.update b e n))
      ((undirRaise e * undirLower e : Module.End ℂ (UndirQuantumSpace N D))
        (undirKet (Function.update b e m))) =
      if n = m ∧ 0 < m.1 then (1 : ℂ) else 0 := by
  classical
  simp only [mul_apply_eq_comp, undirLower_undirKet, Function.update_self]
  by_cases hm : 0 < m.1
  · have hlt : m.1 - 1 + 1 < D := by have := m.isLt; omega
    simp only [hm, ↓reduceIte, undirRaise_undirKet, Function.update_self, hlt, ↓reduceDIte,
      Function.update_idem]
    have hupd : Function.update b e ⟨m.1 - 1 + 1, hlt⟩ = Function.update b e m := by
      congr 1; ext; simp; omega
    simp [hupd, update_eq_update_iff]
  · simp [hm]

private theorem undirLower_undirRaise_same_edge_entry {N D : ℕ} (e : UndirEdge N)
    (b : UndirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (undirKet (Function.update b e n))
      ((undirLower e * undirRaise e : Module.End ℂ (UndirQuantumSpace N D))
        (undirKet (Function.update b e m))) =
      if n = m ∧ m.1 + 1 < D then (1 : ℂ) else 0 := by
  classical
  simp only [mul_apply_eq_comp, undirRaise_undirKet, Function.update_self]
  by_cases hm : m.1 + 1 < D
  · have hpos : 0 < m.1 + 1 := by omega
    simp only [hm, ↓reduceDIte, undirLower_undirKet, Function.update_self, hpos, ↓reduceIte,
      Function.update_idem]
    simp [update_eq_update_iff]
  · simp [hm]

/-- Same-edge anticommutator matrix elements on `UndirQuantumSpace N D` (repaired Eq. 276):
`{L⁺_e, L⁻_e}_{nm} = δ_{nm} (2 - δ_{n0} - δ_{m, D-1})`. -/
theorem undirAnticomm_same_edge_entry {N D : ℕ} (e : UndirEdge N)
    (b : UndirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (undirKet (Function.update b e n))
      ((undirRaise e * undirLower e + undirLower e * undirRaise e :
          Module.End ℂ (UndirQuantumSpace N D))
        (undirKet (Function.update b e m))) =
      if n = m then
        (2 : ℂ) - (if n.1 = 0 then 1 else 0) - (if m.1 = D - 1 then 1 else 0)
      else 0 := by
  simp only [LinearMap.add_apply, inner_add_right, undirRaise_undirLower_same_edge_entry,
    undirLower_undirRaise_same_edge_entry]
  by_cases hnm : n = m
  · subst hnm; simpa using anticomm_diag_cases n
  · simp [hnm]

/-- Same-edge commutator matrix elements on `UndirQuantumSpace N D` (repaired Eq. 275):
`[L⁺_e, L⁻_e]_{nm} = δ_{nm} (δ_{m, D-1} - δ_{n0})`. -/
theorem undirComm_same_edge_entry {N D : ℕ} (e : UndirEdge N)
    (b : UndirMultigraphConfig N D) (n m : Fin D) :
    inner ℂ (undirKet (Function.update b e n))
      ((undirRaise e * undirLower e - undirLower e * undirRaise e :
          Module.End ℂ (UndirQuantumSpace N D))
        (undirKet (Function.update b e m))) =
      if n = m then
        (if m.1 = D - 1 then (1 : ℂ) else 0) - (if n.1 = 0 then 1 else 0)
      else 0 := by
  simp only [LinearMap.sub_apply, inner_sub_right, undirRaise_undirLower_same_edge_entry,
    undirLower_undirRaise_same_edge_entry]
  by_cases hnm : n = m
  · subst hnm; simpa using comm_diag_cases n
  · simp [hnm]

/-- Counterexample disproving the off-diagonal Kronecker factor `δ_{ik} δ_{jl}` in Eq. (276):
for `N = 2, D = 2, e₁ = (0, 0), e₂ = (0, 1)`, `{L⁺_{e₁}, L⁻_{e₂}} |c⟩ = 2 |c'⟩ ≠ 0` when
`c e₁ = 0` and `c e₂ = 1`. -/
theorem dirAnticomm_eq276_counterexample :
    let e₁ : DirEdge 2 := (0, 0)
    let e₂ : DirEdge 2 := (0, 1)
    let c : DirMultigraphConfig 2 2 := fun e ↦ if e = e₂ then 1 else 0
    let c' : DirMultigraphConfig 2 2 := fun e ↦ if e = e₁ then 1 else 0
    let A : Module.End ℂ (DirQuantumSpace 2 2) :=
      (dirRaise e₁ : Module.End ℂ (DirQuantumSpace 2 2)) * dirLower e₂ +
        (dirLower e₂ : Module.End ℂ (DirQuantumSpace 2 2)) * dirRaise e₁
    e₁ ≠ e₂ ∧
    A (dirKet c) = (2 : ℂ) • dirKet c' ∧
    A (dirKet c) ≠ 0 ∧
    inner ℂ (dirKet c') (A (dirKet c)) = (2 : ℂ) := by
  intro e₁ e₂ c c' A
  have hne : e₁ ≠ e₂ := by decide
  have hact : ((dirRaise e₁ * dirLower e₂ : Module.End ℂ (DirQuantumSpace 2 2)) (dirKet c)) =
      dirKet c' := by
    have hlow : dirLower e₂ (dirKet c) = dirKet (fun _ : DirEdge 2 ↦ (0 : Fin 2)) := by
      simp only [dirLower_dirKet, c, ↓reduceIte, Fin.val_one, Nat.zero_lt_succ]
      congr 1; ext e
      by_cases he : e = e₂ <;> simp [he]
    rw [mul_apply_eq_comp, hlow, dirRaise_dirKet]
    simp only [Fin.val_zero, zero_add, Nat.one_lt_ofNat, ↓reduceDIte]
    congr 1; ext e
    by_cases he : e = e₁
    · subst he; simp [c']
    · simp [c', he]
  have hsum : A (dirKet c) = (2 : ℂ) • dirKet c' := by
    have hA : A = (2 : ℂ) • ((dirRaise e₁ : Module.End ℂ (DirQuantumSpace 2 2)) * dirLower e₂) :=
      dirAnticomm_ne_edge hne
    rw [hA, LinearMap.smul_apply, hact]
  have hne0 : A (dirKet c) ≠ 0 := by
    rw [hsum]
    intro hzero
    have heval := congrArg (fun v : DirQuantumSpace 2 2 ↦ v.ofLp c') hzero
    simp at heval
  have hinner : inner ℂ (dirKet c') (A (dirKet c)) = (2 : ℂ) := by
    rw [hsum, inner_smul_right, inner_dirKet]; simp
  exact ⟨hne, hsum, hne0, hinner⟩

/-- Ground state `|0⟩^S = |0⟩^A = |0, ..., 0⟩` of the undirected quantum multigraph Hilbert space
(Eqs. 314–315). -/
noncomputable def undirGroundState (N D : ℕ) [NeZero D] : UndirQuantumSpace N D :=
  undirKet (fun _ ↦ 0)

/-- Under `S_N`, the symmetric ground state `|0⟩^S` is invariant and the antisymmetric ground
state `|0⟩^A` transforms by `sgn(π)` (Eq. 319). -/
theorem symPermOp_undirGroundState (N D : ℕ) [NeZero D] (π : Equiv.Perm (Fin N)) :
    symPermOp π (undirGroundState N D) = undirGroundState N D := by
  have h0 : permUndirConfig π (fun _ : UndirEdge N ↦ (0 : Fin D)) = fun _ ↦ 0 := by
    ext e; simp
  simp [undirGroundState, h0]

theorem antisymPermOp_undirGroundState (N D : ℕ) [NeZero D] (π : Equiv.Perm (Fin N)) :
    antisymPermOp π (undirGroundState N D) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • undirGroundState N D := by
  have h0 : permUndirConfig π (fun _ : UndirEdge N ↦ (0 : Fin D)) = fun _ ↦ 0 := by
    ext e; simp
  simp [undirGroundState, h0]

/-- Raising operator raised to power `k` applied to `|c⟩` shifts `c e` to `c e + k` when
`c e + k < D` and vanishes otherwise. -/
theorem undirRaise_pow_undirKet {N D : ℕ} (e : UndirEdge N) (k : ℕ)
    (c : UndirMultigraphConfig N D) :
    ((undirRaise e ^ k) (undirKet c)) =
      if h : (c e).1 + k < D then undirKet (Function.update c e ⟨(c e).1 + k, h⟩) else 0 := by
  induction k generalizing c with
  | zero =>
    simp [Function.update_eq_self]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, undirRaise_undirKet]
    split_ifs with h1 h2 h3
    · rw [ih]
      have hlt : (Function.update c e ⟨(c e).1 + 1, h1⟩ e).1 + k < D := by simp; omega
      simp only [hlt, ↓reduceDIte, Function.update_idem]
      congr 2; ext; simp; omega
    · rw [ih]
      have hnlt : ¬ ((Function.update c e ⟨(c e).1 + 1, h1⟩ e).1 + k < D) := by simp; omega
      simp only [hnlt, ↓reduceDIte]
    · omega
    · simp

/-- Lowering operator raised to power `k` applied to `|c⟩` shifts `c e` to `c e - k` when
`k ≤ c e` and vanishes otherwise. -/
theorem undirLower_pow_undirKet {N D : ℕ} (e : UndirEdge N) (k : ℕ)
    (c : UndirMultigraphConfig N D) :
    ((undirLower e ^ k) (undirKet c)) =
      if k ≤ (c e).1 then
        undirKet (Function.update c e ⟨(c e).1 - k, Nat.sub_lt_of_lt (c e).2⟩)
      else 0 := by
  induction k generalizing c with
  | zero =>
    simp [Function.update_eq_self]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, undirLower_undirKet]
    split_ifs with h1 h2 h3
    · rw [ih]
      have hle : k ≤ (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩ e).1 := by
        simp; omega
      simp only [hle, ↓reduceIte, Function.update_idem]
      congr 2; ext; simp; omega
    · rw [ih]
      have hnle : ¬ (k ≤ (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩ e).1) := by
        simp; omega
      simp only [hnle, ↓reduceIte]
    · omega
    · simp

private theorem noncommProd_undirRaise_pow {N D : ℕ} [NeZero D]
    (c : UndirMultigraphConfig N D) (s : Finset (UndirEdge N)) :
    (s.noncommProd
      (fun e : UndirEdge N ↦ (undirRaise e : Module.End ℂ (UndirQuantumSpace N D)) ^ (c e).1)
      (fun a _ b _ _ ↦ (commute_undirRaise a b).pow_pow _ _))
      (undirGroundState N D) =
    undirKet (fun e ↦ if e ∈ s then c e else 0) := by
  let f : UndirEdge N → Module.End ℂ (UndirQuantumSpace N D) := fun e ↦ undirRaise e ^ (c e).1
  have hf : Set.Pairwise ↑s (Function.onFun Commute f) :=
    fun a _ b _ _ ↦ (commute_undirRaise a b).pow_pow _ _
  change (s.noncommProd f hf) (undirGroundState N D) = undirKet (fun e ↦ if e ∈ s then c e else 0)
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    rfl
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih,
      undirRaise_pow_undirKet]
    simp only [ha, ↓reduceIte, Fin.val_zero, zero_add, Fin.is_lt, ↓reduceDIte]
    congr 1; ext e
    by_cases hea : e = a
    · subst hea; simp
    · simp [hea]

/-- Every computational basis ket `|c⟩` in `ℋ_{MG}` is obtained by acting on the ground state
`|0⟩` with `∏_{e} (L⁺_e)^{c(e)}` (Eqs. 325–326). -/
theorem undirKet_eq_prod_undirRaise_groundState {N D : ℕ} [NeZero D]
    (c : UndirMultigraphConfig N D) :
    (Finset.univ.noncommProd
      (fun e : UndirEdge N ↦ (undirRaise e : Module.End ℂ (UndirQuantumSpace N D)) ^ (c e).1)
      (fun a _ b _ _ ↦ (commute_undirRaise a b).pow_pow _ _))
      (undirGroundState N D) = undirKet c := by
  simpa using noncommProd_undirRaise_pow c Finset.univ

/-- `S_N`-conjugation covariance of the undirected raising operator:
`π L⁺_e π⁻¹ = L⁺_{π(e)}` on both `ℋ^S_MG` and `ℋ^A_MG` (Eqs. 352, 384). -/
theorem symPermOp_conj_undirRaise {N D : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    (symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirRaise e * symPermOp π⁻¹ =
      undirRaise (permUndirEdge π e) := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp only [mul_apply_eq_comp, symPermOp_undirKet, undirRaise_undirKet, permUndirConfig_apply,
    inv_inv]
  by_cases h : (b (permUndirEdge π e)).1 + 1 < D
  · simp only [h, ↓reduceDIte, symPermOp_undirKet]
    congr 1; ext e'
    by_cases he' : e' = permUndirEdge π e
    · subst he'
      simp
    · have hinv : permUndirEdge π⁻¹ e' ≠ e := by
        intro h2; apply he'; rw [← h2]; simp
      simp [he', hinv]
  · simp [h]

theorem antisymPermOp_conj_undirRaise {N D : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirRaise e *
      antisymPermOp π⁻¹ = undirRaise (permUndirEdge π e) := by
  have hsgn : (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
  rw [antisymPermOp_eq_smul_symPermOp, antisymPermOp_eq_smul_symPermOp]
  calc
    (((Equiv.Perm.sign π : ℤ) : ℂ) • (symPermOp π : Module.End ℂ (UndirQuantumSpace N D))) *
        undirRaise e * (((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ) • symPermOp π⁻¹)
        = (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ)) •
            ((symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirRaise e *
              symPermOp π⁻¹) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = (symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirRaise e * symPermOp π⁻¹ := by
          rw [hsgn, one_smul]
    _ = undirRaise (permUndirEdge π e) := symPermOp_conj_undirRaise π e

/-- `S_N`-conjugation covariance of the undirected lowering operator:
`π L⁻_e π⁻¹ = L⁻_{π(e)}` on both `ℋ^S_MG` and `ℋ^A_MG` (lines 354, 386). -/
theorem symPermOp_conj_undirLower {N D : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    (symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirLower e * symPermOp π⁻¹ =
      undirLower (permUndirEdge π e) := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp only [mul_apply_eq_comp, symPermOp_undirKet, undirLower_undirKet, permUndirConfig_apply,
    inv_inv]
  by_cases h : 0 < (b (permUndirEdge π e)).1
  · simp only [h, ↓reduceIte, symPermOp_undirKet]
    congr 1; ext e'
    by_cases he' : e' = permUndirEdge π e
    · subst he'; simp
    · have hinv : permUndirEdge π⁻¹ e' ≠ e := by
        intro h2; apply he'; rw [← h2]; simp
      simp [he', hinv]
  · simp [h]

theorem antisymPermOp_conj_undirLower {N D : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirLower e *
      antisymPermOp π⁻¹ = undirLower (permUndirEdge π e) := by
  have hsgn : (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
  rw [antisymPermOp_eq_smul_symPermOp, antisymPermOp_eq_smul_symPermOp]
  calc
    (((Equiv.Perm.sign π : ℤ) : ℂ) • (symPermOp π : Module.End ℂ (UndirQuantumSpace N D))) *
        undirLower e * (((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ) • symPermOp π⁻¹)
        = (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ)) •
            ((symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirLower e *
              symPermOp π⁻¹) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = (symPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * undirLower e * symPermOp π⁻¹ := by
          rw [hsgn, one_smul]
    _ = undirLower (permUndirEdge π e) := symPermOp_conj_undirLower π e

/-- Ground state `|0⟩ = |0, ..., 0⟩` of the directed quantum multigraph Hilbert space `ℋ_tot`
(Eq. 313). -/
noncomputable def dirGroundState (N D : ℕ) [NeZero D] : DirQuantumSpace N D :=
  dirKet (fun _ ↦ 0)

/-- The directed ground state `|0⟩` is invariant under `S_N` (`π |0⟩ = |0⟩`, Eq. 319). -/
theorem dirPermOp_dirGroundState (N D : ℕ) [NeZero D] (π : Equiv.Perm (Fin N)) :
    dirPermOp π (dirGroundState N D) = dirGroundState N D := by
  have h0 : permDirConfig π (fun _ : DirEdge N ↦ (0 : Fin D)) = fun _ ↦ 0 := by
    ext e; simp
  simp [dirGroundState, h0]

/-- `S_N`-conjugation covariance of the directed raising operator:
`π L⁺_{ij} π⁻¹ = L⁺_{π(i)π(j)}` on `ℋ_tot` (Eq. 333). -/
theorem dirPermOp_conj_dirRaise {N D : ℕ} (π : Equiv.Perm (Fin N)) (e : DirEdge N) :
    (dirPermOp π : Module.End ℂ (DirQuantumSpace N D)) * dirRaise e * dirPermOp π⁻¹ =
      dirRaise (permDirEdge π e) := by
  ext ψ c
  classical
  have hψ : ψ = ∑ b : DirMultigraphConfig N D, ψ.ofLp b • dirKet b := by ext x; simp
  have hlin :
      (((dirPermOp π : Module.End ℂ (DirQuantumSpace N D)) * dirRaise e * dirPermOp π⁻¹ :
        Module.End ℂ (DirQuantumSpace N D)) ψ) = dirRaise (permDirEdge π e) ψ := by
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp only [mul_apply_eq_comp, dirPermOp_dirKet, dirRaise_dirKet, permDirConfig_apply, inv_inv]
    by_cases h : (b (permDirEdge π e)).1 + 1 < D
    · simp only [h, ↓reduceDIte, dirPermOp_dirKet]
      congr 1; ext e'
      by_cases he' : e' = permDirEdge π e
      · subst he'
        rw [permDirConfig_apply, ← permDirEdge_mul, inv_mul_cancel, permDirEdge_one,
          Function.update_self, Function.update_self]
      · have hinv : permDirEdge π⁻¹ e' ≠ e := by
          intro h2; apply he'; rw [← h2, ← permDirEdge_mul, mul_inv_cancel, permDirEdge_one]
        simp [he', hinv, ← permDirEdge_mul]
    · simp [h]
  exact congrArg (fun v : DirQuantumSpace N D ↦ v.ofLp c) hlin

/-- Directed raising operator raised to power `k` applied to `|c⟩` shifts `c e` to `c e + k` when
`c e + k < D` and vanishes otherwise. -/
theorem dirRaise_pow_dirKet {N D : ℕ} (e : DirEdge N) (k : ℕ)
    (c : DirMultigraphConfig N D) :
    ((dirRaise e ^ k) (dirKet c)) =
      if h : (c e).1 + k < D then dirKet (Function.update c e ⟨(c e).1 + k, h⟩) else 0 := by
  induction k generalizing c with
  | zero =>
    simp [Function.update_eq_self]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, dirRaise_dirKet]
    split_ifs with h1 h2 h3
    · rw [ih]
      have hlt : (Function.update c e ⟨(c e).1 + 1, h1⟩ e).1 + k < D := by simp; omega
      simp only [hlt, ↓reduceDIte, Function.update_idem]
      congr 2; ext; simp; omega
    · rw [ih]
      have hnlt : ¬ ((Function.update c e ⟨(c e).1 + 1, h1⟩ e).1 + k < D) := by simp; omega
      simp only [hnlt, ↓reduceDIte]
    · omega
    · simp

/-- Directed lowering operator raised to power `k` applied to `|c⟩` shifts `c e` to `c e - k`
when `k ≤ c e` and vanishes otherwise. -/
theorem dirLower_pow_dirKet {N D : ℕ} (e : DirEdge N) (k : ℕ)
    (c : DirMultigraphConfig N D) :
    ((dirLower e ^ k) (dirKet c)) =
      if k ≤ (c e).1 then
        dirKet (Function.update c e ⟨(c e).1 - k, Nat.sub_lt_of_lt (c e).2⟩)
      else 0 := by
  induction k generalizing c with
  | zero =>
    simp [Function.update_eq_self]
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, dirLower_dirKet]
    split_ifs with h1 h2 h3
    · rw [ih]
      have hle : k ≤ (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩ e).1 := by
        simp; omega
      simp only [hle, ↓reduceIte, Function.update_idem]
      congr 2; ext; simp; omega
    · rw [ih]
      have hnle : ¬ (k ≤ (Function.update c e ⟨(c e).1 - 1, Nat.sub_lt_of_lt (c e).2⟩ e).1) := by
        simp; omega
      simp only [hnle, ↓reduceIte]
    · omega
    · simp

private theorem noncommProd_dirRaise_pow {N D : ℕ} [NeZero D]
    (c : DirMultigraphConfig N D) (s : Finset (DirEdge N)) :
    (s.noncommProd
      (fun e : DirEdge N ↦ (dirRaise e : Module.End ℂ (DirQuantumSpace N D)) ^ (c e).1)
      (fun a _ b _ _ ↦ (commute_dirRaise a b).pow_pow _ _))
      (dirGroundState N D) =
    dirKet (fun e ↦ if e ∈ s then c e else 0) := by
  let f : DirEdge N → Module.End ℂ (DirQuantumSpace N D) := fun e ↦ dirRaise e ^ (c e).1
  have hf : Set.Pairwise ↑s (Function.onFun Commute f) :=
    fun a _ b _ _ ↦ (commute_dirRaise a b).pow_pow _ _
  change (s.noncommProd f hf) (dirGroundState N D) = dirKet (fun e ↦ if e ∈ s then c e else 0)
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    rfl
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih,
      dirRaise_pow_dirKet]
    simp only [ha, ↓reduceIte, Fin.val_zero, zero_add, Fin.is_lt, ↓reduceDIte]
    congr 1; ext e
    by_cases hea : e = a
    · subst hea; simp
    · simp [hea]

/-- Every computational basis ket `|c⟩` in `ℋ_tot` is obtained by acting on the ground state
`|0⟩` with `∏_{e} (L⁺_e)^{c(e)}` (Eq. 324). -/
theorem dirKet_eq_prod_dirRaise_groundState {N D : ℕ} [NeZero D]
    (c : DirMultigraphConfig N D) :
    (Finset.univ.noncommProd
      (fun e : DirEdge N ↦ (dirRaise e : Module.End ℂ (DirQuantumSpace N D)) ^ (c e).1)
      (fun a _ b _ _ ↦ (commute_dirRaise a b).pow_pow _ _))
      (dirGroundState N D) = dirKet c := by
  simpa using noncommProd_dirRaise_pow c Finset.univ

/-- `S_N`-conjugation covariance of the directed lowering operator:
`π L⁻_{ij} π⁻¹ = L⁻_{π(i)π(j)}` on `ℋ_tot` (lines 354, 386). -/
theorem dirPermOp_conj_dirLower {N D : ℕ} (π : Equiv.Perm (Fin N)) (e : DirEdge N) :
    (dirPermOp π : Module.End ℂ (DirQuantumSpace N D)) * dirLower e * dirPermOp π⁻¹ =
      dirLower (permDirEdge π e) := by
  refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp only [mul_apply_eq_comp, dirPermOp_dirKet, dirLower_dirKet, permDirConfig_apply, inv_inv]
  by_cases h : 0 < (b (permDirEdge π e)).1
  · simp only [h, ↓reduceIte, dirPermOp_dirKet]
    congr 1; ext e'
    by_cases he' : e' = permDirEdge π e
    · subst he'
      rw [permDirConfig_apply, ← permDirEdge_mul, inv_mul_cancel, permDirEdge_one,
        Function.update_self, Function.update_self]
    · have hinv : permDirEdge π⁻¹ e' ≠ e := by
        intro h2; apply he'; rw [← h2, ← permDirEdge_mul, mul_inv_cancel, permDirEdge_one]
      simp [he', hinv, ← permDirEdge_mul]
  · simp [h]

end Papers.arxiv_2509_08296
