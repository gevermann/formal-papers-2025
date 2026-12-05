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

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2509_08296.LadderOperators

/-!
# Occupation Graph Basis, Indicator Operators, and Subgraph Number Operators

Formalizes Section 2.5–2.6 (including Definitions 2.1–2.4) of Kassahun Betre and Nathan Lewis,
*Dynamical Quantum Multigraphs* (`arXiv:2509.08296v1`):

1. **Occupation graph basis (Section 2.5)**: bijection between edge configurations `E → Fin D` and
   weak ordered partitions `(G_0, ..., G_{D-1})` of `E` into `D` parts, the Stirling-number
   counting identity `∑_{k=0}^D C(D, k) (D - k)! S(M, D - k) = D^M`, `S_N`-equivariance on
   occupation partitions, the automorphism group intersection `Γ(|G⟩) = ⋂_{k=0}^{D-1} Γ(G_k)`,
   and ladder-operator shift laws between consecutive parts `G_k` and `G_{k±1}`.
2. **One-particle indicator and edge occupation number operators (Definition 2.1)**:
   `ℐ^k_{ij} = (L⁺_{ij})^k (L⁻_{ij})^{D-1} (L⁺_{ij})^{D-1-k}` and `𝒩^k = ∑_{ij} ℐ^k_{ij}`,
   proving `ℐ^k_{ij} |G_0, ..., G_{D-1}⟩ = δ_{ij ∈ G_k} |G_0, ..., G_{D-1}⟩` and
   `𝒩^k |G_0, ..., G_{D-1}⟩ = |G_k| |G_0, ..., G_{D-1}⟩`.
3. **Subgraph ladder, subgraph indicator, and subgraph occupation number operators
   (Definitions 2.2–2.4)**: `L⁺_g = ∏_{e ∈ E(g)} L⁺_e`, `L⁻_g = ∏_{e ∈ E(g)} L⁻_e`,
   `ℐ^k_g = ∏_{e ∈ E(g)} ℐ^k_e = (L⁺_g)^k (L⁻_g)^{D-1} (L⁺_g)^{D-1-k}`, labeling counts
   `l(g) = C(N, m) m! / |Γ(g)|`, and `𝒩^k_g = ∑_{l ∈ ℒ(g)} ℐ^k_l`.

## Main declarations

* `WeakOrderedPartition`, `occupationSets`, `configEquivWeakPartition`: bijection between
  edge configurations and weak ordered `D`-partitions.
* `sum_choose_mul_factorial_mul_stirlingSecond`: Stirling-number partition counting identity.
* `dirEdgeSetStabilizer`, `dirQuantumAut_dirKet_eq_iInf`, `edgeSetStabilizer`,
  `symQuantumAut_undirKet_eq_iInf`: `Γ(|G⟩) = ⋂_k Γ(G_k)` on `DirQuantumSpace` and
  `UndirQuantumSpace`.
* `fig2RightConfig_occupationSets_benchmark`, `undirRaise_cube_example_eq424`: worked Section 2.5
  occupation-basis and ladder-shift examples (line 391 and Eqs. 424–427).
* `edgeIndicator`, `edgeNumberOp`: Definition 2.1 one-particle indicator and edge count operators.
* `subgraphRaise`, `subgraphLower`, `subgraphIndicator`, `subgraphNumberOp`: Definitions 2.2–2.4.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 2.5–2.6,
  Definitions 2.1–2.4 (`\label{defn.indicator}`, `\label{eq:oneParticleNumber}`).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

/-! ### 1. Occupation Graph Basis and Stirling Counting Identity (Section 2.5) -/

/-- A weak ordered partition of a finite edge set `E` into `D` (possibly empty) edge subsets
`(G_0, G_1, ..., G_{D-1})` covering `E` pairwise disjointly (Section 2.5, line 392). -/
@[ext]
structure WeakOrderedPartition (E : Type*) [Fintype E] [DecidableEq E] (D : ℕ) where
  /-- The `k`-th edge subset `G_k` consisting of edges in single-particle state `|k⟩`. -/
  part : Fin D → Finset E
  pairwiseDisjoint : ∀ k₁ k₂ : Fin D, k₁ ≠ k₂ → Disjoint (part k₁) (part k₂)
  iUnion_eq_univ : (⋃ k : Fin D, (part k : Set E)) = Set.univ

/-- Map a configuration `c : E → Fin D` to its weak ordered partition `G_k = {e | c e = k}`. -/
def occupationSets {E : Type*} [Fintype E] [DecidableEq E] {D : ℕ} (c : E → Fin D) :
    WeakOrderedPartition E D where
  part k := Finset.univ.filter (fun e : E ↦ c e = k)
  pairwiseDisjoint k₁ k₂ hne := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact hne (he₁.symm.trans he₂)
  iUnion_eq_univ := by
    ext e
    simp

@[simp]
theorem mem_occupationSets_part {E : Type*} [Fintype E] [DecidableEq E] {D : ℕ}
    (c : E → Fin D) (k : Fin D) (e : E) :
    e ∈ (occupationSets c).part k ↔ c e = k := by
  simp [occupationSets]

private theorem exists_mem_part {E : Type*} [Fintype E] [DecidableEq E] {D : ℕ}
    (P : WeakOrderedPartition E D) (e : E) : ∃ k : Fin D, e ∈ P.part k := by
  have he : e ∈ (⋃ k : Fin D, (P.part k : Set E)) := P.iUnion_eq_univ ▸ Set.mem_univ e
  simpa [Set.mem_iUnion, Finset.mem_coe] using he

/-- Recover the configuration `c : E → Fin D` from a weak ordered partition `P` by sending each
`e ∈ E` to the unique part index `k` with `e ∈ P.part k`. -/
noncomputable def configOfWeakPartition {E : Type*} [Fintype E] [DecidableEq E] {D : ℕ}
    (P : WeakOrderedPartition E D) : E → Fin D :=
  fun e ↦ Classical.choose (exists_mem_part P e)

/-- Bijection between edge-state configurations `E → Fin D` and `WeakOrderedPartition E D`
(Section 2.5, line 392). -/
noncomputable def configEquivWeakPartition (E : Type*) [Fintype E] [DecidableEq E] (D : ℕ) :
    (E → Fin D) ≃ WeakOrderedPartition E D where
  toFun := occupationSets
  invFun := configOfWeakPartition
  left_inv c := by
    ext e
    have hspec : e ∈ (occupationSets c).part (configOfWeakPartition (occupationSets c) e) :=
      Classical.choose_spec (exists_mem_part (occupationSets c) e)
    exact congrArg Fin.val ((mem_occupationSets_part c _ e).mp hspec).symm
  right_inv P := by
    ext k e
    simp only [mem_occupationSets_part]
    have hspec : e ∈ P.part (configOfWeakPartition P e) :=
      Classical.choose_spec (exists_mem_part P e)
    constructor
    · intro h; rwa [← h]
    · intro he
      by_contra hne
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint _ _ hne) hspec he

/-- Stirling-number counting identity for weak ordered `D`-partitions of an `M`-element set:
`∑_{k=0}^D C(D, k) (D - k)! S(M, D - k) = D ^ M` (Eqs. 395–398). -/
theorem sum_choose_mul_factorial_mul_stirlingSecond (M D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), D.choose k * (D - k).factorial * Nat.stirlingSecond M (D - k) =
      D ^ M := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial D M]
  have hterm : ∀ k ∈ Finset.range (D + 1),
      D.choose k * (D - k).factorial * Nat.stirlingSecond M (D - k) =
        Nat.stirlingSecond M (D - k) * D.descFactorial (D - k) := by
    intro k hk
    have hle : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.descFactorial_eq_factorial_mul_choose D (D - k), Nat.choose_symm hle]
    ring
  have hrefl := Finset.sum_range_reflect
    (fun j ↦ Nat.stirlingSecond M j * D.descFactorial j) (D + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [Finset.sum_congr rfl hterm, hrefl]
  by_cases hMD : M ≤ D
  · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMD)) ?_).symm
    intro j hj hnot
    have hgt : M < j := by
      simp only [Finset.mem_range] at hj hnot; omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hgt]
  · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j hj hnot
    have hgt : D < j := by
      simp only [Finset.mem_range] at hj hnot; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

/-- For `M ≥ 1`, the `k = D` term vanishes (`S(M, 0) = 0`), yielding Eq. (395) verbatim:
`∑_{k=0}^{D-1} C(D, k) (D - k)! S(M, D - k) = D ^ M`. -/
theorem sum_range_choose_mul_factorial_mul_stirlingSecond {M : ℕ} (hM : 1 ≤ M) (D : ℕ) :
    ∑ k ∈ Finset.range D, D.choose k * (D - k).factorial * Nat.stirlingSecond M (D - k) =
      D ^ M := by
  have h := sum_choose_mul_factorial_mul_stirlingSecond M D
  rw [Finset.sum_range_succ] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simpa using h

/-- Stabilizer subgroup in `Equiv.Perm (Fin N)` of an edge subset `S : Finset (UndirEdge N)`. -/
def edgeSetStabilizer {N : ℕ} (S : Finset (UndirEdge N)) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | ∀ e : UndirEdge N, permUndirEdge π e ∈ S ↔ e ∈ S}
  mul_mem' {π₁ π₂} h₁ h₂ e := by
    rw [permUndirEdge_mul, h₁, h₂]
  one_mem' e := by simp
  inv_mem' {π} h e := by
    have h1 := h (permUndirEdge π⁻¹ e)
    simpa [← permUndirEdge_mul] using h1.symm

/-- Automorphism group of a quantum state `|G_0, ..., G_{D-1}⟩` equals the intersection of the
automorphism groups of the single-particle edge subsets `G_k` (Eq. 422):
`Γ(|G⟩) = ⋂_{k=0}^{D-1} Γ(G_k)`. -/
theorem symQuantumAut_undirKet_eq_iInf {N D : ℕ} (c : UndirMultigraphConfig N D) :
    symQuantumAut (undirKet c) = ⨅ k : Fin D, edgeSetStabilizer ((occupationSets c).part k) := by
  ext π
  simp only [mem_symQuantumAut, symPermOp_undirKet, Subgroup.mem_iInf, edgeSetStabilizer,
    Subgroup.mem_mk, mem_occupationSets_part]
  constructor
  · intro hket k e
    have hc : permUndirConfig π c = c := by
      have := congrArg (fun v : UndirQuantumSpace N D ↦ v.ofLp c) hket
      classical
      simpa [undirKet_ofLp, Pi.single_apply, eq_comm] using this
    constructor
    · intro h1
      have h2 := congrFun hc (permUndirEdge π e)
      simp only [permUndirConfig_apply, ← permUndirEdge_mul, inv_mul_cancel,
        permUndirEdge_one] at h2
      rw [← h2] at h1
      exact h1
    · intro h1
      have h2 := congrFun hc (permUndirEdge π e)
      simp only [permUndirConfig_apply, ← permUndirEdge_mul, inv_mul_cancel,
        permUndirEdge_one] at h2
      rw [h2] at h1
      exact h1
  · intro hall
    congr 1; ext e
    have h1 := (hall (c e) (permUndirEdge π⁻¹ e)).mp
    have hback : permUndirEdge π (permUndirEdge π⁻¹ e) = e := by
      rw [← permUndirEdge_mul, mul_inv_cancel, permUndirEdge_one]
    exact congrArg Fin.val (by
      rw [permUndirConfig_apply]
      exact h1 (congrArg c hback))

/-- Stabilizer subgroup in `Equiv.Perm (Fin N)` of a directed edge subset
`S : Finset (DirEdge N)`. -/
def dirEdgeSetStabilizer {N : ℕ} (S : Finset (DirEdge N)) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | ∀ e : DirEdge N, permDirEdge π e ∈ S ↔ e ∈ S}
  mul_mem' {π₁ π₂} h₁ h₂ e := by
    rw [permDirEdge_mul, h₁, h₂]
  one_mem' e := by simp
  inv_mem' {π} h e := by
    have h1 := h (permDirEdge π⁻¹ e)
    rw [← permDirEdge_mul, mul_inv_cancel, permDirEdge_one] at h1
    exact h1.symm

/-- Automorphism group of a directed quantum state `|G_0, ..., G_{D-1}⟩` equals the intersection
of the automorphism groups of the single-particle directed edge subsets `G_k` (Eq. 422):
`Γ(|G⟩) = ⋂_{k=0}^{D-1} Γ(G_k)`. -/
theorem dirQuantumAut_dirKet_eq_iInf {N D : ℕ} (c : DirMultigraphConfig N D) :
    dirQuantumAut (dirKet c) = ⨅ k : Fin D, dirEdgeSetStabilizer ((occupationSets c).part k) := by
  ext π
  simp only [mem_dirQuantumAut, dirPermOp_dirKet, Subgroup.mem_iInf, dirEdgeSetStabilizer,
    Subgroup.mem_mk, mem_occupationSets_part]
  constructor
  · intro hket k e
    have hc : permDirConfig π c = c := by
      have := congrArg (fun v : DirQuantumSpace N D ↦ v.ofLp c) hket
      classical
      simpa [dirKet_ofLp, Pi.single_apply, eq_comm] using this
    constructor
    · intro h1
      have h2 := congrFun hc (permDirEdge π e)
      rw [permDirConfig_apply, ← permDirEdge_mul, inv_mul_cancel, permDirEdge_one] at h2
      rw [← h2] at h1
      exact h1
    · intro h1
      have h2 := congrFun hc (permDirEdge π e)
      rw [permDirConfig_apply, ← permDirEdge_mul, inv_mul_cancel, permDirEdge_one] at h2
      rw [h2] at h1
      exact h1
  · intro hall
    congr 1; ext e
    have h1 := (hall (c e) (permDirEdge π⁻¹ e)).mp
    have hback : permDirEdge π (permDirEdge π⁻¹ e) = e := by
      rw [← permDirEdge_mul, mul_inv_cancel, permDirEdge_one]
    exact congrArg Fin.val (by
      rw [permDirConfig_apply]
      exact h1 (congrArg c hback))

/-! ### 2. One-Particle Indicator and Number Operators (Definition 2.1) -/

/-- One-particle indicator operator `ℐ^k_e = (L⁺_e)^k (L⁻_e)^{D-1} (L⁺_e)^{D-1-k}` on
`UndirQuantumSpace N D` (Definition 2.1, Eq. 453). -/
noncomputable def edgeIndicator {N D : ℕ} (k : Fin D) (e : UndirEdge N) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  (undirRaise e ^ k.1) * (undirLower e ^ (D - 1)) * (undirRaise e ^ (D - 1 - k.1))

/-- Explicit ladder-operator formula for `edgeIndicator`. -/
theorem edgeIndicator_def {N D : ℕ} (k : Fin D) (e : UndirEdge N) :
    edgeIndicator k e =
      (undirRaise e ^ k.1) * (undirLower e ^ (D - 1)) * (undirRaise e ^ (D - 1 - k.1)) := by
  rfl

/-- Action of `edgeIndicator k e` on any computational basis ket `|c⟩`: returns `|c⟩` if
`c e = k` (i.e. `e ∈ G_k`) and `0` otherwise (Eq. 457). -/
@[simp]
theorem edgeIndicator_undirKet {N D : ℕ} (k : Fin D) (e : UndirEdge N)
    (c : UndirMultigraphConfig N D) :
    edgeIndicator k e (undirKet c) = if c e = k then undirKet c else 0 := by
  simp only [edgeIndicator, mul_apply_eq_comp, undirRaise_pow_undirKet]
  by_cases h1 : (c e).1 + (D - 1 - k.1) < D
  · simp only [h1, ↓reduceDIte, undirLower_pow_undirKet]
    have hval : (Function.update c e ⟨(c e).1 + (D - 1 - k.1), h1⟩ e).1 =
        (c e).1 + (D - 1 - k.1) := by simp
    by_cases h2 : D - 1 ≤ (Function.update c e ⟨(c e).1 + (D - 1 - k.1), h1⟩ e).1
    · simp only [h2, ↓reduceIte, undirRaise_pow_undirKet]
      have hce : c e = k := by
        ext; omega
      simp only [Function.update_idem, hce, ↓reduceIte]
      split_ifs with h3
      · congr 1; ext e'
        by_cases he' : e' = e
        · subst he'
          rw [Function.update_self]; dsimp
          rw [Function.update_self]; dsimp
          rw [Function.update_self]; dsimp
          have hval_ce : (c e').1 = k.1 := congrArg Fin.val hce
          omega
        · rw [Function.update_of_ne he']
      · exfalso
        rw [Function.update_self] at h3
        dsimp at h3; omega
    · simp only [h2, ↓reduceIte, map_zero]
      have hne : c e ≠ k := by
        intro hce; subst hce; omega
      simp [hne]
  · simp only [h1, ↓reduceDIte, map_zero]
    have hne : c e ≠ k := by
      intro hce; subst hce; omega
    simp [hne]

/-- Indicator operators on distinct edges or for distinct states commute. -/
theorem commute_edgeIndicator {N D : ℕ} (k₁ k₂ : Fin D) (e₁ e₂ : UndirEdge N) :
    Commute (edgeIndicator k₁ e₁ : Module.End ℂ (UndirQuantumSpace N D)) (edgeIndicator k₂ e₂) := by
  ext ψ c
  classical
  have hψ : ψ = ∑ b : UndirMultigraphConfig N D, ψ.ofLp b • undirKet b := by
    ext x
    simp
  have hlin : (edgeIndicator k₁ e₁ * edgeIndicator k₂ e₂) ψ =
      (edgeIndicator k₂ e₂ * edgeIndicator k₁ e₁) ψ := by
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_sum, map_smul, mul_apply_eq_comp, edgeIndicator_undirKet]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : b e₁ = k₁ <;> by_cases h2 : b e₂ = k₂ <;> simp [h1, h2]
  exact congrArg (fun v : UndirQuantumSpace N D ↦ v.ofLp c) hlin

/-- One-particle edge occupation number operator `𝒩^k = ∑_{e} ℐ^k_e` (Eq. 462). -/
noncomputable def edgeNumberOp {N D : ℕ} (k : Fin D) : Module.End ℂ (UndirQuantumSpace N D) :=
  ∑ e : UndirEdge N, edgeIndicator k e

/-- Explicit sum formula for `edgeNumberOp`. -/
theorem edgeNumberOp_def {N D : ℕ} (k : Fin D) :
    edgeNumberOp (N := N) k = ∑ e : UndirEdge N, edgeIndicator k e := by
  rfl

/-- Eigenvalue action of `𝒩^k` on any computational basis ket `|c⟩`: counts `n_k = |G_k|`
(Eq. 464). -/
@[simp]
theorem edgeNumberOp_undirKet {N D : ℕ} (k : Fin D) (c : UndirMultigraphConfig N D) :
    edgeNumberOp k (undirKet c) =
      (((occupationSets c).part k).card : ℂ) • undirKet c := by
  classical
  simp only [edgeNumberOp, LinearMap.sum_apply, edgeIndicator_undirKet,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rfl

/-! ### 3. Subgraph Ladder, Indicator, and Occupation Number Operators (Definitions 2.2–2.4) -/

/-- Subgraph raising operator `L⁺_g = ∏_{e ∈ E_g} L⁺_e` for a labeled edge set `E_g`
(Definition 2.2, Eq. 471). -/
noncomputable def subgraphRaise {N D : ℕ} (E_g : Finset (UndirEdge N)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  E_g.noncommProd undirRaise (fun a _ b _ _ ↦ commute_undirRaise a b)

/-- Explicit `Finset.noncommProd` formula for `subgraphRaise`. -/
theorem subgraphRaise_def {N D : ℕ} (E_g : Finset (UndirEdge N)) :
    subgraphRaise (N := N) (D := D) E_g =
      E_g.noncommProd undirRaise (fun a _ b _ _ ↦ commute_undirRaise a b) := by
  rfl

/-- Subgraph lowering operator `L⁻_g = ∏_{e ∈ E_g} L⁻_e` for a labeled edge set `E_g`
(Definition 2.2, Eq. 471). -/
noncomputable def subgraphLower {N D : ℕ} (E_g : Finset (UndirEdge N)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  E_g.noncommProd undirLower (fun a _ b _ _ ↦ commute_undirLower a b)

/-- Explicit `Finset.noncommProd` formula for `subgraphLower`. -/
theorem subgraphLower_def {N D : ℕ} (E_g : Finset (UndirEdge N)) :
    subgraphLower (N := N) (D := D) E_g =
      E_g.noncommProd undirLower (fun a _ b _ _ ↦ commute_undirLower a b) := by
  rfl

/-- Subgraph indicator operator `ℐ^k_g = ∏_{e ∈ E_g} ℐ^k_e` for a labeled edge set `E_g`
(Definition 2.3, Eq. 478). -/
noncomputable def subgraphIndicator {N D : ℕ} (k : Fin D) (E_g : Finset (UndirEdge N)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  E_g.noncommProd (edgeIndicator k) (fun a _ b _ _ ↦ commute_edgeIndicator k k a b)

/-- Explicit `Finset.noncommProd` formula for `subgraphIndicator`. -/
theorem subgraphIndicator_def {N D : ℕ} (k : Fin D) (E_g : Finset (UndirEdge N)) :
    subgraphIndicator (N := N) (D := D) k E_g =
      E_g.noncommProd (edgeIndicator k) (fun a _ b _ _ ↦ commute_edgeIndicator k k a b) := by
  rfl

private theorem subgraphRaise_empty {N D : ℕ} :
    subgraphRaise (N := N) (D := D) ∅ = 1 :=
  Finset.noncommProd_empty _ _

private theorem subgraphRaise_insert {N D : ℕ} {a : UndirEdge N} {s : Finset (UndirEdge N)}
    (ha : a ∉ s) :
    subgraphRaise (N := N) (D := D) (insert a s) = undirRaise a * subgraphRaise s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private theorem subgraphLower_empty {N D : ℕ} :
    subgraphLower (N := N) (D := D) ∅ = 1 :=
  Finset.noncommProd_empty _ _

private theorem subgraphLower_insert {N D : ℕ} {a : UndirEdge N} {s : Finset (UndirEdge N)}
    (ha : a ∉ s) :
    subgraphLower (N := N) (D := D) (insert a s) = undirLower a * subgraphLower s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private theorem subgraphIndicator_empty {N D : ℕ} (k : Fin D) :
    subgraphIndicator (N := N) (D := D) k ∅ = 1 :=
  Finset.noncommProd_empty _ _

private theorem subgraphIndicator_insert {N D : ℕ} (k : Fin D) {a : UndirEdge N}
    {s : Finset (UndirEdge N)} (ha : a ∉ s) :
    subgraphIndicator (N := N) (D := D) k (insert a s) =
      edgeIndicator k a * subgraphIndicator k s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private theorem commute_undirRaise_subgraphRaise {N D : ℕ} (a : UndirEdge N)
    (s : Finset (UndirEdge N)) :
    Commute (undirRaise a : Module.End ℂ (UndirQuantumSpace N D)) (subgraphRaise s) :=
  Finset.noncommProd_commute _ _ _ _ fun b _ ↦ commute_undirRaise a b

private theorem commute_undirLower_subgraphLower {N D : ℕ} (a : UndirEdge N)
    (s : Finset (UndirEdge N)) :
    Commute (undirLower a : Module.End ℂ (UndirQuantumSpace N D)) (subgraphLower s) :=
  Finset.noncommProd_commute _ _ _ _ fun b _ ↦ commute_undirLower a b

private theorem commute_subgraphRaise_undirLower {N D : ℕ} {a : UndirEdge N}
    {s : Finset (UndirEdge N)} (ha : a ∉ s) :
    Commute (subgraphRaise s : Module.End ℂ (UndirQuantumSpace N D)) (undirLower a) :=
  (Finset.noncommProd_commute _ _ _ _ fun b hb ↦
    (commute_undirRaise_undirLower (e₁ := b) (e₂ := a) fun h ↦ ha (h ▸ hb)).symm).symm

private theorem commute_subgraphLower_undirRaise {N D : ℕ} {a : UndirEdge N}
    {s : Finset (UndirEdge N)} (ha : a ∉ s) :
    Commute (subgraphLower s : Module.End ℂ (UndirQuantumSpace N D)) (undirRaise a) :=
  (Finset.noncommProd_commute _ _ _ _ fun b hb ↦
    commute_undirRaise_undirLower (e₁ := a) (e₂ := b) fun h ↦ ha (h ▸ hb)).symm

/-- Ladder-operator identity for the subgraph indicator operator (Eq. 483):
`ℐ^k_g = (L⁺_g)^k (L⁻_g)^{D-1} (L⁺_g)^{D-1-k}`. -/
theorem subgraphIndicator_eq_ladder {N D : ℕ} (k : Fin D) (E_g : Finset (UndirEdge N)) :
    subgraphIndicator k E_g =
      (subgraphRaise E_g ^ k.1) * (subgraphLower E_g ^ (D - 1)) *
        (subgraphRaise E_g ^ (D - 1 - k.1)) := by
  classical
  induction E_g using Finset.induction_on with
  | empty =>
    simp [subgraphIndicator_empty, subgraphRaise_empty, subgraphLower_empty]
  | @insert a s ha ih =>
    rw [subgraphIndicator_insert k ha, subgraphRaise_insert ha, subgraphLower_insert ha,
      (commute_undirRaise_subgraphRaise a s).mul_pow,
      (commute_undirLower_subgraphLower a s).mul_pow,
      (commute_undirRaise_subgraphRaise a s).mul_pow, ih]
    have hc1 : Commute (subgraphRaise s ^ k.1 : Module.End ℂ (UndirQuantumSpace N D))
        (undirLower a ^ (D - 1)) :=
      ((commute_subgraphRaise_undirLower ha).pow_left k.1).pow_right (D - 1)
    have hc2 : Commute (subgraphRaise s ^ k.1 : Module.End ℂ (UndirQuantumSpace N D))
        (undirRaise a ^ (D - 1 - k.1)) :=
      (((commute_undirRaise_subgraphRaise a s).symm).pow_left k.1).pow_right (D - 1 - k.1)
    have hc3 : Commute (subgraphLower s ^ (D - 1) : Module.End ℂ (UndirQuantumSpace N D))
        (undirRaise a ^ (D - 1 - k.1)) :=
      ((commute_subgraphLower_undirRaise ha).pow_left (D - 1)).pow_right (D - 1 - k.1)
    simp only [edgeIndicator, mul_assoc]
    have hstep1 :
        ((subgraphLower s ^ (D - 1) : Module.End ℂ (UndirQuantumSpace N D))) *
            ((undirRaise a ^ (D - 1 - k.1)) * (subgraphRaise s ^ (D - 1 - k.1))) =
          (undirRaise a ^ (D - 1 - k.1)) *
            ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1))) := by
      rw [← mul_assoc, hc3.eq, mul_assoc]
    have hstep2 :
        ((subgraphRaise s ^ k.1 : Module.End ℂ (UndirQuantumSpace N D))) *
            ((undirLower a ^ (D - 1)) * ((undirRaise a ^ (D - 1 - k.1)) *
              ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1))))) =
          (undirLower a ^ (D - 1)) * ((undirRaise a ^ (D - 1 - k.1)) *
            ((subgraphRaise s ^ k.1) * ((subgraphLower s ^ (D - 1)) *
              (subgraphRaise s ^ (D - 1 - k.1))))) := by
      calc
        ((subgraphRaise s ^ k.1 : Module.End ℂ (UndirQuantumSpace N D))) *
            ((undirLower a ^ (D - 1)) * ((undirRaise a ^ (D - 1 - k.1)) *
              ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1)))))
            = ((subgraphRaise s ^ k.1) * (undirLower a ^ (D - 1))) *
                ((undirRaise a ^ (D - 1 - k.1)) *
                  ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1)))) := by
              simp only [mul_assoc]
        _ = ((undirLower a ^ (D - 1)) * (subgraphRaise s ^ k.1)) *
                ((undirRaise a ^ (D - 1 - k.1)) *
                  ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1)))) := by
              rw [hc1.eq]
        _ = (undirLower a ^ (D - 1)) *
                (((subgraphRaise s ^ k.1) * (undirRaise a ^ (D - 1 - k.1))) *
                  ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1)))) := by
              simp only [mul_assoc]
        _ = (undirLower a ^ (D - 1)) *
                (((undirRaise a ^ (D - 1 - k.1)) * (subgraphRaise s ^ k.1)) *
                  ((subgraphLower s ^ (D - 1)) * (subgraphRaise s ^ (D - 1 - k.1)))) := by
              rw [hc2.eq]
        _ = (undirLower a ^ (D - 1)) * ((undirRaise a ^ (D - 1 - k.1)) *
                ((subgraphRaise s ^ k.1) * ((subgraphLower s ^ (D - 1)) *
                  (subgraphRaise s ^ (D - 1 - k.1))))) := by
              simp only [mul_assoc]
    rw [hstep1, hstep2]

/-- Eigenvalue action of `subgraphIndicator k E_g` on `|c⟩`: returns `|c⟩` iff `E_g ⊆ G_k`. -/
@[simp]
theorem subgraphIndicator_undirKet {N D : ℕ} (k : Fin D) (E_g : Finset (UndirEdge N))
    (c : UndirMultigraphConfig N D) :
    subgraphIndicator k E_g (undirKet c) =
      if E_g ⊆ (occupationSets c).part k then undirKet c else 0 := by
  classical
  induction E_g using Finset.induction_on with
  | empty =>
    simp [subgraphIndicator_empty]
  | @insert a s ha ih =>
    rw [subgraphIndicator_insert k ha, mul_apply_eq_comp, ih]
    by_cases hs : s ⊆ (occupationSets c).part k
    · simp only [hs, ↓reduceIte, edgeIndicator_undirKet]
      by_cases ha_mem : c a = k
      · have ha_part : a ∈ (occupationSets c).part k :=
          (mem_occupationSets_part c k a).mpr ha_mem
        simp [ha_mem, ha_part, Finset.insert_subset_iff, hs]
      · have ha_part : a ∉ (occupationSets c).part k :=
          fun h ↦ ha_mem ((mem_occupationSets_part c k a).mp h)
        simp [ha_mem, ha_part, Finset.insert_subset_iff]
    · simp [hs, Finset.insert_subset_iff]

/-- Edge finset of a simple graph `g : SimpleGraph (Fin N)` embedded in `Finset (UndirEdge N)`. -/
noncomputable def simpleGraphUndirEdges {N : ℕ} (g : SimpleGraph (Fin N)) :
    Finset (UndirEdge N) := by
  classical
  exact Finset.univ.filter (fun e : UndirEdge N ↦ e.1 ∈ g.edgeSet)

@[simp]
theorem mem_simpleGraphUndirEdges {N : ℕ} (g : SimpleGraph (Fin N)) (e : UndirEdge N) :
    e ∈ simpleGraphUndirEdges g ↔ e.1 ∈ g.edgeSet := by
  classical
  simp [simpleGraphUndirEdges]

/-- Set of all distinct vertex-labeled copies `ℒ(g) = {π • g | π ∈ S_N}` of `g` on `Fin N`
(Definition 2.4, line 487). -/
noncomputable def graphLabelings {N : ℕ} (g : SimpleGraph (Fin N)) :
    Finset (SimpleGraph (Fin N)) := by
  classical
  exact Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ permSimpleGraph π g)

@[simp]
theorem mem_graphLabelings {N : ℕ} (g h : SimpleGraph (Fin N)) :
    h ∈ graphLabelings g ↔ ∃ π : Equiv.Perm (Fin N), permSimpleGraph π g = h := by
  classical
  simp [graphLabelings]

/-- Number of distinct vertex-labeled copies `|ℒ(g)| = N! / |Γ(g)|` (Definition 2.4, Eq. 487). -/
theorem card_graphLabelings_mul_aut {N : ℕ} (g : SimpleGraph (Fin N)) :
    have : Fintype (simpleGraphAutSubgroup g) := Fintype.ofFinite _
    (graphLabelings g).card * Fintype.card (simpleGraphAutSubgroup g) = N.factorial := by
  let _ : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) := simpleGraphMulAction N
  classical
  have hcard : (graphLabelings g).card = Fintype.card (MulAction.orbit (Equiv.Perm (Fin N)) g) := by
    rw [← Set.toFinset_card]
    congr 1
    ext x
    simp [graphLabelings, MulAction.mem_orbit_iff]
  rw [hcard]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin N)) g
  rw [Fintype.card_perm, Fintype.card_fin] at horb
  have hstab : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin N)) g) =
      Fintype.card (simpleGraphAutSubgroup g) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, (mem_simpleGraphAutSubgroup g π).mpr (by
          simpa using MulAction.mem_stabilizer_iff.mp hπ)⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π, MulAction.mem_stabilizer_iff.mpr (by
          simpa using (mem_simpleGraphAutSubgroup g π).mp hπ)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hstab] at horb
  convert horb

/-- Subgraph occupation number operator `𝒩^k_g = ∑_{l ∈ ℒ(g)} ℐ^k_l` (Definition 2.4, Eq. 489). -/
noncomputable def subgraphNumberOp {N D : ℕ} (k : Fin D) (g : SimpleGraph (Fin N)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  ∑ l ∈ graphLabelings g, subgraphIndicator k (simpleGraphUndirEdges l)

/-- Explicit sum formula for `subgraphNumberOp`. -/
theorem subgraphNumberOp_def {N D : ℕ} (k : Fin D) (g : SimpleGraph (Fin N)) :
    subgraphNumberOp k g =
      ∑ l ∈ graphLabelings g, subgraphIndicator k (simpleGraphUndirEdges l) := by
  rfl

/-- Eigenvalue action of `𝒩^k_g` on `|c⟩`: counts `n^g_k`, the number of labeled subgraphs in `G_k`
isomorphic to `g` (Eq. 493). -/
@[simp]
theorem subgraphNumberOp_undirKet {N D : ℕ} (k : Fin D) (g : SimpleGraph (Fin N))
    (c : UndirMultigraphConfig N D) :
    subgraphNumberOp k g (undirKet c) =
      (((graphLabelings g).filter
        (fun l ↦ simpleGraphUndirEdges l ⊆ (occupationSets c).part k)).card : ℂ) •
        undirKet c := by
  classical
  simp only [subgraphNumberOp, LinearMap.sum_apply, subgraphIndicator_undirKet,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-! ### 4. Occupation-Partition `S_N` Action, Ladder Shifts, and Complete Subgraphs `K_m` -/

/-- Under vertex relabeling `π`, the `k`-th occupation edge set `G_k` transforms to `π(G_k)`
(Eqs. 412–415). -/
theorem occupationSets_permUndirConfig_part {N D : ℕ} (π : Equiv.Perm (Fin N))
    (c : UndirMultigraphConfig N D) (k : Fin D) :
    (occupationSets (permUndirConfig π c)).part k =
      ((occupationSets c).part k).image (permUndirEdge π) := by
  classical
  ext e
  simp only [mem_occupationSets_part, permUndirConfig_apply, Finset.mem_image]
  constructor
  · intro h
    exact ⟨permUndirEdge π⁻¹ e, h, permUndirEdge_mul_inv π e⟩
  · rintro ⟨e', he', rfl⟩
    simpa using he'

/-- Vertex permutations preserve the number of edges in every single-particle state `G_k`
(Section 2.5, line 415). -/
theorem card_part_occupationSets_permUndirConfig {N D : ℕ} (π : Equiv.Perm (Fin N))
    (c : UndirMultigraphConfig N D) (k : Fin D) :
    ((occupationSets (permUndirConfig π c)).part k).card =
      ((occupationSets c).part k).card := by
  rw [occupationSets_permUndirConfig_part]
  refine Finset.card_image_of_injective _ fun e₁ e₂ h ↦ ?_
  calc
    e₁ = permUndirEdge π⁻¹ (permUndirEdge π e₁) := (permUndirEdge_inv_mul π e₁).symm
    _ = permUndirEdge π⁻¹ (permUndirEdge π e₂) := by rw [h]
    _ = e₂ := permUndirEdge_inv_mul π e₂

/-- Consequently, for `N ≥ 2` and `D ≥ 2`, `Equiv.Perm (Fin N)` does not act transitively on
`UndirMultigraphConfig N D` (Section 2.5, line 415). -/
theorem not_transitive_permUndirConfig {N D : ℕ} (hN : 2 ≤ N) (hD : 2 ≤ D) :
    ∃ c₁ c₂ : UndirMultigraphConfig N D, ∀ π : Equiv.Perm (Fin N), permUndirConfig π c₁ ≠ c₂ := by
  let z0 : Fin D := ⟨0, by omega⟩
  let z1 : Fin D := ⟨1, by omega⟩
  refine ⟨fun _ ↦ z0, fun _ ↦ z1, fun π h ↦ ?_⟩
  have hcard := card_part_occupationSets_permUndirConfig π (fun _ ↦ z0) z0
  rw [h] at hcard
  have he : Nonempty (UndirEdge N) :=
    ⟨⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  have hc1 : ((occupationSets (fun _ : UndirEdge N ↦ z0)).part z0).card =
      Fintype.card (UndirEdge N) := by
    simp [occupationSets]
  have hc2 : ((occupationSets (fun _ : UndirEdge N ↦ z1)).part z0).card = 0 := by
    have hne : z1 ≠ z0 := by simp [z0, z1, Fin.ext_iff]
    simp [occupationSets, hne]
  rw [hc1, hc2] at hcard
  exact Fintype.card_ne_zero hcard.symm

/-- Shifting an edge `e ∈ G_k` (`k + 1 < D`) via `L⁺_e` removes `e` from `G_k` and inserts `e`
into `G_{k+1}` while leaving all other parts unchanged (Section 2.5, line 423). -/
theorem occupationSets_update_succ {N D : ℕ} (c : UndirMultigraphConfig N D) (e : UndirEdge N)
    (hlt : (c e).1 + 1 < D) :
    let k : Fin D := c e
    let k' : Fin D := ⟨(c e).1 + 1, hlt⟩
    let c' := Function.update c e k'
    (occupationSets c').part k = ((occupationSets c).part k).erase e ∧
    (occupationSets c').part k' = insert e ((occupationSets c).part k') ∧
    ∀ j : Fin D, j ≠ k → j ≠ k' → (occupationSets c').part j = (occupationSets c).part j := by
  classical
  dsimp only
  have hkk' : (c e : Fin D) ≠ ⟨(c e).1 + 1, hlt⟩ := by simp [Fin.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    by_cases hx : x = e
    · subst hx; simp [hkk'.symm]
    · simp [hx]
  · ext x
    by_cases hx : x = e
    · subst hx; simp
    · simp [hx]
  · intro j hjk hjk'
    ext x
    by_cases hx : x = e
    · subst hx; simp [hjk.symm, hjk'.symm]
    · simp [hx]

/-- Section 2.5 worked example (`line 391`, Fig. 2 Right): the `N = 3, D = 3` directed
configuration `fig2RightConfig` splits into occupation parts `G₀ = {(0,2),(1,2),(2,2)}`,
`G₁ = {(0,0),(1,0),(2,1)}`, and `G₂ = {(0,1),(1,1),(2,0)}`. -/
theorem fig2RightConfig_occupationSets_benchmark :
    (occupationSets fig2RightConfig).part 0 = {(0, 2), (1, 2), (2, 2)} ∧
    (occupationSets fig2RightConfig).part 1 = {(0, 0), (1, 0), (2, 1)} ∧
    (occupationSets fig2RightConfig).part 2 = {(0, 1), (1, 1), (2, 0)} := by
  rcases fig2RightConfig_eq with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [mem_occupationSets_part, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · ext ⟨i, j⟩
    simp only [mem_occupationSets_part, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · ext ⟨i, j⟩
    simp only [mem_occupationSets_part, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Eqs. (424)–(427) worked example (`N = 4, D = 3`): starting from `c₀ := fun _ ↦ 0` (`e₀₁` in
part `G₀`), `L⁺_{01}` shifts `e₀₁` through `G₀ → G₁ → G₂ → 0`, giving `(L⁺_{01})^3 |c₀⟩ = 0`. -/
theorem undirRaise_cube_example_eq424 :
    let e₀₁ : UndirEdge 4 := ⟨s(0, 1), by decide⟩
    let c₀ : UndirMultigraphConfig 4 3 := fun _ ↦ 0
    let c₁ : UndirMultigraphConfig 4 3 := Function.update c₀ e₀₁ 1
    let c₂ : UndirMultigraphConfig 4 3 := Function.update c₀ e₀₁ 2
    (occupationSets c₀).part 0 = Finset.univ ∧
    (occupationSets c₁).part 0 = Finset.univ.erase e₀₁ ∧
    (occupationSets c₁).part 1 = {e₀₁} ∧
    (occupationSets c₂).part 1 = ∅ ∧
    (occupationSets c₂).part 2 = {e₀₁} ∧
    undirRaise e₀₁ (undirKet c₀) = undirKet c₁ ∧
    undirRaise e₀₁ (undirKet c₁) = undirKet c₂ ∧
    undirRaise e₀₁ (undirKet c₂) = 0 ∧
    ((undirRaise e₀₁ ^ 3) (undirKet c₀)) = 0 := by
  classical
  intro e₀₁ c₀ c₁ c₂
  have hp0 : (occupationSets c₀).part 0 = Finset.univ := by
    ext e; simp [c₀]
  have hp1_full : (occupationSets c₀).part 1 = ∅ := by
    ext e; simp [c₀]
  have hp2_full : (occupationSets c₀).part 2 = ∅ := by
    ext e; simp [c₀]
  have hsh0 := occupationSets_update_succ c₀ e₀₁ (by simp [c₀])
  dsimp only at hsh0
  have hc1_eq : Function.update c₀ e₀₁ ⟨(c₀ e₀₁).1 + 1, by simp [c₀]⟩ = c₁ := rfl
  rw [hc1_eq] at hsh0
  have hp1_0 : (occupationSets c₁).part 0 = Finset.univ.erase e₀₁ := by
    simpa [c₀, hp0] using hsh0.1
  have hp1_1 : (occupationSets c₁).part 1 = {e₀₁} := by
    have hmem : (⟨(c₀ e₀₁).1 + 1, by simp [c₀]⟩ : Fin 3) = 1 := by ext; simp [c₀]
    simpa [c₀, hp1_full, hmem] using hsh0.2.1
  have hc1_2 : (occupationSets c₁).part 2 = ∅ := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simpa [c₀, hp2_full] using hsh0.2.2 2 h20 h21
  have hsh1 := occupationSets_update_succ c₁ e₀₁ (by simp [c₁, c₀])
  dsimp only at hsh1
  have hc2_eq : Function.update c₁ e₀₁ ⟨(c₁ e₀₁).1 + 1, by simp [c₁, c₀]⟩ = c₂ := by
    dsimp only [c₁, c₂]; rw [Function.update_idem]; rfl
  rw [hc2_eq] at hsh1
  have hp2_1 : (occupationSets c₂).part 1 = ∅ := by
    have h1eq : (c₁ e₀₁) = 1 := by simp [c₁]
    have hsub : (occupationSets c₁).part 1 = {e₀₁} := hp1_1
    have h := hsh1.1
    rw [h1eq, hsub, Finset.erase_singleton] at h
    exact h
  have hp2_2 : (occupationSets c₂).part 2 = {e₀₁} := by
    have hmem : (⟨(c₁ e₀₁).1 + 1, by simp [c₁, c₀]⟩ : Fin 3) = 2 := by
      ext; simp [c₁, c₀]
    have h := hsh1.2.1
    rw [hmem, hc1_2] at h
    simpa using h
  have hr0 : undirRaise e₀₁ (undirKet c₀) = undirKet c₁ := by
    simp [c₀, c₁]
  have hr1 : undirRaise e₀₁ (undirKet c₁) = undirKet c₂ := by
    simp only [undirRaise_undirKet, c₁, Function.update_self, Fin.val_one, Nat.reduceAdd,
      Nat.lt_add_one, ↓reduceDIte]
    rw [Function.update_idem]; rfl
  have hr2 : undirRaise e₀₁ (undirKet c₂) = 0 := by
    simp [c₂]
  have hr3 : ((undirRaise e₀₁ ^ 3) (undirKet c₀)) = 0 := by
    rw [undirRaise_pow_undirKet]
    simp [c₀]
  exact ⟨hp0, hp1_0, hp1_1, hp2_1, hp2_2, hr0, hr1, hr2, hr3⟩

/-- Complete subgraph `K_S` supported on a vertex subset `S : Finset (Fin N)` (line 501). -/
def completeOnFinset {N : ℕ} (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Under `π ∈ S_N`, `completeOnFinset S` maps to `completeOnFinset (S.image π)`. -/
theorem permSimpleGraph_completeOnFinset {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    permSimpleGraph π (completeOnFinset S) = completeOnFinset (S.image π) := by
  ext u v
  simp only [permSimpleGraph_adj, completeOnFinset, ne_eq, Finset.mem_image]
  constructor
  · rintro ⟨hne, hu, hv⟩
    exact ⟨fun h ↦ hne (by simp [h]), ⟨π⁻¹ u, hu, by simp⟩, ⟨π⁻¹ v, hv, by simp⟩⟩
  · rintro ⟨hne, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    exact ⟨fun h ↦ hne (by simpa using h), by simpa using ha, by simpa using hb⟩

/-- For `m ≥ 2` and any `m`-element subset `S₀ ⊆ Fin N`, the labelings `ℒ(K_{S₀})` are in
bijection with the `C(N, m)` `m`-subsets of `Fin N`, yielding Eq. (499):
`𝒩^k_{K_m} = ∑_{S ∈ powersetCard m univ} ℐ^k_{K_S}`. -/
theorem subgraphNumberOp_completeOnFinset {N D m : ℕ} (hm : 2 ≤ m) (k : Fin D)
    {S₀ : Finset (Fin N)} (hS₀ : S₀.card = m) :
    subgraphNumberOp (D := D) k (completeOnFinset S₀) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        subgraphIndicator k (simpleGraphUndirEdges (completeOnFinset S)) := by
  classical
  have hlabelings :
      graphLabelings (completeOnFinset S₀) =
        ((Finset.univ : Finset (Fin N)).powersetCard m).image completeOnFinset := by
    ext H
    simp only [graphLabelings, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, permSimpleGraph_completeOnFinset]
    constructor
    · rintro ⟨π, rfl⟩
      exact ⟨S₀.image π, by rw [Finset.card_image_of_injective _ π.injective, hS₀], rfl⟩
    · rintro ⟨S, hScard, rfl⟩
      have hcard_compl : (S₀ᶜ : Finset (Fin N)).card = (Sᶜ : Finset (Fin N)).card := by
        rw [Finset.card_compl, Finset.card_compl, hS₀, hScard]
      let e₁ : S₀ ≃ S := Finset.equivOfCardEq (hS₀.trans hScard.symm)
      let e₂ : (S₀ᶜ : Finset (Fin N)) ≃ (Sᶜ : Finset (Fin N)) := Finset.equivOfCardEq hcard_compl
      let π : Equiv.Perm (Fin N) :=
        { toFun := fun v ↦ if hv : v ∈ S₀ then (e₁ ⟨v, hv⟩).1
            else (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).1
          invFun := fun w ↦ if hw : w ∈ S then (e₁.symm ⟨w, hw⟩).1 else
            (e₂.symm ⟨w, Finset.mem_compl.mpr hw⟩).1
          left_inv := fun v ↦ by
            by_cases hv : v ∈ S₀
            · have hmem : (e₁ ⟨v, hv⟩).1 ∈ S := (e₁ ⟨v, hv⟩).2
              simp [hv, hmem]
            · have hmem : (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).1 ∉ S :=
                Finset.mem_compl.mp (e₂ ⟨v, Finset.mem_compl.mpr hv⟩).2
              simp [hv, hmem]
          right_inv := fun w ↦ by
            by_cases hw : w ∈ S
            · have hmem : (e₁.symm ⟨w, hw⟩).1 ∈ S₀ := (e₁.symm ⟨w, hw⟩).2
              simp [hw, hmem]
            · have hmem : (e₂.symm ⟨w, Finset.mem_compl.mpr hw⟩).1 ∉ S₀ :=
                Finset.mem_compl.mp (e₂.symm ⟨w, Finset.mem_compl.mpr hw⟩).2
              simp [hw, hmem] }
      refine ⟨π, congrArg completeOnFinset ?_⟩
      ext w
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        simp [π, hv]
      · intro hw
        refine ⟨(e₁.symm ⟨w, hw⟩).1, (e₁.symm ⟨w, hw⟩).2, ?_⟩
        have hv : (e₁.symm ⟨w, hw⟩).1 ∈ S₀ := (e₁.symm ⟨w, hw⟩).2
        simp [π, hv]
  have hinj : Set.InjOn completeOnFinset
      ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
    ext u
    constructor
    · intro hu₁
      have hex : ∃ v ∈ S₁, v ≠ u := by
        have hcard : 1 < S₁.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
        by_cases hau : a = u
        · exact ⟨b, hb, hab.symm.trans_eq hau⟩
        · exact ⟨a, ha, hau⟩
      rcases hex with ⟨v, hv₁, hvu⟩
      have hadj : (completeOnFinset S₁).Adj u v := ⟨hvu.symm, hu₁, hv₁⟩
      rw [heq] at hadj
      exact hadj.2.1
    · intro hu₂
      have hex : ∃ v ∈ S₂, v ≠ u := by
        have hcard : 1 < S₂.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
        by_cases hau : a = u
        · exact ⟨b, hb, hab.symm.trans_eq hau⟩
        · exact ⟨a, ha, hau⟩
      rcases hex with ⟨v, hv₂, hvu⟩
      have hadj : (completeOnFinset S₂).Adj u v := ⟨hvu.symm, hu₂, hv₂⟩
      rw [← heq] at hadj
      exact hadj.2.1
  rw [subgraphNumberOp, hlabelings, Finset.sum_image hinj]

end Papers.arxiv_2509_08296
