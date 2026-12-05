module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Bases
public import Papers.arxiv_2501_17098.BalancedMatrices

/-!
# Compatibility Basis Topology, Going-Up, and Reverse Projection Lemmas

Formalizes the topological and lifting results of Section 4 (`\label{sec:amalgam-1}`, lines
556–663) of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`), building on
`Papers.«arxiv-2501.17098».BalancedMatrices`:

1. **Monotonicity of $\pi$-lifts and Proposition 4.3 (`\label{pr:Basis}`)**:
   `IsPiLift.matrixCompatSet_subset`, `isClopen_matrixCompatSet`,
   `isTopologicalBasis_matrixCompatSet`, and `isTopologicalBasis_piLift`.
2. **Lemma 4.4 (`\label{le:GoingUp}`)**: `exists_lift_of_isCyclePartMatrix`, lifting a
   $\mu$-morphism `p : R.cells → A.P.cells` from a cycle partition matrix `A ∈ \mathcal{C}_V`
   to an `\mathcal{M}_V`-morphism `B ⟶ A` with `B.P = R`.
3. **Realizing Fraïssé chains and Lemma 4.5 (`\label{le:ReverseProjection}`)**:
   `MeasPartitionChain`, `IsRealizingFraisseChain`, and `exists_reverseProjection_of_fraisse`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

private lemma sum_ite_eq_single {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) (f : α → ℝ) :
    (∑ a : α, if a = a₀ then f a else 0) = f a₀ := by
  rw [Finset.sum_eq_single a₀]; · simp
  · intro a _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_ite_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (b : β) (g : α → ℝ) :
    (let _ := Classical.propDecidable; ∑ a : α, if f a = b then g a else 0) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), g a := by
  classical
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b <;> simp [h]

private lemma sum_fiber_pair {α β γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (g₀ : α → β) (g₁ : α → γ) (z : α → ℝ) (i : β) :
    (∑ j : γ, ∑ s ∈ Finset.univ.filter (fun s ↦ g₀ s = i ∧ g₁ s = j), z s) =
      ∑ s ∈ Finset.univ.filter (fun s ↦ g₀ s = i), z s := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : g₀ s = i
  · simp only [hs, true_and]; simp_rw [eq_comm (a := g₁ s)]
    exact sum_ite_eq_single (g₁ s) (fun _ ↦ z s)
  · simp [hs]

private lemma homeo_image_eq_symm_preimage (φ : CantorSpace ≃ₜ CantorSpace) (s : Set CantorSpace) :
    (φ : CantorSpace → CantorSpace) '' s = φ.symm ⁻¹' s := by
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hys, rfl⟩; simpa using hys, fun hx ↦ ⟨φ.symm x, hx, φ.apply_symm_apply x⟩⟩

private lemma isClopen_homeo_image (φ : CantorSpace ≃ₜ CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) :
    IsClopen ((φ : CantorSpace → CantorSpace) '' (U : Set CantorSpace)) := by
  rw [homeo_image_eq_symm_preimage]; exact U.isClopen.preimage φ.symm.continuous

private lemma clopenPartition_meas_pos {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (P : ClopenPartition) (p : P.cells) :
    0 < ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hne0 := hfull.open_pos _ p.1.isClopen.isOpen (P.nonempty_cells p.1 p.2)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))

private lemma nnreal_sum_eq_of_ennreal_eq {ι : Type*} (s : Finset ι) (a : ℝ≥0) (f : ι → ℝ≥0)
    (h : (a : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞)) : (a : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  have h1 : (a : ℝ≥0∞) = ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) := by simpa using h
  simpa [NNReal.coe_sum] using congrArg NNReal.toReal (ENNReal.coe_inj.mp h1)

private lemma sum_clopenPartition_meas_eq_one (P : ClopenPartition)
    (μ : ProbabilityMeasure CantorSpace) :
    (∑ p : P.cells, ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ)) = 1 := by
  have hunion := measure_biUnion_finset (μ := (μ : Measure CantorSpace)) P.pairwiseDisjoint
    (fun p _ ↦ p.isClopen.isClosed.measurableSet)
  rw [P.iUnion_eq_univ, measure_univ] at hunion
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hunion
  rw [Finset.sum_coe_sort P.cells (fun p ↦ ((μ (p : Set CantorSpace) : ℝ≥0) : ℝ))]
  exact (nnreal_sum_eq_of_ennreal_eq P.cells 1 (fun p ↦ μ (p : Set CantorSpace)) hunion).symm

private lemma cell_cast_coe {P₁ P₂ : ClopenPartition} (h : P₁ = P₂) (c : P₁.cells) :
    ((h ▸ c : P₂.cells).1 : Set CantorSpace) = (c.1 : Set CantorSpace) := by cases h; rfl

private lemma cell_cast_symm_cast {P₁ P₂ : ClopenPartition} (h : P₁ = P₂) (c : P₁.cells) :
    (h.symm ▸ (h ▸ c : P₂.cells) : P₁.cells) = c := by cases h; rfl

private lemma exists_wordCylinder_subset_of_isOpen {U : Set CantorSpace} (hU : IsOpen U)
    {x : CantorSpace} (hx : x ∈ U) :
    ∃ n : ℕ, PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) ⊆ U := by
  simp only [isOpen_iff_mem_nhds, nhds_pi] at hU
  obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp (hU x hx)
  refine ⟨hI.toFinset.sup id + 1, fun z hz ↦ ht_sub fun i hi ↦ ?_⟩
  rw [PiNat.mem_wordCylinder_iff] at hz
  have hle : i ≤ hI.toFinset.sup id := Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi)
  have hzi := hz i (by rw [List.length_ofFn]; exact Nat.lt_succ_of_le hle)
  rw [List.getElem_ofFn] at hzi; rw [hzi]; exact mem_of_mem_nhds (ht_mem i)

/-! ### 1. Compatibility Basis Topology (Proposition 4.3) -/

section BasisTopology

private lemma cell_eq_biUnion_fiber {B P : ClopenPartition} [DecidableEq P.cells]
    (π : B.cells → P.cells)
    (hπ : ∀ b : B.cells, (b.1 : Set CantorSpace) ⊆ ((π b).1 : Set CantorSpace))
    (a : P.cells) :
    (a.1 : Set CantorSpace) =
      ⋃ b ∈ Finset.univ.filter (fun b : B.cells ↦ π b = a), (b.1 : Set CantorSpace) := by
  ext x; simp only [mem_iUnion, exists_prop]
  refine ⟨fun hxa ↦ ?_, fun ⟨b, hba, hxb⟩ ↦ (Finset.mem_filter.mp hba).2 ▸ hπ b hxb⟩
  obtain ⟨b, hxb, -⟩ := B.existsUnique_mem x
  refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, hxb⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwiseDisjoint (π b).2 a.2 hne) (hπ b hxb) hxa

private lemma measure_homeo_inter_eq_sum_refines (μ : ProbabilityMeasure CantorSpace)
    (f : MeasurePreservingHomeo μ) {B P : ClopenPartition} [DecidableEq P.cells]
    (π : B.cells → P.cells)
    (hπ : ∀ b : B.cells, (b.1 : Set CantorSpace) ⊆ ((π b).1 : Set CantorSpace))
    (a a' : P.cells) :
    ((μ (((f.1 : CantorSpace → CantorSpace) '' (a.1 : Set CantorSpace)) ∩
      (a'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) =
      ∑ b : B.cells, ∑ b' : B.cells,
        if π b = a ∧ π b' = a' then
          ((μ (((f.1 : CantorSpace → CantorSpace) '' (b.1 : Set CantorSpace)) ∩
            (b'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)
        else 0 := by
  have hinter : ((f.1 : CantorSpace → CantorSpace) '' (a.1 : Set CantorSpace)) ∩
      (a'.1 : Set CantorSpace) =
      ⋃ b ∈ Finset.univ.filter (fun b : B.cells ↦ π b = a),
        ⋃ b' ∈ Finset.univ.filter (fun b' : B.cells ↦ π b' = a'),
          ((f.1 : CantorSpace → CantorSpace) '' (b.1 : Set CantorSpace)) ∩
            (b'.1 : Set CantorSpace) := by
    rw [cell_eq_biUnion_fiber π hπ a, cell_eq_biUnion_fiber π hπ a', image_iUnion₂, iUnion₂_inter]
    simp only [inter_iUnion₂]
  have hmeas_b' (b b' : B.cells) : MeasurableSet
      (((f.1 : CantorSpace → CantorSpace) '' (b.1 : Set CantorSpace)) ∩
        (b'.1 : Set CantorSpace)) :=
    (isClopen_homeo_image f.1 b.1).isClosed.measurableSet.inter
      b'.1.isClopen.isClosed.measurableSet
  have hdisj_b : (Finset.univ.filter (fun b : B.cells ↦ π b = a) : Set B.cells).PairwiseDisjoint
      (fun b ↦ ⋃ b' ∈ Finset.univ.filter (fun b' : B.cells ↦ π b' = a'),
        ((f.1 : CantorSpace → CantorSpace) '' (b.1 : Set CantorSpace)) ∩
          (b'.1 : Set CantorSpace)) := by
    intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
    simp only [mem_iUnion, mem_inter_iff, mem_image, exists_prop] at hy₁ hy₂
    obtain ⟨_, _, ⟨x₁, hxb₁, rfl⟩, _⟩ := hy₁
    obtain ⟨_, _, ⟨x₂, hxb₂, heq⟩, _⟩ := hy₂
    have hxeq := f.1.injective heq; subst hxeq
    exact Set.disjoint_left.mp (B.pairwiseDisjoint b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)) hxb₁ hxb₂
  have hmeas := measure_biUnion_finset (μ := (μ : Measure CantorSpace)) hdisj_b
    (fun b _ ↦ Finset.measurableSet_biUnion _ fun b' _ ↦ hmeas_b' b b')
  rw [← hinter] at hmeas
  have hmeas' : (μ : Measure CantorSpace)
      (((f.1 : CantorSpace → CantorSpace) '' (a.1 : Set CantorSpace)) ∩
        (a'.1 : Set CantorSpace)) =
      ∑ b ∈ Finset.univ.filter (fun b : B.cells ↦ π b = a),
        ∑ b' ∈ Finset.univ.filter (fun b' : B.cells ↦ π b' = a'),
          (μ : Measure CantorSpace)
            (((f.1 : CantorSpace → CantorSpace) '' (b.1 : Set CantorSpace)) ∩
              (b'.1 : Set CantorSpace)) := by
    rw [hmeas]
    refine Finset.sum_congr rfl fun b _ ↦ measure_biUnion_finset ?_ fun b' _ ↦ hmeas_b' b b'
    intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y ⟨_, hyb₁⟩ ⟨_, hyb₂⟩
    exact Set.disjoint_left.mp (B.pairwiseDisjoint b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)) hyb₁ hyb₂
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas'
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas'
  have h2 := nnreal_sum_eq_of_ennreal_eq
    (Finset.univ.filter (fun b : B.cells ↦ π b = a))
    (μ (((f.1 : CantorSpace → CantorSpace) '' (a.1 : Set CantorSpace)) ∩ (a'.1 : Set CantorSpace)))
    (fun b : B.cells ↦ ∑ b' ∈ Finset.univ.filter (fun b' : B.cells ↦ π b' = a'),
      μ (((f.1 : CantorSpace → CantorSpace) '' (b.1 : Set CantorSpace)) ∩ (b'.1 : Set CantorSpace)))
    (by simpa [NNReal.coe_sum] using hmeas')
  simp_rw [NNReal.coe_sum] at h2
  rw [h2]; simp_rw [Finset.sum_filter, Finset.ite_sum_zero, ite_and]

theorem IsPiLift.matrixCompatSet_subset {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (hBA : IsPiLift B A) :
    matrixCompatSet μ B ⊆ matrixCompatSet μ A := by
  classical
  obtain ⟨φ, hφ_sub⟩ := hBA
  intro f hf a a'
  rw [measure_homeo_inter_eq_sum_refines μ f φ.toFun hφ_sub a a']
  have hmor := (isBalancedMor_iff_filter (Matrix.of B.mat) (Matrix.of A.mat) φ.toFun).mp
    φ.isBalancedMor
  simp only [Matrix.of_apply] at hmor
  rw [hmor.2 a a']; simp_rw [Finset.sum_filter, Finset.ite_sum_zero, ite_and]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  split_ifs with h <;> first | exact hf b b' | rfl

/-- **Proposition 4.3 (`\label{pr:Basis}`, part 1)**: For every `A ∈ \mathcal{M}_V`, `[A]` is
clopen in `Homeo(2^ℕ, μ)`. -/
theorem isClopen_matrixCompatSet {V : Set ℝ} (μ : ProbabilityMeasure CantorSpace)
    (A : BalancedPartMatrix V μ) :
    IsClopen (matrixCompatSet μ A) := by
  have hnhds : ∀ f : MeasurePreservingHomeo μ,
      ∃ U : Set (MeasurePreservingHomeo μ), IsOpen U ∧ f ∈ U ∧
        ∀ g ∈ U, ∀ p : A.P.cells,
          (g.1 : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
            (f.1 : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) := by
    intro f
    let U₀ : Set (CantorSpace ≃ₜ CantorSpace) :=
      ⋂ p : A.P.cells, { h : CantorSpace ≃ₜ CantorSpace |
        MapsTo h (p.1 : Set CantorSpace)
          ((f.1 : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace)) }
    have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite fun p ↦
      Homeomorph.isOpen_setOf_mapsTo p.1.isClopen.isClosed.isCompact
        (isClopen_homeo_image f.1 p.1).isOpen
    refine ⟨Subtype.val ⁻¹' U₀, hU₀_open.preimage continuous_subtype_val,
      mem_iInter.mpr fun p _ hx ↦ ⟨_, hx, rfl⟩, fun g hg p ↦ ?_⟩
    have hg_maps : ∀ q : A.P.cells, MapsTo g.1 (q.1 : Set CantorSpace)
        ((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) :=
      fun q ↦ mem_iInter.mp hg q
    refine Subset.antisymm (image_subset_iff.mpr (hg_maps p)) fun y hy_fp ↦ ?_
    obtain ⟨q, hxq, -⟩ := A.P.existsUnique_mem (g.1.symm y)
    have hgx := hg_maps q hxq; rw [g.1.apply_symm_apply] at hgx
    have hpq : p = q := by
      by_contra hne
      have hdisj := (A.P.pairwiseDisjoint p.2 q.2 (Subtype.coe_ne_coe.mpr hne)).image
        f.1.injective.injOn (subset_univ _) (subset_univ _)
      exact Set.disjoint_left.mp hdisj hy_fp hgx
    subst hpq; exact ⟨g.1.symm y, hxq, g.1.apply_symm_apply y⟩
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro f hf
    obtain ⟨U, hUo, hfU, hU_eq⟩ := hnhds f
    refine Filter.mem_of_superset (hUo.mem_nhds hfU) fun g hgU hgA ↦ hf fun p p' ↦ ?_
    rw [← hU_eq g hgU p]; exact hgA p p'
  · rw [isOpen_iff_mem_nhds]; intro f hf
    obtain ⟨U, hUo, hfU, hU_eq⟩ := hnhds f
    refine Filter.mem_of_superset (hUo.mem_nhds hfU) fun g hgU p p' ↦ ?_
    rw [hU_eq g hgU p]; exact hf p p'

private noncomputable def wordCylinderPartition (N : ℕ) : ClopenPartition := by
  classical
  exact
    { cells := Finset.univ.image fun w : Fin N → Bool ↦
        (⟨PiNat.wordCylinder (List.ofFn w), PiNat.isClopen_wordCylinder _⟩ :
          TopologicalSpace.Clopens CantorSpace)
      nonempty_cells := fun c hc ↦ by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hc; exact PiNat.wordCylinder_nonempty _
      pairwiseDisjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
        obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hc₂
        rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
        suffices hw : w₁ = w₂ by subst hw; exact hne rfl
        funext i
        change x ∈ PiNat.wordCylinder (List.ofFn w₁) at hx₁
        change x ∈ PiNat.wordCylinder (List.ofFn w₂) at hx₂
        rw [PiNat.mem_wordCylinder_iff] at hx₁ hx₂
        have h1 := hx₁ i.1 (by rw [List.length_ofFn]; exact i.2)
        have h2 := hx₂ i.1 (by rw [List.length_ofFn]; exact i.2)
        rw [List.getElem_ofFn] at h1 h2; rw [← h1, ← h2]
      iUnion_eq_univ := by
        ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
        refine ⟨⟨PiNat.wordCylinder (List.ofFn fun i : Fin N ↦ x i),
            PiNat.isClopen_wordCylinder _⟩,
          Finset.mem_image.mpr ⟨fun i : Fin N ↦ x i, Finset.mem_univ _, rfl⟩, ?_⟩
        change x ∈ PiNat.wordCylinder (List.ofFn fun i : Fin N ↦ x i)
        rw [PiNat.mem_wordCylinder_iff]; intro i _; rw [List.getElem_ofFn] }

private lemma exists_wordCylinderPartition_refines (P : ClopenPartition) :
    ∃ N : ℕ, ∀ (M : ℕ), N ≤ M → Nonempty ((wordCylinderPartition M).Refines P) := by
  classical
  have hex_x : ∀ x : CantorSpace, ∃ (p : P.cells) (n : ℕ),
      PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) ⊆ (p.1 : Set CantorSpace) := by
    intro x; obtain ⟨p, hxp, -⟩ := P.existsUnique_mem x
    obtain ⟨n, hn⟩ := exists_wordCylinder_subset_of_isOpen p.1.isClopen.isOpen hxp
    exact ⟨p, n, hn⟩
  choose px nx hsubx using hex_x
  have hcov : (Set.univ : Set CantorSpace) ⊆
      ⋃ x : CantorSpace, PiNat.wordCylinder (List.ofFn fun i : Fin (nx x) ↦ x i) := by
    intro x _; refine mem_iUnion.mpr ⟨x, ?_⟩
    rw [PiNat.mem_wordCylinder_iff]; intro i _; rw [List.getElem_ofFn]
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : CantorSpace ↦ PiNat.wordCylinder (List.ofFn fun i : Fin (nx x) ↦ x i))
    (fun x ↦ PiNat.isOpen_wordCylinder _) hcov
  refine ⟨S.sup nx, fun M hNM ↦ ⟨?_⟩⟩
  have hcell_sub : ∀ r : (wordCylinderPartition M).cells,
      ∃ p : P.cells, (r.1 : Set CantorSpace) ⊆ (p.1 : Set CantorSpace) := by
    intro r; obtain ⟨z, hzr⟩ := (wordCylinderPartition M).nonempty_cells r.1 r.2
    obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp (hS_cov (mem_univ z))
    obtain ⟨w, -, hw_eq⟩ := Finset.mem_image.mp r.2
    have hw_set : (r.1 : Set CantorSpace) = PiNat.wordCylinder (List.ofFn w) :=
      congrArg (fun u : TopologicalSpace.Clopens CantorSpace ↦ (u : Set CantorSpace)) hw_eq.symm
    refine ⟨px x, fun y hyr ↦ hsubx x ?_⟩
    rw [hw_set] at hzr hyr
    rw [PiNat.mem_wordCylinder_iff] at hzx hzr hyr ⊢; intro i hi
    have hiM : i < M := lt_of_lt_of_le (by rw [List.length_ofFn] at hi; exact hi)
      (le_trans (Finset.le_sup hxS) hNM)
    have h1 := hyr i (by rw [List.length_ofFn]; exact hiM)
    have h2 := hzr i (by rw [List.length_ofFn]; exact hiM)
    have h3 := hzx i hi; rw [List.getElem_ofFn] at h1 h2 h3 ⊢; rw [h1, ← h2, h3]
  choose toP htoP using hcell_sub; exact ⟨toP, htoP⟩

private noncomputable def mapClopenPartition (φ : CantorSpace ≃ₜ CantorSpace)
    (P : ClopenPartition) : ClopenPartition := by
  classical
  exact
    { cells := P.cells.image fun p : TopologicalSpace.Clopens CantorSpace ↦
        (⟨(φ : CantorSpace → CantorSpace) '' (p : Set CantorSpace),
          isClopen_homeo_image φ p⟩ : TopologicalSpace.Clopens CantorSpace)
      nonempty_cells := fun c hc ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc; exact (P.nonempty_cells p hp).image _
      pairwiseDisjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hc₂
        exact (P.pairwiseDisjoint hp₁ hp₂ fun h ↦ hne (by subst h; rfl)).image
          φ.injective.injOn (subset_univ _) (subset_univ _)
      iUnion_eq_univ := by
        ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
        obtain ⟨p, hxp, -⟩ := P.existsUnique_mem (φ.symm x)
        refine ⟨⟨(φ : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace),
          isClopen_homeo_image φ p.1⟩, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩,
          ⟨φ.symm x, hxp, φ.apply_symm_apply x⟩⟩ }

private lemma homeo_inter_row_sum {μ : ProbabilityMeasure CantorSpace}
    (f : MeasurePreservingHomeo μ) (Q : ClopenPartition) (q : Q.cells) :
    (∑ q' : Q.cells,
      ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)) =
      ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  let imgClopen : TopologicalSpace.Clopens CantorSpace :=
    ⟨(f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace), isClopen_homeo_image f.1 q.1⟩
  have hunion : ((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) =
      ⋃ q' ∈ Q.cells,
        (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
          (q' : Set CantorSpace)) := by rw [← inter_iUnion₂, Q.iUnion_eq_univ, inter_univ]
  have hmeas : (μ : Measure CantorSpace)
      ((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) =
      ∑ q' ∈ Q.cells, (μ : Measure CantorSpace)
        (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
          (q' : Set CantorSpace)) := by
    conv_lhs => rw [hunion]
    exact measure_biUnion_finset
      (fun _ hq₁ _ hq₂ hne ↦ (Q.pairwiseDisjoint hq₁ hq₂ hne).mono inter_subset_right
        inter_subset_right)
      fun q' _ ↦ imgClopen.isClopen.isClosed.measurableSet.inter q'.isClopen.isClosed.measurableSet
  have hpres : (μ : Measure CantorSpace)
      ((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) =
      (μ : Measure CantorSpace) (q.1 : Set CantorSpace) := by
    have hmp := (mem_measurePreservingHomeo_iff.mp f.2).measure_preimage
      imgClopen.isClopen.isClosed.measurableSet.nullMeasurableSet
    rw [show f.1 ⁻¹' (imgClopen : Set CantorSpace) = (q.1 : Set CantorSpace) from
      f.1.injective.preimage_image (q.1 : Set CantorSpace)] at hmp
    exact hmp.symm
  rw [hpres, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas
  have h1 := (nnreal_sum_eq_of_ennreal_eq _ _ _ hmeas).symm
  rwa [← Finset.sum_coe_sort Q.cells (fun x ↦
    ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
      (x : Set CantorSpace)) : ℝ≥0) : ℝ))] at h1

private lemma homeo_inter_col_sum {μ : ProbabilityMeasure CantorSpace}
    (f : MeasurePreservingHomeo μ) (Q : ClopenPartition) (q' : Q.cells) :
    (∑ q : Q.cells,
      ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)) =
      ((μ (q'.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hunion : (q'.1 : Set CantorSpace) =
      ⋃ q ∈ Q.cells,
        (((f.1 : CantorSpace → CantorSpace) '' (q : Set CantorSpace)) ∩
          (q'.1 : Set CantorSpace)) := by
    rw [← iUnion₂_inter, ← image_iUnion₂, Q.iUnion_eq_univ, image_univ,
      f.1.surjective.range_eq, univ_inter]
  have hmeas : (μ : Measure CantorSpace) (q'.1 : Set CantorSpace) =
      ∑ q ∈ Q.cells, (μ : Measure CantorSpace)
        (((f.1 : CantorSpace → CantorSpace) '' (q : Set CantorSpace)) ∩
          (q'.1 : Set CantorSpace)) := by
    conv_lhs => rw [hunion]
    exact measure_biUnion_finset
      (fun _ hq₁ _ hq₂ hne ↦ Disjoint.mono inter_subset_left inter_subset_left
        ((Q.pairwiseDisjoint hq₁ hq₂ hne).image f.1.injective.injOn
          (subset_univ _) (subset_univ _)))
      fun q _ ↦ (isClopen_homeo_image f.1 q).isClosed.measurableSet.inter
        q'.1.isClopen.isClosed.measurableSet
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas
  have h1 := (nnreal_sum_eq_of_ennreal_eq _ _ _ hmeas).symm
  rwa [← Finset.sum_coe_sort Q.cells (fun x ↦
    ((μ (((f.1 : CantorSpace → CantorSpace) '' (x : Set CantorSpace)) ∩
      (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ))] at h1

private lemma exists_coord_bound_of_mapsTo (φ : CantorSpace ≃ₜ CantorSpace)
    {K Z : Set CantorSpace} (hK : IsCompact K) (hZ : IsOpen Z) (hmap : MapsTo φ K Z) :
    ∃ M : ℕ, ∀ ψ : CantorSpace ≃ₜ CantorSpace,
      (∀ x : CantorSpace, ∀ m < M, ψ x m = φ x m) → MapsTo ψ K Z := by
  classical
  choose mx hmx using fun x : K ↦ exists_wordCylinder_subset_of_isOpen hZ (hmap x.2)
  have hcov : K ⊆ ⋃ x : K,
      φ ⁻¹' PiNat.wordCylinder (List.ofFn fun i : Fin (mx x) ↦ φ x.1 i) := by
    intro x hxK; refine mem_iUnion.mpr ⟨⟨x, hxK⟩, ?_⟩
    rw [mem_preimage, PiNat.mem_wordCylinder_iff]; intro i _; rw [List.getElem_ofFn]
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ φ ⁻¹' PiNat.wordCylinder (List.ofFn fun i : Fin (mx x) ↦ φ x.1 i))
    (fun x ↦ (PiNat.isOpen_wordCylinder _).preimage φ.continuous) hcov
  refine ⟨S.sup mx, fun ψ hψ y hyK ↦ ?_⟩
  obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.mp (hS_cov hyK)
  refine hmx x ?_
  change φ y ∈ PiNat.wordCylinder (List.ofFn fun i : Fin (mx x) ↦ φ x.1 i) at hyx
  rw [PiNat.mem_wordCylinder_iff] at hyx ⊢; intro i hi
  have hi_M : i < S.sup mx :=
    lt_of_lt_of_le (by rw [List.length_ofFn] at hi; exact hi) (Finset.le_sup hxS)
  have h1 := hyx i hi; rw [List.getElem_ofFn] at h1 ⊢; rw [hψ y i hi_M, h1]

private lemma exists_refinement_matrix_nhds {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hV : clopenValuesSet μ ⊆ V) (P₀ : ClopenPartition)
    (f : MeasurePreservingHomeo μ) {U : Set (MeasurePreservingHomeo μ)}
    (hUo : IsOpen U) (hfU : f ∈ U) :
    ∃ (B : BalancedPartMatrix V μ) (_ : B.P.Refines P₀),
      f ∈ matrixCompatSet μ B ∧ matrixCompatSet μ B ⊆ U := by
  classical
  have hnhds_M : ∃ M : ℕ, ∀ g : MeasurePreservingHomeo μ,
      (∀ x : CantorSpace, ∀ m < M, g.1 x m = f.1 x m) →
      (∀ y : CantorSpace, ∀ m < M, g.1.symm y m = f.1.symm y m) → g ∈ U := by
    rw [isOpen_induced_iff] at hUo; obtain ⟨W, hWo, rfl⟩ := hUo
    change IsOpen[Homeomorph.bilateralCompactOpen] W at hWo
    rw [Homeomorph.bilateralCompactOpen_eq_generateFrom] at hWo
    induction hWo with
    | basic U' hmem =>
      rcases hmem with ⟨K, hK, Z, hZ, rfl⟩ | ⟨L, hL, Z, hZ, rfl⟩
      · obtain ⟨M, hM⟩ := exists_coord_bound_of_mapsTo f.1 hK hZ hfU
        exact ⟨M, fun g hg₁ _ ↦ hM g.1 hg₁⟩
      · obtain ⟨M, hM⟩ := exists_coord_bound_of_mapsTo f.1.symm hL hZ hfU
        exact ⟨M, fun g _ hg₂ ↦ hM g.1.symm hg₂⟩
    | univ => exact ⟨0, fun _ _ _ ↦ mem_univ _⟩
    | inter U₁ U₂ _ _ ih₁ ih₂ =>
      obtain ⟨M₁, hM₁⟩ := ih₁ hfU.1; obtain ⟨M₂, hM₂⟩ := ih₂ hfU.2
      exact ⟨max M₁ M₂, fun g hg₁ hg₂ ↦
        ⟨hM₁ g (fun x m hm ↦ hg₁ x m (lt_of_lt_of_le hm (le_max_left _ _)))
           (fun y m hm ↦ hg₂ y m (lt_of_lt_of_le hm (le_max_left _ _))),
         hM₂ g (fun x m hm ↦ hg₁ x m (lt_of_lt_of_le hm (le_max_right _ _)))
           (fun y m hm ↦ hg₂ y m (lt_of_lt_of_le hm (le_max_right _ _)))⟩⟩
    | sUnion S _ ih =>
      obtain ⟨O', hO'S, hfO'⟩ := hfU; obtain ⟨M, hM⟩ := ih O' hO'S hfO'
      exact ⟨M, fun g hg₁ hg₂ ↦ ⟨O', hO'S, hM g hg₁ hg₂⟩⟩
  obtain ⟨M, hM⟩ := hnhds_M
  let P₁ : ClopenPartition := P₀.sup (wordCylinderPartition M)
  let P₂ : ClopenPartition := mapClopenPartition f.1 (wordCylinderPartition M)
  let P : ClopenPartition := P₁.sup P₂
  let π_P_P₀ : P.Refines P₀ :=
    (P₀.refinesLeft (wordCylinderPartition M)).comp (P₁.refinesLeft P₂)
  let π_P_M : P.Refines (wordCylinderPartition M) :=
    (P₀.refinesRight (wordCylinderPartition M)).comp (P₁.refinesLeft P₂)
  let π_P_fM : P.Refines P₂ := P₁.refinesRight P₂
  obtain ⟨N, hN⟩ := exists_wordCylinderPartition_refines (mapClopenPartition f.1.symm P)
  obtain ⟨π_N_fP⟩ := hN N le_rfl
  let Q : ClopenPartition := (wordCylinderPartition N).sup P
  let π_Q_N : Q.Refines (wordCylinderPartition N) := (wordCylinderPartition N).refinesLeft P
  let π_Q_P : Q.Refines P := (wordCylinderPartition N).refinesRight P
  let B : BalancedPartMatrix V μ :=
    { P := Q
      mat := fun q q' ↦
        ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
          (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)
      mem_V := fun q q' ↦ hV
        ⟨⟨(f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace),
          isClopen_homeo_image f.1 q.1⟩ ⊓ q'.1, rfl⟩
      isBalanced :=
        ⟨⟨fun _ _ ↦ NNReal.coe_nonneg _,
          fun q ↦ (homeo_inter_row_sum f Q q).trans (homeo_inter_col_sum f Q q).symm⟩,
          by simp_rw [Matrix.of_apply, homeo_inter_row_sum f Q,
            sum_clopenPartition_meas_eq_one Q μ]⟩
      compatible := homeo_inter_row_sum f Q }
  have hcell_img : ∀ (g : MeasurePreservingHomeo μ), g ∈ matrixCompatSet μ B →
      ∀ (q : Q.cells) (x : CantorSpace), x ∈ (q.1 : Set CantorSpace) →
        ∃ c : P.cells, f.1 x ∈ (c.1 : Set CantorSpace) ∧ g.1 x ∈ (c.1 : Set CantorSpace) := by
    intro g hgB q x hxq
    obtain ⟨c', hgc', -⟩ := P.existsUnique_mem (g.1 x)
    have hmem_u : g.1 x ∈
        ⋃ q' ∈ Finset.univ.filter (fun q' : Q.cells ↦ π_Q_P.toFun q' = c'),
          (((g.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
            (q'.1 : Set CantorSpace)) := by
      rw [← inter_iUnion₂, ← cell_eq_biUnion_fiber π_Q_P.toFun π_Q_P.subset c']
      exact ⟨⟨x, hxq, rfl⟩, hgc'⟩
    obtain ⟨q', hq', hnonempty⟩ := mem_iUnion₂.mp hmem_u; rw [Finset.mem_filter] at hq'
    have hcl : IsClopen (((g.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) := (isClopen_homeo_image g.1 q.1).inter q'.1.isClopen
    have hne0 := hfull.open_pos _ hcl.isOpen ⟨g.1 x, hnonempty⟩
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
    have hpos_meas : 0 < ((μ (((g.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))
    have hgb_q := hgB q q'; dsimp only [B] at hgb_q; rw [hgb_q] at hpos_meas
    have hne_f : (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hpos_meas; simp at hpos_meas
    obtain ⟨y₀, ⟨x₀, hx₀q, rfl⟩, hy₀q'⟩ := hne_f
    have hmem_img : (π_N_fP.toFun (π_Q_N.toFun q)).1 ∈ (mapClopenPartition f.1.symm P).cells :=
      (π_N_fP.toFun (π_Q_N.toFun q)).2
    dsimp only [mapClopenPartition] at hmem_img
    obtain ⟨c, hcP, hc_eq⟩ := Finset.mem_image.mp hmem_img
    have hx_in := π_N_fP.subset (π_Q_N.toFun q) (π_Q_N.subset q hxq)
    have hx₀_in := π_N_fP.subset (π_Q_N.toFun q) (π_Q_N.subset q hx₀q)
    rw [hc_eq.symm] at hx_in hx₀_in
    rcases hx_in with ⟨y₁, hy₁c, hy₁_eq⟩; rcases hx₀_in with ⟨y₂, hy₂c, hy₂_eq⟩
    have hfx_c : f.1 x ∈ (c : Set CantorSpace) := by
      rw [← hy₁_eq, f.1.apply_symm_apply]; exact hy₁c
    have hfx₀_c : f.1 x₀ ∈ (c : Set CantorSpace) := by
      rw [← hy₂_eq, f.1.apply_symm_apply]; exact hy₂c
    have hfx₀_c' : f.1 x₀ ∈ (c'.1 : Set CantorSpace) := hq'.2 ▸ π_Q_P.subset q' hy₀q'
    have hc_eq' : c = c'.1 := by
      by_contra hne_c
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hcP c'.2 hne_c) hfx₀_c hfx₀_c'
    exact ⟨c', hc_eq' ▸ hfx_c, hgc'⟩
  refine ⟨B, π_P_P₀.comp π_Q_P, fun _ _ ↦ rfl, fun g hgB ↦ hM g ?_ ?_⟩
  · intro x m hm
    obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x
    obtain ⟨c, hfx_c, hgx_c⟩ := hcell_img g hgB q x hxq
    have hmem_w : (π_P_M.toFun c).1 ∈ (wordCylinderPartition M).cells := (π_P_M.toFun c).2
    dsimp only [wordCylinderPartition] at hmem_w
    obtain ⟨w, -, hw_eq⟩ := Finset.mem_image.mp hmem_w
    have hw_set : ((π_P_M.toFun c).1 : Set CantorSpace) = PiNat.wordCylinder (List.ofFn w) :=
      congrArg (fun u : TopologicalSpace.Clopens CantorSpace ↦ (u : Set CantorSpace)) hw_eq.symm
    have hg_w : g.1 x ∈ PiNat.wordCylinder (List.ofFn w) := hw_set ▸ π_P_M.subset c hgx_c
    have hf_w : f.1 x ∈ PiNat.wordCylinder (List.ofFn w) := hw_set ▸ π_P_M.subset c hfx_c
    rw [PiNat.mem_wordCylinder_iff] at hg_w hf_w
    have h1 := hg_w m (by rw [List.length_ofFn]; exact hm)
    have h2 := hf_w m (by rw [List.length_ofFn]; exact hm)
    rw [List.getElem_ofFn] at h1 h2; rw [h1, h2]
  · intro y m hm
    let x := g.1.symm y
    obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x
    obtain ⟨c, hfx_c, hgx_c⟩ := hcell_img g hgB q x hxq
    rw [g.1.apply_symm_apply] at hgx_c
    have hy_fM := π_P_fM.subset c hgx_c
    have hfx_fM := π_P_fM.subset c hfx_c
    have hmem_d : (π_P_fM.toFun c).1 ∈
        (mapClopenPartition f.1 (wordCylinderPartition M)).cells := (π_P_fM.toFun c).2
    dsimp only [mapClopenPartition] at hmem_d
    obtain ⟨d, hdM, hd_eq⟩ := Finset.mem_image.mp hmem_d
    rw [hd_eq.symm] at hy_fM hfx_fM
    rcases hy_fM with ⟨z₁, hz₁d, hz₁_eq⟩; rcases hfx_fM with ⟨z₂, hz₂d, hz₂_eq⟩
    have hsymm_y : f.1.symm y ∈ (d : Set CantorSpace) := by
      rw [← hz₁_eq, f.1.symm_apply_apply]; exact hz₁d
    have hx_d : x ∈ (d : Set CantorSpace) := by
      have : z₂ = x := f.1.injective hz₂_eq; rwa [← this]
    dsimp only [wordCylinderPartition] at hdM
    obtain ⟨w, -, hw_eq⟩ := Finset.mem_image.mp hdM
    have hw_set : (d : Set CantorSpace) = PiNat.wordCylinder (List.ofFn w) :=
      congrArg (fun u : TopologicalSpace.Clopens CantorSpace ↦ (u : Set CantorSpace)) hw_eq.symm
    rw [hw_set] at hsymm_y hx_d
    rw [PiNat.mem_wordCylinder_iff] at hsymm_y hx_d
    have h1m := hsymm_y m (by rw [List.length_ofFn]; exact hm)
    have h2m := hx_d m (by rw [List.length_ofFn]; exact hm)
    rw [List.getElem_ofFn] at h1m h2m; change x m = f.1.symm y m; rw [h1m, h2m]

/-- **Proposition 4.3 (`\label{pr:Basis}`, part 2)**: When `μ` is full and `clopenValuesSet μ ⊆ V`,
the family `{[A] | A ∈ \mathcal{M}_V}` is a topological basis for `Homeo(2^ℕ, μ)`. -/
theorem isTopologicalBasis_matrixCompatSet {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hV : clopenValuesSet μ ⊆ V) :
    TopologicalSpace.IsTopologicalBasis
      { s : Set (MeasurePreservingHomeo μ) |
        ∃ A : BalancedPartMatrix V μ, s = matrixCompatSet μ A } := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨A, rfl⟩; exact (isClopen_matrixCompatSet μ A).isOpen
  · intro f U hfU hUo
    obtain ⟨B, _, hfB, hBU⟩ :=
      exists_refinement_matrix_nhds hfull hV trivialClopenPartition f hUo hfU
    exact ⟨matrixCompatSet μ B, ⟨B, rfl⟩, hfB, hBU⟩

/-- **Proposition 4.3 (`\label{pr:Basis}`, part 3)**: For every `A ∈ \mathcal{M}_V`, the family
`{[B] | B is a \pi-lift of A}` is a topological basis for `[A]`. -/
theorem isTopologicalBasis_piLift {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hV : clopenValuesSet μ ⊆ V) (A : BalancedPartMatrix V μ) :
    TopologicalSpace.IsTopologicalBasis
      { s : Set (matrixCompatSet μ A) |
        ∃ (B : BalancedPartMatrix V μ) (_ : IsPiLift B A),
          s = Subtype.val ⁻¹' matrixCompatSet μ B } := by
  classical
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨B, _, rfl⟩
    exact (isClopen_matrixCompatSet μ B).isOpen.preimage continuous_subtype_val
  · intro ⟨f, hfA⟩ U hfU hUo
    rw [isOpen_induced_iff] at hUo; obtain ⟨W, hWo, rfl⟩ := hUo
    obtain ⟨B, πB, hfB, hBW⟩ := exists_refinement_matrix_nhds hfull hV A.P f hWo hfU
    have hmor : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) πB.toFun := by
      refine ⟨πB.surjective, fun a a' ↦ ?_⟩
      simp only [Matrix.of_apply]
      rw [← hfA a a', measure_homeo_inter_eq_sum_refines μ f πB.toFun πB.subset a a']
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      split_ifs with h
      · exact hfB b b'
      · rfl
    let φ : B ⟶ A :=
      { toFun := πB.toFun
        isBalancedMor := hmor
        sum_fiber_eq := hmor.sum_fiber_eq }
    exact ⟨Subtype.val ⁻¹' matrixCompatSet μ B, ⟨B, ⟨φ, πB.subset⟩, rfl⟩, hfB, fun x hx ↦ hBW hx⟩

end BasisTopology

/-! ### 2. Going-Up and Reverse Projection Lemmas (Lemmas 4.4 and 4.5) -/

section LiftingLemmas

/-- **Lemma 4.4 (`\label{le:GoingUp}`)**: Given `A ∈ \mathcal{C}_V` (`IsCyclePartMatrix A`),
a clopen partition `R`, and a `μ`-morphism `p : R.cells → A.P.cells`, there exists
`B ∈ \mathcal{M}_V` with `B.P = R` such that `p` is an `\mathcal{M}_V`-morphism `B ⟶ A`. -/
theorem exists_lift_of_isCyclePartMatrix {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hVμ : clopenValuesSet μ ⊆ V)
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A)
    (R : ClopenPartition) (p : R.cells → A.P.cells)
    (hp_surj : Function.Surjective p)
    (hp_mu : ∀ a : A.P.cells,
      ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        let _ := Classical.propDecidable
        ∑ r : R.cells, if p r = a then ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ) else 0) :
    ∃ (B : BalancedPartMatrix V μ) (hP : B.P = R) (φ : B ⟶ A),
      ∀ r : R.cells, φ.toFun (hP.symm ▸ r) = p r := by
  classical
  let σ : A.P.cells → A.P.cells := fun a ↦ (hA a).choose
  have hσ_zero : ∀ a a' : A.P.cells, a' ≠ σ a → A.mat a a' = 0 := fun a a' hne ↦
    le_antisymm (not_lt.mp fun hpos ↦ hne ((hA a).choose_spec.2 a' hpos)) (A.isBalanced.1.1 a a')
  have hrow_σ : ∀ a : A.P.cells, A.mat a (σ a) = ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
    intro a; rw [← A.compatible a, Finset.sum_eq_single (σ a)]
    · intro a' _ hne; exact hσ_zero a a' hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hσ_surj : Function.Surjective σ := by
    intro a'
    have hcol_pos : 0 < ∑ a : A.P.cells, A.mat a a' := by
      have h1 := A.isBalanced.1.2 a'; simp only [Matrix.of_apply] at h1
      rw [← h1, A.compatible a']; exact clopenPartition_meas_pos hfull A.P a'
    by_contra hno; push Not at hno
    have hzero : ∑ a : A.P.cells, A.mat a a' = 0 :=
      Finset.sum_eq_zero fun a _ ↦ hσ_zero a a' (Ne.symm (hno a))
    linarith
  let eσ : A.P.cells ≃ A.P.cells :=
    Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp hσ_surj)
  have hmeas_σ : ∀ a : A.P.cells,
      ((μ ((σ a).1 : Set CantorSpace) : ℝ≥0) : ℝ) = ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
    intro a; have h1 := A.isBalanced.1.2 (σ a); simp only [Matrix.of_apply] at h1
    rw [← A.compatible (σ a), h1, Finset.sum_eq_single a]
    · exact hrow_σ a
    · intro q _ hne; exact hσ_zero q (σ a) fun h ↦ hne (eσ.injective h.symm)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let Y₀ (a : A.P.cells) : Finset R.cells := Finset.univ.filter (fun r : R.cells ↦ p r = a)
  let Y₁ (a : A.P.cells) : Finset R.cells := Finset.univ.filter (fun r : R.cells ↦ p r = σ a)
  have hY₀_pos : ∀ a : A.P.cells, 0 < (Y₀ a).card := fun a ↦ by
    obtain ⟨r, hr⟩ := hp_surj a
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hY₁_pos : ∀ a : A.P.cells, 0 < (Y₁ a).card := fun a ↦ hY₀_pos (σ a)
  let e₀ (a : A.P.cells) : Fin (Y₀ a).card ≃ Y₀ a := (Finset.equivFin (Y₀ a)).symm
  let e₁ (a : A.P.cells) : Fin (Y₁ a).card ≃ Y₁ a := (Finset.equivFin (Y₁ a)).symm
  have hp_mu' : ∀ a : A.P.cells,
      ∑ r ∈ Finset.univ.filter (fun r : R.cells ↦ p r = a),
        ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) := fun a ↦
    (sum_ite_eq_sum_filter p a
      (fun r : R.cells ↦ ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ))).symm.trans (hp_mu a).symm
  have hcommon : ∀ a : A.P.cells,
      ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ)
        (g₀ : Fin m → Fin (Y₀ a).card) (g₁ : Fin m → Fin (Y₁ a).card),
        (∀ s, z s ∈ V ∧ 0 < z s) ∧
        (∀ i, ((μ ((e₀ a i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
          ∑ s ∈ Finset.univ.filter (fun s ↦ g₀ s = i), z s) ∧
        (∀ j, ((μ ((e₁ a j).1.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
          ∑ s ∈ Finset.univ.filter (fun s ↦ g₁ s = j), z s) := by
    intro a
    refine hV.exists_common_partition (hY₀_pos a) (hY₁_pos a)
      (fun i ↦ ((μ ((e₀ a i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ))
      (fun i ↦ ⟨hVμ ⟨(e₀ a i).1.1, rfl⟩, clopenPartition_meas_pos hfull R _⟩)
      (fun j ↦ ((μ ((e₁ a j).1.1 : Set CantorSpace) : ℝ≥0) : ℝ))
      (fun j ↦ ⟨hVμ ⟨(e₁ a j).1.1, rfl⟩, clopenPartition_meas_pos hfull R _⟩) ?_
    have hsum0 : (∑ i : Fin (Y₀ a).card, ((μ ((e₀ a i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ)) =
        ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [(e₀ a).sum_comp (fun x : Y₀ a ↦ ((μ (x.1.1 : Set CantorSpace) : ℝ≥0) : ℝ)),
        Finset.sum_coe_sort (Y₀ a) (fun r : R.cells ↦ ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ))]
      exact hp_mu' a
    have hsum1 : (∑ j : Fin (Y₁ a).card, ((μ ((e₁ a j).1.1 : Set CantorSpace) : ℝ≥0) : ℝ)) =
        ((μ ((σ a).1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [(e₁ a).sum_comp (fun x : Y₁ a ↦ ((μ (x.1.1 : Set CantorSpace) : ℝ≥0) : ℝ)),
        Finset.sum_coe_sort (Y₁ a) (fun r : R.cells ↦ ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ))]
      exact hp_mu' (σ a)
    rw [hsum0, hsum1, hmeas_σ a]
  choose m hm_pos z g₀ g₁ hz_prop hg₀_sum hg₁_sum using hcommon
  let idx₀ (a : A.P.cells) (r : R.cells) : Fin (Y₀ a).card :=
    if h : p r = a then
      (e₀ a).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    else ⟨0, hY₀_pos a⟩
  let idx₁ (a : A.P.cells) (r' : R.cells) : Fin (Y₁ a).card :=
    if h : p r' = σ a then
      (e₁ a).symm ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    else ⟨0, hY₁_pos a⟩
  let bMat (r r' : R.cells) : ℝ :=
    if p r' = σ (p r) then
      ∑ s ∈ Finset.univ.filter (fun s : Fin (m (p r)) ↦
        g₀ (p r) s = idx₀ (p r) r ∧ g₁ (p r) s = idx₁ (p r) r'), z (p r) s
    else 0
  have hbMat_nonneg : ∀ r r', 0 ≤ bMat r r' := fun r r' ↦ by
    simp only [bMat]; split_ifs
    · exact Finset.sum_nonneg fun s _ ↦ (hz_prop _ s).2.le
    · exact le_rfl
  have hrow_bMat : ∀ r : R.cells,
      (∑ r' : R.cells, bMat r r') = ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
    intro r; let a := p r
    have h1 : (∑ r' : R.cells, bMat r r') =
        ∑ r' ∈ Y₁ a, ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦
          g₀ a s = idx₀ a r ∧ g₁ a s = idx₁ a r'), z a s := by rw [Finset.sum_filter]
    rw [h1, ← Finset.sum_coe_sort (Y₁ a),
      ← (e₁ a).sum_comp (fun y : Y₁ a ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦
        g₀ a s = idx₀ a r ∧ g₁ a s = idx₁ a y.1), z a s)]
    have hidx1_eq : ∀ y : Y₁ a, idx₁ a y.1 = (e₁ a).symm y := by
      intro y; have hy : p y.1 = σ a := (Finset.mem_filter.mp y.2).2
      simp only [idx₁, hy, ↓reduceDIte]
    simp_rw [hidx1_eq, Equiv.symm_apply_apply (e₁ a)]
    rw [sum_fiber_pair (g₀ a) (g₁ a) (z a) (idx₀ a r), ← hg₀_sum a (idx₀ a r)]
    have hidx0 : idx₀ a r = (e₀ a).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ := by
      simp only [idx₀, a, ↓reduceDIte]
    rw [hidx0]
    exact congrArg (fun x : R.cells ↦ ((μ (x.1 : Set CantorSpace) : ℝ≥0) : ℝ))
      (congrArg Subtype.val ((e₀ a).apply_symm_apply _))
  have hcol_bMat : ∀ r' : R.cells,
      (∑ r : R.cells, bMat r r') = ((μ (r'.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
    intro r'
    obtain ⟨a, ha_eq⟩ : ∃ a, eσ.symm (p r') = a := ⟨_, rfl⟩
    have hpa : σ a = p r' := ha_eq ▸ eσ.apply_symm_apply (p r')
    let j₀ : Fin (Y₁ a).card := idx₁ a r'
    have hj₀ : j₀ = (e₁ a).symm ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa.symm⟩⟩ := by
      simp only [j₀, idx₁, hpa.symm, ↓reduceDIte]
    have hbMat_eq : ∀ r : R.cells, bMat r r' =
        if p r = a then
          ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦ g₀ a s = idx₀ a r ∧ g₁ a s = j₀), z a s
        else 0 := by
      intro r; dsimp only [bMat]
      by_cases hr_eq : p r = a
      · have h1 : p r' = σ (p r) := by rw [hr_eq, hpa]
        simp only [h1, hr_eq, ↓reduceIte]; subst hr_eq; rfl
      · have h1 : p r' ≠ σ (p r) := fun h ↦ hr_eq (eσ.injective (h.symm.trans hpa.symm))
        simp only [h1, hr_eq, ↓reduceIte]
    have h1 : (∑ r : R.cells, bMat r r') =
        ∑ r ∈ Y₀ a, ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦
          g₀ a s = idx₀ a r ∧ g₁ a s = j₀), z a s := by
      simp_rw [hbMat_eq]; rw [← Finset.sum_filter]
    rw [h1, ← Finset.sum_coe_sort (Y₀ a),
      ← (e₀ a).sum_comp (fun x : Y₀ a ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦
        g₀ a s = idx₀ a x.1 ∧ g₁ a s = j₀), z a s)]
    have hidx0_eq : ∀ x : Y₀ a, idx₀ a x.1 = (e₀ a).symm x := by
      intro x; have hx : p x.1 = a := (Finset.mem_filter.mp x.2).2
      simp only [idx₀, hx, ↓reduceDIte]
    simp_rw [hidx0_eq, Equiv.symm_apply_apply (e₀ a)]
    have hcomm : (∑ i : Fin (Y₀ a).card,
        ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦ g₀ a s = i ∧ g₁ a s = j₀), z a s) =
        ∑ i : Fin (Y₀ a).card,
          ∑ s ∈ Finset.univ.filter (fun s : Fin (m a) ↦ g₁ a s = j₀ ∧ g₀ a s = i), z a s :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr
        (by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm)
        fun _ _ ↦ rfl
    rw [hcomm, sum_fiber_pair (g₁ a) (g₀ a) (z a) j₀, ← hg₁_sum a j₀, hj₀]
    exact congrArg (fun x : R.cells ↦ ((μ (x.1 : Set CantorSpace) : ℝ≥0) : ℝ))
      (congrArg Subtype.val ((e₁ a).apply_symm_apply _))
  obtain ⟨G, hVG⟩ := hV.2.2.2.2.2
  let B : BalancedPartMatrix V μ :=
    { P := R
      mat := bMat
      mem_V := fun r r' ↦ by
        rw [hVG]; refine ⟨⟨hbMat_nonneg r r', ?_⟩, ?_⟩
        · have hle_row : bMat r r' ≤ ∑ r'' : R.cells, bMat r r'' :=
            Finset.single_le_sum (fun r'' _ ↦ hbMat_nonneg r r'') (Finset.mem_univ r')
          rw [hrow_bMat r] at hle_row
          exact hle_row.trans (NNReal.coe_le_one.mpr (μ.apply_le_one _))
        · simp only [bMat]; split_ifs
          · refine G.sum_mem fun s _ ↦ ?_
            have hz := (hz_prop (p r) s).1; rw [hVG] at hz; exact hz.2
          · exact G.zero_mem
      isBalanced :=
        ⟨⟨hbMat_nonneg, fun r ↦ (hrow_bMat r).trans (hcol_bMat r).symm⟩,
          by simp_rw [Matrix.of_apply, hrow_bMat, sum_clopenPartition_meas_eq_one R μ]⟩
      compatible := hrow_bMat }
  have hmor : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) p := by
    refine (isBalancedMor_iff_filter (Matrix.of B.mat) (Matrix.of A.mat) p).mpr
      ⟨hp_surj, fun a a' ↦ ?_⟩
    simp only [Matrix.of_apply, B]
    by_cases ha' : a' = σ a
    · subst ha'
      have hsum_eq : (∑ r ∈ Finset.univ.filter (fun r : R.cells ↦ p r = a),
          ∑ r' ∈ Finset.univ.filter (fun r' : R.cells ↦ p r' = σ a), bMat r r') =
          ∑ r ∈ Finset.univ.filter (fun r : R.cells ↦ p r = a),
            ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hpr : p r = a := (Finset.mem_filter.mp hr).2
        rw [← hrow_bMat r, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        by_cases hpr' : p r' = σ a
        · simp [hpr']
        · have hne : p r' ≠ σ (p r) := by rwa [hpr]
          simp [hpr', bMat, hne]
      rw [hsum_eq, hrow_σ a, hp_mu' a]
    · rw [hσ_zero a a' ha']; symm
      refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun r' hr' ↦ ?_
      have hpr : p r = a := (Finset.mem_filter.mp hr).2
      have hpr' : p r' = a' := (Finset.mem_filter.mp hr').2
      have hne : p r' ≠ σ (p r) := by rw [hpr, hpr']; exact ha'
      simp [bMat, hne]
  let φ : B ⟶ A :=
    { toFun := p
      isBalancedMor := hmor
      sum_fiber_eq := hmor.sum_fiber_eq }
  exact ⟨B, rfl, φ, fun _ ↦ rfl⟩

/-- An inverse sequence `(Q_n, \pi_n)_{n \in \mathbb{N}}` in the category `\mathcal{F}_V`. -/
structure MeasPartitionChain (V : Set ℝ) where
  /-- The `n`-th measured clopen partition in the chain. -/
  obj : ℕ → MeasPartition V
  /-- The bonding morphism `obj (n + 1) ⟶ obj n`. -/
  step : ∀ n : ℕ, MeasPartitionHom (obj (n + 1)) (obj n)

/-- Composite bonding morphism `obj j ⟶ obj i` for `i ≤ j` in a `MeasPartitionChain`. -/
def MeasPartitionChain.proj {V : Set ℝ} (ch : MeasPartitionChain V) :
    ∀ {i j : ℕ}, i ≤ j → MeasPartitionHom (ch.obj j) (ch.obj i)
  | _, 0, hij => by
    have : _ = 0 := Nat.eq_zero_of_le_zero hij
    subst this; exact MeasPartitionHom.id _
  | i, j + 1, hij =>
    if h : i = j + 1 then h ▸ MeasPartitionHom.id _
    else (ch.proj (Nat.lt_succ_iff.mp (lt_of_le_of_ne hij h))).comp (ch.step j)

@[simp]
theorem MeasPartitionChain.proj_refl {V : Set ℝ} (ch : MeasPartitionChain V) (i : ℕ) :
    ch.proj (le_refl i) = MeasPartitionHom.id (ch.obj i) := by
  cases i <;> simp [MeasPartitionChain.proj]

theorem MeasPartitionChain.proj_succ {V : Set ℝ} (ch : MeasPartitionChain V) {i j : ℕ}
    (hij : i ≤ j) :
    ch.proj (Nat.le_succ_of_le hij) = (ch.proj hij).comp (ch.step j) := by
  simp [MeasPartitionChain.proj, Nat.ne_of_lt (Nat.lt_succ_of_le hij)]

/-- Predicate asserting that `ch` is a Fraïssé chain in `\mathcal{F}_V` whose bonding maps are
geometric refinements realizing the measure `μ` on a cofinal sequence of clopen partitions. -/
def IsRealizingFraisseChain {V : Set ℝ} (μ : ProbabilityMeasure CantorSpace)
    (ch : MeasPartitionChain V) : Prop :=
  (∀ A : MeasPartition V, ∃ n : ℕ, Nonempty (MeasPartitionHom (ch.obj n) A)) ∧
    (∀ (i : ℕ) (A : MeasPartition V) (π : MeasPartitionHom A (ch.obj i)),
      ∃ (j : ℕ) (hij : i ≤ j) (r : MeasPartitionHom (ch.obj j) A),
        π.comp r = ch.proj hij) ∧
    (∀ n : ℕ, (ch.step n).IsClopenRefinement) ∧
    (∀ (n : ℕ) (q : (ch.obj n).P.cells),
      (ch.obj n).val q = ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ)) ∧
    (∀ P : ClopenPartition, ∃ n : ℕ, Nonempty ((ch.obj n).P.Refines P))

/-- **Lemma 4.5 (`\label{le:ReverseProjection}`)**: Given a realizing Fraïssé chain `(Q_n)` of
`\mathcal{F}_V` for `μ` and a morphism `p : B ⟶ A` in `\mathcal{M}_V`, there exist `n : ℕ`,
`C ∈ \mathcal{M}_V` with `C.P = Q_n`, and `r : C ⟶ B` such that `r ≫ p` is induced by the
geometric refinement `\pi^{Q_n}_{P_A}`. -/
theorem exists_reverseProjection_of_fraisse {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V)
    {ch : MeasPartitionChain V} (hch : IsRealizingFraisseChain μ ch)
    {B A : BalancedPartMatrix V μ} (p : B ⟶ A) :
    ∃ (n : ℕ) (C : BalancedPartMatrix V μ) (_ : C.P = (ch.obj n).P) (r : C ⟶ B),
      ∀ q : C.P.cells, (q.1 : Set CantorSpace) ⊆ ((p.toFun (r.toFun q)).1 : Set CantorSpace) := by
  classical
  obtain ⟨B', hB'_cyc, ⟨u⟩⟩ := isCofinalSubcat_isCyclePartMatrix hV hfull hmax hVμ B
  let p' : B' ⟶ A := u ≫ p
  obtain ⟨i, ⟨π_i⟩⟩ := hch.2.2.2.2 A.P
  let F_A : MeasPartition V := ProbabilityMeasure.toMeasPartition μ hfull hVμ.subset A.P
  let F_B' : MeasPartition V := ProbabilityMeasure.toMeasPartition μ hfull hVμ.subset B'.P
  let p'_mor : MeasPartitionHom F_B' F_A :=
    { toFun := p'.toFun
      surjective := p'.isBalancedMor.1
      sum_fiber_eq := fun a ↦ p'.sum_fiber_eq a }
  let π_i_mor : MeasPartitionHom (ch.obj i) F_A :=
    { toFun := π_i.toFun
      surjective := π_i.surjective
      sum_fiber_eq := fun a ↦ by
        let a₀ : A.P.cells := a
        have hdisj : (Finset.univ.filter (fun q : (ch.obj i).P.cells ↦ π_i.toFun q = a₀) :
            Set (ch.obj i).P.cells).PairwiseDisjoint (fun q ↦ (q.1 : Set CantorSpace)) :=
          fun q₁ _ q₂ _ hne ↦ (ch.obj i).P.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
        have hmeas := measure_biUnion_finset (μ := (μ : Measure CantorSpace))
          (s := Finset.univ.filter (fun q : (ch.obj i).P.cells ↦ π_i.toFun q = a₀)) hdisj
          (fun q _ ↦ q.1.isClopen.isClosed.measurableSet)
        rw [← cell_eq_biUnion_fiber (P := A.P) π_i.toFun π_i.subset a₀] at hmeas
        simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas
        have h1 := nnreal_sum_eq_of_ennreal_eq
          (Finset.univ.filter (fun q : (ch.obj i).P.cells ↦ π_i.toFun q = a₀))
          (μ (a₀.1 : Set CantorSpace))
          (fun q : (ch.obj i).P.cells ↦ μ (q.1 : Set CantorSpace)) hmeas
        simp_rw [← hch.2.2.2.1 i, Finset.sum_filter] at h1
        change ((μ (a₀.1 : Set CantorSpace) : ℝ≥0) : ℝ) = _
        rw [h1]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 1 }
  obtain ⟨G, s₁, s₂, hcomm⟩ := amalgamation_measPartition hV F_B' (ch.obj i) F_A p'_mor π_i_mor
  obtain ⟨n, hin, t, ht_comm⟩ := hch.2.1 i G s₂
  have hproj_ref : ∀ {j : ℕ} (hij : i ≤ j), (ch.proj hij).IsClopenRefinement := by
    intro j; induction j with
    | zero => intro hij; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; intro q; simp
    | succ k ihk =>
      intro hij; rcases eq_or_lt_of_le hij with rfl | hlt
      · intro q; simp
      · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
        rw [ch.proj_succ hik]; intro q; exact (hch.2.2.1 k q).trans (ihk hik ((ch.step k).toFun q))
  let r_mor : MeasPartitionHom (ch.obj n) F_B' := s₁.comp t
  obtain ⟨C, hP, r₀, hr₀_eq⟩ := exists_lift_of_isCyclePartMatrix hV hfull hVμ.subset hB'_cyc
    (ch.obj n).P r_mor.toFun r_mor.surjective fun b' ↦ by
      refine (r_mor.sum_fiber_eq b').trans (Finset.sum_congr rfl fun q _ ↦ ?_)
      rw [hch.2.2.2.1 n q]; congr 1
  refine ⟨n, C, hP, r₀ ≫ u, fun q ↦ ?_⟩
  let q₀ : (ch.obj n).P.cells := hP ▸ q
  have hq_sub : (q.1 : Set CantorSpace) ⊆ (q₀.1 : Set CantorSpace) :=
    (cell_cast_coe hP q).symm.subset
  have hstep1 := hproj_ref hin q₀
  have hstep2 := π_i.subset ((ch.proj hin).toFun q₀)
  have heq_fun : p.toFun ((r₀ ≫ u).toFun q) = π_i.toFun ((ch.proj hin).toFun q₀) := by
    have hr_id : r₀.toFun q = r_mor.toFun q₀ := by
      have h := hr₀_eq q₀
      rwa [cell_cast_symm_cast hP q] at h
    have hcomp1 : (r₀ ≫ u).toFun q = u.toFun (r₀.toFun q) :=
      BalancedPartMatrixHom.comp_toFun u r₀ q
    have h1 : p.toFun ((r₀ ≫ u).toFun q) = (p'_mor.comp r_mor).toFun q₀ := by
      rw [hcomp1, hr_id]; exact (BalancedPartMatrixHom.comp_toFun p u (r_mor.toFun q₀)).symm
    have hc1 := congrFun (congrArg MeasPartitionHom.toFun hcomm) (t.toFun q₀)
    have hc2 := congrFun (congrArg MeasPartitionHom.toFun ht_comm) q₀
    rw [h1]
    change (p'_mor.comp s₁).toFun (t.toFun q₀) = π_i_mor.toFun ((ch.proj hin).toFun q₀)
    rw [hc1]; exact congrArg π_i_mor.toFun hc2
  rw [heq_fun]
  exact hq_sub.trans (hstep1.trans hstep2)

end LiftingLemmas

end Papers.arxiv_2501_17098
