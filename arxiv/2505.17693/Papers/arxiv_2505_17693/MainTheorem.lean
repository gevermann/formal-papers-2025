module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness
public import PaperLib.Analysis.SeveralComplexVariables.PropertyPq
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import PaperLib.Topology.Grassmannian.SubspaceBundle
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2505_17693.CRDistributionLift
public import Papers.arxiv_2505_17693.CountableRegularity
public import Papers.arxiv_2505_17693.LeviQCore

import Mathlib.Topology.Bases
import Papers.arxiv_2505_17693.ComplexGrassmannianCore
import Papers.arxiv_2505_17693.CountableUnionPq
import Papers.arxiv_2505_17693.HolomorphicDimensionPq

/-!
# Main Theorems on the Levi $q$-Core, Property ($P_q$), and Countable $q$-Regularity

This module establishes the headline results of Gian Maria Dall'Ara, Samuele Mongodi, and John N.
Treuer, *The Levi $q$-core and Property ($P_q$)* (`arXiv:2505.17693v1`), proving Theorem 1.3,
Theorem 1.2, Corollary 3.3, and their
$\overline{\partial}$-Neumann compactness consequences, together with explicit non-vacuity and
non-degeneracy witnesses on the open unit ball in $\mathbb{C}^2$.

## Main declarations

- `leviQCoreSupport`, `leviCoreSupport`: ambient supports in `EuclideanSpace ℂ (Fin n)` of the Levi
  $q$-core `leviQCore q Ω` and of Dall'Ara--Mongodi's Levi core `leviCore Ω`.
- `hasPropertyPq_leviQCoreSupport_iff_frontier`: **Theorem 1.3**, proving
  under standard Lean axioms that for a bounded pseudoconvex domain `Ω ⊆ ℂ^n` with $C^\infty$
  boundary, the support of the Levi $q$-core satisfies Property ($P_q$) if and only if `frontier Ω`
  satisfies Property ($P_q$).
- `isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_leviQCoreSupport`: compactness of the
  $\overline{\partial}$-Neumann operator $N_q$ (`1 ≤ q ≤ n`) when the support of the Levi $q$-core
  satisfies Property ($P_q$).
- `hasPropertyPq_one_leviCoreSupport_iff_frontier`,
  `isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_one_leviCoreSupport`: **Theorem 1.2**
  and compactness of $N_q$ for all `1 ≤ q ≤ n`.
- `hasPropertyPq_frontier_of_isCountablyQRegular_leviNullDist`,
  `hasPropertyPq_and_isCompactOperator_of_isCountablyQRegular_leviNullDist`: **Corollary 3.3**,
  deducing Property ($P_q$) on `frontier Ω` and compactness of $N_q$ from countable $q$-regularity
  of `frontier Ω` with respect to the Levi null distribution.
- `unitBall_fin_two_leviQCore_and_countableRegularity_witness`: joint non-vacuity and
  non-degeneracy witness on `Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`.

## Source correspondence

- `q_core.tex`, Section 1 (`L116–124`, Theorem 1.2
  `\label{Treuer theorem}` and Theorem 1.3 `\label{main theorem}`), Section 2 (`L238–254`, proof of
  Theorem 1.3), and Section 3 (`L291–293`, Corollary 3.3).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2505_17693

/-! ### 1. Ambient Supports of the Levi Core and Levi $q$-Core -/

section Supports

/-- Ambient support in `EuclideanSpace ℂ (Fin n)` of Dall'Ara--Mongodi's Levi core `leviCore Ω`. -/
def leviCoreSupport {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  Subtype.val '' complexDistributionSupport (leviCore Ω)

/-- Defining formula for `leviCoreSupport`. -/
theorem leviCoreSupport_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviCoreSupport Ω = Subtype.val '' complexDistributionSupport (leviCore Ω) :=
  rfl

/-- Membership characterization for `leviCoreSupport`. -/
@[simp, grind =]
theorem mem_leviCoreSupport_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ leviCoreSupport Ω ↔
      ∃ x : ↥(frontier Ω), leviCore Ω x ≠ ⊥ ∧ x.1 = z := by
  simp only [leviCoreSupport_def, mem_image, mem_complexDistributionSupport_iff]

/-- The support of the Levi core lies in `frontier Ω`. -/
theorem leviCoreSupport_subset_frontier {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviCoreSupport Ω ⊆ frontier Ω :=
  Subtype.coe_image_subset (frontier Ω) _

/-- Ambient support $S_{\mathfrak{C}_q(\mathcal{N})} \subseteq \partial\Omega$ in
`EuclideanSpace ℂ (Fin n)` of the Levi $q$-core `leviQCore q Ω`. -/
def leviQCoreSupport {n : ℕ} (q : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  Subtype.val '' Grassmannian.SubspaceBundle.support (leviQCore q Ω)

/-- Defining formula for `leviQCoreSupport`. -/
theorem leviQCoreSupport_def {n : ℕ} (q : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviQCoreSupport q Ω = Subtype.val '' Grassmannian.SubspaceBundle.support (leviQCore q Ω) :=
  rfl

/-- Membership characterization for `leviQCoreSupport`. -/
@[simp, grind =]
theorem mem_leviQCoreSupport_iff {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ leviQCoreSupport q Ω ↔
      ∃ x : ↥(frontier Ω), x ∈ Grassmannian.SubspaceBundle.support (leviQCore q Ω) ∧ x.1 = z :=
  Iff.rfl

/-- The support of the Levi $q$-core lies in `frontier Ω`. -/
theorem leviQCoreSupport_subset_frontier {n : ℕ} (q : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviQCoreSupport q Ω ⊆ frontier Ω :=
  Subtype.coe_image_subset (frontier Ω) _

/-- **Remark 2.5 (ambient support form)**: for $q = 1$, `leviQCoreSupport 1 Ω` coincides with
`leviCoreSupport Ω`. -/
theorem leviQCoreSupport_one_eq_leviCoreSupport {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviQCoreSupport 1 Ω = leviCoreSupport Ω := by
  rw [leviQCoreSupport_def, support_leviQCore_one_eq_leviCoreSupport, leviCoreSupport_def]

/-- `leviQCoreSupport q Ω` is empty if and only if `leviQCore q Ω` is empty. -/
theorem leviQCoreSupport_eq_empty_iff {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} :
    leviQCoreSupport q Ω = ∅ ↔ leviQCore q Ω = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_leviQCoreSupport_iff,
    Grassmannian.SubspaceBundle.mem_support_iff]
  exact ⟨fun h p hp ↦ h p.proj.1 ⟨p.proj, ⟨p, hp, rfl⟩, rfl⟩,
    fun h _ ⟨_, ⟨p, hp, _⟩, _⟩ ↦ h p hp⟩

/-- At degree $q = 0$, the zero subspace lies in every fiber of the Levi $0$-core, so
`leviQCoreSupport 0 Ω = frontier Ω`. -/
theorem leviQCoreSupport_zero_eq_frontier {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviQCoreSupport 0 Ω = frontier Ω := by
  let V := EuclideanSpace ℂ (Fin n)
  let M := ↥(frontier Ω)
  have hsupp : Grassmannian.SubspaceBundle.support (leviQCore 0 Ω) = (Set.univ : Set M) := by
    apply eq_univ_of_forall
    intro x
    let p₀ : Grassmannian.SubspaceBundle ℂ 0 V (Bundle.Trivial M V) :=
      Grassmannian.SubspaceBundle.mk x (⊥ : Submodule ℂ V) (finrank_bot ℂ V)
    refine ⟨p₀, mem_leviQCore_iff.mpr fun α ↦ ?_, rfl⟩
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
      · rw [complexGrassmannianDerivedIter_zero, Grassmannian.mem_inducedGrassmannian_iff]
        exact bot_le
      · rw [Order.succ_eq_add_one, complexGrassmannianDerivedIter_succ_eq_inter]
        exact ⟨Grassmannian.mem_inducedGrassmannian_iff _ _ |>.mpr bot_le,
          Grassmannian.mem_inducedGrassmannian_iff _ _ |>.mpr bot_le⟩
      · rw [complexGrassmannianDerivedIter_of_isSuccLimit _ _ hlim, mem_iInter₂]
        exact fun β hβ ↦ ih β hβ
  rw [leviQCoreSupport_def, hsupp, Subtype.coe_image_univ]

/-- For a $C^\infty$-smooth pseudoconvex domain `Ω`, `leviQCoreSupport q Ω` is closed in `ℂ^n`. -/
theorem isClosed_leviQCoreSupport {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    IsClosed (leviQCoreSupport q Ω) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin n)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin n))
  have hcl : IsClosed (Grassmannian.SubspaceBundle.support (leviQCore q Ω)) :=
    Grassmannian.SubspaceBundle.isClosed_support (isClosed_leviQCore hΩ hsm)
  exact isClosed_frontier.isClosedMap_subtype_val _ hcl

/-- For a bounded $C^\infty$-smooth pseudoconvex domain `Ω`, `leviQCoreSupport q Ω` is compact. -/
theorem isCompact_leviQCoreSupport {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) (hΩ : Complex.IsPseudoconvex Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    IsCompact (leviQCoreSupport q Ω) :=
  (hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier sdiff_subset).of_isClosed_subset
    (isClosed_leviQCoreSupport hΩ hsm) (leviQCoreSupport_subset_frontier q Ω)

end Supports

/-! ### 2. Proof of Theorem 1.3 (`main theorem`) and Theorem 1.2 (`Treuer theorem`) -/

section MainTheorems

private lemma exists_countable_compact_propertyPq_cover_of_stratum {n q : ℕ} (hq1 : 1 ≤ q)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    {Z S : Set ↥(frontier Ω)} (hZS : Z ⊆ S) (hS : IsClosed S)
    (hloc : ∀ x ∈ Z, ∃ (d : ℕ) (U F : Set ↥(frontier Ω)),
      IsOpen U ∧ x ∈ U ∧ F ⊆ U ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ d (Subtype.val '' F) ∧
      S ∩ U ⊆ F ∧
      ∀ y ∈ F,
        Module.finrank ℂ ↥(leviNullDist Ω y ⊓ complexSubmanifoldTangentSubspace _ F y) < q) :
    ∃ (I : Type) (_ : Countable I) (K : I → Set (EuclideanSpace ℂ (Fin n))),
      (∀ i : I, IsCompact (K i) ∧ K i ⊆ frontier Ω ∧ Complex.HasPropertyPq q (K i)) ∧
      Subtype.val '' Z ⊆ ⋃ i : I, K i := by
  let V := EuclideanSpace ℂ (Fin n)
  let M := ↥(frontier Ω)
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hfr_comp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier sdiff_subset
  have hS_comp : IsCompact (Subtype.val '' S : Set V) :=
    hfr_comp.of_isClosed_subset (isClosed_frontier.isClosedMap_subtype_val S hS)
      (Subtype.coe_image_subset (frontier Ω) S)
  have hpt : ∀ x : ↥Z, ∃ (r : ℝ) (Kx : Set V),
      0 < r ∧ IsCompact Kx ∧ Kx ⊆ frontier Ω ∧ Complex.HasPropertyPq q Kx ∧
      (Subtype.val '' S) ∩ Metric.ball x.1.1 (r / 2) ⊆ Kx := by
    intro x
    obtain ⟨d, U_M, F_M, hU_M_open, hxU_M, _, hF_emb, hSU_F, hF_dim⟩ := hloc x.1 x.2
    obtain ⟨U_V, hU_V_open, hU_V_eq⟩ := isOpen_induced_iff.mp hU_M_open
    have hxU_V : x.1.1 ∈ U_V := by rw [← mem_preimage, hU_V_eq]; exact hxU_M
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_V_open x.1.1 hxU_V
    let Kx : Set V := (Subtype.val '' S) ∩ Metric.closedBall x.1.1 (r / 2)
    have hKx_comp : IsCompact Kx := hS_comp.inter_right Metric.isClosed_closedBall
    have hKx_fr : Kx ⊆ frontier Ω :=
      inter_subset_left.trans (Subtype.coe_image_subset (frontier Ω) S)
    have hKx_sub_F : Kx ⊆ Subtype.val '' F_M := by
      rintro w ⟨⟨p, hpS, rfl⟩, hwb⟩
      have hp_ball : p.1 ∈ Metric.ball x.1.1 r :=
        Metric.closedBall_subset_ball (half_lt_self hr_pos) hwb
      have hpU_M : p ∈ U_M := by rw [← hU_V_eq]; exact hr_sub hp_ball
      exact ⟨p, hSU_F ⟨hpS, hpU_M⟩, rfl⟩
    have hKx_Pq : Complex.HasPropertyPq q Kx :=
      hasPropertyPq_of_isCompact_subset_submanifold_finrank_inter_lt hq1 hΩ hsm hF_emb hF_dim
        hKx_comp hKx_sub_F
    exact ⟨r, Kx, hr_pos, hKx_comp, hKx_fr, hKx_Pq,
      inter_subset_inter_right _ Metric.ball_subset_closedBall⟩
  choose r Kx hr_pos hKx_comp hKx_fr hKx_Pq hKx_ball using hpt
  obtain ⟨T, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : ↥Z ↦ Metric.ball x.1.1 (r x / 2))
      fun _ ↦ Metric.isOpen_ball
  have : Countable ↥T := hT_count.to_subtype
  refine ⟨↥T, inferInstance, fun i ↦ Kx i.1,
    fun i ↦ ⟨hKx_comp i.1, hKx_fr i.1, hKx_Pq i.1⟩, ?_⟩
  rintro w ⟨p, hpZ, rfl⟩
  have hp_u : p.1 ∈ ⋃ x : ↥Z, Metric.ball x.1.1 (r x / 2) :=
    mem_iUnion.mpr ⟨⟨p, hpZ⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨p, hpZ⟩))⟩
  rw [← hT_eq, mem_iUnion₂] at hp_u
  obtain ⟨x, hxT, hpx⟩ := hp_u
  exact mem_iUnion.mpr ⟨⟨x, hxT⟩, hKx_ball x ⟨⟨p, hZS hpZ, rfl⟩, hpx⟩⟩

/-- **Theorem 1.3** (`q_core.tex`): for any bounded pseudoconvex domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` with $C^\infty$ boundary, the support of the Levi $q$-core satisfies
Property ($P_q$) if and only if the boundary `frontier Ω` satisfies Property ($P_q$). -/
theorem hasPropertyPq_leviQCoreSupport_iff_frontier {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    Complex.HasPropertyPq q (leviQCoreSupport q Ω) ↔
      Complex.HasPropertyPq q (frontier Ω) := by
  refine ⟨?_, fun h ↦ h.mono (leviQCoreSupport_subset_frontier q Ω)⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [leviQCoreSupport_zero_eq_frontier]; exact id
  · intro hcore_Pq
    classical
    let V := EuclideanSpace ℂ (Fin n)
    let M := ↥(frontier Ω)
    let 𝒟 := leviNullDist Ω
    have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
    have hfr_comp : IsCompact (frontier Ω) :=
      hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier sdiff_subset
    have hM_emb := isEmbeddedSubmanifold_frontier_of_hasSmoothBoundary hsm
    have h𝒟_closed := isClosed_totalSpace_leviNullDist hΩ hsm
    let A : Set Ordinal := complexDiffOrdinals (q := q) V 𝒟
    have : Countable ↥A := (countable_complexDiffOrdinals h𝒟_closed).to_subtype
    obtain ⟨ι_A, hι_A⟩ := Countable.exists_injective_nat (Option ↥A)
    let e_A : Option ↥A ≃ Set.range ι_A := Equiv.ofInjective ι_A hι_A
    let Z_idx : Set.range ι_A → Set M := fun j ↦ match e_A.symm j with
      | none => Set.univ \ complexSupportLevel (q := q) V 𝒟 0
      | some α =>
          complexSupportLevel (q := q) V 𝒟 α.1 \ complexSupportLevel (q := q) V 𝒟 (α.1 + 1)
    have hstratum : ∀ j : Set.range ι_A,
        ∃ (I : Type) (_ : Countable I) (K : I → Set V),
          (∀ i : I, IsCompact (K i) ∧ K i ⊆ frontier Ω ∧ Complex.HasPropertyPq q (K i)) ∧
          Subtype.val '' Z_idx j ⊆ ⋃ i : I, K i := by
      intro j
      dsimp only [Z_idx]
      cases hsymm : e_A.symm j with
      | none =>
        refine exists_countable_compact_propertyPq_cover_of_stratum hq1 hbdd hΩ hsm
          (S := Set.univ) (subset_univ _) isClosed_univ fun x hx ↦ ?_
        obtain ⟨U, F, hU_open, hxU, hFU, hF_emb, hUF, hlt⟩ :=
          complex_exists_local_submanifold_finrank_inter_lt_zero hM_emb h𝒟_closed hx
        exact ⟨2 * n - 1, U, F, hU_open, hxU, hFU, hF_emb, inter_subset_right.trans hUF,
          fun y hyF ↦ hlt y (hFU hyF)⟩
      | some α =>
        refine exists_countable_compact_propertyPq_cover_of_stratum hq1 hbdd hΩ hsm
          (S := complexSupportLevel (q := q) V 𝒟 α.1) sdiff_subset
          (isClosed_complexSupportLevel h𝒟_closed α.1) fun x hx ↦ ?_
        obtain ⟨d, U, F, hU_open, hxU, hFU, hF_emb, hSUF, hlt⟩ :=
          complex_exists_local_submanifold_finrank_inter_lt hM_emb h𝒟_closed hx
        exact ⟨d, U, F, hU_open, hxU, hFU, hF_emb, hSUF, fun y hyF ↦ hlt y (hFU hyF)⟩
    choose I hI_count K hK_props hK_cov using hstratum
    let Idx : Type := (Σ j : Set.range ι_A, I j) ⊕ Unit
    have : Countable Idx := inferInstance
    let piece : Idx → Set V := fun idx ↦ match idx with
      | Sum.inl ⟨j, i⟩ => K j i
      | Sum.inr () => leviQCoreSupport q Ω
    have hpiece_comp : ∀ idx : Idx, IsCompact (piece idx) := fun idx ↦ match idx with
      | Sum.inl ⟨j, i⟩ => (hK_props j i).1
      | Sum.inr () => isCompact_leviQCoreSupport hbdd hΩ hsm
    have hpiece_fr : ∀ idx : Idx, piece idx ⊆ frontier Ω := fun idx ↦ match idx with
      | Sum.inl ⟨j, i⟩ => (hK_props j i).2.1
      | Sum.inr () => leviQCoreSupport_subset_frontier q Ω
    have hpiece_Pq : ∀ idx : Idx, Complex.HasPropertyPq q (piece idx) := fun idx ↦ match idx with
      | Sum.inl ⟨j, i⟩ => (hK_props j i).2.2
      | Sum.inr () => hcore_Pq
    obtain ⟨ι_all, hι_all⟩ := Countable.exists_injective_nat Idx
    let Xseq : ℕ → Set V := fun k ↦
      if hk : ∃ idx : Idx, ι_all idx = k then piece hk.choose else ∅
    have hXseq_comp : ∀ k : ℕ, IsCompact (Xseq k) := fun k ↦ by
      dsimp only [Xseq]; split_ifs with hk
      · exact hpiece_comp hk.choose
      · exact isCompact_empty
    have hXseq_Pq : ∀ k : ℕ, Complex.HasPropertyPq q (Xseq k) := fun k ↦ by
      dsimp only [Xseq]; split_ifs with hk
      · exact hpiece_Pq hk.choose
      · exact Complex.hasPropertyPq_empty q
    have hfr_eq : frontier Ω = ⋃ k : ℕ, Xseq k := by
      refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun k ↦ ?_)
      · let x : M := ⟨z, hz⟩
        have hx_univ : x ∈ (Set.univ : Set M) := mem_univ x
        rw [complex_univ_eq_union_supportDiff_union_support_grassmannianQCore (q := q)
          h𝒟_closed] at hx_univ
        have hmem_idx : ∃ idx : Idx, z ∈ piece idx := by
          rcases hx_univ with (hx0 | hxA) | hxCore
          · let j₀ := e_A none
            have hj₀ : Z_idx j₀ = Set.univ \ complexSupportLevel (q := q) V 𝒟 0 := by
              simp [Z_idx, j₀]
            have hz_cov : z ∈ ⋃ i : I j₀, K j₀ i :=
              hK_cov j₀ (hj₀.symm ▸ ⟨x, hx0, rfl⟩)
            obtain ⟨i, hzi⟩ := mem_iUnion.mp hz_cov
            exact ⟨Sum.inl ⟨j₀, i⟩, hzi⟩
          · rw [mem_iUnion₂] at hxA
            obtain ⟨α, hαA, hxα⟩ := hxA
            let jα := e_A (some ⟨α, hαA⟩)
            have hjα : Z_idx jα =
                complexSupportLevel (q := q) V 𝒟 α \
                  complexSupportLevel (q := q) V 𝒟 (α + 1) := by
              simp [Z_idx, jα]
            have hz_cov : z ∈ ⋃ i : I jα, K jα i :=
              hK_cov jα (hjα.symm ▸ ⟨x, hxα, rfl⟩)
            obtain ⟨i, hzi⟩ := mem_iUnion.mp hz_cov
            exact ⟨Sum.inl ⟨jα, i⟩, hzi⟩
          · exact ⟨Sum.inr (), ⟨x, (leviQCore_def q Ω).symm ▸ hxCore, rfl⟩⟩
        obtain ⟨idx, hz_idx⟩ := hmem_idx
        refine mem_iUnion.mpr ⟨ι_all idx, ?_⟩
        have hk : ∃ idx' : Idx, ι_all idx' = ι_all idx := ⟨idx, rfl⟩
        have hchoose : hk.choose = idx := hι_all hk.choose_spec
        dsimp only [Xseq]
        rw [dite_eq_left hk, hchoose]
        exact hz_idx
      · dsimp only [Xseq]; split_ifs with hk
        · exact hpiece_fr hk.choose
        · exact empty_subset _
    exact hasPropertyPq_of_countable_iUnion hq1 hfr_comp hXseq_comp hXseq_Pq hfr_eq

/-- Compactness of the $\overline{\partial}$-Neumann operator $N_q$ (`1 ≤ q ≤ n`) when the support
of the Levi $q$-core satisfies Property ($P_q$). -/
theorem isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_leviQCoreSupport
    {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hPq : Complex.HasPropertyPq q (leviQCoreSupport q Ω)) :
    IsCompactOperator ⇑(Complex.dbarNeumannOperator Ω q) :=
  Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier hq1 hqn hbdd hΩ hsm
    ((hasPropertyPq_leviQCoreSupport_iff_frontier hbdd hΩ hsm).mp hPq)

/-- **Theorem 1.2** (`q_core.tex`; Treuer 2023, Theorem 1.1): for any
bounded pseudoconvex domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` with $C^\infty$ boundary, the support of
the Levi core satisfies Property ($P$) (`Property (P_1)`) if and only if `frontier Ω` satisfies
Property ($P$). -/
theorem hasPropertyPq_one_leviCoreSupport_iff_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    Complex.HasPropertyPq 1 (leviCoreSupport Ω) ↔
      Complex.HasPropertyPq 1 (frontier Ω) := by
  rw [← leviQCoreSupport_one_eq_leviCoreSupport]
  exact hasPropertyPq_leviQCoreSupport_iff_frontier hbdd hΩ hsm

/-- Corollary of Theorem 1.2 (`q_core.tex`, `L120`): if Property ($P$) holds on `leviCoreSupport Ω`,
then the $\overline{\partial}$-Neumann operator $N_q$ is compact for every `1 ≤ q ≤ n` (in
particular for $N_1$). -/
theorem isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_one_leviCoreSupport
    {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hP : Complex.HasPropertyPq 1 (leviCoreSupport Ω)) :
    IsCompactOperator ⇑(Complex.dbarNeumannOperator Ω q) :=
  Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_le_frontier le_rfl hq1 hqn hbdd
    hΩ hsm ((hasPropertyPq_one_leviCoreSupport_iff_frontier hbdd hΩ hsm).mp hP)

end MainTheorems

/-! ### 3. Corollary 3.3 and Concrete Non-Vacuity Witnesses -/

section CountableRegularityCorollary

/-- Every domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` with $C^\infty$ boundary canonically induces a
`C^∞` manifold structure on `↥(frontier Ω)` modeled on `Fin (2 * n - 1) → ℝ` for which
`Subtype.val : ↥(frontier Ω) → EuclideanSpace ℂ (Fin n)` is a smooth embedding. -/
theorem exists_smoothEmbedding_frontier_of_hasSmoothBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    ∃ C : ChartedSpace (Fin (2 * n - 1) → ℝ) ↥(frontier Ω),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (2 * n - 1) → ℝ) ∞ ↥(frontier Ω) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (2 * n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
        (Subtype.val : ↥(frontier Ω) → EuclideanSpace ℂ (Fin n)) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin n)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin n))
  exact (isEmbeddedSubmanifold_frontier_of_hasSmoothBoundary
    hsm).exists_inducedManifold_smoothEmbedding

/-- **Corollary 3.3 (Property ($P_q$) part, standard Lean axioms)** (`q_core.tex`, `L291–293`):
if `Ω ⊆ EuclideanSpace ℂ (Fin n)` is a bounded pseudoconvex domain with $C^\infty$ boundary `M` and
`M` is countably $q$-regular in the sense of Definition 3.1 with respect to the $(1,0)$-lift of the
Levi null distribution, then `frontier Ω` satisfies Property ($P_q$). -/
theorem hasPropertyPq_frontier_of_isCountablyQRegular_leviNullDist {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    [ChartedSpace (Fin (2 * n - 1) → ℝ) ↥(frontier Ω)]
    [IsManifold 𝓘(ℝ, Fin (2 * n - 1) → ℝ) ∞ ↥(frontier Ω)]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (2 * n - 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (Subtype.val : ↥(frontier Ω) → EuclideanSpace ℂ (Fin n)))
    (hreg : IsCountablyQRegular 𝓘(ℝ, Fin (2 * n - 1) → ℝ) q
      (liftCRDistribution (2 * n - 1) (leviNullDist Ω))) :
    Complex.HasPropertyPq q (frontier Ω) := by
  have htan : ∀ y : ↥(frontier Ω),
      leviNullDist Ω y ≤ complexSubmanifoldTangentSubspace (EuclideanSpace ℂ (Fin n)) Set.univ y :=
    fun y ↦ (leviNullDist_le_complexTangentHypertangent Ω y).trans_eq
      (complexTangentHypertangent_eq_complexSubmanifoldTangentSubspace hsm y)
  have hemp : leviQCore q Ω = ∅ := by
    rw [leviQCore_def]
    exact (isCountablyQRegular_liftCRDistribution_iff_complexQCore_eq_empty hemb
      (isClosed_totalSpace_leviNullDist hΩ hsm) htan).mp hreg
  have hsupp_emp : leviQCoreSupport q Ω = ∅ := leviQCoreSupport_eq_empty_iff.mpr hemp
  refine (hasPropertyPq_leviQCoreSupport_iff_frontier hbdd hΩ hsm).mp ?_
  rw [hsupp_emp]
  exact Complex.hasPropertyPq_empty q

/-- **Corollary 3.3** (`q_core.tex`, `L291–293`; cf. Zaitsev 2024, Proposition 1.17): let
`Ω ⊆ EuclideanSpace ℂ (Fin n)` be a smooth bounded pseudoconvex domain (`1 ≤ q ≤ n`) whose
boundary `M = ↥(frontier Ω)` is countably $q$-regular in the sense of Definition 3.1 with respect
to the Levi null distribution. Then `frontier Ω` satisfies Property ($P_q$) and the
$\overline{\partial}$-Neumann operator $N_q$ is compact. -/
theorem hasPropertyPq_and_isCompactOperator_of_isCountablyQRegular_leviNullDist
    {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    [ChartedSpace (Fin (2 * n - 1) → ℝ) ↥(frontier Ω)]
    [IsManifold 𝓘(ℝ, Fin (2 * n - 1) → ℝ) ∞ ↥(frontier Ω)]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (2 * n - 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (Subtype.val : ↥(frontier Ω) → EuclideanSpace ℂ (Fin n)))
    (hreg : IsCountablyQRegular 𝓘(ℝ, Fin (2 * n - 1) → ℝ) q
      (liftCRDistribution (2 * n - 1) (leviNullDist Ω))) :
    Complex.HasPropertyPq q (frontier Ω) ∧
      IsCompactOperator ⇑(Complex.dbarNeumannOperator Ω q) := by
  have hPq := hasPropertyPq_frontier_of_isCountablyQRegular_leviNullDist hbdd hΩ hsm hemb hreg
  exact ⟨hPq,
    Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier hq1 hqn hbdd hΩ hsm
      hPq⟩

/-- **Joint non-vacuity and non-degeneracy witness** on the open unit ball in `ℂ²`: for every
`1 ≤ q ≤ 2`, `Ω = Metric.ball 0 1 ⊆ EuclideanSpace ℂ (Fin 2)` is bounded, pseudoconvex, and
$C^\infty$-smooth with nonempty boundary, has empty Levi $q$-core support and empty Levi core
support, admits an induced $3$-dimensional smooth manifold structure on `frontier Ω` that is
countably $q$-regular with respect to the Levi null distribution, satisfies Property ($P_q$) on
`frontier Ω`, and has a nonzero $\overline{\partial}$-Neumann operator $N_q$. -/
theorem unitBall_fin_two_leviQCore_and_countableRegularity_witness {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    Bornology.IsBounded Ω ∧ Complex.IsPseudoconvex Ω ∧
      EuclideanGeometry.HasSmoothBoundary ∞ Ω ∧ (frontier Ω).Nonempty ∧
      leviQCoreSupport q Ω = ∅ ∧ leviCoreSupport Ω = ∅ ∧
      (∃ C : ChartedSpace (Fin 3 → ℝ) ↥(frontier Ω),
        let _ := C
        IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ ↥(frontier Ω) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
          (Subtype.val : ↥(frontier Ω) → EuclideanSpace ℂ (Fin 2)) ∧
        IsCountablyQRegular 𝓘(ℝ, Fin 3 → ℝ) q (liftCRDistribution 3 (leviNullDist Ω))) ∧
      Complex.HasPropertyPq q (frontier Ω) ∧
      Complex.dbarNeumannOperator Ω q ≠ 0 := by
  intro Ω
  obtain ⟨hbdd, hpc, hsm, _, _, hne⟩ :=
    Complex.exists_ball_joint_dbarNeumannCompactness_hypotheses hq1 hq2
      (0 : EuclideanSpace ℂ (Fin 2)) zero_lt_one
  have hfr_ne : (frontier Ω).Nonempty := by
    rw [show frontier Ω = Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 from
      frontier_ball 0 one_ne_zero]
    refine ⟨EuclideanSpace.single 0 (1 : ℂ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  have hqcore_emp : leviQCore q Ω = ∅ := leviQCore_ball_eq_empty hq1 0 zero_lt_one
  have hqsupp_emp : leviQCoreSupport q Ω = ∅ := leviQCoreSupport_eq_empty_iff.mpr hqcore_emp
  have hcsupp_emp : leviCoreSupport Ω = ∅ := by
    rw [← leviQCoreSupport_one_eq_leviCoreSupport, leviQCoreSupport_eq_empty_iff]
    exact leviQCore_ball_eq_empty le_rfl 0 zero_lt_one
  obtain ⟨C, hman, hemb⟩ := exists_smoothEmbedding_frontier_of_hasSmoothBoundary hsm
  let : ChartedSpace (Fin 3 → ℝ) ↥(frontier Ω) := C
  have : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ ↥(frontier Ω) := hman
  have htan : ∀ y : ↥(frontier Ω),
      leviNullDist Ω y ≤ complexSubmanifoldTangentSubspace (EuclideanSpace ℂ (Fin 2)) Set.univ y :=
    fun y ↦ (leviNullDist_le_complexTangentHypertangent Ω y).trans_eq
      (complexTangentHypertangent_eq_complexSubmanifoldTangentSubspace hsm y)
  have hreg : IsCountablyQRegular 𝓘(ℝ, Fin 3 → ℝ) q (liftCRDistribution 3 (leviNullDist Ω)) :=
    (isCountablyQRegular_liftCRDistribution_iff_complexQCore_eq_empty hemb
      (isClosed_totalSpace_leviNullDist hpc hsm) htan).mpr (leviQCore_def q Ω ▸ hqcore_emp)
  have hPq : Complex.HasPropertyPq q (frontier Ω) :=
    hasPropertyPq_frontier_of_isCountablyQRegular_leviNullDist (n := 2) hbdd hpc hsm hemb hreg
  exact ⟨hbdd, hpc, hsm, hfr_ne, hqsupp_emp, hcsupp_emp, ⟨C, hman, hemb, hreg⟩, hPq, hne⟩

end CountableRegularityCorollary

end Papers.arxiv_2505_17693
