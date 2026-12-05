module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.ZigZagGraph

/-!
# Classification of Maximal Zig-Zag Trails (Crowns and M-, N-, W-Fences)

Definitions, mutual exclusivity, and exhaustive classification of maximal zig-zag trails into
crowns, `M`-fences, `N`-fences, and `W`-fences (`arXiv:2505.11947v1`).

## Main declarations

- `IsCrown`, `IsFence`, `IsNFence`, `IsMFence`, `IsWFence`, `degree_eq_two_of_isCrown`,
  `degrees_of_isMFence`, `degrees_of_isWFence`,
  `IsRootedBinaryPhylogeneticNetwork.disjoint_trail_types`,
  `IsRootedBinaryPhylogeneticNetwork.crown_or_mFence_or_nFence_or_wFence`,
  `IsRootedBinaryPhylogeneticNetwork.mFence_or_nFence_or_wFence_of_isFence`

## Source correspondence

- `takatora-counting.tex`: Section 2.2 (lines 285–290).
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

/-! ### 2. Four Types of Maximal Zig-Zag Trails (`Crown`, `M`-, `N`-, `W`-Fences) -/

section TrailTypes
variable {V : Type*} [Fintype V]

/-- A maximal zig-zag trail `Z` of `N` is a crown if `|E(Z)|` is even, `4 ≤ |E(Z)|`, and `Z`
admits a cyclic vertex-alternating trail representation `v₀ < v₁ > v₂ < ... > v_m = v₀`. -/
@[expose] def IsCrown (N : Digraph V) (Z : Subdigraph N) : Prop :=
  IsMaximalZigZagTrail N Z ∧ Even Z.edgeCount ∧ 4 ≤ Z.edgeCount ∧
    ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
      v ⟨Z.edgeCount, Nat.lt_succ_self _⟩ = v ⟨0, Nat.zero_lt_succ _⟩ ∧
      (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
        (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩)) ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
        (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))
lemma isCrown_def (N : Digraph V) (Z : Subdigraph N) : IsCrown N Z =
    (IsMaximalZigZagTrail N Z ∧ Even Z.edgeCount ∧ 4 ≤ Z.edgeCount ∧
      ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
        v ⟨Z.edgeCount, Nat.lt_succ_self _⟩ = v ⟨0, Nat.zero_lt_succ _⟩ ∧
        (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
          (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩)) ∧
        (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
          (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))) := by rfl

/-- A fence is a maximal zig-zag trail that is not a crown. -/
@[expose] def IsFence (N : Digraph V) (Z : Subdigraph N) : Prop :=
  IsMaximalZigZagTrail N Z ∧ ¬ IsCrown N Z
lemma isFence_def (N : Digraph V) (Z : Subdigraph N) :
    IsFence N Z = (IsMaximalZigZagTrail N Z ∧ ¬ IsCrown N Z) := by rfl
theorem isFence_iff {N : Digraph V} {Z : Subdigraph N} :
    IsFence N Z ↔ IsMaximalZigZagTrail N Z ∧ ¬ IsCrown N Z := .rfl
/-- Every maximal zig-zag trail contains at least one arc. -/
theorem IsMaximalZigZagTrail.one_le_edgeCount {N : Digraph V} {Z : Subdigraph N}
    (hZ : IsMaximalZigZagTrail N Z) : 1 ≤ Z.edgeCount := hZ.prop.2.1
/-- Every fence contains at least one arc. -/
theorem IsFence.one_le_edgeCount {N : Digraph V} {Z : Subdigraph N}
    (hF : IsFence N Z) : 1 ≤ Z.edgeCount := hF.1.one_le_edgeCount

/-- An `N`-fence is a fence of odd size `m ≥ 1` of the form `v₀ > v₁ < v₂ > ... > v_m`. -/
@[expose] def IsNFence (N : Digraph V) (Z : Subdigraph N) : Prop :=
  IsFence N Z ∧ Odd Z.edgeCount ∧ 1 ≤ Z.edgeCount ∧
    ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
      (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
        (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩)) ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
        (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))
lemma isNFence_def (N : Digraph V) (Z : Subdigraph N) : IsNFence N Z =
    (IsFence N Z ∧ Odd Z.edgeCount ∧ 1 ≤ Z.edgeCount ∧
      ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
        (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
          (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩)) ∧
        (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
          (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))) := by rfl

/-- An `M`-fence is a fence of even size `m ≥ 2` of the form `v₀ < v₁ > v₂ < ... > v_m`. -/
@[expose] def IsMFence (N : Digraph V) (Z : Subdigraph N) : Prop :=
  IsFence N Z ∧ Even Z.edgeCount ∧ 2 ≤ Z.edgeCount ∧
    ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
      (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
        (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩)) ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
        (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))
lemma isMFence_def (N : Digraph V) (Z : Subdigraph N) : IsMFence N Z =
    (IsFence N Z ∧ Even Z.edgeCount ∧ 2 ≤ Z.edgeCount ∧
      ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
        (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
          (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩)) ∧
        (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
          (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))) := by rfl

/-- A `W`-fence is a fence of even size `m ≥ 2` of the form `v₀ > v₁ < v₂ > ... < v_m`. -/
@[expose] def IsWFence (N : Digraph V) (Z : Subdigraph N) : Prop :=
  IsFence N Z ∧ Even Z.edgeCount ∧ 2 ≤ Z.edgeCount ∧
    ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
      (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
        (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩)) ∧
      (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
        (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))
lemma isWFence_def (N : Digraph V) (Z : Subdigraph N) : IsWFence N Z =
    (IsFence N Z ∧ Even Z.edgeCount ∧ 2 ≤ Z.edgeCount ∧
      ∃ (e : Fin Z.edgeCount ≃ Z.edgeSet) (v : Fin (Z.edgeCount + 1) → V),
        (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) →
          (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩)) ∧
        (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
          (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))) := by rfl

private def buildVertsTF {W : Type*} {m : ℕ} (hm : 1 ≤ m) (e : Fin m → W × W)
    (i : Fin (m + 1)) : W :=
  if hi : i.1 < m then if Even i.1 then (e ⟨i.1, hi⟩).2 else (e ⟨i.1, hi⟩).1
  else if Even m then (e ⟨m - 1, by omega⟩).2 else (e ⟨m - 1, by omega⟩).1

private lemma buildVertsTF_spec {W : Type*} {m : ℕ} (hm : 1 ≤ m) {e : Fin m → W × W}
    (ht : ∀ k, (hk : 2 * k + 1 < m) → (e ⟨2 * k, by omega⟩).1 = (e ⟨2 * k + 1, hk⟩).1)
    (hh : ∀ k, (hk : 2 * k + 2 < m) → (e ⟨2 * k + 1, by omega⟩).2 = (e ⟨2 * k + 2, hk⟩).2) :
    (∀ k, (hk : 2 * k < m) →
      e ⟨2 * k, hk⟩ = (buildVertsTF hm e ⟨2 * k + 1, by omega⟩,
        buildVertsTF hm e ⟨2 * k, by omega⟩)) ∧
    (∀ k, (hk : 2 * k + 1 < m) →
      e ⟨2 * k + 1, hk⟩ = (buildVertsTF hm e ⟨2 * k + 1, by omega⟩,
        buildVertsTF hm e ⟨2 * k + 2, by omega⟩)) := by
  have hev : ∀ k, Even (2 * k) := fun k ↦ ⟨k, by omega⟩
  have hnev : ∀ k, ¬ Even (2 * k + 1) := fun k ⟨r, hr⟩ ↦ by omega
  refine ⟨fun k hk ↦ Prod.ext ?_ ?_, fun k hk ↦ Prod.ext ?_ ?_⟩
  · dsimp [buildVertsTF]; split_ifs with h1 h2 h3
    · exact (hnev k h2).elim
    · exact ht k h1
    · obtain ⟨r, hr⟩ := h3; omega
    · exact congrArg (fun j ↦ (e j).1) (Fin.ext (by dsimp; omega))
  · dsimp [buildVertsTF]; simp [hk, hev k]
  · dsimp [buildVertsTF]; simp [hk, hnev k]
  · dsimp [buildVertsTF]; split_ifs with h1 h2 h3
    · exact hh k h1
    · exact (h2 ⟨k + 1, by omega⟩).elim
    · exact congrArg (fun j ↦ (e j).2) (Fin.ext (by dsimp; omega))
    · exact (h3 ⟨k + 1, by omega⟩).elim

private def buildVertsHF {W : Type*} {m : ℕ} (hm : 1 ≤ m) (e : Fin m → W × W) :
    Fin (m + 1) → W := buildVertsTF hm (Prod.swap ∘ e)

private lemma buildVertsHF_spec {W : Type*} {m : ℕ} (hm : 1 ≤ m) {e : Fin m → W × W}
    (hh : ∀ k, (hk : 2 * k + 1 < m) → (e ⟨2 * k, by omega⟩).2 = (e ⟨2 * k + 1, hk⟩).2)
    (ht : ∀ k, (hk : 2 * k + 2 < m) → (e ⟨2 * k + 1, by omega⟩).1 = (e ⟨2 * k + 2, hk⟩).1) :
    (∀ k, (hk : 2 * k < m) →
      e ⟨2 * k, hk⟩ = (buildVertsHF hm e ⟨2 * k, by omega⟩,
        buildVertsHF hm e ⟨2 * k + 1, by omega⟩)) ∧
    (∀ k, (hk : 2 * k + 1 < m) →
      e ⟨2 * k + 1, hk⟩ = (buildVertsHF hm e ⟨2 * k + 2, by omega⟩,
        buildVertsHF hm e ⟨2 * k + 1, by omega⟩)) := by
  have hs := buildVertsTF_spec hm (e := Prod.swap ∘ e) hh ht
  exact ⟨fun k hk ↦ Prod.swap_inj.mp (hs.1 k hk), fun k hk ↦ Prod.swap_inj.mp (hs.2 k hk)⟩

namespace IsRootedBinaryPhylogeneticNetwork
variable {N : Digraph V}

private lemma alt_step (hN : IsRootedBinaryPhylogeneticNetwork N) {a₀ a₁ a₂ : N.arcSet}
    (h₀₁ : AreZigZagAdj a₀.1 a₁.1) (h₁₂ : AreZigZagAdj a₁.1 a₂.1) (hne : a₀ ≠ a₂) :
    (a₀.1.1 = a₁.1.1 ↔ a₁.1.2 = a₂.1.2) ∧ (a₀.1.2 = a₁.1.2 ↔ a₁.1.1 = a₂.1.1) := by
  have hnt : ¬ (a₀.1.1 = a₁.1.1 ∧ a₁.1.1 = a₂.1.1) := fun ⟨h1, h2⟩ ↦
    hne (hN.subsingleton_tailMate a₁ ⟨Subtype.coe_ne_coe.mp h₀₁.1, h1⟩
      ⟨Subtype.coe_ne_coe.mp h₁₂.symm.1, h2.symm⟩)
  have hnh : ¬ (a₀.1.2 = a₁.1.2 ∧ a₁.1.2 = a₂.1.2) := fun ⟨h1, h2⟩ ↦
    hne (hN.subsingleton_headMate a₁ ⟨Subtype.coe_ne_coe.mp h₀₁.1, h1⟩
      ⟨Subtype.coe_ne_coe.mp h₁₂.symm.1, h2.symm⟩)
  have nb₀ := h₀₁.not_both_eq; have nb₁ := h₁₂.not_both_eq
  rcases h₀₁.2 with ht₀ | hh₀ <;> rcases h₁₂.2 with ht₁ | hh₁ <;> tauto

private lemma alt_chain_even (hN : IsRootedBinaryPhylogeneticNetwork N) {m : ℕ} (hm : 1 ≤ m)
    {a : Fin m → N.arcSet} (hinj : Injective a)
    (hchain : ∀ i : ℕ, (hi : i + 1 < m) →
      AreZigZagAdj (a ⟨i, Nat.lt_of_succ_lt hi⟩).1 (a ⟨i + 1, hi⟩).1) :
    (∀ (hi1 : 1 < m), (a ⟨0, hm⟩).1.1 = (a ⟨1, hi1⟩).1.1 →
      ∀ j : ℕ, (hj : j + 1 < m) →
        (Even j → (a ⟨j, Nat.lt_of_succ_lt hj⟩).1.1 = (a ⟨j + 1, hj⟩).1.1) ∧
        (Odd j → (a ⟨j, Nat.lt_of_succ_lt hj⟩).1.2 = (a ⟨j + 1, hj⟩).1.2)) ∧
    (∀ (hi1 : 1 < m), (a ⟨0, hm⟩).1.2 = (a ⟨1, hi1⟩).1.2 →
      ∀ j : ℕ, (hj : j + 1 < m) →
        (Even j → (a ⟨j, Nat.lt_of_succ_lt hj⟩).1.2 = (a ⟨j + 1, hj⟩).1.2) ∧
        (Odd j → (a ⟨j, Nat.lt_of_succ_lt hj⟩).1.1 = (a ⟨j + 1, hj⟩).1.1)) := by
  have hne2 : ∀ j : ℕ, (hj : j + 2 < m) → a ⟨j, by omega⟩ ≠ a ⟨j + 2, hj⟩ :=
    fun j hj h ↦ by have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
  refine ⟨fun hi1 h0 j ↦ ?_, fun hi1 h0 j ↦ ?_⟩
  · induction j with
    | zero => exact fun _ ↦ ⟨fun _ ↦ h0, fun ho ↦ (Nat.not_odd_zero ho).elim⟩
    | succ j ih =>
      intro hj; obtain ⟨ihe, iho⟩ := ih (by omega)
      have hs := hN.alt_step (hchain j (by omega)) (hchain (j + 1) hj) (hne2 j hj)
      rcases Nat.even_or_odd j with he | ho
      · exact ⟨fun he1 ↦ (Nat.even_add_one.mp he1 he).elim, fun _ ↦ hs.1.mp (ihe he)⟩
      · exact ⟨fun _ ↦ hs.2.mp (iho ho), fun ⟨k, hk⟩ ↦ by obtain ⟨r, hr⟩ := ho; omega⟩
  · induction j with
    | zero => exact fun _ ↦ ⟨fun _ ↦ h0, fun ho ↦ (Nat.not_odd_zero ho).elim⟩
    | succ j ih =>
      intro hj; obtain ⟨ihe, iho⟩ := ih (by omega)
      have hs := hN.alt_step (hchain j (by omega)) (hchain (j + 1) hj) (hne2 j hj)
      rcases Nat.even_or_odd j with he | ho
      · exact ⟨fun he1 ↦ (Nat.even_add_one.mp he1 he).elim, fun _ ↦ hs.2.mp (ihe he)⟩
      · exact ⟨fun _ ↦ hs.1.mp (iho ho), fun ⟨k, hk⟩ ↦ by obtain ⟨r, hr⟩ := ho; omega⟩

/-- Every arc of a crown has tail out-degree `2`, head in-degree `2`, and `zigZagGraph`-degree
`2`. -/
theorem degree_eq_two_of_isCrown (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hC : IsCrown N Z) {a : N.arcSet} (ha : a.1 ∈ Z.edgeSet) :
    N.outDegree a.1.1 = 2 ∧ N.inDegree a.1.2 = 2 ∧ (zigZagGraph N).degree a = 2 := by
  obtain ⟨-, ⟨r, hr⟩, hm4, e, v, hclose, he0, he1⟩ := hC
  obtain ⟨i, hi⟩ := e.surjective ⟨a.1, ha⟩
  have hai : a.1 = (e i).1 := (congrArg Subtype.val hi).symm
  have hmem : ∀ j : Fin Z.edgeCount, (e j).1 ∈ N.arcSet := fun j ↦ Z.edgeSet_subset_arcSet (e j).2
  have hne : ∀ j₁ j₂ : Fin Z.edgeCount, j₁.1 ≠ j₂.1 → (e j₁).1 ≠ (e j₂).1 :=
    fun j₁ j₂ h heq ↦ h (congrArg Fin.val (e.injective (Subtype.ext heq)))
  have mk : ∀ (j₁ j₂ : Fin Z.edgeCount), j₁.1 ≠ i.1 → j₂.1 ≠ i.1 →
      (e j₁).1.1 = a.1.1 → (e j₂).1.2 = a.1.2 →
      N.outDegree a.1.1 = 2 ∧ N.inDegree a.1.2 = 2 ∧ (zigZagGraph N).degree a = 2 :=
    fun j₁ j₂ hj₁ hj₂ ht hh ↦
      have hout : N.outDegree a.1.1 = 2 := (hN.exists_tailMate_iff a).mp
        ⟨⟨(e j₁).1, hmem j₁⟩, fun h ↦ hne j₁ i hj₁ (hai ▸ congrArg Subtype.val h), ht⟩
      have hin : N.inDegree a.1.2 = 2 := (hN.exists_headMate_iff a).mp
        ⟨⟨(e j₂).1, hmem j₂⟩, fun h ↦ hne j₂ i hj₂ (hai ▸ congrArg Subtype.val h), hh⟩
      ⟨hout, hin, by rw [hN.degree_zigZagGraph, hout, hin]⟩
  rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
    let j₁ : Fin Z.edgeCount := ⟨2 * k + 1, by omega⟩
    let j₂ : Fin Z.edgeCount :=
      ⟨if k = 0 then Z.edgeCount - 1 else 2 * k - 1, by split_ifs <;> omega⟩
    have ht : (e j₁).1.1 = a.1.1 := by rw [hai, hi_eq, he0 k (by omega), he1 k (by omega)]
    have hh : (e j₂).1.2 = a.1.2 := by
      rw [hai, hi_eq, he0 k (by omega)]; dsimp [j₂]; split_ifs with hk0
      · have hl := he1 (r - 1) (by omega)
        rw [show (⟨2 * (r - 1) + 1, _⟩ : Fin Z.edgeCount) = ⟨Z.edgeCount - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hl
        rw [hl]; dsimp
        exact (congrArg v (Fin.ext (by dsimp; omega) :
          (⟨2 * (r - 1) + 2, _⟩ : Fin (Z.edgeCount + 1)) = ⟨Z.edgeCount, _⟩)).trans
          (hclose.trans (congrArg v (Fin.ext (by dsimp; omega))))
      · have hp := he1 (k - 1) (by omega)
        rw [show (⟨2 * (k - 1) + 1, _⟩ : Fin Z.edgeCount) = ⟨2 * k - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hp
        rw [hp]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
    exact mk j₁ j₂ (by dsimp [j₁]; omega) (by dsimp [j₂]; split_ifs <;> omega) ht hh
  · have hi_eq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
    let j₁ : Fin Z.edgeCount := ⟨2 * k, by omega⟩
    let j₂ : Fin Z.edgeCount :=
      ⟨if 2 * k + 2 < Z.edgeCount then 2 * k + 2 else 0, by split_ifs <;> omega⟩
    have ht : (e j₁).1.1 = a.1.1 := by rw [hai, hi_eq, he1 k (by omega), he0 k (by omega)]
    have hh : (e j₂).1.2 = a.1.2 := by
      rw [hai, hi_eq, he1 k (by omega)]; dsimp [j₂]; split_ifs with hlt
      · have hn := he0 (k + 1) (by omega)
        rw [show (⟨2 * (k + 1), _⟩ : Fin Z.edgeCount) = ⟨2 * k + 2, hlt⟩ from
          Fin.ext (by dsimp; omega)] at hn
        rw [hn]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
      · rw [he0 0 (by omega)]; dsimp
        exact hclose.symm.trans (congrArg v (Fin.ext (by dsimp; omega)))
    exact mk j₁ j₂ (by dsimp [j₁]; omega) (by dsimp [j₂]; split_ifs <;> omega) ht hh

/-- Every arc of an `M`-fence has tail out-degree `2` in `N`. -/
theorem degrees_of_isMFence (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hM : IsMFence N Z) : ∀ a : N.arcSet, a.1 ∈ Z.edgeSet → N.outDegree a.1.1 = 2 := by
  obtain ⟨-, ⟨r, hr⟩, hm2, e, v, he0, he1⟩ := hM
  intro a ha; obtain ⟨i, hi⟩ := e.surjective ⟨a.1, ha⟩
  have hai : a.1 = (e i).1 := (congrArg Subtype.val hi).symm
  rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
    let j : Fin Z.edgeCount := ⟨2 * k + 1, by omega⟩
    have ht : (e j).1.1 = a.1.1 := by rw [hai, hi_eq, he0 k (by omega), he1 k (by omega)]
    exact (hN.exists_tailMate_iff a).mp ⟨⟨(e j).1, Z.edgeSet_subset_arcSet (e j).2⟩,
      fun h ↦ by
        have hv := congrArg Fin.val (e.injective (Subtype.ext (hai ▸ congrArg Subtype.val h)))
        dsimp [j] at hv; omega, ht⟩
  · have hi_eq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
    let j : Fin Z.edgeCount := ⟨2 * k, by omega⟩
    have ht : (e j).1.1 = a.1.1 := by rw [hai, hi_eq, he1 k (by omega), he0 k (by omega)]
    exact (hN.exists_tailMate_iff a).mp ⟨⟨(e j).1, Z.edgeSet_subset_arcSet (e j).2⟩,
      fun h ↦ by
        have hv := congrArg Fin.val (e.injective (Subtype.ext (hai ▸ congrArg Subtype.val h)))
        dsimp [j] at hv; omega, ht⟩

/-- Every arc of a `W`-fence has head in-degree `2` in `N`. -/
theorem degrees_of_isWFence (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hW : IsWFence N Z) : ∀ a : N.arcSet, a.1 ∈ Z.edgeSet → N.inDegree a.1.2 = 2 := by
  obtain ⟨-, ⟨r, hr⟩, hm2, e, v, he0, he1⟩ := hW
  intro a ha; obtain ⟨i, hi⟩ := e.surjective ⟨a.1, ha⟩
  have hai : a.1 = (e i).1 := (congrArg Subtype.val hi).symm
  rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
    let j : Fin Z.edgeCount := ⟨2 * k + 1, by omega⟩
    have hh : (e j).1.2 = a.1.2 := by rw [hai, hi_eq, he0 k (by omega), he1 k (by omega)]
    exact (hN.exists_headMate_iff a).mp ⟨⟨(e j).1, Z.edgeSet_subset_arcSet (e j).2⟩,
      fun h ↦ by
        have hv := congrArg Fin.val (e.injective (Subtype.ext (hai ▸ congrArg Subtype.val h)))
        dsimp [j] at hv; omega, hh⟩
  · have hi_eq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
    let j : Fin Z.edgeCount := ⟨2 * k, by omega⟩
    have hh : (e j).1.2 = a.1.2 := by rw [hai, hi_eq, he1 k (by omega), he0 k (by omega)]
    exact (hN.exists_headMate_iff a).mp ⟨⟨(e j).1, Z.edgeSet_subset_arcSet (e j).2⟩,
      fun h ↦ by
        have hv := congrArg Fin.val (e.injective (Subtype.ext (hai ▸ congrArg Subtype.val h)))
        dsimp [j] at hv; omega, hh⟩

lemma isCrown_of_cycle (hN : IsRootedBinaryPhylogeneticNetwork N)
    {c : (zigZagGraph N).ConnectedComponent} [Fintype c.supp] (hm3 : 3 ≤ Fintype.card c.supp)
    (a : Fin (Fintype.card c.supp) ≃ c.supp)
    (hadj : ∀ i j : Fin (Fintype.card c.supp), c.toSimpleGraph.Adj (a i) (a j) ↔
      (i.1 + 1) % Fintype.card c.supp = j.1 ∨ (j.1 + 1) % Fintype.card c.supp = i.1) :
    IsCrown N (edgeInduce N (Subtype.val '' c.supp)) := by
  set Z := edgeInduce N (Subtype.val '' c.supp)
  let m := Fintype.card c.supp; have hm_def : Fintype.card c.supp = m := rfl
  have hm3' : 3 ≤ m := hm3
  have hedge : Z.edgeSet = Subtype.val '' c.supp := edgeSet_edgeInduce_of_subset (supp_val_sub c)
  let himg := Equiv.Set.image Subtype.val c.supp Subtype.val_injective
  let eqvE : Subtype.val '' c.supp ≃ Z.edgeSet :=
    ⟨fun x ↦ ⟨x.1, hedge.symm ▸ x.2⟩, fun x ↦ ⟨x.1, hedge ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcount : Z.edgeCount = m := by
    let _ : Fintype Z.edgeSet := Fintype.ofEquiv (Fin m) ((a.trans himg).trans eqvE)
    rw [Z.edgeCount_eq_ncard, ← Set.fintypeCard_eq_ncard]
    simpa [m] using (Fintype.card_congr ((a.trans himg).trans eqvE)).symm
  let b : Fin m → N.arcSet := fun i ↦ (a i).1
  have hbinj : Injective b := Subtype.val_injective.comp a.injective
  have hb_adj : ∀ i : ℕ, (hi : i + 1 < m) →
      AreZigZagAdj (b ⟨i, Nat.lt_of_succ_lt hi⟩).1 (b ⟨i + 1, hi⟩).1 :=
    fun i hi ↦ (hadj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mpr (.inl (Nat.mod_eq_of_lt hi))
  have hb_close : AreZigZagAdj (b ⟨m - 1, by omega⟩).1 (b ⟨0, by omega⟩).1 :=
    (hadj ⟨m - 1, by omega⟩ ⟨0, by omega⟩).mpr
      (.inl (by change (m - 1 + 1) % m = 0; rw [show m - 1 + 1 = m by omega, Nat.mod_self]))
  have hb_m2 : AreZigZagAdj (b ⟨m - 2, by omega⟩).1 (b ⟨m - 1, by omega⟩).1 := by
    have h := hb_adj (m - 2) (by omega)
    rwa [show (⟨m - 2 + 1, _⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  have salt_m2 := hN.alt_step hb_m2 hb_close
    (fun h ↦ by have hv := congrArg Fin.val (hbinj h); dsimp at hv; omega)
  have salt_m1 := hN.alt_step hb_close (hb_adj 0 (by omega))
    (fun h ↦ by have hv := congrArg Fin.val (hbinj h); dsimp at hv; omega)
  have halt := hN.alt_chain_even (by omega) hbinj hb_adj
  have hev_m : Even m := by
    by_contra hodd; rw [Nat.not_even_iff_odd] at hodd; obtain ⟨r, hr⟩ := hodd
    have hem1 : Odd (m - 2) := ⟨r - 1, by omega⟩
    rcases (hb_adj 0 (by omega)).2 with ht0 | hh0
    · have hh := (halt.1 (by omega) ht0 (m - 2) (by omega)).2 hem1
      rw [show (⟨m - 2 + 1, _⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at hh
      exact hb_close.not_both_eq ⟨salt_m2.2.mp hh, salt_m1.2.mpr ht0⟩
    · have ht := (halt.2 (by omega) hh0 (m - 2) (by omega)).2 hem1
      rw [show (⟨m - 2 + 1, _⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at ht
      exact hb_close.not_both_eq ⟨salt_m1.1.mpr hh0, salt_m2.1.mp ht⟩
  have hm4 : 4 ≤ m := by obtain ⟨r, hr⟩ := hev_m; omega
  have hex_rot : ∃ a' : Fin m ≃ c.supp,
      (∀ i : ℕ, (hi : i + 1 < m) →
        AreZigZagAdj ((a' ⟨i, Nat.lt_of_succ_lt hi⟩).1).1 ((a' ⟨i + 1, hi⟩).1).1) ∧
      AreZigZagAdj ((a' ⟨m - 1, by omega⟩).1).1 ((a' ⟨0, by omega⟩).1).1 ∧
      ((a' ⟨0, by omega⟩).1).1.1 = ((a' ⟨1, by omega⟩).1).1.1 := by
    rcases (hb_adj 0 (by omega)).2 with ht0 | hh0
    · exact ⟨a, hb_adj, hb_close, ht0⟩
    · let rot : Fin m ≃ Fin m :=
        { toFun := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp; have hi_lt : i.1 < m := i.2
            by_cases h : i.1 + 1 = m
            · have hm0 : (i.1 + 1) % m = 0 := by rw [h, Nat.mod_self]
              rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have hm1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm1, show i.1 + 1 + m - 1 = i.1 + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hi_lt]
          right_inv := fun i ↦ Fin.ext <| by
            dsimp; have hi_lt : i.1 < m := i.2
            by_cases h : i.1 = 0
            · have hm0 : (i.1 + m - 1) % m = m - 1 := by
                rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hm0, show m - 1 + 1 = m by omega, Nat.mod_self, h]
            · have hm1 : (i.1 + m - 1) % m = i.1 - 1 := by
                rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hm1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi_lt] }
      refine ⟨rot.trans a, fun i hi ↦ ?_, ?_, ?_⟩
      · exact (hadj (rot ⟨i, _⟩) (rot ⟨i + 1, hi⟩)).mpr (.inl (by
          change ((i + 1) % m + 1) % m = (i + 1 + 1) % m
          rw [Nat.mod_eq_of_lt hi]))
      · exact (hadj (rot ⟨m - 1, _⟩) (rot ⟨0, _⟩)).mpr (.inl (by
          change ((m - 1 + 1) % m + 1) % m = (0 + 1) % m
          rw [show m - 1 + 1 = m by omega, Nat.mod_self]))
      · have h12 := (halt.2 (by omega) hh0 1 (by omega)).2 (by decide)
        dsimp [rot]
        rw [show (⟨(0 + 1) % m, _⟩ : Fin m) = ⟨1, by omega⟩ from
            Fin.ext (Nat.mod_eq_of_lt (by omega)),
          show (⟨(1 + 1) % m, _⟩ : Fin m) = ⟨2, by omega⟩ from
            Fin.ext (Nat.mod_eq_of_lt (by omega))]
        exact h12
  obtain ⟨a', ha'_adj, ha'_close, ha'_t0⟩ := hex_rot
  let b' : Fin m → N.arcSet := fun i ↦ (a' i).1
  have hb'inj : Injective b' := Subtype.val_injective.comp a'.injective
  have halt' := (hN.alt_chain_even (by omega) hb'inj ha'_adj).1 (by omega) ha'_t0
  have hspec := buildVertsTF_spec (m := m) (by omega) (e := fun i ↦ (b' i).1)
    (fun k hk ↦ (halt' (2 * k) hk).1 ⟨k, by omega⟩) (fun k hk ↦ (halt' (2 * k + 1) hk).2 ⟨k, rfl⟩)
  have ht_m2 := (halt' (m - 2) (by omega)).1 (by obtain ⟨r, hr⟩ := hev_m; exact ⟨r - 1, by omega⟩)
  rw [show (⟨m - 2 + 1, _⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at ht_m2
  have ha'_m2 : AreZigZagAdj (b' ⟨m - 2, by omega⟩).1 (b' ⟨m - 1, by omega⟩).1 := by
    have h := ha'_adj (m - 2) (by omega)
    rwa [show (⟨m - 2 + 1, _⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  have hclose_h : (b' ⟨m - 1, by omega⟩).1.2 = (b' ⟨0, by omega⟩).1.2 :=
    (hN.alt_step ha'_m2 ha'_close
      (fun h ↦ by have hv := congrArg Fin.val (hb'inj h); dsimp at hv; omega)).1.mp ht_m2
  let eZ : Fin Z.edgeCount ≃ Z.edgeSet := ((finCongr hcount).trans (a'.trans himg)).trans eqvE
  have heZ : ∀ i : Fin Z.edgeCount, (eZ i).1 = (b' (finCongr hcount i)).1 := fun _ ↦ rfl
  let vZ : Fin (Z.edgeCount + 1) → V :=
    buildVertsTF (by omega) (fun i ↦ (b' i).1) ∘ finCongr (congrArg (· + 1) hcount)
  refine ⟨hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mpr ⟨c, rfl⟩, hcount ▸ hev_m,
    hcount ▸ hm4, eZ, vZ, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp [vZ, buildVertsTF]; split_ifs <;> first | exact hclose_h | omega
  · rw [heZ]; exact hspec.1 k (hcount ▸ hk)
  · rw [heZ]; exact hspec.2 k (hcount ▸ hk)

lemma isCrown_of_forall_deg_two (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hZ : IsMaximalZigZagTrail N Z)
    (hall2 : ∀ a : N.arcSet, a.1 ∈ Z.edgeSet → (zigZagGraph N).degree a = 2) : IsCrown N Z := by
  obtain ⟨c, rfl⟩ := hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp hZ
  have : Finite N.arcSet := Set.toFinite N.arcSet
  let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let _ : ∀ x : c.supp, Fintype (c.toSimpleGraph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  have hdeg_c : ∀ x : c.supp, c.toSimpleGraph.degree x = 2 := fun x ↦ by
    rw [degree_connectedComponent_eq]; refine hall2 x.1 ?_
    rw [edgeSet_edgeInduce_of_subset (supp_val_sub c)]; exact ⟨x.1, x.2, rfl⟩
  rcases connected_maxDegree_le_two_path_or_cycle c.toSimpleGraph c.connected_toSimpleGraph
      (fun x ↦ (hdeg_c x).le) with ⟨⟨x, hx⟩, -⟩ | ⟨hm3, -, a, hadj⟩
  · rw [hdeg_c x] at hx; omega
  · exact hN.isCrown_of_cycle hm3 a hadj

/-- Mutual exclusivity among `IsCrown`, `IsMFence`, `IsNFence`, and `IsWFence`. -/
theorem disjoint_trail_types (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N} :
    ¬ (IsCrown N Z ∧ IsMFence N Z) ∧ ¬ (IsCrown N Z ∧ IsNFence N Z) ∧
    ¬ (IsCrown N Z ∧ IsWFence N Z) ∧ ¬ (IsMFence N Z ∧ IsNFence N Z) ∧
    ¬ (IsMFence N Z ∧ IsWFence N Z) ∧ ¬ (IsNFence N Z ∧ IsWFence N Z) :=
  ⟨fun ⟨hC, hM⟩ ↦ hM.1.2 hC, fun ⟨hC, hNf⟩ ↦ hNf.1.2 hC, fun ⟨hC, hW⟩ ↦ hW.1.2 hC,
    fun ⟨hM, hNf⟩ ↦ Nat.not_even_iff_odd.mpr hNf.2.1 hM.2.1,
    fun ⟨hM, hW⟩ ↦ hM.1.2 (hN.isCrown_of_forall_deg_two hM.1.1 fun a ha ↦ by
      rw [hN.degree_zigZagGraph, hN.degrees_of_isMFence hM a ha, hN.degrees_of_isWFence hW a ha]),
    fun ⟨hNf, hW⟩ ↦ Nat.not_even_iff_odd.mpr hNf.2.1 hW.2.1⟩

/-- Exhaustiveness: every maximal zig-zag trail in `zigZagDecomp N` is a crown, `M`-fence,
`N`-fence, or `W`-fence (and by `disjoint_trail_types`, satisfies **exactly one** of the four). -/
theorem crown_or_mFence_or_nFence_or_wFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hZ : Z ∈ zigZagDecomp N) :
    IsCrown N Z ∨ IsMFence N Z ∨ IsNFence N Z ∨ IsWFence N Z := by
  have hmax := mem_zigZagDecomp_iff.mp hZ
  obtain ⟨c, rfl⟩ := hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp hmax
  set Z := edgeInduce N (Subtype.val '' c.supp)
  have : Finite N.arcSet := Set.toFinite N.arcSet
  let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let _ : ∀ x : c.supp, Fintype (c.toSimpleGraph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
  have hdeg_c : ∀ x : c.supp, c.toSimpleGraph.degree x ≤ 2 := fun x ↦ by
    rw [degree_connectedComponent_eq]; exact hN.degree_zigZagGraph_le_two x.1
  rcases connected_maxDegree_le_two_path_or_cycle (α := c.supp) c.toSimpleGraph
      c.connected_toSimpleGraph hdeg_c with ⟨⟨x₀, hx₀⟩, a, hadj⟩ | ⟨hm3, -, a, hadj⟩
  · right
    let m := Fintype.card c.supp; have hm_def : Fintype.card c.supp = m := rfl
    have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
    have hedge : Z.edgeSet = Subtype.val '' c.supp :=
      edgeSet_edgeInduce_of_subset (supp_val_sub c)
    let himg := Equiv.Set.image Subtype.val c.supp Subtype.val_injective
    let eqvE : Subtype.val '' c.supp ≃ Z.edgeSet :=
      ⟨fun x ↦ ⟨x.1, hedge.symm ▸ x.2⟩, fun x ↦ ⟨x.1, hedge ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcount : Z.edgeCount = m := by
      let _ : Fintype Z.edgeSet := Fintype.ofEquiv (Fin m) ((a.trans himg).trans eqvE)
      rw [Z.edgeCount_eq_ncard, ← Set.fintypeCard_eq_ncard]
      simpa [m] using (Fintype.card_congr ((a.trans himg).trans eqvE)).symm
    have hfence : IsFence N Z := ⟨hmax, fun hC ↦ by
      have hx_mem : x₀.1.1 ∈ Z.edgeSet := by rw [hedge]; exact ⟨x₀.1, x₀.2, rfl⟩
      have h2 := (hN.degree_eq_two_of_isCrown hC hx_mem).2.2
      rw [← degree_connectedComponent_eq c x₀] at h2; omega⟩
    let b : Fin m → N.arcSet := fun i ↦ (a i).1
    have hbinj : Injective b := Subtype.val_injective.comp a.injective
    have hb_adj : ∀ i : ℕ, (hi : i + 1 < m) →
        AreZigZagAdj (b ⟨i, Nat.lt_of_succ_lt hi⟩).1 (b ⟨i + 1, hi⟩).1 :=
      fun i hi ↦ (hadj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mpr (.inl rfl)
    have halt := hN.alt_chain_even hm1 hbinj hb_adj
    let eBase : Fin Z.edgeCount ≃ Z.edgeSet := ((finCongr hcount).trans (a.trans himg)).trans eqvE
    have heBase : ∀ i : Fin Z.edgeCount, (eBase i).1 = (b (finCongr hcount i)).1 := fun _ ↦ rfl
    rcases Nat.even_or_odd m with hev | hodd
    · have hm2 : 2 ≤ m := by obtain ⟨r, hr⟩ := hev; omega
      rcases (hb_adj 0 hm2).2 with ht0 | hh0
      · left; have hspec := buildVertsTF_spec hm1 (e := fun i ↦ (b i).1)
          (fun k hk ↦ (halt.1 hm2 ht0 (2 * k) hk).1 ⟨k, by omega⟩)
          (fun k hk ↦ (halt.1 hm2 ht0 (2 * k + 1) hk).2 ⟨k, rfl⟩)
        let vZ : Fin (Z.edgeCount + 1) → V :=
          buildVertsTF hm1 (fun i ↦ (b i).1) ∘ finCongr (congrArg (· + 1) hcount)
        refine ⟨hfence, hcount ▸ hev, hcount ▸ hm2, eBase, vZ, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · rw [heBase]; exact hspec.1 k (hcount ▸ hk)
        · rw [heBase]; exact hspec.2 k (hcount ▸ hk)
      · right; right; have hspec := buildVertsHF_spec hm1 (e := fun i ↦ (b i).1)
          (fun k hk ↦ (halt.2 hm2 hh0 (2 * k) hk).1 ⟨k, by omega⟩)
          (fun k hk ↦ (halt.2 hm2 hh0 (2 * k + 1) hk).2 ⟨k, rfl⟩)
        let vZ : Fin (Z.edgeCount + 1) → V :=
          buildVertsHF hm1 (fun i ↦ (b i).1) ∘ finCongr (congrArg (· + 1) hcount)
        refine ⟨hfence, hcount ▸ hev, hcount ▸ hm2, eBase, vZ, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · rw [heBase]; exact hspec.1 k (hcount ▸ hk)
        · rw [heBase]; exact hspec.2 k (hcount ▸ hk)
    · right; left
      let vZ0 : Fin (Z.edgeCount + 1) → V :=
        buildVertsHF hm1 (fun i ↦ (b i).1) ∘ finCongr (congrArg (· + 1) hcount)
      by_cases hm_eq1 : m = 1
      · have hspec := buildVertsHF_spec hm1 (e := fun i ↦ (b i).1) (by omega) (by omega)
        refine ⟨hfence, hcount ▸ hodd, hcount ▸ hm1, eBase, vZ0, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · rw [heBase]; exact hspec.1 k (hcount ▸ hk)
        · rw [heBase]; exact hspec.2 k (hcount ▸ hk)
      · have hm2 : 2 ≤ m := by omega
        rcases (hb_adj 0 hm2).2 with ht0 | hh0
        · let ar : Fin m ≃ c.supp := Fin.revPerm.trans a
          let br : Fin m → N.arcSet := fun i ↦ (ar i).1
          have hbr_adj : ∀ i : ℕ, (hi : i + 1 < m) →
              AreZigZagAdj (br ⟨i, Nat.lt_of_succ_lt hi⟩).1 (br ⟨i + 1, hi⟩).1 := fun i hi ↦
            (hadj (Fin.rev ⟨i, Nat.lt_of_succ_lt hi⟩) (Fin.rev ⟨i + 1, hi⟩)).mpr
              (.inr (by dsimp [Fin.rev]; omega))
          have hbr_h0 : (br ⟨0, hm1⟩).1.2 = (br ⟨1, hm2⟩).1.2 := by
            have hh := (halt.1 hm2 ht0 (m - 2) (by omega)).2
              (by obtain ⟨r, hr⟩ := hodd; exact ⟨r - 1, by omega⟩)
            change ((a (Fin.rev ⟨0, hm1⟩)).1).1.2 = ((a (Fin.rev ⟨1, hm2⟩)).1).1.2
            have hr0 : (⟨0, hm1⟩ : Fin m).rev = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp [Fin.rev])
            have hr1 : (⟨1, hm2⟩ : Fin m).rev = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp [Fin.rev])
            have hm1_eq : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hm1_eq] at hh; rw [hr0, hr1]; exact hh.symm
          have haltr :=
            (hN.alt_chain_even hm1 (Subtype.val_injective.comp ar.injective) hbr_adj).2 hm2 hbr_h0
          have hspec := buildVertsHF_spec hm1 (e := fun i ↦ (br i).1)
            (fun k hk ↦ (haltr (2 * k) hk).1 ⟨k, by omega⟩)
            (fun k hk ↦ (haltr (2 * k + 1) hk).2 ⟨k, rfl⟩)
          let eRev : Fin Z.edgeCount ≃ Z.edgeSet :=
            ((finCongr hcount).trans (ar.trans himg)).trans eqvE
          have heRev : ∀ i : Fin Z.edgeCount, (eRev i).1 = (br (finCongr hcount i)).1 :=
            fun _ ↦ rfl
          let vRev : Fin (Z.edgeCount + 1) → V :=
            buildVertsHF hm1 (fun i ↦ (br i).1) ∘ finCongr (congrArg (· + 1) hcount)
          refine ⟨hfence, hcount ▸ hodd, hcount ▸ hm1, eRev, vRev, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · rw [heRev]; exact hspec.1 k (hcount ▸ hk)
          · rw [heRev]; exact hspec.2 k (hcount ▸ hk)
        · have hspec := buildVertsHF_spec hm1 (e := fun i ↦ (b i).1)
            (fun k hk ↦ (halt.2 hm2 hh0 (2 * k) hk).1 ⟨k, by omega⟩)
            (fun k hk ↦ (halt.2 hm2 hh0 (2 * k + 1) hk).2 ⟨k, rfl⟩)
          refine ⟨hfence, hcount ▸ hodd, hcount ▸ hm1, eBase, vZ0, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · rw [heBase]; exact hspec.1 k (hcount ▸ hk)
          · rw [heBase]; exact hspec.2 k (hcount ▸ hk)
  · exact .inl (hN.isCrown_of_cycle hm3 a hadj)

/-- Every fence in `zigZagDecomp N` is an `M`-fence, `N`-fence, or `W`-fence. -/
theorem mFence_or_nFence_or_wFence_of_isFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hZ : Z ∈ zigZagDecomp N) (hF : IsFence N Z) :
    IsMFence N Z ∨ IsNFence N Z ∨ IsWFence N Z :=
  (hN.crown_or_mFence_or_nFence_or_wFence hZ).resolve_left hF.2


end IsRootedBinaryPhylogeneticNetwork
end TrailTypes
end Papers.arxiv_2505_11947
