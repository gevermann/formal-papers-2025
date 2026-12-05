module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cecilia, "A Formalization of the
   Reversible Concurrent Calculus CCSKP in Beluga", arXiv:2508.13612 (v1),
   https://arxiv.org/abs/2508.13612v1, DOI: 10.4204/EPTCS.425.5. Original paper copyright (c) 2025
   Gabriele Cecilia, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13612.Labels

/-!
# Causality Relations and Complementarity in $\mathrm{CCSK}^{\mathrm{P}}$

Connectivity ($\theta_1 \curlyvee \theta_2$), dependence ($\theta_1 \otimes \theta_2$), and
independence ($\theta_1 \iota \theta_2$) on incremental and canonical proof keyed labels of the
reversible concurrent calculus $\mathrm{CCSK}^{\mathrm{P}}$, together with their symmetry,
reflexivity/irreflexivity, and the complementarity theorem partitioning connected proof labels into
mutually exclusive dependent and independent pairs.

## Main declarations

- `Papers.arxiv_2508_13612.ProofLabel.Conn`, `Papers.arxiv_2508_13612.ProofLabel.Dep`,
  `Papers.arxiv_2508_13612.ProofLabel.Indep`: inductive connectivity, dependence, and independence
  relations on incremental proof keyed labels with complete constructor inversion APIs.
- `Papers.arxiv_2508_13612.ProofLabel.Conn.symm`, `Papers.arxiv_2508_13612.ProofLabel.Dep.symm`,
  `Papers.arxiv_2508_13612.ProofLabel.Indep.symm`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.refl`, `Papers.arxiv_2508_13612.ProofLabel.Dep.refl`,
  `Papers.arxiv_2508_13612.ProofLabel.Indep.irrefl`: symmetry, reflexivity of connectivity and
  dependence, irreflexivity of independence, and non-totality of connectivity.
- `Papers.arxiv_2508_13612.ProofLabel.Indep.conn`,
  `Papers.arxiv_2508_13612.ProofLabel.Dep.conn`,
  `Papers.arxiv_2508_13612.ProofLabel.not_dep_and_indep`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.indep_or_dep`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.xor_indep_dep`,
  `Papers.arxiv_2508_13612.ProofLabel.Conn.indep_or_dep_and_not_both`: complementarity of
  independence and dependence within connectivity.
- `Papers.arxiv_2508_13612.CanonicalProofLabel.Conn`,
  `Papers.arxiv_2508_13612.CanonicalProofLabel.Dep`,
  `Papers.arxiv_2508_13612.CanonicalProofLabel.Indep`,
  `Papers.arxiv_2508_13612.CanonicalProofLabel.Conn.xor_indep_dep`: causality relations and
  complementarity transferred to the canonical string-based grammar.
- `Papers.arxiv_2508_13612.indep_exampleTwo`, `Papers.arxiv_2508_13612.dep_exampleTwo`,
  `Papers.arxiv_2508_13612.dep_exampleTwo_same_key`: concrete parallel independence and
  sequential/shared-key dependence witnesses.

## Source correspondence

- Section 2.2:
  connectivity, dependence, and independence rules on proof labels and concrete independence versus
  dependence witnesses (`arXiv:2508.13612v1`).
- Section 2.3: complementarity of dependence and
  independence.
- Sections 3.2–3.3: Beluga constructor encoding,
  symmetry and irreflexivity of causality relations, and contradiction between dependence and
  independence.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_13612

universe u
variable {N : Type u}

namespace ProofLabel

/-! ### 1. Connectivity Relation on Proof Keyed Labels -/

/-- Connectivity relation $\theta_1 \curlyvee \theta_2$ on incremental proof keyed labels,
characterizing pairs of proof labels that can arise along connected reversible transitions. -/
inductive Conn : ProofLabel N → ProofLabel N → Prop
  /-- Base action on the left is connected to every proof label. -/
  | actL (α : Label N) (k : Key) (θ : ProofLabel N) : Conn (.base α k) θ
  /-- Every proof label is connected to a base action on the right. -/
  | actR (θ : ProofLabel N) (α : Label N) (k : Key) : Conn θ (.base α k)
  /-- Connectivity is preserved under left sum tags on both sides. -/
  | sumLL {θ₁ θ₂ : ProofLabel N} : Conn θ₁ θ₂ → Conn (.sumL θ₁) (.sumL θ₂)
  /-- Connectivity is preserved under right sum tags on both sides. -/
  | sumRR {θ₁ θ₂ : ProofLabel N} : Conn θ₁ θ₂ → Conn (.sumR θ₁) (.sumR θ₂)
  /-- Opposite sum branches (left and right) are always connected. -/
  | sumLR (θ₁ θ₂ : ProofLabel N) : Conn (.sumL θ₁) (.sumR θ₂)
  /-- Opposite sum branches (right and left) are always connected. -/
  | sumRL (θ₁ θ₂ : ProofLabel N) : Conn (.sumR θ₁) (.sumL θ₂)
  /-- Connectivity is preserved under left parallel tags on both sides. -/
  | parLL {θ₁ θ₂ : ProofLabel N} : Conn θ₁ θ₂ → Conn (.parL θ₁) (.parL θ₂)
  /-- Connectivity is preserved under right parallel tags on both sides. -/
  | parRR {θ₁ θ₂ : ProofLabel N} : Conn θ₁ θ₂ → Conn (.parR θ₁) (.parR θ₂)
  /-- Opposite parallel components (left and right) are always connected. -/
  | parLR (θ₁ θ₂ : ProofLabel N) : Conn (.parL θ₁) (.parR θ₂)
  /-- Opposite parallel components (right and left) are always connected. -/
  | parRL (θ₁ θ₂ : ProofLabel N) : Conn (.parR θ₁) (.parL θ₂)
  /-- A left parallel label is connected to a synchronization when connected to its left part. -/
  | syncParLL {θ θL θR : ProofLabel N} : Conn θ θL → Conn (.parL θ) (.sync θL θR)
  /-- A right parallel label is connected to a synchronization when connected to its right part. -/
  | syncParLR {θ θL θR : ProofLabel N} : Conn θ θR → Conn (.parR θ) (.sync θL θR)
  /-- A synchronization is connected to a left parallel label when its left part is connected. -/
  | syncParRL {θL θR θ : ProofLabel N} : Conn θL θ → Conn (.sync θL θR) (.parL θ)
  /-- A synchronization is connected to a right parallel label when its right part is connected. -/
  | syncParRR {θL θR θ : ProofLabel N} : Conn θR θ → Conn (.sync θL θR) (.parR θ)
  /-- Two synchronizations are connected when both component pairs are connected. -/
  | syncSync {θ₁ θ₂ θ₁' θ₂' : ProofLabel N} :
      Conn θ₁ θ₁' → Conn θ₂ θ₂' → Conn (.sync θ₁ θ₂) (.sync θ₁' θ₂')

section
variable {α : Label N} {k : Key} {θ θ₁ θ₂ θ₁' θ₂' θL θR : ProofLabel N}

/-- Base proof label `base α k` on the left is connected to any `θ`. -/
@[simp] theorem conn_base_left : (base α k).Conn θ := .actL α k θ
/-- Any proof label `θ` is connected to `base α k` on the right. -/
@[simp] theorem conn_base_right : θ.Conn (base α k) := .actR θ α k
/-- Two `sumL` proof labels are connected iff their inner proof labels are connected. -/
@[simp] theorem conn_sumL_sumL : (sumL θ₁).Conn (sumL θ₂) ↔ θ₁.Conn θ₂ :=
  ⟨fun | .sumLL h => h, .sumLL⟩
/-- Two `sumR` proof labels are connected iff their inner proof labels are connected. -/
@[simp] theorem conn_sumR_sumR : (sumR θ₁).Conn (sumR θ₂) ↔ θ₁.Conn θ₂ :=
  ⟨fun | .sumRR h => h, .sumRR⟩
/-- A `sumL` proof label is always connected to a `sumR` proof label. -/
@[simp] theorem conn_sumL_sumR : (sumL θ₁).Conn (sumR θ₂) := .sumLR θ₁ θ₂
/-- A `sumR` proof label is always connected to a `sumL` proof label. -/
@[simp] theorem conn_sumR_sumL : (sumR θ₁).Conn (sumL θ₂) := .sumRL θ₁ θ₂
/-- `sumL` and `parL` proof labels are never connected. -/
@[simp] theorem conn_sumL_parL : ¬ (sumL θ₁).Conn (parL θ₂) := fun h ↦ nomatch h
/-- `sumL` and `parR` proof labels are never connected. -/
@[simp] theorem conn_sumL_parR : ¬ (sumL θ₁).Conn (parR θ₂) := fun h ↦ nomatch h
/-- `sumL` and `sync` proof labels are never connected. -/
@[simp] theorem conn_sumL_sync : ¬ (sumL θ₁).Conn (sync θL θR) := fun h ↦ nomatch h
/-- `sumR` and `parL` proof labels are never connected. -/
@[simp] theorem conn_sumR_parL : ¬ (sumR θ₁).Conn (parL θ₂) := fun h ↦ nomatch h
/-- `sumR` and `parR` proof labels are never connected. -/
@[simp] theorem conn_sumR_parR : ¬ (sumR θ₁).Conn (parR θ₂) := fun h ↦ nomatch h
/-- `sumR` and `sync` proof labels are never connected. -/
@[simp] theorem conn_sumR_sync : ¬ (sumR θ₁).Conn (sync θL θR) := fun h ↦ nomatch h
/-- `parL` and `sumL` proof labels are never connected. -/
@[simp] theorem conn_parL_sumL : ¬ (parL θ₁).Conn (sumL θ₂) := fun h ↦ nomatch h
/-- `parL` and `sumR` proof labels are never connected. -/
@[simp] theorem conn_parL_sumR : ¬ (parL θ₁).Conn (sumR θ₂) := fun h ↦ nomatch h
/-- `parR` and `sumL` proof labels are never connected. -/
@[simp] theorem conn_parR_sumL : ¬ (parR θ₁).Conn (sumL θ₂) := fun h ↦ nomatch h
/-- `parR` and `sumR` proof labels are never connected. -/
@[simp] theorem conn_parR_sumR : ¬ (parR θ₁).Conn (sumR θ₂) := fun h ↦ nomatch h
/-- `sync` and `sumL` proof labels are never connected. -/
@[simp] theorem conn_sync_sumL : ¬ (sync θL θR).Conn (sumL θ) := fun h ↦ nomatch h
/-- `sync` and `sumR` proof labels are never connected. -/
@[simp] theorem conn_sync_sumR : ¬ (sync θL θR).Conn (sumR θ) := fun h ↦ nomatch h
/-- Two `parL` proof labels are connected iff their inner proof labels are connected. -/
@[simp] theorem conn_parL_parL : (parL θ₁).Conn (parL θ₂) ↔ θ₁.Conn θ₂ :=
  ⟨fun | .parLL h => h, .parLL⟩
/-- Two `parR` proof labels are connected iff their inner proof labels are connected. -/
@[simp] theorem conn_parR_parR : (parR θ₁).Conn (parR θ₂) ↔ θ₁.Conn θ₂ :=
  ⟨fun | .parRR h => h, .parRR⟩
/-- A `parL` proof label is always connected to a `parR` proof label. -/
@[simp] theorem conn_parL_parR : (parL θ₁).Conn (parR θ₂) := .parLR θ₁ θ₂
/-- A `parR` proof label is always connected to a `parL` proof label. -/
@[simp] theorem conn_parR_parL : (parR θ₁).Conn (parL θ₂) := .parRL θ₁ θ₂
/-- `parL θ` is connected to `sync θL θR` iff `θ` is connected to `θL`. -/
@[simp] theorem conn_parL_sync : (parL θ).Conn (sync θL θR) ↔ θ.Conn θL :=
  ⟨fun | .syncParLL h => h, .syncParLL⟩
/-- `parR θ` is connected to `sync θL θR` iff `θ` is connected to `θR`. -/
@[simp] theorem conn_parR_sync : (parR θ).Conn (sync θL θR) ↔ θ.Conn θR :=
  ⟨fun | .syncParLR h => h, .syncParLR⟩
/-- `sync θL θR` is connected to `parL θ` iff `θL` is connected to `θ`. -/
@[simp] theorem conn_sync_parL : (sync θL θR).Conn (parL θ) ↔ θL.Conn θ :=
  ⟨fun | .syncParRL h => h, .syncParRL⟩
/-- `sync θL θR` is connected to `parR θ` iff `θR` is connected to `θ`. -/
@[simp] theorem conn_sync_parR : (sync θL θR).Conn (parR θ) ↔ θR.Conn θ :=
  ⟨fun | .syncParRR h => h, .syncParRR⟩
/-- Two `sync` proof labels are connected iff both left and right components are connected. -/
@[simp] theorem conn_sync_sync : (sync θ₁ θ₂).Conn (sync θ₁' θ₂') ↔ θ₁.Conn θ₁' ∧ θ₂.Conn θ₂' :=
  ⟨fun | .syncSync h₁ h₂ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .syncSync h₁ h₂⟩

end

/-! ### 2. Dependence Relation on Proof Keyed Labels -/

/-- Causal dependence relation $\theta_1 \otimes \theta_2$ on incremental proof keyed labels,
capturing sequential prefixing, conflicting choice branches, shared-key interference across parallel
components, and dependent synchronization threads. -/
inductive Dep : ProofLabel N → ProofLabel N → Prop
  /-- Base action on the left is dependent with every proof label. -/
  | actL (α : Label N) (k : Key) (θ : ProofLabel N) : Dep (.base α k) θ
  /-- Every proof label is dependent with a base action on the right. -/
  | actR (θ : ProofLabel N) (α : Label N) (k : Key) : Dep θ (.base α k)
  /-- Dependence is preserved under left sum tags on both sides. -/
  | sumLL {θ₁ θ₂ : ProofLabel N} : Dep θ₁ θ₂ → Dep (.sumL θ₁) (.sumL θ₂)
  /-- Dependence is preserved under right sum tags on both sides. -/
  | sumRR {θ₁ θ₂ : ProofLabel N} : Dep θ₁ θ₂ → Dep (.sumR θ₁) (.sumR θ₂)
  /-- Opposite sum branches (left and right) are always dependent. -/
  | sumLR (θ₁ θ₂ : ProofLabel N) : Dep (.sumL θ₁) (.sumR θ₂)
  /-- Opposite sum branches (right and left) are always dependent. -/
  | sumRL (θ₁ θ₂ : ProofLabel N) : Dep (.sumR θ₁) (.sumL θ₂)
  /-- Dependence is preserved under left parallel tags on both sides. -/
  | parLL {θ₁ θ₂ : ProofLabel N} : Dep θ₁ θ₂ → Dep (.parL θ₁) (.parL θ₂)
  /-- Dependence is preserved under right parallel tags on both sides. -/
  | parRR {θ₁ θ₂ : ProofLabel N} : Dep θ₁ θ₂ → Dep (.parR θ₁) (.parR θ₂)
  /-- Left and right parallel proof labels with equal keys are dependent. -/
  | parLR {θ₁ θ₂ : ProofLabel N} : θ₁.key = θ₂.key → Dep (.parL θ₁) (.parR θ₂)
  /-- Right and left parallel proof labels with equal keys are dependent. -/
  | parRL {θ₁ θ₂ : ProofLabel N} : θ₁.key = θ₂.key → Dep (.parR θ₁) (.parL θ₂)
  /-- A left parallel label is dependent with a synchronization when dependent with its left. -/
  | syncParLL {θ θL θR : ProofLabel N} : Dep θ θL → Dep (.parL θ) (.sync θL θR)
  /-- A right parallel label is dependent with a synchronization when dependent with its right. -/
  | syncParLR {θ θL θR : ProofLabel N} : Dep θ θR → Dep (.parR θ) (.sync θL θR)
  /-- A synchronization is dependent with a left parallel label when its left part is dependent. -/
  | syncParRL {θL θR θ : ProofLabel N} : Dep θL θ → Dep (.sync θL θR) (.parL θ)
  /-- A synchronization is dependent with a right parallel label when its right part is. -/
  | syncParRR {θL θR θ : ProofLabel N} : Dep θR θ → Dep (.sync θL θR) (.parR θ)
  /-- Two synchronizations are dependent when their left parts are dependent and right connected. -/
  | syncSyncL {θ₁ θ₂ θ₁' θ₂' : ProofLabel N} :
      Dep θ₁ θ₁' → Conn θ₂ θ₂' → Dep (.sync θ₁ θ₂) (.sync θ₁' θ₂')
  /-- Two synchronizations are dependent when their left parts are connected and right dependent. -/
  | syncSyncR {θ₁ θ₂ θ₁' θ₂' : ProofLabel N} :
      Conn θ₁ θ₁' → Dep θ₂ θ₂' → Dep (.sync θ₁ θ₂) (.sync θ₁' θ₂')

section
variable {α : Label N} {k : Key} {θ θ₁ θ₂ θ₁' θ₂' θL θR : ProofLabel N}

/-- Base proof label `base α k` on the left is dependent with any `θ`. -/
@[simp] theorem dep_base_left : (base α k).Dep θ := .actL α k θ
/-- Any proof label `θ` is dependent with `base α k` on the right. -/
@[simp] theorem dep_base_right : θ.Dep (base α k) := .actR θ α k
/-- Two `sumL` proof labels are dependent iff their inner proof labels are dependent. -/
@[simp] theorem dep_sumL_sumL : (sumL θ₁).Dep (sumL θ₂) ↔ θ₁.Dep θ₂ :=
  ⟨fun | .sumLL h => h, .sumLL⟩
/-- Two `sumR` proof labels are dependent iff their inner proof labels are dependent. -/
@[simp] theorem dep_sumR_sumR : (sumR θ₁).Dep (sumR θ₂) ↔ θ₁.Dep θ₂ :=
  ⟨fun | .sumRR h => h, .sumRR⟩
/-- A `sumL` proof label is always dependent with a `sumR` proof label. -/
@[simp] theorem dep_sumL_sumR : (sumL θ₁).Dep (sumR θ₂) := .sumLR θ₁ θ₂
/-- A `sumR` proof label is always dependent with a `sumL` proof label. -/
@[simp] theorem dep_sumR_sumL : (sumR θ₁).Dep (sumL θ₂) := .sumRL θ₁ θ₂
/-- `sumL` and `parL` proof labels are never dependent. -/
@[simp] theorem dep_sumL_parL : ¬ (sumL θ₁).Dep (parL θ₂) := fun h ↦ nomatch h
/-- `sumL` and `parR` proof labels are never dependent. -/
@[simp] theorem dep_sumL_parR : ¬ (sumL θ₁).Dep (parR θ₂) := fun h ↦ nomatch h
/-- `sumL` and `sync` proof labels are never dependent. -/
@[simp] theorem dep_sumL_sync : ¬ (sumL θ₁).Dep (sync θL θR) := fun h ↦ nomatch h
/-- `sumR` and `parL` proof labels are never dependent. -/
@[simp] theorem dep_sumR_parL : ¬ (sumR θ₁).Dep (parL θ₂) := fun h ↦ nomatch h
/-- `sumR` and `parR` proof labels are never dependent. -/
@[simp] theorem dep_sumR_parR : ¬ (sumR θ₁).Dep (parR θ₂) := fun h ↦ nomatch h
/-- `sumR` and `sync` proof labels are never dependent. -/
@[simp] theorem dep_sumR_sync : ¬ (sumR θ₁).Dep (sync θL θR) := fun h ↦ nomatch h
/-- `parL` and `sumL` proof labels are never dependent. -/
@[simp] theorem dep_parL_sumL : ¬ (parL θ₁).Dep (sumL θ₂) := fun h ↦ nomatch h
/-- `parL` and `sumR` proof labels are never dependent. -/
@[simp] theorem dep_parL_sumR : ¬ (parL θ₁).Dep (sumR θ₂) := fun h ↦ nomatch h
/-- `parR` and `sumL` proof labels are never dependent. -/
@[simp] theorem dep_parR_sumL : ¬ (parR θ₁).Dep (sumL θ₂) := fun h ↦ nomatch h
/-- `parR` and `sumR` proof labels are never dependent. -/
@[simp] theorem dep_parR_sumR : ¬ (parR θ₁).Dep (sumR θ₂) := fun h ↦ nomatch h
/-- `sync` and `sumL` proof labels are never dependent. -/
@[simp] theorem dep_sync_sumL : ¬ (sync θL θR).Dep (sumL θ) := fun h ↦ nomatch h
/-- `sync` and `sumR` proof labels are never dependent. -/
@[simp] theorem dep_sync_sumR : ¬ (sync θL θR).Dep (sumR θ) := fun h ↦ nomatch h
/-- Two `parL` proof labels are dependent iff their inner proof labels are dependent. -/
@[simp] theorem dep_parL_parL : (parL θ₁).Dep (parL θ₂) ↔ θ₁.Dep θ₂ :=
  ⟨fun | .parLL h => h, .parLL⟩
/-- Two `parR` proof labels are dependent iff their inner proof labels are dependent. -/
@[simp] theorem dep_parR_parR : (parR θ₁).Dep (parR θ₂) ↔ θ₁.Dep θ₂ :=
  ⟨fun | .parRR h => h, .parRR⟩
/-- `parL θ₁` and `parR θ₂` are dependent iff their keys coincide. -/
@[simp] theorem dep_parL_parR : (parL θ₁).Dep (parR θ₂) ↔ θ₁.key = θ₂.key :=
  ⟨fun | .parLR h => h, .parLR⟩
/-- `parR θ₁` and `parL θ₂` are dependent iff their keys coincide. -/
@[simp] theorem dep_parR_parL : (parR θ₁).Dep (parL θ₂) ↔ θ₁.key = θ₂.key :=
  ⟨fun | .parRL h => h, .parRL⟩
/-- `parL θ` is dependent with `sync θL θR` iff `θ` is dependent with `θL`. -/
@[simp] theorem dep_parL_sync : (parL θ).Dep (sync θL θR) ↔ θ.Dep θL :=
  ⟨fun | .syncParLL h => h, .syncParLL⟩
/-- `parR θ` is dependent with `sync θL θR` iff `θ` is dependent with `θR`. -/
@[simp] theorem dep_parR_sync : (parR θ).Dep (sync θL θR) ↔ θ.Dep θR :=
  ⟨fun | .syncParLR h => h, .syncParLR⟩
/-- `sync θL θR` is dependent with `parL θ` iff `θL` is dependent with `θ`. -/
@[simp] theorem dep_sync_parL : (sync θL θR).Dep (parL θ) ↔ θL.Dep θ :=
  ⟨fun | .syncParRL h => h, .syncParRL⟩
/-- `sync θL θR` is dependent with `parR θ` iff `θR` is dependent with `θ`. -/
@[simp] theorem dep_sync_parR : (sync θL θR).Dep (parR θ) ↔ θR.Dep θ :=
  ⟨fun | .syncParRR h => h, .syncParRR⟩
/-- Two `sync` proof labels are dependent iff one component pair is dependent and the other is
connected. -/
@[simp] theorem dep_sync_sync :
    (sync θ₁ θ₂).Dep (sync θ₁' θ₂') ↔
      (θ₁.Dep θ₁' ∧ θ₂.Conn θ₂') ∨ (θ₁.Conn θ₁' ∧ θ₂.Dep θ₂') :=
  ⟨fun | .syncSyncL hd hc => .inl ⟨hd, hc⟩ | .syncSyncR hc hd => .inr ⟨hc, hd⟩,
    fun | .inl ⟨hd, hc⟩ => .syncSyncL hd hc | .inr ⟨hc, hd⟩ => .syncSyncR hc hd⟩

end

/-! ### 3. Independence Relation on Proof Keyed Labels -/

/-- Causal independence (concurrency) relation $\theta_1 \iota \theta_2$ on incremental proof keyed
labels, holding when actions take place in distinct parallel threads with distinct keys. -/
inductive Indep : ProofLabel N → ProofLabel N → Prop
  /-- Independence is preserved under left sum tags on both sides. -/
  | sumLL {θ₁ θ₂ : ProofLabel N} : Indep θ₁ θ₂ → Indep (.sumL θ₁) (.sumL θ₂)
  /-- Independence is preserved under right sum tags on both sides. -/
  | sumRR {θ₁ θ₂ : ProofLabel N} : Indep θ₁ θ₂ → Indep (.sumR θ₁) (.sumR θ₂)
  /-- Independence is preserved under left parallel tags on both sides. -/
  | parLL {θ₁ θ₂ : ProofLabel N} : Indep θ₁ θ₂ → Indep (.parL θ₁) (.parL θ₂)
  /-- Independence is preserved under right parallel tags on both sides. -/
  | parRR {θ₁ θ₂ : ProofLabel N} : Indep θ₁ θ₂ → Indep (.parR θ₁) (.parR θ₂)
  /-- Left and right parallel proof labels with distinct keys are independent. -/
  | parLR {θ₁ θ₂ : ProofLabel N} : θ₁.key ≠ θ₂.key → Indep (.parL θ₁) (.parR θ₂)
  /-- Right and left parallel proof labels with distinct keys are independent. -/
  | parRL {θ₁ θ₂ : ProofLabel N} : θ₁.key ≠ θ₂.key → Indep (.parR θ₁) (.parL θ₂)
  /-- A left parallel label is independent of a synchronization when independent of its left. -/
  | syncParLL {θ θL θR : ProofLabel N} : Indep θ θL → Indep (.parL θ) (.sync θL θR)
  /-- A right parallel label is independent of a synchronization when independent of its right. -/
  | syncParLR {θ θL θR : ProofLabel N} : Indep θ θR → Indep (.parR θ) (.sync θL θR)
  /-- A synchronization is independent of a left parallel label when its left part is. -/
  | syncParRL {θL θR θ : ProofLabel N} : Indep θL θ → Indep (.sync θL θR) (.parL θ)
  /-- A synchronization is independent of a right parallel label when its right part is. -/
  | syncParRR {θL θR θ : ProofLabel N} : Indep θR θ → Indep (.sync θL θR) (.parR θ)
  /-- Two synchronizations are independent when both component pairs are independent. -/
  | syncSync {θ₁ θ₂ θ₁' θ₂' : ProofLabel N} :
      Indep θ₁ θ₁' → Indep θ₂ θ₂' → Indep (.sync θ₁ θ₂) (.sync θ₁' θ₂')

section
variable {α : Label N} {k : Key} {θ θ₁ θ₂ θ₁' θ₂' θL θR : ProofLabel N}

/-- Base proof label `base α k` on the left is never independent of `θ`. -/
@[simp] theorem indep_base_left : ¬ (base α k).Indep θ := fun h ↦ nomatch h
/-- No proof label `θ` is independent of `base α k` on the right. -/
@[simp] theorem indep_base_right : ¬ θ.Indep (base α k) := fun h ↦ nomatch h
/-- Two `sumL` proof labels are independent iff their inner proof labels are independent. -/
@[simp] theorem indep_sumL_sumL : (sumL θ₁).Indep (sumL θ₂) ↔ θ₁.Indep θ₂ :=
  ⟨fun | .sumLL h => h, .sumLL⟩
/-- Two `sumR` proof labels are independent iff their inner proof labels are independent. -/
@[simp] theorem indep_sumR_sumR : (sumR θ₁).Indep (sumR θ₂) ↔ θ₁.Indep θ₂ :=
  ⟨fun | .sumRR h => h, .sumRR⟩
/-- Opposite sum branches `sumL` and `sumR` are never independent. -/
@[simp] theorem indep_sumL_sumR : ¬ (sumL θ₁).Indep (sumR θ₂) := fun h ↦ nomatch h
/-- Opposite sum branches `sumR` and `sumL` are never independent. -/
@[simp] theorem indep_sumR_sumL : ¬ (sumR θ₁).Indep (sumL θ₂) := fun h ↦ nomatch h
/-- `sumL` and `parL` proof labels are never independent. -/
@[simp] theorem indep_sumL_parL : ¬ (sumL θ₁).Indep (parL θ₂) := fun h ↦ nomatch h
/-- `sumL` and `parR` proof labels are never independent. -/
@[simp] theorem indep_sumL_parR : ¬ (sumL θ₁).Indep (parR θ₂) := fun h ↦ nomatch h
/-- `sumL` and `sync` proof labels are never independent. -/
@[simp] theorem indep_sumL_sync : ¬ (sumL θ₁).Indep (sync θL θR) := fun h ↦ nomatch h
/-- `sumR` and `parL` proof labels are never independent. -/
@[simp] theorem indep_sumR_parL : ¬ (sumR θ₁).Indep (parL θ₂) := fun h ↦ nomatch h
/-- `sumR` and `parR` proof labels are never independent. -/
@[simp] theorem indep_sumR_parR : ¬ (sumR θ₁).Indep (parR θ₂) := fun h ↦ nomatch h
/-- `sumR` and `sync` proof labels are never independent. -/
@[simp] theorem indep_sumR_sync : ¬ (sumR θ₁).Indep (sync θL θR) := fun h ↦ nomatch h
/-- `parL` and `sumL` proof labels are never independent. -/
@[simp] theorem indep_parL_sumL : ¬ (parL θ₁).Indep (sumL θ₂) := fun h ↦ nomatch h
/-- `parL` and `sumR` proof labels are never independent. -/
@[simp] theorem indep_parL_sumR : ¬ (parL θ₁).Indep (sumR θ₂) := fun h ↦ nomatch h
/-- `parR` and `sumL` proof labels are never independent. -/
@[simp] theorem indep_parR_sumL : ¬ (parR θ₁).Indep (sumL θ₂) := fun h ↦ nomatch h
/-- `parR` and `sumR` proof labels are never independent. -/
@[simp] theorem indep_parR_sumR : ¬ (parR θ₁).Indep (sumR θ₂) := fun h ↦ nomatch h
/-- `sync` and `sumL` proof labels are never independent. -/
@[simp] theorem indep_sync_sumL : ¬ (sync θL θR).Indep (sumL θ) := fun h ↦ nomatch h
/-- `sync` and `sumR` proof labels are never independent. -/
@[simp] theorem indep_sync_sumR : ¬ (sync θL θR).Indep (sumR θ) := fun h ↦ nomatch h
/-- Two `parL` proof labels are independent iff their inner proof labels are independent. -/
@[simp] theorem indep_parL_parL : (parL θ₁).Indep (parL θ₂) ↔ θ₁.Indep θ₂ :=
  ⟨fun | .parLL h => h, .parLL⟩
/-- Two `parR` proof labels are independent iff their inner proof labels are independent. -/
@[simp] theorem indep_parR_parR : (parR θ₁).Indep (parR θ₂) ↔ θ₁.Indep θ₂ :=
  ⟨fun | .parRR h => h, .parRR⟩
/-- `parL θ₁` and `parR θ₂` are independent iff their keys are distinct. -/
@[simp] theorem indep_parL_parR : (parL θ₁).Indep (parR θ₂) ↔ θ₁.key ≠ θ₂.key :=
  ⟨fun | .parLR h => h, .parLR⟩
/-- `parR θ₁` and `parL θ₂` are independent iff their keys are distinct. -/
@[simp] theorem indep_parR_parL : (parR θ₁).Indep (parL θ₂) ↔ θ₁.key ≠ θ₂.key :=
  ⟨fun | .parRL h => h, .parRL⟩
/-- `parL θ` is independent of `sync θL θR` iff `θ` is independent of `θL`. -/
@[simp] theorem indep_parL_sync : (parL θ).Indep (sync θL θR) ↔ θ.Indep θL :=
  ⟨fun | .syncParLL h => h, .syncParLL⟩
/-- `parR θ` is independent of `sync θL θR` iff `θ` is independent of `θR`. -/
@[simp] theorem indep_parR_sync : (parR θ).Indep (sync θL θR) ↔ θ.Indep θR :=
  ⟨fun | .syncParLR h => h, .syncParLR⟩
/-- `sync θL θR` is independent of `parL θ` iff `θL` is independent of `θ`. -/
@[simp] theorem indep_sync_parL : (sync θL θR).Indep (parL θ) ↔ θL.Indep θ :=
  ⟨fun | .syncParRL h => h, .syncParRL⟩
/-- `sync θL θR` is independent of `parR θ` iff `θR` is independent of `θ`. -/
@[simp] theorem indep_sync_parR : (sync θL θR).Indep (parR θ) ↔ θR.Indep θ :=
  ⟨fun | .syncParRR h => h, .syncParRR⟩
/-- Two `sync` proof labels are independent iff both left and right components are independent. -/
@[simp] theorem indep_sync_sync : (sync θ₁ θ₂).Indep (sync θ₁' θ₂') ↔ θ₁.Indep θ₁' ∧ θ₂.Indep θ₂' :=
  ⟨fun | .syncSync h₁ h₂ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .syncSync h₁ h₂⟩

end

/-! ### 4. Context-Path Congruence, Symmetry, Reflexivity, Irreflexivity, and Non-Totality -/

/-- Applying the same context-path symbol preserves and reflects connectivity. -/
@[simp] theorem conn_applySym_same (s : PathSym) (θ₁ θ₂ : ProofLabel N) :
    (applySym s θ₁).Conn (applySym s θ₂) ↔ θ₁.Conn θ₂ := by cases s <;> simp
/-- Applying the same context-path symbol preserves and reflects dependence. -/
@[simp] theorem dep_applySym_same (s : PathSym) (θ₁ θ₂ : ProofLabel N) :
    (applySym s θ₁).Dep (applySym s θ₂) ↔ θ₁.Dep θ₂ := by cases s <;> simp
/-- Applying the same context-path symbol preserves and reflects independence. -/
@[simp] theorem indep_applySym_same (s : PathSym) (θ₁ θ₂ : ProofLabel N) :
    (applySym s θ₁).Indep (applySym s θ₂) ↔ θ₁.Indep θ₂ := by cases s <;> simp
/-- Prepending a shared context path preserves and reflects connectivity. -/
@[simp] theorem conn_prependPath_same (v : List PathSym) (θ₁ θ₂ : ProofLabel N) :
    (prependPath v θ₁).Conn (prependPath v θ₂) ↔ θ₁.Conn θ₂ := by
  induction v with | nil => rfl | cons s v ih => simp [ih]
/-- Prepending a shared context path preserves and reflects dependence. -/
@[simp] theorem dep_prependPath_same (v : List PathSym) (θ₁ θ₂ : ProofLabel N) :
    (prependPath v θ₁).Dep (prependPath v θ₂) ↔ θ₁.Dep θ₂ := by
  induction v with | nil => rfl | cons s v ih => simp [ih]
/-- Prepending a shared context path preserves and reflects independence. -/
@[simp] theorem indep_prependPath_same (v : List PathSym) (θ₁ θ₂ : ProofLabel N) :
    (prependPath v θ₁).Indep (prependPath v θ₂) ↔ θ₁.Indep θ₂ := by
  induction v with | nil => rfl | cons s v ih => simp [ih]

section
variable {θ₁ θ₂ : ProofLabel N}

/-- Connectivity of proof labels is symmetric. -/
theorem Conn.symm (h : θ₁.Conn θ₂) : θ₂.Conn θ₁ := by induction h <;> simp [*]
/-- Symmetry equivalence for `ProofLabel.Conn`. -/
theorem conn_comm : θ₁.Conn θ₂ ↔ θ₂.Conn θ₁ := ⟨Conn.symm, Conn.symm⟩
/-- Every proof label is connected to itself. -/
@[simp, refl] theorem Conn.refl (θ : ProofLabel N) : θ.Conn θ := by induction θ <;> simp_all

/-- Dependence of proof labels is symmetric. -/
theorem Dep.symm (h : θ₁.Dep θ₂) : θ₂.Dep θ₁ := by
  induction h with
  | syncSyncL _ hc ih => exact .syncSyncL ih hc.symm
  | syncSyncR hc _ ih => exact .syncSyncR hc.symm ih
  | _ => simp_all
/-- Symmetry equivalence for `ProofLabel.Dep`. -/
theorem dep_comm : θ₁.Dep θ₂ ↔ θ₂.Dep θ₁ := ⟨Dep.symm, Dep.symm⟩
/-- Every proof label is dependent with itself. -/
@[simp, refl] theorem Dep.refl (θ : ProofLabel N) : θ.Dep θ := by induction θ <;> simp_all

/-- Independence of proof labels is symmetric. -/
theorem Indep.symm (h : θ₁.Indep θ₂) : θ₂.Indep θ₁ := by induction h <;> simp [*, ne_comm]
/-- Symmetry equivalence for `ProofLabel.Indep`. -/
theorem indep_comm : θ₁.Indep θ₂ ↔ θ₂.Indep θ₁ := ⟨Indep.symm, Indep.symm⟩
/-- Independence of proof labels is irreflexive: no proof label is independent of itself. -/
@[simp] theorem Indep.irrefl (θ : ProofLabel N) : ¬ θ.Indep θ := by induction θ <;> simp_all
/-- Independent proof labels are necessarily distinct. -/
theorem Indep.ne (h : θ₁.Indep θ₂) : θ₁ ≠ θ₂ := fun heq ↦ Indep.irrefl θ₁ (heq ▸ h)

/-- Connectivity is non-total: a sum-tagged base label and a parallel-tagged base label are never
connected. -/
theorem not_conn_sumL_parL_base (α β : Label N) (k m : Key) :
    ¬ (ProofLabel.sumL (.base α k)).Conn (.parL (.base β m)) := conn_sumL_parL

/-- For every channel-name type `N`, there exist valid proof labels that are not connected. -/
theorem exists_valid_not_conn :
    ∃ η₁ η₂ : ProofLabel N, η₁.IsValid ∧ η₂.IsValid ∧ ¬ η₁.Conn η₂ :=
  ⟨.sumL (.base .tau 0), .parL (.base .tau 0), by simp, by simp, conn_sumL_parL⟩

/-! ### 5. Complementarity of Independence and Dependence -/

/-- Every pair of independent proof labels is connected. -/
theorem Indep.conn (h : θ₁.Indep θ₂) : θ₁.Conn θ₂ := by induction h <;> simp [*]
/-- Every pair of dependent proof labels is connected. -/
theorem Dep.conn (h : θ₁.Dep θ₂) : θ₁.Conn θ₂ := by induction h <;> simp [*]
/-- Two proof labels can never be simultaneously dependent and independent. -/
theorem not_dep_and_indep (hd : θ₁.Dep θ₂) (hi : θ₁.Indep θ₂) : False := by
  induction hd <;> simp_all
/-- Independent proof labels are not dependent. -/
theorem Indep.not_dep (hi : θ₁.Indep θ₂) : ¬ θ₁.Dep θ₂ := fun hd ↦ not_dep_and_indep hd hi
/-- Dependent proof labels are not independent. -/
theorem Dep.not_indep (hd : θ₁.Dep θ₂) : ¬ θ₁.Indep θ₂ := fun hi ↦ not_dep_and_indep hd hi

/-- Every pair of connected proof labels is either independent or dependent. -/
theorem Conn.indep_or_dep (hc : θ₁.Conn θ₂) : θ₁.Indep θ₂ ∨ θ₁.Dep θ₂ := by
  induction hc with
  | parLR η₁ η₂ => exact if hk : η₁.key = η₂.key then .inr (.parLR hk) else .inl (.parLR hk)
  | parRL η₁ η₂ => exact if hk : η₁.key = η₂.key then .inr (.parRL hk) else .inl (.parRL hk)
  | syncSync hc₁ hc₂ ih₁ ih₂ =>
    exact ih₁.elim (fun hi₁ ↦ ih₂.imp (.syncSync hi₁) (.syncSyncR hc₁))
      (fun hd₁ ↦ .inr (.syncSyncL hd₁ hc₂))
  | _ => simp_all

/-- Connected proof labels are either independent or dependent, and never both (`Xor`). -/
theorem Conn.xor_indep_dep (hc : θ₁.Conn θ₂) : Xor (θ₁.Indep θ₂) (θ₁.Dep θ₂) :=
  hc.indep_or_dep.imp (fun hi ↦ ⟨hi, hi.not_dep⟩) (fun hd ↦ ⟨hd, hd.not_indep⟩)
/-- Connected proof labels satisfy `(θ₁.Indep θ₂ ∨ θ₁.Dep θ₂) ∧ ¬ (θ₁.Indep θ₂ ∧ θ₁.Dep θ₂)`. -/
theorem Conn.indep_or_dep_and_not_both (hc : θ₁.Conn θ₂) :
    (θ₁.Indep θ₂ ∨ θ₁.Dep θ₂) ∧ ¬ (θ₁.Indep θ₂ ∧ θ₁.Dep θ₂) :=
  ⟨hc.indep_or_dep, fun ⟨hi, hd⟩ ↦ not_dep_and_indep hd hi⟩
/-- Two proof labels are connected if and only if they are either independent or dependent. -/
theorem conn_iff_indep_or_dep : θ₁.Conn θ₂ ↔ θ₁.Indep θ₂ ∨ θ₁.Dep θ₂ :=
  ⟨Conn.indep_or_dep, fun h ↦ h.elim Indep.conn Dep.conn⟩
/-- Two proof labels are connected if and only if `Xor (θ₁.Indep θ₂) (θ₁.Dep θ₂)` holds. -/
theorem conn_iff_xor_indep_dep : θ₁.Conn θ₂ ↔ Xor (θ₁.Indep θ₂) (θ₁.Dep θ₂) :=
  ⟨Conn.xor_indep_dep, fun h ↦ conn_iff_indep_or_dep.mpr h.or⟩
/-- Two proof labels are independent if and only if they are connected and not dependent. -/
theorem indep_iff_conn_and_not_dep : θ₁.Indep θ₂ ↔ θ₁.Conn θ₂ ∧ ¬ θ₁.Dep θ₂ :=
  ⟨fun hi ↦ ⟨hi.conn, hi.not_dep⟩, fun ⟨hc, hnd⟩ ↦ hc.indep_or_dep.resolve_right hnd⟩
/-- Two proof labels are dependent if and only if they are connected and not independent. -/
theorem dep_iff_conn_and_not_indep : θ₁.Dep θ₂ ↔ θ₁.Conn θ₂ ∧ ¬ θ₁.Indep θ₂ :=
  ⟨fun hd ↦ ⟨hd.conn, hd.not_indep⟩, fun ⟨hc, hni⟩ ↦ hc.indep_or_dep.resolve_left hni⟩

/-- Mapping channel names preserves connectivity. -/
theorem Conn.map {M : Type u} (f : N → M) (h : θ₁.Conn θ₂) :
    (θ₁.map f).Conn (θ₂.map f) := by
  induction h <;> simp [*]

/-- Mapping channel names preserves dependence. -/
theorem Dep.map {M : Type u} (f : N → M) (h : θ₁.Dep θ₂) :
    (θ₁.map f).Dep (θ₂.map f) := by
  induction h with
  | syncSyncL _ hc ih => exact .syncSyncL ih (hc.map f)
  | syncSyncR hc _ ih => exact .syncSyncR (hc.map f) ih
  | _ => simp [*]

/-- Mapping channel names preserves independence. -/
theorem Indep.map {M : Type u} (f : N → M) (h : θ₁.Indep θ₂) :
    (θ₁.map f).Indep (θ₂.map f) := by
  induction h <;> simp [*]

/-- Swapping channel names preserves connectivity. -/
theorem Conn.swap [DecidableEq N] (a b : N) (h : θ₁.Conn θ₂) :
    (θ₁.swap a b).Conn (θ₂.swap a b) := h.map (swapName a b)

/-- Swapping channel names preserves dependence. -/
theorem Dep.swap [DecidableEq N] (a b : N) (h : θ₁.Dep θ₂) :
    (θ₁.swap a b).Dep (θ₂.swap a b) := h.map (swapName a b)

/-- Swapping channel names preserves independence. -/
theorem Indep.swap [DecidableEq N] (a b : N) (h : θ₁.Indep θ₂) :
    (θ₁.swap a b).Indep (θ₂.swap a b) := h.map (swapName a b)

/-- Mapping channel names on the left preserves connectivity. -/
theorem Conn.map_left (f : N → N) {θ₁ θ₂ : ProofLabel N}
    (h : (θ₁.map f).Conn θ₂) : ∀ {g : N → N}, (θ₁.map g).Conn θ₂ := by
  intro g
  induction θ₁ generalizing θ₂ with
  | base => simp
  | sumL _ ih => cases θ₂ <;> simp_all
  | sumR _ ih => cases θ₂ <;> simp_all
  | parL _ ih => cases θ₂ <;> simp_all
  | parR _ ih => cases θ₂ <;> simp_all
  | sync _ _ ih₁ ih₂ =>
    cases θ₂ with
    | base => simp
    | sumL | sumR => simp at h
    | parL => simp only [map_sync, conn_sync_parL] at h ⊢; exact ih₁ h
    | parR => simp only [map_sync, conn_sync_parR] at h ⊢; exact ih₂ h
    | sync _ _ =>
      simp only [map_sync, conn_sync_sync] at h ⊢
      exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Connectivity depends only on proof-label structure, invariant under left name maps. -/
theorem conn_map_left_iff (f : N → N) (θ₁ θ₂ : ProofLabel N) :
    (θ₁.map f).Conn θ₂ ↔ θ₁.Conn θ₂ :=
  ⟨fun h ↦ by simpa using h.map_left f (g := id),
   fun h ↦ by simpa using Conn.map_left id (by simpa using h) (g := f)⟩

/-- Connectivity depends only on proof-label structure, invariant under right name maps. -/
theorem conn_map_right_iff (f : N → N) (θ₁ θ₂ : ProofLabel N) :
    θ₁.Conn (θ₂.map f) ↔ θ₁.Conn θ₂ :=
  conn_comm.trans ((conn_map_left_iff f θ₂ θ₁).trans conn_comm)

/-- Swapping channel names on the left preserves and reflects connectivity. -/
@[simp] theorem conn_swap_left_iff [DecidableEq N] (a b : N) (θ₁ θ₂ : ProofLabel N) :
    (θ₁.swap a b).Conn θ₂ ↔ θ₁.Conn θ₂ :=
  conn_map_left_iff (swapName a b) θ₁ θ₂

/-- Swapping channel names on the right preserves and reflects connectivity. -/
@[simp] theorem conn_swap_right_iff [DecidableEq N] (a b : N) (θ₁ θ₂ : ProofLabel N) :
    θ₁.Conn (θ₂.swap a b) ↔ θ₁.Conn θ₂ :=
  conn_map_right_iff (swapName a b) θ₁ θ₂

/-- Swapping channel names preserves and reflects connectivity. -/
theorem conn_swap_iff [DecidableEq N] (a b : N) (θ₁ θ₂ : ProofLabel N) :
    (θ₁.swap a b).Conn (θ₂.swap a b) ↔ θ₁.Conn θ₂ := by simp

/-- Swapping channel names preserves and reflects dependence. -/
@[simp] theorem dep_swap_iff [DecidableEq N] (a b : N) (θ₁ θ₂ : ProofLabel N) :
    (θ₁.swap a b).Dep (θ₂.swap a b) ↔ θ₁.Dep θ₂ :=
  ⟨fun h ↦ by simpa only [ProofLabel.swap_swap] using h.swap a b, Dep.swap a b⟩

/-- Swapping channel names preserves and reflects independence. -/
@[simp] theorem indep_swap_iff [DecidableEq N] (a b : N) (θ₁ θ₂ : ProofLabel N) :
    (θ₁.swap a b).Indep (θ₂.swap a b) ↔ θ₁.Indep θ₂ :=
  ⟨fun h ↦ by simpa only [ProofLabel.swap_swap] using h.swap a b, Indep.swap a b⟩

end

end ProofLabel

/-! ### 6. Causality Relations on Canonical String-Based Proof Labels -/

namespace CanonicalProofLabel

/-- Connectivity relation on canonical proof labels, defined via `toProofLabel`. -/
def Conn (c₁ c₂ : CanonicalProofLabel N) : Prop := c₁.toProofLabel.Conn c₂.toProofLabel
/-- Dependence relation on canonical proof labels, defined via `toProofLabel`. -/
def Dep (c₁ c₂ : CanonicalProofLabel N) : Prop := c₁.toProofLabel.Dep c₂.toProofLabel
/-- Independence relation on canonical proof labels, defined via `toProofLabel`. -/
def Indep (c₁ c₂ : CanonicalProofLabel N) : Prop := c₁.toProofLabel.Indep c₂.toProofLabel

section
variable {c₁ c₂ : CanonicalProofLabel N}

/-- Unfolding characterization of `CanonicalProofLabel.Conn`. -/
theorem conn_iff : c₁.Conn c₂ ↔ c₁.toProofLabel.Conn c₂.toProofLabel := Iff.rfl
/-- Unfolding characterization of `CanonicalProofLabel.Dep`. -/
theorem dep_iff : c₁.Dep c₂ ↔ c₁.toProofLabel.Dep c₂.toProofLabel := Iff.rfl
/-- Unfolding characterization of `CanonicalProofLabel.Indep`. -/
theorem indep_iff : c₁.Indep c₂ ↔ c₁.toProofLabel.Indep c₂.toProofLabel := Iff.rfl
/-- `toProofLabel` preserves and reflects connectivity. -/
@[simp] theorem toProofLabel_conn_iff : c₁.toProofLabel.Conn c₂.toProofLabel ↔ c₁.Conn c₂ := Iff.rfl
/-- `toProofLabel` preserves and reflects dependence. -/
@[simp] theorem toProofLabel_dep_iff : c₁.toProofLabel.Dep c₂.toProofLabel ↔ c₁.Dep c₂ := Iff.rfl
/-- `toProofLabel` preserves and reflects independence. -/
@[simp] theorem toProofLabel_indep_iff :
    c₁.toProofLabel.Indep c₂.toProofLabel ↔ c₁.Indep c₂ := Iff.rfl

private theorem toProofLabel_validProofLabelEquivCanonical
    (θ : {θ : ProofLabel N // θ.IsValid}) :
    (validProofLabelEquivCanonical θ).toProofLabel = θ.1 :=
  congrArg Subtype.val (validProofLabelEquivCanonical.symm_apply_apply θ)

/-- `toCanonical` preserves and reflects connectivity on valid proof labels. -/
@[simp] theorem toCanonical_conn_iff {θ₁ θ₂ : ProofLabel N} (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) :
    (θ₁.toCanonical h₁).Conn (θ₂.toCanonical h₂) ↔ θ₁.Conn θ₂ := by
  rw [← toProofLabel_conn_iff, ProofLabel.toProofLabel_toCanonical,
    ProofLabel.toProofLabel_toCanonical]
/-- `toCanonical` preserves and reflects dependence on valid proof labels. -/
@[simp] theorem toCanonical_dep_iff {θ₁ θ₂ : ProofLabel N} (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) :
    (θ₁.toCanonical h₁).Dep (θ₂.toCanonical h₂) ↔ θ₁.Dep θ₂ := by
  rw [← toProofLabel_dep_iff, ProofLabel.toProofLabel_toCanonical,
    ProofLabel.toProofLabel_toCanonical]
/-- `toCanonical` preserves and reflects independence on valid proof labels. -/
@[simp] theorem toCanonical_indep_iff {θ₁ θ₂ : ProofLabel N} (h₁ : θ₁.IsValid) (h₂ : θ₂.IsValid) :
    (θ₁.toCanonical h₁).Indep (θ₂.toCanonical h₂) ↔ θ₁.Indep θ₂ := by
  rw [← toProofLabel_indep_iff, ProofLabel.toProofLabel_toCanonical,
    ProofLabel.toProofLabel_toCanonical]
/-- `validProofLabelEquivCanonical` preserves and reflects connectivity. -/
@[simp] theorem validProofLabelEquivCanonical_conn_iff (θ₁ θ₂ : {θ : ProofLabel N // θ.IsValid}) :
    (validProofLabelEquivCanonical θ₁).Conn (validProofLabelEquivCanonical θ₂) ↔
      θ₁.1.Conn θ₂.1 := by
  rw [← toProofLabel_conn_iff, toProofLabel_validProofLabelEquivCanonical,
    toProofLabel_validProofLabelEquivCanonical]
/-- `validProofLabelEquivCanonical` preserves and reflects dependence. -/
@[simp] theorem validProofLabelEquivCanonical_dep_iff (θ₁ θ₂ : {θ : ProofLabel N // θ.IsValid}) :
    (validProofLabelEquivCanonical θ₁).Dep (validProofLabelEquivCanonical θ₂) ↔
      θ₁.1.Dep θ₂.1 := by
  rw [← toProofLabel_dep_iff, toProofLabel_validProofLabelEquivCanonical,
    toProofLabel_validProofLabelEquivCanonical]
/-- `validProofLabelEquivCanonical` preserves and reflects independence. -/
@[simp] theorem validProofLabelEquivCanonical_indep_iff (θ₁ θ₂ : {θ : ProofLabel N // θ.IsValid}) :
    (validProofLabelEquivCanonical θ₁).Indep (validProofLabelEquivCanonical θ₂) ↔
      θ₁.1.Indep θ₂.1 := by
  rw [← toProofLabel_indep_iff, toProofLabel_validProofLabelEquivCanonical,
    toProofLabel_validProofLabelEquivCanonical]

/-- Symmetry of `CanonicalProofLabel.Conn`. -/
theorem Conn.symm (h : c₁.Conn c₂) : c₂.Conn c₁ := ProofLabel.Conn.symm h
/-- Symmetry equivalence for `CanonicalProofLabel.Conn`. -/
theorem conn_comm : c₁.Conn c₂ ↔ c₂.Conn c₁ := ⟨Conn.symm, Conn.symm⟩
/-- Reflexivity of `CanonicalProofLabel.Conn`. -/
@[simp, refl] theorem Conn.refl (c : CanonicalProofLabel N) : c.Conn c :=
  ProofLabel.Conn.refl c.toProofLabel
/-- Symmetry of `CanonicalProofLabel.Dep`. -/
theorem Dep.symm (h : c₁.Dep c₂) : c₂.Dep c₁ := ProofLabel.Dep.symm h
/-- Symmetry equivalence for `CanonicalProofLabel.Dep`. -/
theorem dep_comm : c₁.Dep c₂ ↔ c₂.Dep c₁ := ⟨Dep.symm, Dep.symm⟩
/-- Reflexivity of `CanonicalProofLabel.Dep`. -/
@[simp, refl] theorem Dep.refl (c : CanonicalProofLabel N) : c.Dep c :=
  ProofLabel.Dep.refl c.toProofLabel
/-- Symmetry of `CanonicalProofLabel.Indep`. -/
theorem Indep.symm (h : c₁.Indep c₂) : c₂.Indep c₁ := ProofLabel.Indep.symm h
/-- Symmetry equivalence for `CanonicalProofLabel.Indep`. -/
theorem indep_comm : c₁.Indep c₂ ↔ c₂.Indep c₁ := ⟨Indep.symm, Indep.symm⟩
/-- Irreflexivity of `CanonicalProofLabel.Indep`. -/
@[simp] theorem Indep.irrefl (c : CanonicalProofLabel N) : ¬ c.Indep c :=
  ProofLabel.Indep.irrefl c.toProofLabel
/-- Independent canonical proof labels are distinct. -/
theorem Indep.ne (h : c₁.Indep c₂) : c₁ ≠ c₂ := fun heq ↦ Indep.irrefl c₁ (heq ▸ h)
/-- Independent canonical proof labels are connected. -/
theorem Indep.conn (h : c₁.Indep c₂) : c₁.Conn c₂ := ProofLabel.Indep.conn h
/-- Dependent canonical proof labels are connected. -/
theorem Dep.conn (h : c₁.Dep c₂) : c₁.Conn c₂ := ProofLabel.Dep.conn h
/-- Canonical proof labels cannot be both dependent and independent. -/
theorem not_dep_and_indep (hd : c₁.Dep c₂) (hi : c₁.Indep c₂) : False :=
  ProofLabel.not_dep_and_indep hd hi
/-- Independent canonical proof labels are not dependent. -/
theorem Indep.not_dep (hi : c₁.Indep c₂) : ¬ c₁.Dep c₂ := ProofLabel.Indep.not_dep hi
/-- Dependent canonical proof labels are not independent. -/
theorem Dep.not_indep (hd : c₁.Dep c₂) : ¬ c₁.Indep c₂ := ProofLabel.Dep.not_indep hd
/-- Connected canonical proof labels are either independent or dependent. -/
theorem Conn.indep_or_dep (hc : c₁.Conn c₂) : c₁.Indep c₂ ∨ c₁.Dep c₂ :=
  ProofLabel.Conn.indep_or_dep hc
/-- Connected canonical proof labels satisfy exclusive-or between independence and dependence. -/
theorem Conn.xor_indep_dep (hc : c₁.Conn c₂) : Xor (c₁.Indep c₂) (c₁.Dep c₂) :=
  ProofLabel.Conn.xor_indep_dep hc
/-- Connected canonical proof labels are independent or dependent, and never both. -/
theorem Conn.indep_or_dep_and_not_both (hc : c₁.Conn c₂) :
    (c₁.Indep c₂ ∨ c₁.Dep c₂) ∧ ¬ (c₁.Indep c₂ ∧ c₁.Dep c₂) :=
  ProofLabel.Conn.indep_or_dep_and_not_both hc
/-- Canonical connectivity is equivalent to the disjunction of independence and dependence. -/
theorem conn_iff_indep_or_dep : c₁.Conn c₂ ↔ c₁.Indep c₂ ∨ c₁.Dep c₂ :=
  ProofLabel.conn_iff_indep_or_dep
/-- Canonical independence is equivalent to connectivity without dependence. -/
theorem indep_iff_conn_and_not_dep : c₁.Indep c₂ ↔ c₁.Conn c₂ ∧ ¬ c₁.Dep c₂ :=
  ProofLabel.indep_iff_conn_and_not_dep
/-- Canonical dependence is equivalent to connectivity without independence. -/
theorem dep_iff_conn_and_not_indep : c₁.Dep c₂ ↔ c₁.Conn c₂ ∧ ¬ c₁.Indep c₂ :=
  ProofLabel.dep_iff_conn_and_not_indep

end

end CanonicalProofLabel

/-! ### 7. Concrete Parallel Independence and Sequential Dependence Examples -/

/-- Toggling visual mode `m` on the left parallel branch with key `k₁` and switching language `l`
on the right parallel branch with distinct key `k₂` yield independent proof labels. -/
theorem indep_exampleTwo (m l : N) {k₁ k₂ : Key} (hk : k₁ ≠ k₂) :
    ProofLabel.Indep (.parL (.base (.inp m) k₁)) (.parR (.base (.inp l) k₂)) :=
  .parLR hk

/-- Executing sequential input actions `a` (key `k`) and `b` (key `n`) on the left component of a
parallel composition yields causally dependent proof labels. -/
theorem dep_exampleTwo (a b : N) (k n : Key) :
    ProofLabel.Dep (.parL (.base (.inp a) k)) (.parL (.base (.inp b) n)) :=
  .parLL (.actL (.inp a) k (.base (.inp b) n))

/-- Sharpness companion to `indep_exampleTwo`: when both parallel branches reuse the same key `k`,
the resulting proof labels are dependent rather than independent. -/
theorem dep_exampleTwo_same_key (m l : N) (k : Key) :
    ProofLabel.Dep (.parL (.base (.inp m) k)) (.parR (.base (.inp l) k)) :=
  .parLR rfl

end Papers.arxiv_2508_13612
