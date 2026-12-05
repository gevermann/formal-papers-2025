module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GreedyBasis.Basic
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Higher-Order Schreier Families, Ordinal Tree Rank, and Uniform Boundedness

Formalizes Sections 1–3 of Mark Shiliaev, *On Unconditionality and Higher-Order Schreier
Unconditionality* (`arXiv:2510.02783`):

1. **Higher-order Schreier families** (`SchreierStep`, `SchreierFamilyRaw`, `ApproxSystem`,
   `SchreierFamily`): recursive definition of $S_\alpha$ for $\alpha < \omega_1$ on `0`-indexed
   `ℕ` (so index `n : ℕ` corresponds to `n + 1` in `1`-indexed $\mathbb{N}$), hereditariness,
   almost-inclusion $S_\alpha \cap \mathcal{P}(\mathbb{N}_{\ge N}) \subseteq S_\beta$ for
   $\alpha < \beta < \omega_1$, and the `0`-indexed `n = 0` (`1`-indexed `n = 1`) obstruction
   `{0, 1} ∉ S_α`.
2. **Ordinal tree graph and rank function** (`OrientedTreeEdge`, `OrientedTreePath`,
   `treeRank`, `treeRank_eq_sSup_paths`): the directed graph $G_n$ on ordinals, its path-maximum
   successor-edge count $F(n, \alpha)$, Lemma 2.1 (`F3Prop`), Corollary 2.2 (`F_more_than_m`),
   Lemma 2.3 (`F_ordered`), and Corollary 2.4 (`tendsto_treeRank_atTop`).
3. **Relationship between $F(n, \alpha)$ and $S_\alpha$** (Section 3): Lemma 3.1 (`unb_F`: sharp
   for `1 ≤ n`, corresponding to `1`-indexed `n ≥ 2`), Definition 3.2 (`IsUniformlyBounded`),
   Definition 3.3 (`treeRankFamily`), Lemma 3.4 (`bound_F`), and Corollary 3.5 (`3Main`).

## Main declarations

- `IsHereditaryFamily`, `IsAlmostSubset`, `SchreierZero`, `SchreierStep`, `SchreierFamilyRaw`,
  `ApproxSystem`, `SchreierFamily`, `isHereditaryFamily_schreierFamily`,
  `isAlmostSubset_schreierFamily`, `not_mem_schreierFamily_zero_one`
- `OrientedTreeEdge`, `OrientedTreePath`, `treeRank`, `treeRank_eq_sSup_paths`,
  `treeRank_zero`, `treeRank_succ`, `treeRank_add_one`, `treeRank_limit`, `le_treeRank_add_nat`,
  `eventually_treeRank_lt_of_lt`, `tendsto_treeRank_omega_atTop`, `tendsto_treeRank_atTop`
- `Icc_add_treeRank_mem_schreierFamily`, `iUnion_schreierFamily_of_unbounded_treeRank`,
  `IsUniformlyBounded`, `isUniformlyBounded_iff_isEventuallyBoundedSeq`, `treeRankFamily`,
  `isUniformlyBounded_treeRankFamily_of_bddAbove`, `exists_tail_subset_iUnion_schreierFamily`

## Source correspondence

- `main.tex:199-206`: `SchreierZero`, `SchreierStep`, `SchreierFamilyRaw`, `ApproxSystem`,
  `SchreierFamily`
- `main.tex:251-255`: `IsUniformlyBounded`
- `main.tex:280-333`:
  `OrientedTreeEdge`, `OrientedTreePath`, `treeRank`, `treeRank_eq_sSup_paths`,
  `treeRank_zero`, `treeRank_succ`, `treeRank_limit`, `le_treeRank_add_nat`,
  `eventually_treeRank_lt_of_lt`, `tendsto_treeRank_atTop`
- `main.tex:339-368`:
  `iUnion_schreierFamily_of_unbounded_treeRank`, `treeRankFamily`,
  `isUniformlyBounded_treeRankFamily_of_bddAbove`, `exists_tail_subset_iUnion_schreierFamily`

## Formalization Notes

- Lemma 3.1 (`\label{unb_F}`, `main.tex:339-345`) claims that for every $n \in \mathbb{N}$ and
  $A \subseteq \omega_1$ with $\sup_{\alpha \in A} F(n, \alpha) = \infty$,
  $\mathcal{P}_{<\infty}(\mathbb{N}_{\ge n}) \subseteq \bigcup_{\alpha \in A} S_\alpha$, via
  $\{n, \dots, n + F(n, \alpha)\} \in S_\alpha$. At the minimum index (`1`-indexed $n = 1$,
  corresponding to `0`-indexed `n = 0`), $\{1, 2\} \notin \bigcup_{\alpha < \omega_1} S_\alpha$
  (`not_mem_schreierFamily_zero_one`) even though $\sup_{\alpha < \omega_1} F(1, \alpha) = \infty$.
  The lemma holds sharply for all `1`-indexed $n \ge 2$ (`0`-indexed `1 ≤ n`), as formalized in
  `iUnion_schreierFamily_of_unbounded_treeRank`.
-/

public section

open Filter Finset Function Set
open scoped Cardinal Ordinal Topology

namespace Papers.arxiv_2510_02783

/-! ### Section 1: Hereditary families and higher-order Schreier families -/

/-- A family `ℱ` of finite subsets of `ℕ` is *hereditary* if it is closed under subsets. -/
def IsHereditaryFamily (ℱ : Set (Finset ℕ)) : Prop :=
  ∀ ⦃A B : Finset ℕ⦄, B ∈ ℱ → A ⊆ B → A ∈ ℱ

theorem isHereditaryFamily_def (ℱ : Set (Finset ℕ)) :
    IsHereditaryFamily ℱ ↔ ∀ ⦃A B : Finset ℕ⦄, B ∈ ℱ → A ⊆ B → A ∈ ℱ := Iff.rfl

@[simp, grind =]
theorem isHereditaryFamily_iff {ℱ : Set (Finset ℕ)} :
    IsHereditaryFamily ℱ ↔ ∀ ⦃A B : Finset ℕ⦄, B ∈ ℱ → A ⊆ B → A ∈ ℱ := Iff.rfl

/-- Almost-inclusion of families of finite subsets of `ℕ`: `ℱ₁` is contained in `ℱ₂` on subsets
supported in `{n : ℕ | N ≤ n}` for some threshold `N : ℕ`. -/
def IsAlmostSubset (ℱ₁ ℱ₂ : Set (Finset ℕ)) : Prop :=
  ∃ N : ℕ, ∀ E ∈ ℱ₁, (∀ x ∈ E, N ≤ x) → E ∈ ℱ₂

theorem isAlmostSubset_def (ℱ₁ ℱ₂ : Set (Finset ℕ)) :
    IsAlmostSubset ℱ₁ ℱ₂ ↔ ∃ N : ℕ, ∀ E ∈ ℱ₁, (∀ x ∈ E, N ≤ x) → E ∈ ℱ₂ := Iff.rfl

@[simp, grind =]
theorem isAlmostSubset_iff {ℱ₁ ℱ₂ : Set (Finset ℕ)} :
    IsAlmostSubset ℱ₁ ℱ₂ ↔ ∃ N : ℕ, ∀ E ∈ ℱ₁, (∀ x ∈ E, N ≤ x) → E ∈ ℱ₂ := Iff.rfl

/-- The base Schreier family `S_0` consisting of the empty set and all singletons. -/
def SchreierZero : Set (Finset ℕ) := {E : Finset ℕ | E.card ≤ 1}

theorem schreierZero_def : SchreierZero = {E : Finset ℕ | E.card ≤ 1} := by rw [SchreierZero]

@[simp, grind =]
theorem mem_schreierZero_iff {E : Finset ℕ} : E ∈ SchreierZero ↔ E.card ≤ 1 := Iff.rfl

theorem empty_mem_schreierZero : (∅ : Finset ℕ) ∈ SchreierZero := by simp

theorem singleton_mem_schreierZero (x : ℕ) : ({x} : Finset ℕ) ∈ SchreierZero := by simp

theorem isHereditaryFamily_schreierZero : IsHereditaryFamily SchreierZero :=
  fun _ _ hB hAB ↦ (Finset.card_le_card hAB).trans hB

/-- The successor Schreier operation `S_{γ + 1}` built from a family `ℱ`: unions
`⋃ i : Fin m, B i` with `B i ∈ ℱ`, `m ≤ x + 1` for all `x ∈ B i` (`1`-indexed `m ≤ B_i`),
and `B 0 < B 1 < ... < B (m - 1)`. -/
def SchreierStep (ℱ : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {E : Finset ℕ | ∃ (m : ℕ) (B : Fin m → Finset ℕ),
    (∀ i : Fin m, B i ∈ ℱ) ∧
    (∀ i : Fin m, ∀ x ∈ B i, m ≤ x + 1) ∧
    (∀ i j : Fin m, i < j → GreedyBasis.FinsetLt (B i) (B j)) ∧
    Finset.univ.biUnion B = E}

theorem schreierStep_def (ℱ : Set (Finset ℕ)) :
    SchreierStep ℱ = {E : Finset ℕ | ∃ (m : ℕ) (B : Fin m → Finset ℕ),
      (∀ i : Fin m, B i ∈ ℱ) ∧
      (∀ i : Fin m, ∀ x ∈ B i, m ≤ x + 1) ∧
      (∀ i j : Fin m, i < j → GreedyBasis.FinsetLt (B i) (B j)) ∧
      Finset.univ.biUnion B = E} := by rw [SchreierStep]

@[simp, grind =]
theorem mem_schreierStep_iff {ℱ : Set (Finset ℕ)} {E : Finset ℕ} :
    E ∈ SchreierStep ℱ ↔ ∃ (m : ℕ) (B : Fin m → Finset ℕ),
      (∀ i : Fin m, B i ∈ ℱ) ∧
      (∀ i : Fin m, ∀ x ∈ B i, m ≤ x + 1) ∧
      (∀ i j : Fin m, i < j → GreedyBasis.FinsetLt (B i) (B j)) ∧
      Finset.univ.biUnion B = E := Iff.rfl

theorem empty_mem_schreierStep (ℱ : Set (Finset ℕ)) : (∅ : Finset ℕ) ∈ SchreierStep ℱ :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩

theorem mem_schreierStep_of_mem {ℱ : Set (Finset ℕ)} {E : Finset ℕ} (hE : E ∈ ℱ) :
    E ∈ SchreierStep ℱ :=
  ⟨1, fun _ ↦ E, fun _ ↦ hE, fun _ _ _ ↦ Nat.succ_pos _, fun i j hij ↦ absurd hij (by omega),
    by simp⟩

theorem schreierStep_mono {ℱ₁ ℱ₂ : Set (Finset ℕ)} (h : ℱ₁ ⊆ ℱ₂) :
    SchreierStep ℱ₁ ⊆ SchreierStep ℱ₂ := by
  rintro E ⟨m, B, hB, hmin, hlt, rfl⟩
  exact ⟨m, B, fun i ↦ h (hB i), hmin, hlt, rfl⟩

theorem isHereditaryFamily_schreierStep {ℱ : Set (Finset ℕ)} (hℱ : IsHereditaryFamily ℱ) :
    IsHereditaryFamily (SchreierStep ℱ) := by
  classical
  rintro A B ⟨m, E, hE, hmin, hlt, rfl⟩ hAB
  refine ⟨m, fun i ↦ E i ∩ A, fun i ↦ hℱ (hE i) Finset.inter_subset_left, ?_, ?_, ?_⟩
  · intro i x hx
    exact hmin i x (Finset.mem_inter.mp hx).1
  · intro i j hij
    rw [GreedyBasis.finsetLt_iff]
    intro a ha b hb
    exact (GreedyBasis.finsetLt_iff _ _).mp (hlt i j hij) a
      (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨i, hxE, hxA⟩; exact hxA
    · intro hxA
      obtain ⟨i, _, hxE⟩ := Finset.mem_biUnion.mp (hAB hxA)
      exact ⟨i, hxE, hxA⟩

/-- Inductive step from Lemma 3.1: for `1 ≤ n` (`1`-indexed `n ≥ 2`),
adjoining `k + 1` to `[n, k] ∈ ℱ` yields `[n, k + 1] ∈ SchreierStep ℱ`. -/
theorem Icc_succ_mem_schreierStep {ℱ : Set (Finset ℕ)} (h₀ : ∀ x : ℕ, ({x} : Finset ℕ) ∈ ℱ)
    {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) (hmem : Finset.Icc n k ∈ ℱ) :
    Finset.Icc n (k + 1) ∈ SchreierStep ℱ := by
  let B : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then Finset.Icc n k else {k + 1}
  refine ⟨2, B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [B, hmem, h₀]
  · intro i x hx
    fin_cases i
    · dsimp [B] at hx; rw [Finset.mem_Icc] at hx; omega
    · dsimp [B] at hx; rw [Finset.mem_singleton] at hx; omega
  · intro i j hij
    rw [GreedyBasis.finsetLt_iff]
    intro a ha b hb
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp [B] at ha hb
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_singleton] at hb
    omega
  · ext x
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Finset.mem_Icc, Finset.mem_singleton]
    omega

/-- Transfinite Schreier hierarchy `SchreierFamilyRaw approx α` parameterized by an arbitrary
assignment `approx : Ordinal.{0} → ℕ → Ordinal.{0}` of approximating sequences at limit
ordinals. -/
noncomputable def SchreierFamilyRaw (approx : Ordinal.{0} → ℕ → Ordinal.{0})
    (α : Ordinal.{0}) : Set (Finset ℕ) :=
  Ordinal.limitRecOn α
    SchreierZero
    (fun _ ih ↦ SchreierStep ih)
    (fun β _ ih ↦ {E : Finset ℕ | ∃ m : ℕ, (∀ x ∈ E, m ≤ x) ∧
      ∃ hlt : approx β m < β, E ∈ ih (approx β m) hlt})

theorem schreierFamilyRaw_zero (approx : Ordinal.{0} → ℕ → Ordinal.{0}) :
    SchreierFamilyRaw approx 0 = SchreierZero := by
  rw [SchreierFamilyRaw, Ordinal.limitRecOn_zero]

theorem schreierFamilyRaw_add_one (approx : Ordinal.{0} → ℕ → Ordinal.{0}) (γ : Ordinal.{0}) :
    SchreierFamilyRaw approx (γ + 1) = SchreierStep (SchreierFamilyRaw approx γ) := by
  rw [SchreierFamilyRaw, Ordinal.limitRecOn_add_one]; rfl

theorem schreierFamilyRaw_limit (approx : Ordinal.{0} → ℕ → Ordinal.{0}) {β : Ordinal.{0}}
    (hβ : Order.IsSuccLimit β) :
    SchreierFamilyRaw approx β =
      {E : Finset ℕ | ∃ m : ℕ, (∀ x ∈ E, m ≤ x) ∧
        ∃ _ : approx β m < β, E ∈ SchreierFamilyRaw approx (approx β m)} := by
  rw [SchreierFamilyRaw, Ordinal.limitRecOn_limit _ _ _ _ hβ]; rfl

/-- A coherent system of approximating sequences for countable limit ordinals `< ω₁`
(`main.tex:204-206`): for every countable limit ordinal `β`, `approx β` is a strictly increasing
sequence of successor ordinals with supremum `β` and `S_{approx β n} ⊆ S_{approx β (n + 1)}`. -/
structure ApproxSystem where
  /-- Assignment of approximating sequences `ℕ → Ordinal.{0}` at limit ordinals. -/
  approx : Ordinal.{0} → ℕ → Ordinal.{0}
  /-- Every term `approx β n` at any limit ordinal `β` lies strictly below `β`. -/
  approx_lt : ∀ β : Ordinal.{0}, Order.IsSuccLimit β → ∀ n : ℕ, approx β n < β
  /-- Every term `approx β n` for a countable limit ordinal `β` is a successor ordinal. -/
  isSucc : ∀ β < ω₁, Order.IsSuccLimit β → ∀ n : ℕ, ∃ γ : Ordinal.{0},
    approx β n = Order.succ γ
  /-- `approx β` is strictly increasing for every countable limit ordinal `β`. -/
  strictMono : ∀ β < ω₁, Order.IsSuccLimit β → StrictMono (approx β)
  /-- `⨆ n, approx β n = β` for every countable limit ordinal `β`. -/
  iSup_eq : ∀ β < ω₁, Order.IsSuccLimit β → ⨆ n : ℕ, approx β n = β
  /-- Monotonicity `S_{approx β n} ⊆ S_{approx β (n + 1)}` along each approximating sequence. -/
  schreier_mono : ∀ β < ω₁, Order.IsSuccLimit β → ∀ n : ℕ,
    SchreierFamilyRaw approx (approx β n) ⊆ SchreierFamilyRaw approx (approx β (n + 1))

/-- The higher-order Schreier family `S_α` (`α < ω₁`) associated with an approximating system
`sys : ApproxSystem`. -/
noncomputable def SchreierFamily (sys : ApproxSystem) (α : Ordinal.{0}) : Set (Finset ℕ) :=
  SchreierFamilyRaw sys.approx α

theorem schreierFamily_zero (sys : ApproxSystem) :
    SchreierFamily sys 0 = SchreierZero :=
  schreierFamilyRaw_zero sys.approx

theorem schreierFamily_add_one (sys : ApproxSystem) (γ : Ordinal.{0}) :
    SchreierFamily sys (γ + 1) = SchreierStep (SchreierFamily sys γ) :=
  schreierFamilyRaw_add_one sys.approx γ

theorem schreierFamily_succ (sys : ApproxSystem) (γ : Ordinal.{0}) :
    SchreierFamily sys (Order.succ γ) = SchreierStep (SchreierFamily sys γ) := by
  rw [Order.succ_eq_add_one, schreierFamily_add_one]

theorem schreierFamily_limit (sys : ApproxSystem) {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    SchreierFamily sys β =
      {E : Finset ℕ | ∃ m : ℕ, (∀ x ∈ E, m ≤ x) ∧ E ∈ SchreierFamily sys (sys.approx β m)} := by
  ext E
  simp only [SchreierFamily, schreierFamilyRaw_limit sys.approx hβ, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hm, _, hE⟩ ↦ ⟨m, hm, hE⟩, fun ⟨m, hm, hE⟩ ↦ ⟨m, hm, sys.approx_lt β hβ m, hE⟩⟩

/-- Every Schreier family `S_α` is hereditary. -/
theorem isHereditaryFamily_schreierFamily (sys : ApproxSystem) (α : Ordinal.{0}) :
    IsHereditaryFamily (SchreierFamily sys α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamily_zero]; exact isHereditaryFamily_schreierZero
  | add_one γ ih => rw [schreierFamily_add_one]; exact isHereditaryFamily_schreierStep ih
  | limit β hβ ih =>
    intro A B hB hAB
    rw [schreierFamily_limit sys hβ] at hB ⊢
    obtain ⟨m, hm, hBm⟩ := hB
    exact ⟨m, fun x hx ↦ hm x (hAB hx), ih _ (sys.approx_lt β hβ m) hBm hAB⟩

theorem empty_mem_schreierFamily (sys : ApproxSystem) (α : Ordinal.{0}) :
    (∅ : Finset ℕ) ∈ SchreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamily_zero]; exact empty_mem_schreierZero
  | add_one γ _ => rw [schreierFamily_add_one]; exact empty_mem_schreierStep _
  | limit β hβ ih =>
    rw [schreierFamily_limit sys hβ]
    exact ⟨0, by simp, ih _ (sys.approx_lt β hβ 0)⟩

theorem singleton_mem_schreierFamily (sys : ApproxSystem) (x : ℕ) (α : Ordinal.{0}) :
    ({x} : Finset ℕ) ∈ SchreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [schreierFamily_zero]; exact singleton_mem_schreierZero x
  | add_one γ ih => rw [schreierFamily_add_one]; exact mem_schreierStep_of_mem ih
  | limit β hβ ih =>
    rw [schreierFamily_limit sys hβ]
    exact ⟨0, by simp, ih _ (sys.approx_lt β hβ 0)⟩

/-- Only `{0}` and `∅` belong to `S_α` when `0` is present (`1`-indexed index `1`). -/
theorem mem_schreierFamily_zero_subset (sys : ApproxSystem) (α : Ordinal.{0}) :
    ∀ E ∈ SchreierFamily sys α, 0 ∈ E → E ⊆ {0} := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro E hE h0
    rw [schreierFamily_zero, mem_schreierZero_iff] at hE
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hne
    have h2 : ({0, x} : Finset ℕ).card ≤ E.card :=
      Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hx))
    rw [Finset.card_pair (Ne.symm hne)] at h2
    omega
  | add_one γ ih =>
    intro E hE h0
    rw [schreierFamily_add_one, mem_schreierStep_iff] at hE
    obtain ⟨m, B, hB, hmin, _, rfl⟩ := hE
    obtain ⟨i₀, _, h0i⟩ := Finset.mem_biUnion.mp h0
    have hm1 : m ≤ 1 := hmin i₀ 0 h0i
    have hm0 : m = 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Fin.elim0 i₀
      · omega
    subst hm0
    have hBi : B i₀ ⊆ {0} := ih (B i₀) (hB i₀) h0i
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    have hj : j = i₀ := Subsingleton.elim j i₀
    exact hBi (hj ▸ hxj)
  | limit β hβ ih =>
    intro E hE h0
    rw [schreierFamily_limit sys hβ] at hE
    obtain ⟨m, hm, hEm⟩ := hE
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hm 0 h0)
    subst hm0
    exact ih _ (sys.approx_lt β hβ 0) E hEm h0

/-- Counterexample witnessing the erratum in Lemma 3.1 at `0`-indexed `n = 0`
(`1`-indexed `n = 1`): `{0, 1}` does not belong to `S_α` for any `α`. -/
theorem not_mem_schreierFamily_zero_one (sys : ApproxSystem) (α : Ordinal.{0}) :
    ({0, 1} : Finset ℕ) ∉ SchreierFamily sys α := by
  intro hmem
  have hsub := mem_schreierFamily_zero_subset sys α {0, 1} hmem (by simp)
  have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := hsub (by simp)
  simp at h1

/-- Every family `S_α` is *almost contained* in `S_β` whenever `α < β < ω₁`. -/
theorem isAlmostSubset_schreierFamily (sys : ApproxSystem) :
    ∀ β < ω₁, ∀ α < β, IsAlmostSubset (SchreierFamily sys α) (SchreierFamily sys β) := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => intro _ α hα; exact absurd hα (not_lt_bot)
  | add_one γ ih =>
    intro hγ α hα
    have hγ₁ : γ < ω₁ := (Order.lt_succ γ).trans hγ
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hα
    rcases lt_or_eq_of_le hα with hlt | rfl
    · obtain ⟨N, hN⟩ := ih hγ₁ α hlt
      refine ⟨N, fun E hE hmin ↦ ?_⟩
      rw [schreierFamily_add_one]
      exact mem_schreierStep_of_mem (hN E hE hmin)
    · refine ⟨0, fun E hE _ ↦ ?_⟩
      rw [schreierFamily_add_one]
      exact mem_schreierStep_of_mem hE
  | limit β hβ ih =>
    intro hβ₁ α hα
    have hlt_sup : α < ⨆ n : ℕ, sys.approx β n := (sys.iSup_eq β hβ₁ hβ).symm ▸ hα
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
    have hk_lt : sys.approx β k < β := sys.approx_lt β hβ k
    obtain ⟨N₀, hN₀⟩ := ih (sys.approx β k) hk_lt (hk_lt.trans hβ₁) α hk
    refine ⟨max N₀ k, fun E hE hmin ↦ ?_⟩
    rw [schreierFamily_limit sys hβ]
    refine ⟨k, fun x hx ↦ (le_max_right N₀ k).trans (hmin x hx), ?_⟩
    exact hN₀ E hE fun x hx ↦ (le_max_left N₀ k).trans (hmin x hx)

/-! ### Section 2: Ordinal tree graph $G_n$ and rank function $F(n, \alpha)$ -/

/-- Directed edges in the ordinal tree graph `G_n` (`main.tex:280-282`):
- successor edge `succ α`: from `α + 1` to `α`;
- limit edge `limit β m` (`m ≤ n`): from a limit ordinal `β` to `sys.approx β m`. -/
inductive OrientedTreeEdge (sys : ApproxSystem) (n : ℕ) : Ordinal.{0} → Ordinal.{0} → Type 2
  | succ (δ : Ordinal.{0}) : OrientedTreeEdge sys n (δ + 1) δ
  | limit {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) {m : ℕ} (hm : m ≤ n) :
      OrientedTreeEdge sys n β (sys.approx β m)

/-- Boolean flag distinguishing successor edges (`true`) from limit edges (`false`). -/
def OrientedTreeEdge.isSuccEdge {sys : ApproxSystem} {n : ℕ} {α β : Ordinal.{0}} :
    OrientedTreeEdge sys n α β → Bool
  | .succ _ => true
  | .limit _ _ => false

/-- Directed paths from `α` to `β` in `G_n`, recording the number of successor edges traversed. -/
inductive OrientedTreePath (sys : ApproxSystem) (n : ℕ) : Ordinal.{0} → Ordinal.{0} → ℕ → Prop
  | refl (α : Ordinal.{0}) : OrientedTreePath sys n α α 0
  | step {α β γ : Ordinal.{0}} {k : ℕ} (e : OrientedTreeEdge sys n α β)
      (p : OrientedTreePath sys n β γ k) :
      OrientedTreePath sys n α γ (if e.isSuccEdge then k + 1 else k)

theorem OrientedTreeEdge.lt {sys : ApproxSystem} {n : ℕ} {α β : Ordinal.{0}}
    (e : OrientedTreeEdge sys n α β) : β < α := by
  cases e with
  | succ => exact Order.lt_succ β
  | limit hβ _ => exact sys.approx_lt _ hβ _

theorem OrientedTreePath.le {sys : ApproxSystem} {n : ℕ} {α β : Ordinal.{0}} {k : ℕ}
    (p : OrientedTreePath sys n α β k) : β ≤ α := by
  induction p with
  | refl _ => exact le_rfl
  | step e _ ih => exact ih.trans e.lt.le

/-- The ordinal tree function `F(n, α)` (`main.tex:284-285`), defined recursively by
`F(n, 0) = 0`, `F(n, α + 1) = F(n, α) + 1`, and `F(n, β) = sup_{m ≤ n} F(n, β_m)` for limit
ordinals `β`, and proven below (`treeRank_eq_sSup_paths`) to equal the maximum number of
successor edges over all directed paths in `G_n` from `α` to `0`. -/
noncomputable def treeRank (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) : ℕ :=
  Ordinal.limitRecOn α
    0
    (fun _ ih ↦ ih + 1)
    (fun β hβ ih ↦ (Finset.Iic n).sup fun m ↦ ih (sys.approx β m) (sys.approx_lt β hβ m))

/-- Lemma 2.1(1): `F(n, 0) = 0`. -/
@[simp, grind =]
theorem treeRank_zero (sys : ApproxSystem) (n : ℕ) : treeRank sys n 0 = 0 := by
  rw [treeRank, Ordinal.limitRecOn_zero]

/-- Lemma 2.1(2): `F(n, α + 1) = F(n, α) + 1`. -/
@[simp, grind =]
theorem treeRank_add_one (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) :
    treeRank sys n (α + 1) = treeRank sys n α + 1 := by
  rw [treeRank, Ordinal.limitRecOn_add_one]; rfl

/-- Lemma 2.1(2) in `Order.succ` form: `F(n, Order.succ α) = F(n, α) + 1`. -/
theorem treeRank_succ (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) :
    treeRank sys n (Order.succ α) = treeRank sys n α + 1 := by
  rw [Order.succ_eq_add_one, treeRank_add_one]

/-- Lemma 2.1(3): `F(n, β) = sup_{m ≤ n} F(n, β_m)` at limit ordinals. -/
theorem treeRank_limit (sys : ApproxSystem) (n : ℕ) {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    treeRank sys n β = (Finset.Iic n).sup fun m ↦ treeRank sys n (sys.approx β m) := by
  rw [treeRank, Ordinal.limitRecOn_limit _ _ _ _ hβ]; rfl

theorem exists_orientedTreePath_treeRank (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) :
    OrientedTreePath sys n α 0 (treeRank sys n α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [treeRank_zero]; exact .refl 0
  | add_one γ ih =>
    rw [treeRank_add_one]
    exact .step (.succ γ) ih
  | limit β hβ ih =>
    rw [treeRank_limit sys n hβ]
    obtain ⟨m, hm, hsup⟩ :=
      Finset.exists_mem_eq_sup (Finset.Iic n) (Finset.nonempty_Iic (a := n))
        (fun m ↦ treeRank sys n (sys.approx β m))
    rw [hsup]
    have hp := ih (sys.approx β m) (sys.approx_lt β hβ m)
    exact .step (.limit hβ (Finset.mem_Iic.mp hm)) hp

private lemma orientedTreePath_add_one_inv {sys : ApproxSystem} {n : ℕ} {γ : Ordinal.{0}}
    {k : ℕ} (hp : OrientedTreePath sys n (γ + 1) 0 k) :
    ∃ k' : ℕ, k = k' + 1 ∧ OrientedTreePath sys n γ 0 k' := by
  generalize hα : γ + 1 = α at hp
  cases hp with
  | refl _ =>
    have hpos : (0 : Ordinal.{0}) < γ + 1 := by
      rw [← Order.succ_eq_add_one]; exact Order.lt_succ_of_le (zero_le (a := γ))
    exact absurd hα hpos.ne'
  | step e p =>
    cases e with
    | succ =>
      have hδ : _ = γ := Order.succ_injective (by simpa [Order.succ_eq_add_one] using hα.symm)
      subst hδ
      exact ⟨_, rfl, p⟩
    | limit hlim _ =>
      subst hα
      rw [← Order.succ_eq_add_one] at hlim
      exact absurd hlim (Order.not_isSuccLimit_succ γ)

private lemma orientedTreePath_limit_inv {sys : ApproxSystem} {n : ℕ} {β : Ordinal.{0}}
    (hβ : Order.IsSuccLimit β) {k : ℕ} (hp : OrientedTreePath sys n β 0 k) :
    ∃ m ≤ n, OrientedTreePath sys n (sys.approx β m) 0 k := by
  generalize hα : β = α at hp
  cases hp with
  | refl _ => exact absurd (hα ▸ hβ.pos) (lt_irrefl _)
  | step e p =>
    cases e with
    | succ =>
      subst hα
      rw [← Order.succ_eq_add_one] at hβ
      exact absurd hβ (Order.not_isSuccLimit_succ _)
    | limit _ hm =>
      subst hα
      exact ⟨_, hm, p⟩

theorem orientedTreePath_le_treeRank (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) :
    ∀ {k : ℕ}, OrientedTreePath sys n α 0 k → k ≤ treeRank sys n α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro k hp
    generalize h₀ : (0 : Ordinal.{0}) = z at hp
    cases hp with
    | refl _ => simp
    | step e _ =>
      subst h₀
      exact absurd e.lt not_lt_bot
  | add_one γ ih =>
    intro k hp
    rw [treeRank_add_one]
    obtain ⟨k', rfl, hp'⟩ := orientedTreePath_add_one_inv hp
    exact Nat.succ_le_succ (ih hp')
  | limit β hβ ih =>
    intro k hp
    rw [treeRank_limit sys n hβ]
    obtain ⟨m, hm, hp'⟩ := orientedTreePath_limit_inv hβ hp
    exact (ih _ (sys.approx_lt β hβ m) hp').trans
      (Finset.le_sup (f := fun m ↦ treeRank sys n (sys.approx β m)) (Finset.mem_Iic.mpr hm))

/-- Path-maximum characterization (`main.tex:284-285`): `treeRank sys n α` equals the supremum
of successor-edge counts over all directed paths in `G_n` from `α` to `0`. -/
theorem treeRank_eq_sSup_paths (sys : ApproxSystem) (n : ℕ) (α : Ordinal.{0}) :
    treeRank sys n α = sSup {k : ℕ | OrientedTreePath sys n α 0 k} := by
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨treeRank sys n α, fun k hk ↦ orientedTreePath_le_treeRank sys n α hk⟩ ?_
    exact exists_orientedTreePath_treeRank sys n α
  · refine csSup_le ⟨treeRank sys n α, exists_orientedTreePath_treeRank sys n α⟩ ?_
    intro k hk
    exact orientedTreePath_le_treeRank sys n α hk

theorem treeRank_mono_left (sys : ApproxSystem) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (α : Ordinal.{0}) :
    treeRank sys n₁ α ≤ treeRank sys n₂ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih => simp [ih]
  | limit β hβ ih =>
    rw [treeRank_limit sys n₁ hβ, treeRank_limit sys n₂ hβ]
    refine Finset.sup_le fun m hm ↦ ?_
    exact (ih _ (sys.approx_lt β hβ m)).trans
      (Finset.le_sup (f := fun k ↦ treeRank sys n₂ (sys.approx β k))
        (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hm).trans hn)))

theorem monotone_treeRank (sys : ApproxSystem) (α : Ordinal.{0}) :
    Monotone (fun n ↦ treeRank sys n α) :=
  fun _ _ hn ↦ treeRank_mono_left sys hn α

/-- Corollary 2.2: `F(n, α + m) ≥ m` for all `n, m : ℕ` and `α`. -/
theorem le_treeRank_add_nat (sys : ApproxSystem) (n m : ℕ) (α : Ordinal.{0}) :
    m ≤ treeRank sys n (α + (m : Ordinal.{0})) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, treeRank_add_one]
    exact Nat.succ_le_succ ih

/-- Lemma 2.3: if `α < β < ω₁`, there exists `N : ℕ` such that
`F(n, α) < F(n, β)` for all `n > N`. -/
theorem eventually_treeRank_lt_of_lt (sys : ApproxSystem) :
    ∀ β < ω₁, ∀ α < β, ∃ N : ℕ, ∀ n > N, treeRank sys n α < treeRank sys n β := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => intro _ α hα; exact absurd hα not_lt_bot
  | add_one γ ih =>
    intro hγ α hα
    have hγ₁ : γ < ω₁ := (Order.lt_succ γ).trans hγ
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hα
    rcases lt_or_eq_of_le hα with hlt | rfl
    · obtain ⟨N, hN⟩ := ih hγ₁ α hlt
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [treeRank_add_one]
      exact Nat.lt_succ_of_lt (hN n hn)
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [treeRank_add_one]
      exact Nat.lt_succ_self _
  | limit β hβ ih =>
    intro hβ₁ α hα
    have hlt_sup : α < ⨆ n : ℕ, sys.approx β n := (sys.iSup_eq β hβ₁ hβ).symm ▸ hα
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
    have hm_lt : sys.approx β m < β := sys.approx_lt β hβ m
    obtain ⟨N, hN⟩ := ih (sys.approx β m) hm_lt (hm_lt.trans hβ₁) α hm
    refine ⟨max m N, fun n hn ↦ ?_⟩
    have hn_m : m ≤ n := le_of_lt ((le_max_left m N).trans_lt hn)
    have hn_N : N < n := (le_max_right m N).trans_lt hn
    calc treeRank sys n α < treeRank sys n (sys.approx β m) := hN n hn_N
      _ ≤ treeRank sys n β := by
        rw [treeRank_limit sys n hβ]
        exact Finset.le_sup (f := fun k ↦ treeRank sys n (sys.approx β k))
          (Finset.mem_Iic.mpr hn_m)

private lemma treeRank_natCast (sys : ApproxSystem) (n k : ℕ) :
    treeRank sys n (k : Ordinal.{0}) = k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, treeRank_add_one, ih]

/-- Corollary 2.4 (`main.tex:330-333`), part 1: `lim_{n → ∞} F(n, ω) = ∞`. -/
theorem tendsto_treeRank_omega_atTop (sys : ApproxSystem) :
    Tendsto (fun n ↦ treeRank sys n ω) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hω₁ : (ω : Ordinal.{0}) < ω₁ := by
    rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨N, hN⟩ := eventually_treeRank_lt_of_lt sys ω hω₁
    (M : Ordinal.{0}) (Ordinal.natCast_lt_omega0 M)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hlt := hN n (by omega)
  rw [treeRank_natCast] at hlt
  omega

/-- Corollary 2.4 (`main.tex:330-333`), part 2: for every `ω ≤ α < ω₁`,
`F(n, ω) ≤ F(n, α)` eventually and `lim_{n → ∞} F(n, α) = ∞`. -/
theorem tendsto_treeRank_atTop (sys : ApproxSystem) {α : Ordinal.{0}}
    (hω : ω ≤ α) (hα : α < ω₁) :
    (∀ᶠ n in atTop, treeRank sys n ω ≤ treeRank sys n α) ∧
      Tendsto (fun n ↦ treeRank sys n α) atTop atTop := by
  rcases eq_or_lt_of_le hω with rfl | hlt
  · exact ⟨Eventually.of_forall fun _ ↦ le_rfl, tendsto_treeRank_omega_atTop sys⟩
  · obtain ⟨N, hN⟩ := eventually_treeRank_lt_of_lt sys α hα ω hlt
    have hev : ∀ᶠ n in atTop, treeRank sys n ω ≤ treeRank sys n α :=
      eventually_atTop.mpr ⟨N + 1, fun n hn ↦ (hN n (by omega)).le⟩
    refine ⟨hev, tendsto_atTop_mono' atTop hev (tendsto_treeRank_omega_atTop sys)⟩

/-! ### Section 3: Relationship between $F(n, \alpha)$ and $S_\alpha$ -/

/-- Key inclusion in the proof of Lemma 3.1: for `1 ≤ n` (`1`-indexed `n ≥ 2`)
and every `α`, `[n, n + F(n, α)] ∈ S_α`. -/
theorem Icc_add_treeRank_mem_schreierFamily (sys : ApproxSystem) {n : ℕ} (hn : 1 ≤ n)
    (α : Ordinal.{0}) :
    Finset.Icc n (n + treeRank sys n α) ∈ SchreierFamily sys α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [treeRank_zero, add_zero, schreierFamily_zero, mem_schreierZero_iff]
    simp
  | add_one γ ih =>
    rw [treeRank_add_one, ← add_assoc, schreierFamily_add_one]
    exact Icc_succ_mem_schreierStep (fun x ↦ singleton_mem_schreierFamily sys x γ) hn
      (Nat.le_add_right n _) ih
  | limit β hβ ih =>
    rw [treeRank_limit sys n hβ, schreierFamily_limit sys hβ]
    obtain ⟨m, hm, hsup⟩ :=
      Finset.exists_mem_eq_sup (Finset.Iic n) (Finset.nonempty_Iic (a := n))
        (fun m ↦ treeRank sys n (sys.approx β m))
    rw [hsup]
    refine ⟨m, ?_, ih _ (sys.approx_lt β hβ m)⟩
    intro x hx
    rw [Finset.mem_Icc] at hx
    exact (Finset.mem_Iic.mp hm).trans hx.1

/-- Lemma 3.1 (`\label{unb_F}`, sharp version for `1 ≤ n`, i.e. `1`-indexed `n ≥ 2`): if
`sup_{α ∈ A} F(n, α) = ∞`, then every finite subset of `{k : ℕ | n ≤ k}` lies in
`⋃ α ∈ A, S_α`. -/
theorem iUnion_schreierFamily_of_unbounded_treeRank (sys : ApproxSystem) {A : Set Ordinal.{0}}
    {n : ℕ} (hn : 1 ≤ n) (hunb : ∀ M : ℕ, ∃ α ∈ A, M ≤ treeRank sys n α) :
    ∀ E : Finset ℕ, (∀ x ∈ E, n ≤ x) → ∃ α ∈ A, E ∈ SchreierFamily sys α := by
  intro E hE
  let m : ℕ := E.sup id
  obtain ⟨α, hαA, hrank⟩ := hunb m
  refine ⟨α, hαA, isHereditaryFamily_schreierFamily sys α
    (Icc_add_treeRank_mem_schreierFamily sys hn α) ?_⟩
  intro x hx
  rw [Finset.mem_Icc]
  refine ⟨hE x hx, ?_⟩
  have hxm : x ≤ m := Finset.le_sup (f := id) hx
  omega

/-- Definition 3.2 (`main.tex:251-255`, `main.tex:346-351`): a subset `H` of monotone functions
`ℕ → ℕ` is *uniformly bounded* if there is a monotone `g : ℕ → ℕ` such that for every `h ∈ H`,
`h n < g n` for all sufficiently large `n`. -/
def IsUniformlyBounded (H : Set (ℕ → ℕ)) : Prop :=
  ∃ g : ℕ → ℕ, Monotone g ∧ ∀ h ∈ H, ∃ N : ℕ, ∀ n > N, h n < g n

theorem isUniformlyBounded_def (H : Set (ℕ → ℕ)) :
    IsUniformlyBounded H ↔
      ∃ g : ℕ → ℕ, Monotone g ∧ ∀ h ∈ H, ∃ N : ℕ, ∀ n > N, h n < g n := Iff.rfl

@[simp, grind =]
theorem isUniformlyBounded_iff {H : Set (ℕ → ℕ)} :
    IsUniformlyBounded H ↔ ∃ g : ℕ → ℕ, Monotone g ∧ ∀ h ∈ H, ∃ N : ℕ, ∀ n > N, h n < g n :=
  Iff.rfl

/-- Equivalence between `IsUniformlyBounded` and `Topology.IsEventuallyBoundedSeq` from
`PaperLib.Topology.SelectionPrinciples.QuasiNormal`. -/
theorem isUniformlyBounded_iff_isEventuallyBoundedSeq {H : Set (ℕ → ℕ)} :
    IsUniformlyBounded H ↔ Topology.IsEventuallyBoundedSeq H := by
  rw [isUniformlyBounded_iff, Topology.isEventuallyBoundedSeq_iff]
  constructor
  · rintro ⟨g, _, hg⟩
    refine ⟨g, fun h hh ↦ ?_⟩
    obtain ⟨N, hN⟩ := hg h hh
    exact eventually_atTop.mpr ⟨N + 1, fun n hn ↦ (hN n (by omega)).le⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun n ↦ (Finset.Iic n).sup g + 1, fun a b hab ↦ ?_, fun h hh ↦ ?_⟩
    · exact Nat.succ_le_succ (Finset.sup_mono (Finset.Iic_subset_Iic.mpr hab))
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (hg h hh)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : h n ≤ g n := hN n (by omega)
      have h2 : g n ≤ (Finset.Iic n).sup g := Finset.le_sup (Finset.mem_Iic.mpr le_rfl)
      change h n < (Finset.Iic n).sup g + 1
      omega

/-- Definition 3.3 (`main.tex:352-354`): `H_A = {n ↦ F(n, α) | α ∈ A}`. -/
noncomputable def treeRankFamily (sys : ApproxSystem) (A : Set Ordinal.{0}) : Set (ℕ → ℕ) :=
  (fun α n ↦ treeRank sys n α) '' A

theorem treeRankFamily_def (sys : ApproxSystem) (A : Set Ordinal.{0}) :
    treeRankFamily sys A = (fun α n ↦ treeRank sys n α) '' A := by rw [treeRankFamily]

/-- Lemma 3.4: if `A ⊆ Iio ω₁` has cardinality `ℵ₁` and `F(n, ·)` is bounded
above on `A` for every `n : ℕ`, then `H_{ω₁}` is uniformly bounded. -/
theorem isUniformlyBounded_treeRankFamily_of_bddAbove (sys : ApproxSystem) {A : Set Ordinal.{0}}
    (hA₁ : A ⊆ Set.Iio ω₁) (hcard : #A = Cardinal.aleph 1)
    (hbdd : ∀ n : ℕ, BddAbove ((fun α ↦ treeRank sys n α) '' A)) :
    IsUniformlyBounded (treeRankFamily sys (Set.Iio ω₁)) := by
  let g : ℕ → ℕ := fun n ↦ sSup ((fun α ↦ treeRank sys n α) '' A)
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hemp : #(∅ : Set Ordinal.{0}) = Cardinal.aleph 1 := h ▸ hcard
    simp only [Cardinal.mk_eq_zero] at hemp
    exact absurd hemp (ne_of_lt (Cardinal.aleph_pos 1))
  have hg_mono : Monotone g := by
    intro n₁ n₂ hn
    refine csSup_le (hAne.image _) ?_
    rintro _ ⟨α, hαA, rfl⟩
    exact (treeRank_mono_left sys hn α).trans (le_csSup (hbdd n₂) ⟨α, hαA, rfl⟩)
  refine ⟨g, hg_mono, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have hex : ∃ β ∈ A, α < β := by
    by_contra hno
    push Not at hno
    have hsub : A ⊆ Set.Iic α := fun β hβA ↦ hno β hβA
    have hle : #A ≤ #(Set.Iic α) := Cardinal.mk_le_mk_of_subset hsub
    have hlt : #(Set.Iic α) < Cardinal.aleph 1 := by
      have hIio : Set.Iic α = Set.Iio (Order.succ α) := by
        ext x
        simp only [Set.mem_Iic, Set.mem_Iio]
        exact Order.lt_succ_iff.symm
      rw [hIio, Ordinal.cardinalMk_Iio,
        show (Cardinal.aleph 1 : Cardinal.{1}) = Cardinal.lift.{1, 0} (Cardinal.aleph 1) by simp,
        Cardinal.lift_lt, Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
      have hα_card : α.card < Cardinal.aleph 1 := by
        rwa [← Cardinal.lt_ord, Cardinal.ord_aleph 1]
      exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hα_card
        (Cardinal.one_lt_aleph0.trans (Cardinal.aleph0_lt_aleph_one))
    rw [hcard] at hle
    exact not_lt_of_ge hle hlt
  obtain ⟨β, hβA, hαβ⟩ := hex
  obtain ⟨N, hN⟩ := eventually_treeRank_lt_of_lt sys β (hA₁ hβA) α hαβ
  refine ⟨N, fun n hn ↦ ?_⟩
  exact (hN n hn).trans_le (le_csSup (hbdd n) ⟨β, hβA, rfl⟩)

/-- Corollary 3.5: if `H_{ω₁}` is not uniformly bounded, then for every
uncountable `A ⊆ Iio ω₁`, there exists `n ≥ 1` (`1`-indexed `n ≥ 2`) such that
`𝒫_{<∞}(ℕ_{≥ n}) ⊆ ⋃ α ∈ A, S_α`. -/
theorem exists_tail_subset_iUnion_schreierFamily (sys : ApproxSystem)
    (hunb : ¬ IsUniformlyBounded (treeRankFamily sys (Set.Iio ω₁)))
    {A : Set Ordinal.{0}} (hA₁ : A ⊆ Set.Iio ω₁) (hcard : #A = Cardinal.aleph 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ E : Finset ℕ, (∀ x ∈ E, n ≤ x) → ∃ α ∈ A, E ∈ SchreierFamily sys α := by
  have hex_n : ∃ n₀ : ℕ, ¬ BddAbove ((fun α ↦ treeRank sys n₀ α) '' A) := by
    by_contra hall
    push Not at hall
    exact hunb (isUniformlyBounded_treeRankFamily_of_bddAbove sys hA₁ hcard hall)
  obtain ⟨n₀, hn₀⟩ := hex_n
  let n : ℕ := max n₀ 1
  refine ⟨n, le_max_right n₀ 1, iUnion_schreierFamily_of_unbounded_treeRank sys
    (le_max_right n₀ 1) fun M ↦ ?_⟩
  rw [not_bddAbove_iff] at hn₀
  obtain ⟨_, ⟨α, hαA, rfl⟩, hlt⟩ := hn₀ M
  exact ⟨α, hαA, hlt.le.trans (treeRank_mono_left sys (le_max_left n₀ 1) α)⟩

end Papers.arxiv_2510_02783
