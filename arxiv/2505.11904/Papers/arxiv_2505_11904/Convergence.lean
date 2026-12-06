module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Mahon, Mirella Lapata, "K*-Means: A
   Parameter-free Clustering Algorithm", arXiv:2505.11904 (v1),
   https://arxiv.org/abs/2505.11904v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.Bell
public import Papers.arxiv_2505_11904.StepsAndDescent

/-!
# Finite-Time Convergence of $k^*$-Means and Bell-Number Step Bounds

Formalizes the full $k^*$-means cycle transition, exact Bell-number counting of finite set
partitions, the global
existence of an MDL-optimal partition $P^*$, the finite-time
convergence theorem of Appendix C, a non-vacuous two-cluster
execution witness, and formal counterexamples for the heuristic cost-change approximations in
Section 3.2 and Algorithms 1–3 of Mahon and Lapata (`arXiv:2505.11904v1`).

## Main declarations

- `Papers.arxiv_2505_11904.IsKStarMeansCycle`: one full iteration of $k^*$-means combining
  `assign` + `update`, `maybe-split`, and conditional `assign` + `update` + `maybe-merge`.
- `Papers.arxiv_2505_11904.IsKStarMeansCycle.mdlObjective_le`,
  `Papers.arxiv_2505_11904.IsKStarMeansCycle.mdlObjective_lt_of_ne`: monotone MDL descent across
  every cycle and strict MDL descent whenever the partition changes.
- `Papers.arxiv_2505_11904.card_finpartition_eq_bell`,
  `Papers.arxiv_2505_11904.bell_le_bell_succ`: exact Bell-number count
  $|\Pi(S)| = B_{|S|} \le B_{|S|+1}$ of `Finpartition S`.
- `Papers.arxiv_2505_11904.exists_isMinOn_mdlObjective`: existence of a global MDL minimizer
  $P^* \in \Pi(S)$ with $1 \le |P^*| \le |S|$.
- `Papers.arxiv_2505_11904.kStarMeans_strict_descent_of_ne`,
  `Papers.arxiv_2505_11904.kStarMeans_no_revisit_of_ne`,
  `Papers.arxiv_2505_11904.kStarMeans_finite_convergence`,
  `Papers.arxiv_2505_11904.kStarMeans_finite_convergence_bell_succ`: **Appendix C Theorem**
  proving finite-time termination in fewer than $B_{|S|} \le B_{|S|+1}$ cycles.
- `Papers.arxiv_2505_11904.PatienceState`, `Papers.arxiv_2505_11904.patienceTrace`,
  `Papers.arxiv_2505_11904.kStarMeans_patience_termination`: **Algorithm 1 (Lines 2–3, 15–21)**
  patience-bounded early stopping (`patience` consecutive unimproved cycles within
  `patience * B_{|S|}` steps).
- `Papers.arxiv_2505_11904.exists_nontrivial_kStarMeans_convergence`: non-vacuity witness on
  $\mathbb{R}^2$ splitting a 1-cluster initialization into 2 clusters and converging.
- `Papers.arxiv_2505_11904.exists_heuristic_split_increases_mdlObjective`,
  `Papers.arxiv_2505_11904.merge_heuristic_lt_implies_mdlObjective_lt`,
  `Papers.arxiv_2505_11904.exists_strict_subcluster_misses_equidistant_point`,
  `Papers.arxiv_2505_11904.card_finpartition_two_ne_bell_three`: formal witnesses documenting
  the source discrepancies recorded in `README.md#formalization-notes`.

## Source correspondence (`main.tex`, `arXiv:2505.11904v1`)

- Section 3.1 Equation (1): `exists_isMinOn_mdlObjective`.
- Section 3.2, Algorithm 1:
  `initialSingleCluster`, `IsKStarMeansCycle`, `IsKStarMeansCycle.mdlObjective_le`,
  `IsKStarMeansCycle.mdlObjective_lt_of_ne`, `PatienceState`, `patienceTrace`,
  `kStarMeans_patience_termination`.
- Appendix C Theorem: `card_finpartition_eq_bell`,
  `bell_le_bell_succ`, `kStarMeans_strict_descent_of_ne`, `kStarMeans_no_revisit_of_ne`,
  `kStarMeans_finite_convergence`, `kStarMeans_finite_convergence_bell_succ`.

## Formalization Notes
See `README.md#formalization-notes` for details of the four source discrepancies witnessed at
the end of this module.
-/

public section

namespace Papers.arxiv_2505_11904

open ProbabilityTheory

section CycleDynamics

variable {κ E : Type*} [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Initial single-cluster partition `C = [X]` of a nonempty finite dataset `S` in Algorithm 1. -/
@[nolint defsWithUnderscore]
def initialSingleCluster {S : Finset κ} (hS : S.Nonempty) : Finpartition S :=
  Finpartition.indiscrete hS.ne_empty

/-- The initial single-cluster partition has `1` cluster. -/
@[simp]
lemma initialSingleCluster_parts_card {S : Finset κ} (hS : S.Nonempty) :
    (initialSingleCluster hS).parts.card = 1 := by
  simp [initialSingleCluster]

/-- Valid Lloyd (`assign` + `update`) transition from partition `P` to `P'`: each point in `S` is
assigned to a cluster in `P.parts` minimizing Euclidean distance to its empirical centroid, with
strict tie-breaking in favor of the current cluster `P.part y`. -/
@[nolint defsWithUnderscore]
def IsLloydStep (S : Finset κ) (x : κ → E) (P P' : Finpartition S) : Prop :=
  ∃ (assign : κ → Finset κ),
    (∀ y ∈ S, assign y ∈ P.parts) ∧
    (∀ y ∈ S, ∀ A ∈ P.parts, ‖x y - (assign y).centroid ℝ x‖ ≤ ‖x y - A.centroid ℝ x‖) ∧
    (∀ y ∈ S, assign y ≠ P.part y →
      ‖x y - (assign y).centroid ℝ x‖ < ‖x y - (P.part y).centroid ℝ x‖) ∧
    P' = voronoiPartition S assign

/-- Any `IsLloydStep` monotonically decreases `mdlObjective` when `0 ≤ d * m`. -/
theorem IsLloydStep.mdlObjective_le {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {P P' : Finpartition S} (h : IsLloydStep S x P P') :
    mdlObjective d m S x P' ≤ mdlObjective d m S x P := by
  rcases h with ⟨assign, hassign, hvor, _, rfl⟩
  exact mdlObjective_lloydStep_le hdm P hassign x hvor

/-- Any partition-changing `IsLloydStep` (`P' ≠ P`) strictly decreases `mdlObjective`. -/
theorem IsLloydStep.mdlObjective_lt_of_ne {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {P P' : Finpartition S} (h : IsLloydStep S x P P')
    (hne : P' ≠ P) :
    mdlObjective d m S x P' < mdlObjective d m S x P := by
  rcases h with ⟨assign, hassign, hvor, htie, rfl⟩
  exact mdlObjective_lloydStep_lt_of_ne hdm P hassign x hvor htie hne

/-- One full cycle of the $k^*$-means algorithm:
1. Perform a Lloyd `assign` + `update` step `P ↦ P₁`;
2. Perform a `maybe-split` step `P₁ ↦ P₂`;
3. If `P₂ ≠ P₁` (a split occurred), finish the cycle at `P' = P₂`; otherwise (`P₂ = P₁`), perform a
   second Lloyd `assign` + `update` step `P₁ ↦ P₃` followed by a `maybe-merge` step `P₃ ↦ P'`. -/
@[nolint defsWithUnderscore]
def IsKStarMeansCycle (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E)
    (P P' : Finpartition S) : Prop :=
  ∃ (P₁ P₂ : Finpartition S),
    IsLloydStep S x P P₁ ∧
    IsMaybeSplitStep d m S x P₁ P₂ ∧
    ((P₂ ≠ P₁ ∧ P' = P₂) ∨
      (P₂ = P₁ ∧ ∃ P₃ : Finpartition S, IsLloydStep S x P₁ P₃ ∧ IsMaybeMergeStep d m S x P₃ P'))

/-- **Monotone MDL Descent per Cycle**: every full $k^*$-means cycle monotonically decreases
`mdlObjective` whenever `0 ≤ d * m`. -/
theorem IsKStarMeansCycle.mdlObjective_le {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {P P' : Finpartition S}
    (h : IsKStarMeansCycle d m S x P P') :
    mdlObjective d m S x P' ≤ mdlObjective d m S x P := by
  rcases h with ⟨P₁, P₂, hL1, hSp, ⟨_, rfl⟩ | ⟨rfl, P₃, hL2, hMg⟩⟩
  · exact (hSp.mdlObjective_le).trans (hL1.mdlObjective_le hdm)
  · exact (hMg.mdlObjective_le).trans ((hL2.mdlObjective_le hdm).trans (hL1.mdlObjective_le hdm))

/-- **Strict MDL Descent per Non-Stationary Cycle**: whenever a full $k^*$-means cycle produces a
distinct partition `P' ≠ P`, `mdlObjective` strictly decreases. -/
theorem IsKStarMeansCycle.mdlObjective_lt_of_ne {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {P P' : Finpartition S}
    (h : IsKStarMeansCycle d m S x P P') (hne : P' ≠ P) :
    mdlObjective d m S x P' < mdlObjective d m S x P := by
  rcases h with ⟨P₁, P₂, hL1, hSp, ⟨h21, rfl⟩ | ⟨_, P₃, hL2, hMg⟩⟩
  · exact lt_of_lt_of_le (hSp.mdlObjective_lt_of_ne h21) (hL1.mdlObjective_le hdm)
  · by_cases h10 : P₁ = P
    · rw [h10] at hL2
      by_cases h30 : P₃ = P
      · rw [h30] at hMg
        exact hMg.mdlObjective_lt_of_ne hne
      · exact lt_of_le_of_lt hMg.mdlObjective_le (hL2.mdlObjective_lt_of_ne hdm h30)
    · exact lt_of_le_of_lt ((hMg.mdlObjective_le).trans (hL2.mdlObjective_le hdm))
        (hL1.mdlObjective_lt_of_ne hdm h10)

end CycleDynamics

section BellCardinality

variable {α : Type*} [DecidableEq α]

/-- Erase the part containing `a` from a partition `P : Finpartition (insert a s)` (where `a ∉ s`)
to obtain a `Finpartition (s \ ((P.part a).erase a))`. -/
private def erasePartAt {a : α} {s : Finset α} (ha : a ∉ s)
    (P : Finpartition (insert a s)) : Finpartition (s \ ((P.part a).erase a)) :=
  Finpartition.ofExistsUnique
    (P.parts.erase (P.part a))
    (fun p hp ↦ by
      obtain ⟨hne, hpP⟩ := Finset.mem_erase.mp hp
      have haS : a ∈ insert a s := Finset.mem_insert_self a s
      have hdisj : Disjoint p (P.part a) := P.disjoint hpP (P.part_mem.mpr haS) hne
      intro y hy
      have hyins : y ∈ insert a s := P.subset hpP hy
      have hynot : y ∉ P.part a := fun hyA ↦ Finset.disjoint_left.mp hdisj hy hyA
      have hyne : y ≠ a := fun hya ↦ hynot (hya ▸ P.mem_part_self.mpr haS)
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp hyins).resolve_left hyne, ?_⟩
      exact fun hyB ↦ hynot (Finset.mem_of_mem_erase hyB))
    (fun y hy ↦ by
      obtain ⟨hys, hyB⟩ := Finset.mem_sdiff.mp hy
      have hyS : y ∈ insert a s := Finset.mem_insert_of_mem hys
      have hyne : y ≠ a := fun hya ↦ ha (hya ▸ hys)
      have hynot : y ∉ P.part a := fun hyA ↦ hyB (Finset.mem_erase.mpr ⟨hyne, hyA⟩)
      have hne : P.part y ≠ P.part a := fun heq ↦ hynot (heq ▸ P.mem_part_self.mpr hyS)
      refine ⟨P.part y,
        ⟨Finset.mem_erase.mpr ⟨hne, P.part_mem.mpr hyS⟩, P.mem_part_self.mpr hyS⟩, ?_⟩
      rintro p ⟨hp, hyp⟩
      exact (P.part_eq_of_mem (Finset.mem_of_mem_erase hp) hyp).symm)
    (fun hemp ↦ P.empty_notMem_parts (Finset.mem_of_mem_erase hemp))

/-- Extend a partition `Q : Finpartition (s \ B)` (where `B ⊆ s` and `a ∉ s`) by inserting the new
part `insert a B` to obtain a `Finpartition (insert a s)`. -/
private def insertPartAt {a : α} {s B : Finset α} (ha : a ∉ s) (hBs : B ⊆ s)
    (Q : Finpartition (s \ B)) : Finpartition (insert a s) :=
  Q.extend
    (Finset.insert_nonempty a B).ne_empty
    (by
      rw [Finset.disjoint_left]
      intro y hyQ hyA
      obtain ⟨hys, hyB⟩ := Finset.mem_sdiff.mp hyQ
      rcases Finset.mem_insert.mp hyA with rfl | hyB'
      · exact ha hys
      · exact hyB hyB')
    (by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro (⟨hys, _⟩ | rfl | hyB)
        · exact Or.inr hys
        · exact Or.inl rfl
        · exact Or.inr (hBs hyB)
      · rintro (rfl | hys)
        · exact Or.inr (Or.inl rfl)
        · by_cases hyB : y ∈ B
          · exact Or.inr (Or.inr hyB)
          · exact Or.inl ⟨hys, hyB⟩)

private lemma finpartition_heq_of_parts_eq {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    (P₁ : Finpartition s₁) (P₂ : Finpartition s₂) (hp : P₁.parts = P₂.parts) :
    P₁ ≍ P₂ := by
  subst hs
  exact heq_of_eq (Finpartition.ext hp)

/-- Canonical bijection splitting `Finpartition (insert a s)` (`a ∉ s`) according to the subset
`B = (P.part a).erase a ⊆ s` of elements sharing a cluster with `a`. -/
private def finpartitionInsertEquiv {a : α} {s : Finset α} (ha : a ∉ s) :
    Finpartition (insert a s) ≃ Σ B : s.powerset, Finpartition (s \ B.1) where
  toFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr fun y hy ↦ by
        obtain ⟨hyne, hyA⟩ := Finset.mem_erase.mp hy
        exact (Finset.mem_insert.mp (P.part_subset a hyA)).resolve_left hyne⟩,
      erasePartAt ha P⟩
  invFun p := insertPartAt ha (Finset.mem_powerset.mp p.1.2) p.2
  left_inv P := by
    apply Finpartition.ext
    change insert (insert a ((P.part a).erase a)) (P.parts.erase (P.part a)) = P.parts
    have haA : a ∈ P.part a := P.mem_part_self.mpr (Finset.mem_insert_self a s)
    rw [Finset.insert_erase haA, Finset.insert_erase (P.part_mem.mpr (Finset.mem_insert_self a s))]
  right_inv := by
    rintro ⟨⟨B, hBs⟩, Q⟩
    have hBs' : B ⊆ s := Finset.mem_powerset.mp hBs
    have haB : a ∉ B := fun haB' ↦ ha (hBs' haB')
    let P := insertPartAt ha hBs' Q
    have hpart : P.part a = insert a B :=
      P.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self a B)
    have herase : (P.part a).erase a = B := by
      rw [hpart, Finset.erase_insert haB]
    have hsub : (⟨(P.part a).erase a, Finset.mem_powerset.mpr fun y hy ↦ by
        obtain ⟨hyne, hyA⟩ := Finset.mem_erase.mp hy
        exact (Finset.mem_insert.mp (P.part_subset a hyA)).resolve_left hyne⟩ : s.powerset) =
        ⟨B, hBs⟩ := Subtype.ext herase
    refine Sigma.ext hsub (finpartition_heq_of_parts_eq (congrArg (fun X ↦ s \ X) herase) _ _ ?_)
    change P.parts.erase (P.part a) = Q.parts
    rw [hpart]
    change (insert (insert a B) Q.parts).erase (insert a B) = Q.parts
    refine Finset.erase_insert fun hmem ↦ ?_
    have hsub' : insert a B ⊆ s \ B := Q.subset hmem
    exact ha (Finset.mem_sdiff.mp (hsub' (Finset.mem_insert_self a B))).1

/-- `Finpartition S` is finite for every finite set `S`. -/
local instance instFiniteFinpartition (S : Finset α) : Finite (Finpartition S) :=
  Finite.of_injective
    (fun P : Finpartition S ↦
      (⟨P.parts, Finset.mem_powerset.mpr fun _ hp ↦
        Finset.mem_powerset.mpr (P.subset hp)⟩ :
        {p : Finset (Finset α) // p ∈ S.powerset.powerset}))
    (fun _ _ h ↦ Finpartition.ext (congrArg Subtype.val h))

private theorem card_finpartition_eq_bell_of_card :
    ∀ (n : ℕ) (S : Finset α), S.card = n → Nat.card (Finpartition S) = Nat.bell n
  | 0, S, hcard => by
    rw [Nat.bell_zero]
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have : Unique (Finpartition (∅ : Finset α)) :=
      inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
    exact Nat.card_unique
  | n + 1, S, hcard => by
    obtain ⟨a, s, ha, hS, hsc⟩ := Finset.card_eq_succ.mp hcard
    subst hS
    rw [Nat.bell_succ, Nat.card_congr (finpartitionInsertEquiv ha), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hfib : ∀ B : s.powerset,
        Fintype.card (Finpartition (s \ B.1)) = Nat.bell (n - B.1.card) := fun B ↦ by
      rw [← Nat.card_eq_fintype_card]
      apply card_finpartition_eq_bell_of_card
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp B.2), hsc]
    simp_rw [hfib]
    rw [Finset.univ_eq_attach, Finset.sum_attach s.powerset (fun B ↦ Nat.bell (n - B.card)),
      ← Finset.sum_fiberwise_of_maps_to
        (g := Finset.card) (t := Finset.Iic n)
        (fun B hB ↦ Finset.mem_Iic.mpr
          (hsc ▸ Finset.card_le_card (Finset.mem_powerset.mp hB)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt : {B ∈ s.powerset | B.card = i} = s.powersetCard i := by
      ext B
      simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, hsc, smul_eq_mul]

/-- **Bell-Number Partition Count**: the number of partitions `Finpartition S` of a finite set `S`
equals the `S.card`-th Bell number `Nat.bell S.card` (Graham, Knuth, Patashnik, *Concrete
Mathematics*, Eq. (6.10)). -/
theorem card_finpartition_eq_bell (S : Finset α) :
    Nat.card (Finpartition S) = Nat.bell S.card :=
  card_finpartition_eq_bell_of_card S.card S rfl

/-- Monotonicity of consecutive Bell numbers: `Nat.bell n ≤ Nat.bell (n + 1)`. -/
theorem bell_le_bell_succ (n : ℕ) : Nat.bell n ≤ Nat.bell (n + 1) := by
  rw [Nat.bell_succ]
  have hmem : 0 ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.zero_le n)
  have hle := Finset.single_le_sum (f := fun i ↦ n.choose i * (n - i).bell)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simpa using hle

/-- **Equation (1) Existence of Optimal Partition**: for every
nonempty finite dataset `S` in a real inner product space, `mdlObjective d m S x` attains a global
minimum over `Finpartition S` at some partition `PStar` with `1 ≤ |PStar| ≤ |S|`. -/
theorem exists_isMinOn_mdlObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) {S : Finset α} (hS : S.Nonempty) (x : α → E) :
    ∃ PStar : Finpartition S,
      IsMinOn (mdlObjective d m S x) Set.univ PStar ∧
      1 ≤ PStar.parts.card ∧ PStar.parts.card ≤ S.card := by
  classical
  have : Nonempty (Finpartition S) := ⟨initialSingleCluster hS⟩
  obtain ⟨PStar, hmin⟩ := Finite.exists_min (mdlObjective d m S x)
  refine ⟨PStar, fun P _ ↦ hmin P, ?_, PStar.card_parts_le_card⟩
  exact (PStar.parts_nonempty hS.ne_empty).card_pos

end BellCardinality

section FiniteConvergence

variable {κ E : Type*} [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Strict Monotone Descent Along Non-Stationary Runs**: if a sequence of partitions
`seq : ℕ → Finpartition S` executes valid $k^*$-means cycles for `T` steps with
`seq t ≠ seq (t + 1)` at every step `t < T` (and `0 ≤ d * m`), then `mdlObjective` strictly
decreases along `0, …, T`. -/
theorem kStarMeans_strict_descent_of_ne {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {seq : ℕ → Finpartition S} {T : ℕ}
    (hstep : ∀ t < T, IsKStarMeansCycle d m S x (seq t) (seq (t + 1)))
    (hne : ∀ t < T, seq t ≠ seq (t + 1)) :
    ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < t₂ → t₂ ≤ T →
      mdlObjective d m S x (seq t₂) < mdlObjective d m S x (seq t₁) := by
  intro t₁ t₂ hlt hle
  induction t₂, hlt using Nat.le_induction with
  | base =>
    exact (hstep t₁ (by omega)).mdlObjective_lt_of_ne hdm (hne t₁ (by omega)).symm
  | succ k hk ih =>
    exact lt_trans
      ((hstep k (by omega)).mdlObjective_lt_of_ne hdm (hne k (by omega)).symm)
      (ih (by omega))

/-- **No Revisited Partition**: along any sequence of `T` partition-changing $k^*$-means cycles,
all `T + 1` visited partitions `seq 0, …, seq T` are pairwise distinct. -/
theorem kStarMeans_no_revisit_of_ne {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {seq : ℕ → Finpartition S} {T : ℕ}
    (hstep : ∀ t < T, IsKStarMeansCycle d m S x (seq t) (seq (t + 1)))
    (hne : ∀ t < T, seq t ≠ seq (t + 1)) :
    Set.InjOn seq (Finset.Iic T : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_Iic] at ht₁ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hstrict := kStarMeans_strict_descent_of_ne hdm hstep hne hlt ht₂
    rw [heq] at hstrict
    exact False.elim (lt_irrefl _ hstrict)
  · rfl
  · have hstrict := kStarMeans_strict_descent_of_ne hdm hstep hne hgt ht₁
    rw [heq] at hstrict
    exact False.elim (lt_irrefl _ hstrict)

/-- **Upper Bound on Partition-Changing Cycles**: any sequence of consecutive partition-changing
$k^*$-means cycles has length strictly less than `Nat.bell S.card`. -/
theorem kStarMeans_change_count_lt_bell {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {seq : ℕ → Finpartition S} {T : ℕ}
    (hstep : ∀ t < T, IsKStarMeansCycle d m S x (seq t) (seq (t + 1)))
    (hne : ∀ t < T, seq t ≠ seq (t + 1)) :
    T < Nat.bell S.card := by
  have hinj := kStarMeans_no_revisit_of_ne hdm hstep hne
  have hcard : (Finset.Iic T).card ≤ Nat.card (Finpartition S) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (Finset.Iic T)]
    exact Fintype.card_le_of_injective (fun t ↦ seq t.1) fun a b hab ↦
      Subtype.ext (hinj a.2 b.2 hab)
  rw [Nat.card_Iic, card_finpartition_eq_bell] at hcard
  omega

/-- **Appendix C Main Theorem — Finite-Time Convergence of $k^*$-Means**: every trajectory `seq
: ℕ → Finpartition S` of $k^*$-means cycles
(when `0 ≤ d * m`) reaches a stationary partition `seq (t + 1) = seq t` within fewer than
`Nat.bell S.card` steps (i.e., in at most `Nat.bell S.card` cycles). -/
theorem kStarMeans_finite_convergence {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {seq : ℕ → Finpartition S}
    (hstep : ∀ t : ℕ, IsKStarMeansCycle d m S x (seq t) (seq (t + 1))) :
    ∃ t < Nat.bell S.card, seq (t + 1) = seq t := by
  by_contra hall
  push Not at hall
  have hlt := kStarMeans_change_count_lt_bell hdm
    (T := Nat.bell S.card) (fun t _ ↦ hstep t) (fun t ht ↦ (hall t ht).symm)
  exact lt_irrefl _ hlt

/-- **Bell Bound Corollary (`B_{N+1}` form in Appendix C)**: every trajectory of $k^*$-means cycles
terminates in fewer than `Nat.bell (S.card + 1)` steps. -/
theorem kStarMeans_finite_convergence_bell_succ {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {seq : ℕ → Finpartition S}
    (hstep : ∀ t : ℕ, IsKStarMeansCycle d m S x (seq t) (seq (t + 1))) :
    ∃ t < Nat.bell (S.card + 1), seq (t + 1) = seq t := by
  obtain ⟨t, ht, hfix⟩ := kStarMeans_finite_convergence hdm hstep
  exact ⟨t, lt_of_lt_of_le ht (bell_le_bell_succ S.card), hfix⟩

/-- Early-stopping tracker state `(best_cost, unimproved_count)` in Algorithm 1 (Lines 2–3 and
15–21, `main.tex:214-241`), where `bestCost = ⊤` represents `∞`. -/
structure PatienceState where
  /-- Best MDL cost observed so far (`⊤` initially, representing `∞`). -/
  bestCost : WithTop ℝ
  /-- Number of consecutive cycles without strict improvement (`cost < best_cost`). -/
  unimprovedCount : ℕ

attribute [nolint defsWithUnderscore] PatienceState.bestCost PatienceState.unimprovedCount

/-- Initial early-stopping state before the first cycle (`best_cost ← ∞`,
`unimproved_count ← 0`). -/
@[nolint defsWithUnderscore]
def PatienceState.init : PatienceState :=
  ⟨⊤, 0⟩

/-- One update of Algorithm 1's early-stopping state (Lines 16–20) upon evaluating a cycle's MDL
cost `cost`: if `cost < best_cost`, update `best_cost ← cost` and reset `unimproved_count ← 0`;
otherwise increment `unimproved_count ← unimproved_count + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def PatienceState.step (st : PatienceState) (cost : ℝ) : PatienceState := by
  classical
  exact if (cost : WithTop ℝ) < st.bestCost then ⟨(cost : WithTop ℝ), 0⟩
  else ⟨st.bestCost, st.unimprovedCount + 1⟩

lemma PatienceState.step_of_lt {st : PatienceState} {cost : ℝ}
    (h : (cost : WithTop ℝ) < st.bestCost) :
    st.step cost = ⟨(cost : WithTop ℝ), 0⟩ := by
  unfold PatienceState.step
  split_ifs
  rfl

lemma PatienceState.step_of_not_lt {st : PatienceState} {cost : ℝ}
    (h : ¬ ((cost : WithTop ℝ) < st.bestCost)) :
    st.step cost = ⟨st.bestCost, st.unimprovedCount + 1⟩ := by
  unfold PatienceState.step
  split_ifs
  rfl

/-- Early-stopping state after `n` cycles along a sequence of per-cycle MDL costs `costs : ℕ → ℝ`.
Thus `patienceTrace costs (t + 1)` is the state at the end of cycle `t` (Lines 15–20), where the
loop breaks once `(patienceTrace costs (t + 1)).unimprovedCount = patience` (Line 21). -/
@[expose, nolint defsWithUnderscore]
noncomputable def patienceTrace (costs : ℕ → ℝ) : ℕ → PatienceState
  | 0 => PatienceState.init
  | n + 1 => (patienceTrace costs n).step (costs n)

@[simp]
lemma patienceTrace_zero (costs : ℕ → ℝ) : patienceTrace costs 0 = PatienceState.init := rfl

lemma patienceTrace_succ (costs : ℕ → ℝ) (n : ℕ) :
    patienceTrace costs (n + 1) = (patienceTrace costs n).step (costs n) := rfl

@[simp]
lemma patienceTrace_one (costs : ℕ → ℝ) :
    patienceTrace costs 1 = ⟨(costs 0 : WithTop ℝ), 0⟩ := by
  rw [patienceTrace_succ, patienceTrace_zero, PatienceState.init,
    PatienceState.step_of_lt (WithTop.coe_lt_top (costs 0))]

/-- Shifting every cycle's cost by a partition-independent constant `c` preserves `unimprovedCount`
at every step. -/
theorem patienceTrace_add_const_unimprovedCount (costs : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    (patienceTrace (fun t ↦ costs t + c) n).unimprovedCount =
      (patienceTrace costs n).unimprovedCount := by
  suffices h :
      (((patienceTrace costs n).bestCost = ⊤ ∧
          (patienceTrace (fun t ↦ costs t + c) n).bestCost = ⊤) ∨
        ∃ b : ℝ, (patienceTrace costs n).bestCost = (b : WithTop ℝ) ∧
          (patienceTrace (fun t ↦ costs t + c) n).bestCost = ((b + c : ℝ) : WithTop ℝ)) ∧
      (patienceTrace (fun t ↦ costs t + c) n).unimprovedCount =
        (patienceTrace costs n).unimprovedCount from h.2
  induction n with
  | zero => simp [PatienceState.init]
  | succ n ih =>
    rcases ih with ⟨hbest, hcnt⟩
    rw [patienceTrace_succ, patienceTrace_succ]
    rcases hbest with ⟨hb1, hb2⟩ | ⟨b, hb1, hb2⟩
    · have hlt1 : (costs n : WithTop ℝ) < (patienceTrace costs n).bestCost := by
        rw [hb1]; exact WithTop.coe_lt_top _
      have hlt2 : ((costs n + c : ℝ) : WithTop ℝ) <
          (patienceTrace (fun t ↦ costs t + c) n).bestCost := by
        rw [hb2]; exact WithTop.coe_lt_top _
      rw [PatienceState.step_of_lt hlt1, PatienceState.step_of_lt hlt2]
      exact ⟨Or.inr ⟨costs n, rfl, rfl⟩, rfl⟩
    · have hequiv : ((costs n + c : ℝ) : WithTop ℝ) <
          (patienceTrace (fun t ↦ costs t + c) n).bestCost ↔
          (costs n : WithTop ℝ) < (patienceTrace costs n).bestCost := by
        rw [hb1, hb2, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
        exact add_lt_add_iff_right c
      by_cases hlt : (costs n : WithTop ℝ) < (patienceTrace costs n).bestCost
      · have hlt' := hequiv.mpr hlt
        rw [PatienceState.step_of_lt hlt, PatienceState.step_of_lt hlt']
        exact ⟨Or.inr ⟨costs n, rfl, rfl⟩, rfl⟩
      · have hlt' : ¬ ((costs n + c : ℝ) : WithTop ℝ) <
            (patienceTrace (fun t ↦ costs t + c) n).bestCost := mt hequiv.mp hlt
        rw [PatienceState.step_of_not_lt hlt, PatienceState.step_of_not_lt hlt', hcnt]
        exact ⟨Or.inr ⟨b, hb1, hb2⟩, rfl⟩

/-- Algorithm 1's literal `MDLCost` (`fullGaussianDL`) and `mdlObjective` produce the exact same
`unimprovedCount` trace at every step. -/
theorem patienceTrace_fullGaussianDL_unimprovedCount {d : ℕ} (m : ℝ) {S : Finset κ}
    (x : κ → EuclideanSpace ℝ (Fin d)) (seq : ℕ → Finpartition S) (n : ℕ) :
    (patienceTrace (fun t ↦ fullGaussianDL d m S x (seq (t + 1))) n).unimprovedCount =
      (patienceTrace (fun t ↦ mdlObjective d m S x (seq (t + 1))) n).unimprovedCount := by
  have hfun : (fun t ↦ fullGaussianDL d m S x (seq (t + 1))) =
      fun t ↦ mdlObjective d m S x (seq (t + 1)) +
        ((S.card : ℝ) * (d : ℝ) * Real.log (2 * Real.pi)) / 2 := by
    funext t
    exact fullGaussianDL_eq_mdlObjective_add_const d m S x (seq (t + 1))
  rw [hfun]
  exact patienceTrace_add_const_unimprovedCount _ _ n

private lemma patienceTrace_unimprovedCount_step_le (costs : ℕ → ℝ) (n : ℕ) :
    (patienceTrace costs (n + 1)).unimprovedCount ≤
      (patienceTrace costs n).unimprovedCount + 1 := by
  rw [patienceTrace_succ]
  unfold PatienceState.step
  split_ifs <;> dsimp only <;> omega

private lemma patienceTrace_bestCost_succ_of_antitone {costs : ℕ → ℝ}
    (hanti : Antitone costs) (n : ℕ) :
    (patienceTrace costs (n + 1)).bestCost = (costs n : WithTop ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [patienceTrace_succ]
    by_cases hlt : costs (n + 1) < costs n
    · have hlt' : (costs (n + 1) : WithTop ℝ) < (patienceTrace costs (n + 1)).bestCost := by
        rw [ih, WithTop.coe_lt_coe]; exact hlt
      rw [PatienceState.step_of_lt hlt']
    · have hlt' : ¬ ((costs (n + 1) : WithTop ℝ) < (patienceTrace costs (n + 1)).bestCost) := by
        rw [ih, WithTop.coe_lt_coe]; exact hlt
      have hle : costs (n + 1) ≤ costs n := hanti (Nat.le_succ n)
      have heq : costs (n + 1) = costs n := le_antisymm hle (not_lt.mp hlt)
      rw [PatienceState.step_of_not_lt hlt']
      dsimp only
      rw [ih, heq]

private lemma patienceTrace_unimprovedCount_add_of_no_improve {costs : ℕ → ℝ} {a k : ℕ}
    (hno : ∀ j < k, ¬ ((costs (a + j) : WithTop ℝ) < (patienceTrace costs (a + j)).bestCost)) :
    (patienceTrace costs (a + k)).unimprovedCount =
      (patienceTrace costs a).unimprovedCount + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, patienceTrace_succ,
      PatienceState.step_of_not_lt (hno k (Nat.lt_succ_self k))]
    dsimp only
    rw [ih (fun j hj ↦ hno j (Nat.lt_succ_of_lt hj))]
    omega

private lemma patienceTrace_no_improve_of_lt_unimprovedCount {costs : ℕ → ℝ} :
    ∀ j n : ℕ, j < (patienceTrace costs n).unimprovedCount →
      j + 1 < n ∧
      ¬ ((costs (n - 1 - j) : WithTop ℝ) < (patienceTrace costs (n - 1 - j)).bestCost) ∧
      (patienceTrace costs (n - j)).unimprovedCount =
        (patienceTrace costs n).unimprovedCount - j
  | 0, 0, hj => by simp [PatienceState.init] at hj
  | 0, 1, hj => by simp at hj
  | 0, n + 2, hj => by
    refine ⟨by omega, ?_, by simp⟩
    intro hlt
    have hsub : n + 2 - 1 - 0 = n + 1 := by omega
    rw [hsub] at hlt
    rw [patienceTrace_succ, PatienceState.step_of_lt hlt] at hj
    simp at hj
  | j + 1, n, hj => by
    obtain ⟨hn, _, hcnt⟩ :=
      patienceTrace_no_improve_of_lt_unimprovedCount j n (Nat.lt_of_succ_lt hj)
    have hm1 : 1 ≤ n - 1 - j := by
      by_contra hlt
      have hnj : n - j = 1 := by omega
      rw [hnj, patienceTrace_one] at hcnt
      dsimp only at hcnt
      omega
    have hstep_nj : n - j = (n - 1 - j) + 1 := by omega
    have hno_prev : ¬ ((costs (n - 1 - j) : WithTop ℝ) <
        (patienceTrace costs (n - 1 - j)).bestCost) := by
      intro hlt
      rw [hstep_nj, patienceTrace_succ, PatienceState.step_of_lt hlt] at hcnt
      dsimp only at hcnt
      omega
    have hcnt_prev : (patienceTrace costs (n - 1 - j)).unimprovedCount =
        (patienceTrace costs n).unimprovedCount - (j + 1) := by
      rw [hstep_nj, patienceTrace_succ, PatienceState.step_of_not_lt hno_prev] at hcnt
      dsimp only at hcnt
      omega
    have hm2 : 2 ≤ n - 1 - j := by
      by_contra hlt
      have hm1_eq : n - 1 - j = 1 := by omega
      rw [hm1_eq, patienceTrace_one] at hcnt_prev
      dsimp only at hcnt_prev
      omega
    have hidx : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
    have hno_next : ¬ ((costs (n - 1 - (j + 1)) : WithTop ℝ) <
        (patienceTrace costs (n - 1 - (j + 1))).bestCost) := by
      intro hlt
      rw [hidx, patienceTrace_succ, PatienceState.step_of_lt hlt] at hcnt_prev
      dsimp only at hcnt_prev
      omega
    have hsub_eq : n - (j + 1) = n - 1 - j := by omega
    rw [hsub_eq]
    exact ⟨by omega, hno_next, hcnt_prev⟩

/-- **Patience-Bounded Early Stopping (Algorithm 1, Lines 2–3 and 15–21)**: along any
trajectory `seq : ℕ → Finpartition S` of $k^*$-means cycles (with `0 ≤ d * m`) and any
`1 ≤ patience`, Algorithm 1's `(best_cost, unimproved_count)` tracker reaches
`unimproved_count = patience` at a first cycle `t` with `patience ≤ t ≤ patience * Nat.bell S.card`
(in particular `t < patience * Nat.bell S.card + patience`). Moreover, the final `patience`
consecutive cycles `s ∈ [t + 1 - patience, t]` all fail the improvement test
`cost < best_cost`, preserve `mdlObjective`, and leave the partition stationary
(`seq (s + 1) = seq s`). -/
theorem kStarMeans_patience_termination {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} {x : κ → E} {seq : ℕ → Finpartition S}
    (hstep : ∀ t : ℕ, IsKStarMeansCycle d m S x (seq t) (seq (t + 1)))
    {patience : ℕ} (hp : 1 ≤ patience) :
    let costs : ℕ → ℝ := fun t ↦ mdlObjective d m S x (seq (t + 1))
    let tr := patienceTrace costs
    ∃ t : ℕ,
      patience ≤ t ∧
      t ≤ patience * Nat.bell S.card ∧
      t < patience * Nat.bell S.card + patience ∧
      (tr (t + 1)).unimprovedCount = patience ∧
      (∀ s < t, (tr (s + 1)).unimprovedCount < patience) ∧
      (∀ s : ℕ, t + 1 - patience ≤ s → s ≤ t →
        ¬ ((costs s : WithTop ℝ) < (tr s).bestCost) ∧
        mdlObjective d m S x (seq (s + 1)) = mdlObjective d m S x (seq s) ∧
        seq (s + 1) = seq s) := by
  classical
  intro costs tr
  have hanti : Antitone costs :=
    antitone_nat_of_succ_le fun n ↦ (hstep (n + 1)).mdlObjective_le hdm
  have hbest : ∀ n : ℕ, (tr (n + 1)).bestCost = (costs n : WithTop ℝ) :=
    patienceTrace_bestCost_succ_of_antitone hanti
  have hbound : ∃ t ≤ patience * Nat.bell S.card, patience ≤ (tr (t + 1)).unimprovedCount := by
    by_contra hall
    push Not at hall
    have hblock : ∀ b < Nat.bell S.card,
        ∃ j < patience, costs (b * patience + j + 1) < costs (b * patience + j) := by
      intro b hb
      by_contra hno
      push Not at hno
      have hno' : ∀ j < patience,
          ¬ ((costs (b * patience + 1 + j) : WithTop ℝ) <
            (tr (b * patience + 1 + j)).bestCost) := by
        intro j hj
        have heq1 : b * patience + 1 + j = b * patience + j + 1 := by omega
        rw [heq1, hbest (b * patience + j), WithTop.coe_lt_coe]
        exact not_lt.mpr (hno j hj)
      have hadd := patienceTrace_unimprovedCount_add_of_no_improve hno'
      have heq2 : b * patience + 1 + patience = (b * patience + patience) + 1 := by omega
      rw [heq2] at hadd
      have hle_prod : b * patience + patience ≤ patience * Nat.bell S.card := by
        calc b * patience + patience = (b + 1) * patience := by ring
          _ ≤ Nat.bell S.card * patience := Nat.mul_le_mul_right patience hb
          _ = patience * Nat.bell S.card := mul_comm _ _
      have hlt_pat := hall (b * patience + patience) hle_prod
      dsimp only [tr] at hlt_pat
      omega
    choose jOf hjOf_lt hjOf_imp using hblock
    let idx : ℕ → ℕ
      | 0 => 0
      | b + 1 => if hb : b < Nat.bell S.card then b * patience + jOf b hb + 1 else 0
    have hsucc_lt : ∀ b < Nat.bell S.card, costs (idx (b + 1)) < costs (idx b) := by
      intro b hb
      cases b with
      | zero =>
        change costs (if hb0 : 0 < Nat.bell S.card then 0 * patience + jOf 0 hb0 + 1 else 0) <
          costs 0
        split_ifs
        exact lt_of_lt_of_le (hjOf_imp 0 hb) (hanti (Nat.zero_le _))
      | succ b =>
        have hb' : b < Nat.bell S.card := Nat.lt_of_succ_lt hb
        change costs (if h : b + 1 < Nat.bell S.card then
            (b + 1) * patience + jOf (b + 1) h + 1 else 0) <
          costs (if h' : b < Nat.bell S.card then b * patience + jOf b h' + 1 else 0)
        split_ifs
        have hle_idx : b * patience + jOf b hb' + 1 ≤ (b + 1) * patience + jOf (b + 1) hb := by
          have hj1 := hjOf_lt b hb'
          nlinarith
        exact lt_of_lt_of_le (hjOf_imp (b + 1) hb) (hanti hle_idx)
    have hstrict : ∀ {a b : ℕ}, a < b → b ≤ Nat.bell S.card →
        costs (idx b) < costs (idx a) := by
      intro a b hab hb
      induction b, hab using Nat.le_induction with
      | base => exact hsucc_lt a (by omega)
      | succ k hk ih => exact lt_trans (hsucc_lt k (by omega)) (ih (by omega))
    have hinj : Function.Injective (fun i : Fin (Nat.bell S.card + 1) ↦ seq (idx i.1 + 1)) := by
      intro i₁ i₂ heq
      dsimp only at heq
      by_contra hne
      have hne1 : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq' | hgt
      · have hclt := hstrict hlt (by omega)
        change mdlObjective d m S x (seq (idx i₂.1 + 1)) <
          mdlObjective d m S x (seq (idx i₁.1 + 1)) at hclt
        rw [heq] at hclt
        exact lt_irrefl _ hclt
      · exact hne1 heq'
      · have hclt := hstrict hgt (by omega)
        change mdlObjective d m S x (seq (idx i₁.1 + 1)) <
          mdlObjective d m S x (seq (idx i₂.1 + 1)) at hclt
        rw [heq] at hclt
        exact lt_irrefl _ hclt
    have hcard : Nat.bell S.card + 1 ≤ Nat.card (Finpartition S) := by
      simpa [Fintype.card_fin, Nat.card_eq_fintype_card] using
        Fintype.card_le_of_injective _ hinj
    rw [card_finpartition_eq_bell] at hcard
    omega
  have hex : ∃ t : ℕ, patience ≤ (tr (t + 1)).unimprovedCount :=
    let ⟨t₀, _, ht₀⟩ := hbound
    ⟨t₀, ht₀⟩
  let t := Nat.find hex
  have ht_ge : patience ≤ (tr (t + 1)).unimprovedCount := Nat.find_spec hex
  have ht_min : ∀ s < t, (tr (s + 1)).unimprovedCount < patience := fun s hs ↦
    not_le.mp (Nat.find_min hex hs)
  have ht_le_bell : t ≤ patience * Nat.bell S.card := by
    obtain ⟨t₀, ht₀_le, ht₀_ge⟩ := hbound
    exact (Nat.find_min' hex ht₀_ge).trans ht₀_le
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_ge
    simp [tr] at ht_ge
    omega
  have ht_eq : (tr (t + 1)).unimprovedCount = patience := by
    have hprev := ht_min (t - 1) (by omega)
    have hstep_le := patienceTrace_unimprovedCount_step_le costs t
    have hts : (t - 1) + 1 = t := by omega
    rw [hts] at hprev
    dsimp only [tr] at ht_ge hprev ⊢
    omega
  have hback_pat : patience - 1 < (tr (t + 1)).unimprovedCount := by omega
  obtain ⟨ht_pat_lt, _, _⟩ :=
    patienceTrace_no_improve_of_lt_unimprovedCount (patience - 1) (t + 1) hback_pat
  have hp_le_t : patience ≤ t := by omega
  refine ⟨t, hp_le_t, ht_le_bell, by omega, ht_eq, ht_min, ?_⟩
  intro s hs1 hs2
  have hj_lt : t - s < (tr (t + 1)).unimprovedCount := by omega
  obtain ⟨_, hno_s, _⟩ := patienceTrace_no_improve_of_lt_unimprovedCount (t - s) (t + 1) hj_lt
  have hidx_s : t + 1 - 1 - (t - s) = s := by omega
  rw [hidx_s] at hno_s
  have hs_pos : 1 ≤ s := by omega
  have hno_cost : ¬ (costs s < costs (s - 1)) := by
    have hs_eq : (s - 1) + 1 = s := by omega
    have hbest_s : (tr s).bestCost = (costs (s - 1) : WithTop ℝ) := by
      rw [← hs_eq]
      exact hbest (s - 1)
    rwa [hbest_s, WithTop.coe_lt_coe] at hno_s
  have hle_s : mdlObjective d m S x (seq (s + 1)) ≤ mdlObjective d m S x (seq s) :=
    (hstep s).mdlObjective_le hdm
  have hlt_eq : costs s = mdlObjective d m S x (seq (s + 1)) := rfl
  have hlt_prev : costs (s - 1) = mdlObjective d m S x (seq s) := by
    dsimp only [costs]
    have hs_eq : (s - 1) + 1 = s := by omega
    rw [hs_eq]
  rw [hlt_eq, hlt_prev] at hno_cost
  have heq_obj : mdlObjective d m S x (seq (s + 1)) = mdlObjective d m S x (seq s) :=
    le_antisymm hle_s (not_lt.mp hno_cost)
  have heq_seq : seq (s + 1) = seq s := by
    by_contra hne
    have hlt_obj := (hstep s).mdlObjective_lt_of_ne hdm hne
    exact lt_irrefl _ (heq_obj ▸ hlt_obj)
  exact ⟨hno_s, heq_obj, heq_seq⟩

end FiniteConvergence

section WitnessesAndErrata

private noncomputable def pt1 (v : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ v

private noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma norm_pt1_sub (u v : ℝ) : ‖pt1 u - pt1 v‖ = |u - v| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [pt1, Real.sqrt_sq_eq_abs]

private lemma norm_pt2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖pt2 a₁ b₁ - pt2 a₂ b₂‖ = Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [pt2]

private lemma centroid_apply_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset ι} (hA : A.Nonempty) (x : ι → E) :
    A.centroid ℝ x = (A.card : ℝ)⁻¹ • ∑ i ∈ A, x i := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination]
  · simp [Finset.centroidWeights, Finset.smul_sum]
  · simp only [Finset.centroidWeights_apply, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hA.card_ne_zero)

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl

/-- **Non-Vacuity Witness**: on a 4-point dataset in $\mathbb{R}^2$ consisting of two separated
clusters `{(0,0), (0,2)}` and `{(10,0), (10,2)}`, `k*means` initialized at the single-cluster
partition `initialSingleCluster` executes a split cycle strictly decreasing `mdlObjective` and
then stabilizes at the 2-cluster partition. -/
theorem exists_nontrivial_kStarMeans_convergence :
    ∃ (S : Finset (Fin 4)) (hS : S.Nonempty) (x : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (P₂ : Finpartition S),
      P₂.parts.card = 2 ∧
      IsKStarMeansCycle 2 1 S x (initialSingleCluster hS) P₂ ∧
      mdlObjective 2 1 S x P₂ < mdlObjective 2 1 S x (initialSingleCluster hS) ∧
      IsKStarMeansCycle 2 1 S x P₂ P₂ := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 0 2, pt2 10 0, pt2 10 2]
  let S : Finset (Fin 4) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  let P₀ : Finpartition S := initialSingleCluster hS
  let A₁ : Finset (Fin 4) := {0, 1}
  let A₂ : Finset (Fin 4) := {2, 3}
  have hA : S ∈ P₀.parts := Finset.mem_singleton_self S
  have h1ne : A₁.Nonempty := ⟨0, by simp [A₁]⟩
  have h2ne : A₂.Nonempty := ⟨2, by simp [A₂]⟩
  have hdisj : Disjoint A₁ A₂ := by decide
  have hunion : A₁ ∪ A₂ = S := by decide
  let P₂ : Finpartition S := splitPart P₀ hA h1ne h2ne hdisj hunion
  have hcard2 : P₂.parts.card = 2 := by
    rw [splitPart_parts_card, initialSingleCluster_parts_card]
  have hcentS : S.centroid ℝ x = pt2 5 1 := by
    rw [centroid_apply_eq hS]
    ext i
    fin_cases i <;>
      simp [S, x, pt2, Fin.sum_univ_four] <;> norm_num
  have hcent1 : A₁.centroid ℝ x = pt2 0 1 := by
    rw [centroid_apply_eq h1ne]
    ext i
    fin_cases i <;>
      simp [A₁, x, pt2]
  have hcent2 : A₂.centroid ℝ x = pt2 10 1 := by
    rw [centroid_apply_eq h2ne]
    ext i
    fin_cases i <;>
      simp [A₂, x, pt2]; norm_num
  have hQS : clusterSumSq S x = 104 := by
    rw [clusterSumSq_apply, hcentS, Fin.sum_univ_four]
    simp only [x, vec4_zero, vec4_one, vec4_two, vec4_three, norm_pt2_sub]
    have hsq : ∀ u : ℝ, 0 ≤ u → Real.sqrt u ^ 2 = u := fun u hu ↦ Real.sq_sqrt hu
    rw [hsq _ (by norm_num), hsq _ (by norm_num), hsq _ (by norm_num), hsq _ (by norm_num)]
    norm_num
  have hQ1 : clusterSumSq A₁ x = 2 := by
    rw [clusterSumSq_apply, hcent1, Finset.sum_pair (by decide)]
    simp only [x, vec4_zero, vec4_one, norm_pt2_sub]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hQ2 : clusterSumSq A₂ x = 2 := by
    rw [clusterSumSq_apply, hcent2, Finset.sum_pair (by decide)]
    simp only [x, vec4_two, vec4_three, norm_pt2_sub]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hsub : mdlObjective 2 1 S x P₂ - mdlObjective 2 1 S x P₀ =
      2 + 4 * Real.log 2 - 50 := by
    rw [splitPart_mdlObjective_sub, initialSingleCluster_parts_card, hQS, hQ1, hQ2]
    have hScard : (S.card : ℝ) = 4 := by simp [S]
    rw [hScard]
    norm_num
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hlt : mdlObjective 2 1 S x P₂ < mdlObjective 2 1 S x P₀ := by linarith
  have hLloyd0 : IsLloydStep S x P₀ P₀ := by
    refine ⟨P₀.part, fun y hy ↦ P₀.part_mem.mpr hy, ?_, ?_,
      (voronoiPartition_part_eq_self S P₀).symm⟩
    · intro y hy A hA'
      have hAe : A = P₀.part y := by
        rw [Finset.mem_singleton.mp hA', P₀.part_eq_of_mem (Finset.mem_singleton_self S) hy]
      rw [hAe]
    · intro y _ hne
      exact absurd rfl hne
  have hSplit0 : IsMaybeSplitStep 2 1 S x P₀ P₂ :=
    Or.inr ⟨S, A₁, A₂, hA, h1ne, h2ne, hdisj, hunion, rfl, hlt⟩
  have hne20 : P₂ ≠ P₀ := fun heq ↦ by
    have h1 := congrArg (fun P : Finpartition S ↦ P.parts.card) heq
    rw [hcard2, initialSingleCluster_parts_card] at h1
    omega
  have hCycle0 : IsKStarMeansCycle 2 1 S x P₀ P₂ :=
    ⟨P₀, P₂, hLloyd0, hSplit0, Or.inl ⟨hne20, rfl⟩⟩
  have hLloyd2 : IsLloydStep S x P₂ P₂ := by
    refine ⟨P₂.part, fun y hy ↦ P₂.part_mem.mpr hy, ?_, ?_,
      (voronoiPartition_part_eq_self S P₂).symm⟩
    · intro y _ A hA'
      have hpart1 : ∀ z ∈ A₁, P₂.part z = A₁ := fun z hz ↦
        P₂.part_eq_of_mem (by simp [P₂, splitPart_parts]) hz
      have hpart2 : ∀ z ∈ A₂, P₂.part z = A₂ := fun z hz ↦
        P₂.part_eq_of_mem (by simp [P₂, splitPart_parts]) hz
      have hA_cases : A = A₁ ∨ A = A₂ := by
        have hparts : P₂.parts = {A₁, A₂} := by
          ext B
          simp [P₂, splitPart_parts, P₀, initialSingleCluster]
        rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hA'
        exact hA'
      fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hpart1 0 (by simp [A₁]), hcent1]
        rcases hA_cases with rfl | rfl
        · rw [hcent1]
        · rw [hcent2]
          simp only [x, vec4_zero, norm_pt2_sub]
          exact Real.sqrt_le_sqrt (by norm_num)
      · rw [hpart1 1 (by simp [A₁]), hcent1]
        rcases hA_cases with rfl | rfl
        · rw [hcent1]
        · rw [hcent2]
          simp only [x, vec4_one, norm_pt2_sub]
          exact Real.sqrt_le_sqrt (by norm_num)
      · rw [hpart2 2 (by simp [A₂]), hcent2]
        rcases hA_cases with rfl | rfl
        · rw [hcent1]
          simp only [x, vec4_two, norm_pt2_sub]
          exact Real.sqrt_le_sqrt (by norm_num)
        · rw [hcent2]
      · rw [hpart2 3 (by simp [A₂]), hcent2]
        rcases hA_cases with rfl | rfl
        · rw [hcent1]
          simp only [x, vec4_three, norm_pt2_sub]
          exact Real.sqrt_le_sqrt (by norm_num)
        · rw [hcent2]
    · intro y _ hne
      exact absurd rfl hne
  have hCycle2 : IsKStarMeansCycle 2 1 S x P₂ P₂ :=
    ⟨P₂, P₂, hLloyd2, Or.inl rfl, Or.inr ⟨rfl, P₂, hLloyd2, Or.inl rfl⟩⟩
  exact ⟨S, hS, x, P₂, hcard2, hCycle0, hlt, hCycle2⟩

/-- **ERRATA Counterexample 1 (Section 3.2.1 & Algorithm 2 Split Threshold)**: on a 2-point
dataset `{-2, 2}` in $\mathbb{R}^1$ with `d = 1, m = 3` (`k = 1, N = 2`), the heuristic threshold
condition $Q(S) - (Q(S_1) + Q(S_2)) = 8 > 2 = 2N/(k+1)$ holds, yet splitting increases
`mdlObjective` by `3 + 2 log 2 - 4 > 0`, refuting monotone MDL decrease under the uncalibrated
split threshold. -/
theorem exists_heuristic_split_increases_mdlObjective :
    ∃ (S : Finset (Fin 2)) (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (P : Finpartition S)
      (A A₁ A₂ : Finset (Fin 2)) (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
      (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A),
      (2 * (S.card : ℝ) / ((P.parts.card : ℝ) + 1) <
        clusterSumSq A x - (clusterSumSq A₁ x + clusterSumSq A₂ x)) ∧
      mdlObjective 1 3 S x P < mdlObjective 1 3 S x (splitPart P hA h₁ h₂ hdisj hunion) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1 (-2), pt1 2]
  let S : Finset (Fin 2) := Finset.univ
  let P : Finpartition S := Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  let A₁ : Finset (Fin 2) := {0}
  let A₂ : Finset (Fin 2) := {1}
  have hA : S ∈ P.parts := Finset.mem_singleton_self S
  have h1ne : A₁.Nonempty := ⟨0, by simp [A₁]⟩
  have h2ne : A₂.Nonempty := ⟨1, by simp [A₂]⟩
  have hdisj : Disjoint A₁ A₂ := by decide
  have hunion : A₁ ∪ A₂ = S := by decide
  have hcentS : S.centroid ℝ x = pt1 0 := by
    rw [centroid_apply_eq Finset.univ_nonempty]
    ext i; fin_cases i; simp [x, pt1, Fin.sum_univ_two]
  have hcent1 : A₁.centroid ℝ x = pt1 (-2) := by
    rw [centroid_apply_eq h1ne]
    ext i; fin_cases i; simp [A₁, x, pt1]
  have hcent2 : A₂.centroid ℝ x = pt1 2 := by
    rw [centroid_apply_eq h2ne]
    ext i; fin_cases i; simp [A₂, x, pt1]
  have hQS : clusterSumSq S x = 8 := by
    rw [clusterSumSq_apply, hcentS, Fin.sum_univ_two]
    simp [x, norm_pt1_sub]; norm_num
  have hQ1 : clusterSumSq A₁ x = 0 := by
    rw [clusterSumSq_apply, hcent1]; simp [A₁, x]
  have hQ2 : clusterSumSq A₂ x = 0 := by
    rw [clusterSumSq_apply, hcent2]; simp [A₂, x]
  have hsub : mdlObjective 1 3 S x (splitPart P hA h1ne h2ne hdisj hunion) -
      mdlObjective 1 3 S x P = 3 + 2 * Real.log 2 - 4 := by
    rw [splitPart_mdlObjective_sub]
    simp only [P, Finpartition.indiscrete_parts, Finset.card_singleton, S, Finset.card_univ,
      Fintype.card_fin, hQS, hQ1, hQ2]
    norm_num
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) :=
      Real.add_one_lt_exp (by norm_num)
    have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    have hpos : (0 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    have hlt2 : (Real.exp (-(1 / 2 : ℝ)))⁻¹ < 2 := by
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    linarith
  refine ⟨S, x, P, S, A₁, A₂, hA, h1ne, h2ne, hdisj, hunion, ?_, by linarith⟩
  rw [hQS, hQ1, hQ2]
  simp only [S, P, Finpartition.indiscrete_parts, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- **ERRATA Verification 2 (Section 3.2.2 & Algorithm 3 Merge Criterion)**: for `k ≥ 2` and
`0 ≤ d * m`, the conservative merge condition
$\frac{1}{2}(Q(A_1 \cup A_2) - (Q(A_1) + Q(A_2))) - N/k < 0$ (with strict `< 0` rather than
Section 3.2.2's `> 0`, and with the `1/2` factor omitted in Algorithm 3) strictly implies
`mdlObjective(mergeParts) < mdlObjective(P)` because $\log k - \log(k - 1) > 1/k$. -/
theorem merge_heuristic_lt_implies_mdlObjective_lt {κ E : Type*} [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (hne : A₁ ≠ A₂) (x : κ → E)
    (hheur : (clusterSumSq (A₁ ∪ A₂) x - (clusterSumSq A₁ x + clusterSumSq A₂ x)) / 2 -
      (S.card : ℝ) / (P.parts.card : ℝ) < 0) :
    mdlObjective d m S x (mergeParts P h₁ h₂ hne) < mdlObjective d m S x P := by
  have hk2 : 2 ≤ P.parts.card := Finset.one_lt_card.mpr ⟨A₁, h₁, A₂, h₂, hne⟩
  have hkpos : (0 : ℝ) < (P.parts.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1pos : (0 : ℝ) < ((P.parts.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_pos : (0 : ℝ) < ((P.parts.card - 1 : ℕ) : ℝ) / (P.parts.card : ℝ) :=
    div_pos hkm1pos hkpos
  have h1 := Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div hkm1pos.ne' hkpos.ne'] at h1
  have hcast : ((P.parts.card - 1 : ℕ) : ℝ) = (P.parts.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P.parts.card), Nat.cast_one]
  rw [hcast] at h1
  have hdiv : ((P.parts.card : ℝ) - 1) / (P.parts.card : ℝ) - 1 = -(1 / (P.parts.card : ℝ)) := by
    field_simp [hkpos.ne']
    ring
  rw [hdiv, ← hcast] at h1
  have hlog : 1 / (P.parts.card : ℝ) ≤
      Real.log (P.parts.card : ℝ) - Real.log ((P.parts.card - 1 : ℕ) : ℝ) := by
    linarith
  have hSnn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hidx : (S.card : ℝ) / (P.parts.card : ℝ) ≤
      (S.card : ℝ) * (Real.log (P.parts.card : ℝ) - Real.log ((P.parts.card - 1 : ℕ) : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hlog hSnn
  rw [← sub_lt_zero, mergeParts_mdlObjective_sub]
  linarith

/-- **ERRATA Counterexample 3 (Algorithm 1, Line 7 Strict Inequality Subclusters)**: on the
3-point dataset `{-1, 0, 1}` in $\mathbb{R}^1$ with subcentroids `-1` and `1`, the two
strict-inequality subclusters `{x ∈ X : ‖x - (-1)‖ < ‖x - 1‖}` and
`{x ∈ X : ‖x - 1‖ < ‖x - (-1)‖}` fail to cover `X` because `0` is equidistant from `-1` and `1`. -/
theorem exists_strict_subcluster_misses_equidistant_point :
    ∃ (X : Finset (Fin 3)) (x : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (μ₁ μ₂ : EuclideanSpace ℝ (Fin 1)),
      let C₁ := X.filter fun i ↦ ‖x i - μ₁‖ < ‖x i - μ₂‖
      let C₂ := X.filter fun i ↦ ‖x i - μ₂‖ < ‖x i - μ₁‖
      C₁ ∪ C₂ ≠ X := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![pt1 (-1), pt1 0, pt1 1]
  refine ⟨Finset.univ, x, pt1 (-1), pt1 1, ?_⟩
  dsimp only
  intro heq
  have hmem : (1 : Fin 3) ∈
      (Finset.univ.filter fun i : Fin 3 ↦ ‖x i - pt1 (-1)‖ < ‖x i - pt1 1‖) ∪
      (Finset.univ.filter fun i : Fin 3 ↦ ‖x i - pt1 1‖ < ‖x i - pt1 (-1)‖) := by
    rw [heq]
    exact Finset.mem_univ 1
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, x, vec3_one,
    norm_pt1_sub] at hmem
  norm_num at hmem

/-- **ERRATA Witness 4 (Appendix C Bell-Number Index)**: on a 2-element set
`Finset.univ : Finset (Fin 2)`, the number of partitions is `Nat.bell 2 = 2`, whereas
`Nat.bell 3 = 5` (Graham, Knuth, Patashnik, *Concrete Mathematics*, Eq. (6.10)). -/
theorem card_finpartition_two_ne_bell_three :
    Nat.card (Finpartition (Finset.univ : Finset (Fin 2))) = Nat.bell 2 ∧
      Nat.card (Finpartition (Finset.univ : Finset (Fin 2))) ≠ Nat.bell 3 := by
  have h2 : Nat.card (Finpartition (Finset.univ : Finset (Fin 2))) = Nat.bell 2 := by
    rw [card_finpartition_eq_bell, Finset.card_univ, Fintype.card_fin]
  have h3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ]
    have hIic : Finset.Iic 2 = {0, 1, 2} := rfl
    rw [hIic]
    simp
  refine ⟨h2, ?_⟩
  rw [h2, h3, Nat.bell_two]
  decide

end WitnessesAndErrata

end Papers.arxiv_2505_11904
