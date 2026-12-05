module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.RateEvolution
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allelic Partitions, Markov Jump Generators, and Master ODE Projection

Formalization of the allelic partition state space $\mathcal{P}_N$, mutation ($s_i$) and
migration ($\sigma_{j \to i}$) operators, empirical partition frequencies $f_\pi(\vec{\sigma})$
and genetic proximities $P^L_{ij}(\vec{\sigma})$, the transition rate matrix $A(\vec{\rho})$,
the $L$-locus Markov jump generator $Q^L$, its action on empirical frequencies, the quadratic
variation integrand bound, and the algebraic projection of the master Kolmogorov drift onto
pairwise genetic proximities for `arXiv:2503.22784v3`.

## Main declarations

* `AllelicPartition`, `sameBlock`, `card_allelicPartition`, `allelicPartition_ext_iff`,
  `isolatePartition`, `migratePartition`.
* `LocusPartitions`, `empiricalPartitionFreq`, `empiricalProximity`, `blockProb`,
  `sum_empiricalPartitionFreq`, `empiricalProximity_eq_sum_sameBlock`.
* `partitionOffDiagRate`, `partitionRateMatrix`, `isMarkovGenerator_partitionRateMatrix`,
  `totalOffDiagRate_partitionRateMatrix_le`,
  `exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix`.
* `unsummedPartitionOffDiagRate`, `unsummedPartitionRateMatrix`,
  `erratum_unsummed_bullet_inconsistent`, `erratum_unsummed_symm_rate_mismatch`,
  `erratum_unsummed_symm_drift_mismatch`, `erratum_unsummed_symm_propGen_mismatch`.
* `locusJumpRate`, `locusGenerator`, `locusGenerator_apply_sum_single_locus`,
  `locusGenerator_empiricalPartitionFreq`,
  `locusGenerator_empiricalPartitionFreq_eq_kolmogorovDrift`,
  `erratum_scalar_propGen_const_counterexample`, `erratum_scalar_propGen_indicator_counterexample`,
  `locusQuadVarIntegrand_le`, `locusQuadVarIntegrand_le_bell`.
* `sum_sameBlock_vecMul_partitionRateMatrix`, `sum_sameBlock_kolmogorovDrift`.

## Source correspondence (`main.tex`, v3)

* Section 2 (`\label{chap:model}`, lines 368–432): `\label{eq:def_genprox}` (`empiricalProximity`)
  and `\label{eq:ODE}` (`sum_sameBlock_vecMul_partitionRateMatrix`,
  `sum_sameBlock_kolmogorovDrift`).
* SI Section 1 (`\label{chap:master_eq}`, `\label{eq:EqSystemPij}`, lines 1435–1441): algebraic
  projection of $\vec{\rho} A(\vec{\rho})$ onto pairwise block indicators.
* SI Section 1.1 (`\label{chap:master_eq_part}`, lines 1446–1564): $\mathcal{P}_N$ and $B_N$
  (`AllelicPartition`, `card_allelicPartition`); `\label{eq:MastEqGen}`, `\label{eq:DefProxGen}`,
  `\label{DefXL}` (`LocusPartitions`, `empiricalPartitionFreq`, `empiricalProximity`); $s_i$ and
  $\sigma_{j \to i}$ (`isolatePartition`, `migratePartition`); $A(\vec{\rho})$
  (`partitionRateMatrix`, `isMarkovGenerator_partitionRateMatrix`,
  `totalOffDiagRate_partitionRateMatrix_le`,
  `exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix`); `\label{PropGen}`
  (`locusGenerator_empiricalPartitionFreq`); and `\label{MajGen}` (`locusQuadVarIntegrand_le_bell`).

## Formalization Notes (`arXiv:2503.22784v3`, SI Section 1.1)

1. **Unsummed transition rates $A_{\pi, \pi'}(\vec{\rho})$ (lines 1495–1500)**: defining
   $A_{\pi, \pi'}(\vec{\rho})$ existentially rather than summing over $i$ and $(i, j)$ is
   ill-defined when $M_{01} \ne M_{10}$ (`erratum_unsummed_bullet_inconsistent`), and for
   $M_{01} = M_{10} = m$ assigns rate $\mu$ instead of $2\mu$ from $\top$ to $\bot$, halving the
   drift (`erratum_unsummed_symm_rate_mismatch`, `erratum_unsummed_symm_drift_mismatch`,
   `erratum_unsummed_symm_propGen_mismatch`).
2. **Scalar observable statement in generator identity (`\label{PropGen}`, lines 1524–1531)**:
   $Q^L f(\nu) = f(\nu) A(f(\nu))$ for scalar $f : \mathcal{P}_N^{\otimes L} \to \mathbb{R}$ is
   ill-typed and false when $f(\nu)$ is broadcast to a constant vector
   (`erratum_scalar_propGen_const_counterexample`,
   `erratum_scalar_propGen_indicator_counterexample`); `locusGenerator_empiricalPartitionFreq`
   proves the repaired vector identity for $\vec{f}(\nu) = (f_\pi(\nu))_{\pi}$.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2503_22784

/-! ### 1. Allelic partitions and Bell numbers -/

section AllelicPartitions

/-- The finite set $\mathcal{P}_N$ of set partitions of the $N$ populations `{0, ..., N - 1}`. -/
abbrev AllelicPartition (N : ℕ) := Finpartition (Finset.univ : Finset (Fin N))

/-- Two populations $i$ and $j$ belong to the same block of $\pi$ ($i \sim_\pi j$). -/
def sameBlock {N : ℕ} (π : AllelicPartition N) (i j : Fin N) : Prop := π.part i = π.part j

instance decidableRelSameBlock {N : ℕ} (π : AllelicPartition N) : DecidableRel (sameBlock π) :=
  fun i j ↦ inferInstanceAs (Decidable (π.part i = π.part j))

/-- Definitional expansion of `sameBlock`. -/
theorem sameBlock_def {N : ℕ} (π : AllelicPartition N) (i j : Fin N) :
    sameBlock π i j = (π.part i = π.part j) := rfl

/-- Characterization of `sameBlock` as equality of blocks containing $i$ and $j$. -/
theorem sameBlock_iff {N : ℕ} (π : AllelicPartition N) (i j : Fin N) :
    sameBlock π i j ↔ π.part i = π.part j := Iff.rfl

/-- Membership in `π.part j` is equivalent to `sameBlock π i j`. -/
theorem mem_part_iff_sameBlock {N : ℕ} (π : AllelicPartition N) (i j : Fin N) :
    i ∈ π.part j ↔ sameBlock π i j :=
  π.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j)

/-- Reflexivity of `sameBlock`: every population shares a block with itself. -/
@[simp] theorem sameBlock_self {N : ℕ} (π : AllelicPartition N) (i : Fin N) : sameBlock π i i :=
  (sameBlock_iff π i i).mpr rfl

/-- Symmetry of `sameBlock`. -/
theorem sameBlock_symm {N : ℕ} {π : AllelicPartition N} {i j : Fin N} (h : sameBlock π i j) :
    sameBlock π j i := Eq.symm h

/-- Commutativity of `sameBlock`. -/
theorem sameBlock_comm {N : ℕ} (π : AllelicPartition N) (i j : Fin N) :
    sameBlock π i j ↔ sameBlock π j i := eq_comm

/-- Transitivity of `sameBlock`. -/
theorem sameBlock_trans {N : ℕ} {π : AllelicPartition N} {i j k : Fin N}
    (h₁ : sameBlock π i j) (h₂ : sameBlock π j k) : sameBlock π i k := Eq.trans h₁ h₂

/-- In the discrete singleton partition $\bot$, $i \sim_\bot j$ holds iff $i = j$. -/
@[simp, grind =] theorem sameBlock_bot_iff {N : ℕ} (i j : Fin N) :
    sameBlock (⊥ : AllelicPartition N) i j ↔ i = j := by
  have hpart (k : Fin N) : (⊥ : AllelicPartition N).part k = {k} :=
    Finpartition.part_eq_of_mem _ (Finpartition.mem_bot_iff.2 ⟨k, Finset.mem_univ k, rfl⟩)
      (Finset.mem_singleton_self k)
  rw [sameBlock_iff, hpart i, hpart j, Finset.singleton_inj]

/-- In the indiscrete single-block partition $\top$, any two populations share a block. -/
@[simp] theorem sameBlock_top {N : ℕ} (i j : Fin N) : sameBlock (⊤ : AllelicPartition N) i j := by
  have huniv : (Finset.univ : Finset (Fin N)) ∈ (⊤ : AllelicPartition N).parts := by
    change Finset.univ ∈ (if h : (Finset.univ : Finset (Fin N)) = ∅ then _ else
      Finpartition.indiscrete h).parts
    rw [dite_eq_right (Finset.univ_nonempty_iff.2 ⟨i⟩).ne_empty]; exact Finset.mem_singleton_self _
  rw [sameBlock_iff, Finpartition.part_eq_of_mem _ huniv (Finset.mem_univ i),
    Finpartition.part_eq_of_mem _ huniv (Finset.mem_univ j)]

/-- Two allelic partitions are equal iff they induce the same block-equivalence relation. -/
theorem allelicPartition_ext_iff {N : ℕ} (π₁ π₂ : AllelicPartition N) :
    π₁ = π₂ ↔ ∀ i j : Fin N, sameBlock π₁ i j ↔ sameBlock π₂ i j := by
  refine ⟨fun h _ _ ↦ h ▸ Iff.rfl, fun h ↦ ?_⟩
  have hpart (j : Fin N) : π₁.part j = π₂.part j := by
    ext i; rw [mem_part_iff_sameBlock, mem_part_iff_sameBlock]; exact h i j
  ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨j, hj⟩ := π₁.nonempty_of_mem_parts ht
    rw [← π₁.part_eq_of_mem ht hj, hpart j]; exact π₂.part_mem.2 (Finset.mem_univ j)
  · obtain ⟨j, hj⟩ := π₂.nonempty_of_mem_parts ht
    rw [← π₂.part_eq_of_mem ht hj, ← hpart j]; exact π₁.part_mem.2 (Finset.mem_univ j)

private lemma sdiff_disjoint_insert {α : Type*} [DecidableEq α] {a : α} {s t : Finset α}
    (ha : a ∉ s) : Disjoint (s \ t) (insert a t) :=
  Finset.disjoint_left.2 fun _ hy₁ hy₂ ↦ (Finset.mem_insert.1 hy₂).elim
    (fun h ↦ ha (h ▸ (Finset.mem_sdiff.1 hy₁).1)) (Finset.mem_sdiff.1 hy₁).2

private lemma sdiff_sup_insert {α : Type*} [DecidableEq α] {a : α} {s t : Finset α}
    (hts : t ⊆ s) : (s \ t) ⊔ insert a t = insert a s := by
  ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
  by_cases hya : y = a <;> by_cases hyt : y ∈ t <;> by_cases hys : y ∈ s <;>
    simp_all [fun h : y ∈ t ↦ hts h]

private lemma finpartition_sigma_ext {α : Type*} [DecidableEq α] {s : Finset α}
    {u v : s.powerset} (huv : u.1 = v.1) {P : Finpartition (s \ u.1)}
    {Q : Finpartition (s \ v.1)} (hparts : P.parts = Q.parts) :
    (⟨u, P⟩ : Σ w : s.powerset, Finpartition (s \ w.1)) = ⟨v, Q⟩ := by
  rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩; dsimp only at huv; subst huv
  exact congrArg _ (Finpartition.ext hparts)

private def finpartitionInsertEquiv {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) : Finpartition (insert a s) ≃ Σ t : s.powerset, Finpartition (s \ t.1) where
  toFun P :=
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.2 fun _ hx ↦
      (Finset.mem_insert.1 (P.part_subset a (Finset.mem_erase.1 hx).2)).resolve_left
        (Finset.mem_erase.1 hx).1⟩,
      (P.avoid (P.part a)).copy (by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a <;> by_cases hxp : x ∈ P.part a <;> by_cases hxs : x ∈ s <;>
          simp_all [P.mem_part ha_mem])⟩
  invFun x := x.2.extend (Finset.insert_ne_empty a x.1.1) (sdiff_disjoint_insert ha)
    (sdiff_sup_insert (Finset.mem_powerset.1 x.1.2))
  left_inv P := by
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    ext C; simp only [Finpartition.extend_parts, Finpartition.copy_parts, Finset.mem_insert,
      Finset.insert_erase (P.mem_part ha_mem), Finpartition.mem_avoid]
    refine ⟨?_, fun hC ↦ if hCa : C = P.part a then Or.inl hCa else Or.inr ⟨C, hC, fun hle ↦ ?_,
      (P.disjoint hC (P.part_mem.2 ha_mem) hCa).sdiff_eq_left⟩⟩
    · rintro (rfl | ⟨D, hD, hnotle, rfl⟩)
      · exact P.part_mem.2 ha_mem
      · have hdisj : Disjoint D (P.part a) :=
          P.disjoint hD (P.part_mem.2 ha_mem) (fun h ↦ hnotle (h ▸ le_rfl))
        rwa [hdisj.sdiff_eq_left]
    · obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hC
      exact Finset.disjoint_left.1 (P.disjoint hC (P.part_mem.2 ha_mem) hCa) hy (hle hy)
  right_inv := by
    rintro ⟨⟨t, ht⟩, Q⟩
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    let P := Q.extend (Finset.insert_ne_empty a t) (sdiff_disjoint_insert ha) (sdiff_sup_insert hts)
    have hpart : P.part a = insert a t :=
      Finpartition.part_eq_of_mem P (by simp [P]) (Finset.mem_insert_self a t)
    have hdisj_of {D : Finset α} (hD : D ∈ Q.parts) : Disjoint D (insert a t) :=
      Finset.disjoint_left.2 fun _ hyD hyat ↦ (Finset.mem_insert.1 hyat).elim
        (fun h ↦ ha (h ▸ (Finset.mem_sdiff.1 (Q.le hD hyD)).1))
        (Finset.mem_sdiff.1 (Q.le hD hyD)).2
    refine finpartition_sigma_ext
      (by dsimp only; rw [hpart, Finset.erase_insert (fun h ↦ ha (hts h))]) ?_
    ext C; simp only [Finpartition.copy_parts, Finpartition.mem_avoid, P, Finpartition.extend_parts,
      Finset.mem_insert, hpart]
    refine ⟨?_, fun hC ↦ ⟨C, Or.inr hC, fun hle ↦ ?_, (hdisj_of hC).sdiff_eq_left⟩⟩
    · rintro ⟨D, rfl | hD, hnotle, rfl⟩
      · exact absurd le_rfl hnotle
      · rwa [(hdisj_of hD).sdiff_eq_left]
    · obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hC
      exact Finset.disjoint_left.1 (hdisj_of hC) hy (hle hy)

private theorem card_finpartition {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n → Fintype.card (Finpartition s) = Nat.bell n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs; rcases eq_or_ne n 0 with rfl | hn
    · have hs0 : s = ∅ := Finset.card_eq_zero.1 hs
      subst hs0; rw [Nat.bell_zero, Fintype.card_eq_one_iff]
      refine ⟨Finpartition.empty (Finset α), fun P ↦ ?_⟩
      ext C; simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
      exact fun hC ↦ P.ne_empty hC (Finset.subset_empty.1 (P.le hC))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
      let s' := s.erase a
      have ha' : a ∉ s' := Finset.notMem_erase a s
      have hs'_card : s'.card = m := by rw [Finset.card_erase_of_mem ha, hs]; omega
      rw [← Finset.insert_erase ha, Fintype.card_congr (finpartitionInsertEquiv ha'),
        Fintype.card_sigma, s'.powerset.sum_coe_sort (fun t ↦ Fintype.card (Finpartition (s' \ t))),
        Finset.sum_congr rfl (fun t ht ↦ ih (m - t.card) (by omega) (s' \ t)
          (by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 ht), hs'_card])),
        ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic m)
          (fun t ht ↦ Finset.mem_Iic.2 (hs'_card ▸ Finset.card_le_card (Finset.mem_powerset.1 ht))),
        Nat.bell_succ m]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.powersetCard_eq_filter,
        Finset.sum_congr rfl (fun t ht ↦ by rw [(Finset.mem_powersetCard.1 ht).2]),
        Finset.sum_const, Finset.card_powersetCard, hs'_card, smul_eq_mul]

/-- The cardinality of $\mathcal{P}_N$ equals the $N$-th Bell number $B_N$. -/
theorem card_allelicPartition (N : ℕ) : Fintype.card (AllelicPartition N) = Nat.bell N :=
  (Fintype.card_congr (Equiv.refl _)).trans (card_finpartition N _ (by simp))

private lemma one_le_bell (N : ℕ) : 1 ≤ Nat.bell N := by
  rw [← card_allelicPartition N]; exact Fintype.card_pos

/-- For $2 \le N$, the discrete partition $\bot$ and indiscrete partition $\top$ are distinct. -/
theorem bot_ne_top_allelicPartition {N : ℕ} (hN : 2 ≤ N) : (⊥ : AllelicPartition N) ≠ ⊤ := by
  intro h; exact (fun heq : (⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ ↦ by
    have := congrArg Fin.val heq; simp at this)
    ((sameBlock_bot_iff _ _).1 (by rw [h]; exact sameBlock_top _ _))

/-- Every allelic partition of $2$ populations equals either $\bot$ or $\top$. -/
theorem allelicPartition_fin_two_eq_bot_or_top (π : AllelicPartition 2) : π = ⊥ ∨ π = ⊤ := by
  by_cases h01 : sameBlock π 0 1
  · right; rw [allelicPartition_ext_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [h01, sameBlock_symm h01]
  · left; have h10 : ¬ sameBlock π 1 0 := fun h ↦ h01 (sameBlock_symm h)
    rw [allelicPartition_ext_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- For $N = 2$, the universal finset of allelic partitions is `{⊥, ⊤}`. -/
theorem univ_allelicPartition_fin_two :
    (Finset.univ : Finset (AllelicPartition 2)) = {⊥, ⊤} := by
  ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact allelicPartition_fin_two_eq_bot_or_top π

private lemma erase_allelicPartition_fin_two {π₁ π₂ : AllelicPartition 2} (hne : π₁ ≠ π₂) :
    (Finset.univ.erase π₁) = {π₂} := by
  ext π; rw [Finset.mem_erase, Finset.mem_singleton]
  rcases allelicPartition_fin_two_eq_bot_or_top π with rfl | rfl <;>
    rcases allelicPartition_fin_two_eq_bot_or_top π₁ with rfl | rfl <;>
    rcases allelicPartition_fin_two_eq_bot_or_top π₂ with rfl | rfl <;>
    simp_all [eq_comm]

private lemma fin_two_eq_zero_one_or_one_zero (i j : Fin 2) (hij : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp_all

end AllelicPartitions

/-! ### 2. Mutation and migration operators on allelic partitions -/

section PartitionOperators

/-- Setoid isolating population $i$ into a singleton block. -/
def isolateSetoid {N : ℕ} (π : AllelicPartition N) (i : Fin N) : Setoid (Fin N) where
  r u v := (u = i ∧ v = i) ∨ (u ≠ i ∧ v ≠ i ∧ sameBlock π u v)
  iseqv :=
    { refl := fun u ↦ if hu : u = i then Or.inl ⟨hu, hu⟩ else Or.inr ⟨hu, hu, sameBlock_self π u⟩
      symm := fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)
        (fun ⟨hu, hv, huv⟩ ↦ .inr ⟨hv, hu, sameBlock_symm huv⟩)
      trans := by
        rintro u v w (⟨h1, h2⟩ | ⟨hu, hv, huv⟩) (⟨h3, h4⟩ | ⟨hv', hw, hvw⟩)
        · exact Or.inl ⟨h1, h4⟩
        · exact absurd h2 hv'
        · exact absurd h3 hv
        · exact Or.inr ⟨hu, hw, sameBlock_trans huv hvw⟩ }

instance decidableRelIsolateSetoid {N : ℕ} (π : AllelicPartition N) (i : Fin N) :
    DecidableRel (isolateSetoid π i).r :=
  fun u v ↦ inferInstanceAs (Decidable ((u = i ∧ v = i) ∨ (u ≠ i ∧ v ≠ i ∧ sameBlock π u v)))

/-- The mutation operator $s_i(\pi)$, isolating population $i$ into a singleton block. -/
def isolatePartition {N : ℕ} (π : AllelicPartition N) (i : Fin N) : AllelicPartition N :=
  Finpartition.ofSetoid (isolateSetoid π i)

/-- Two populations share a block in $s_i(\pi)$ iff both equal $i$ or neither equals $i$ and
they shared a block in $\pi$. -/
@[simp, grind =] theorem sameBlock_isolatePartition_iff {N : ℕ} (π : AllelicPartition N)
    (i u v : Fin N) :
    sameBlock (isolatePartition π i) u v ↔
      (u = i ∧ v = i) ∨ (u ≠ i ∧ v ≠ i ∧ sameBlock π u v) := by
  rw [← mem_part_iff_sameBlock, isolatePartition, Finpartition.mem_part_ofSetoid_iff_rel]
  change (v = i ∧ u = i) ∨ (v ≠ i ∧ u ≠ i ∧ sameBlock π v u) ↔ _
  simp only [sameBlock_comm π v u]; tauto

/-- If $i$ already forms a singleton block $\{i\}$ in $\pi$, then $s_i(\pi) = \pi$. -/
theorem isolatePartition_self_of_part_eq_singleton {N : ℕ} {π : AllelicPartition N} {i : Fin N}
    (hi : π.part i = {i}) : isolatePartition π i = π := by
  rw [allelicPartition_ext_iff]; intro u v; rw [sameBlock_isolatePartition_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ sameBlock_self π _) (fun h ↦ h.2.2),
    fun huv ↦ ?_⟩
  by_cases hui : u = i
  · subst hui; have hv := (mem_part_iff_sameBlock π v u).2 (sameBlock_symm huv)
    rw [hi, Finset.mem_singleton] at hv; exact Or.inl ⟨rfl, hv⟩
  · by_cases hvi : v = i
    · subst hvi; have hu := (mem_part_iff_sameBlock π u v).2 huv
      rw [hi, Finset.mem_singleton] at hu; exact absurd hu hui
    · exact Or.inr ⟨hui, hvi, huv⟩

/-- Mutating any population in the discrete partition $\bot$ leaves $\bot$ unchanged. -/
@[simp] theorem isolatePartition_bot {N : ℕ} (i : Fin N) :
    isolatePartition (⊥ : AllelicPartition N) i = ⊥ :=
  isolatePartition_self_of_part_eq_singleton (Finpartition.part_eq_of_mem _
    (Finpartition.mem_bot_iff.2 ⟨i, Finset.mem_univ i, rfl⟩) (Finset.mem_singleton_self i))

/-- Setoid merging population $j$ into the block of $\pi$ containing $i$. -/
def migrateSetoid {N : ℕ} (π : AllelicPartition N) (i j : Fin N) : Setoid (Fin N) :=
  Setoid.ker fun u ↦ if u = j then π.part i else π.part u

instance decidableRelMigrateSetoid {N : ℕ} (π : AllelicPartition N) (i j : Fin N) :
    DecidableRel (migrateSetoid π i j).r := fun u v ↦ inferInstanceAs
  (Decidable ((if u = j then π.part i else π.part u) = (if v = j then π.part i else π.part v)))

/-- The migration operator $\sigma_{j \to i}(\pi)$, placing $j$ into the block of $\pi$
containing $i$. -/
def migratePartition {N : ℕ} (π : AllelicPartition N) (i j : Fin N) : AllelicPartition N :=
  Finpartition.ofSetoid (migrateSetoid π i j)

/-- Two populations share a block in $\sigma_{j \to i}(\pi)$ iff their reassigned block labels
agree. -/
@[simp, grind =] theorem sameBlock_migratePartition_iff {N : ℕ} (π : AllelicPartition N)
    (i j u v : Fin N) :
    sameBlock (migratePartition π i j) u v ↔
      (if u = j then π.part i else π.part u) = (if v = j then π.part i else π.part v) := by
  rw [← mem_part_iff_sameBlock, migratePartition, Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

/-- Self-migration $\sigma_{i \to i}(\pi)$ leaves $\pi$ unchanged. -/
@[simp] theorem migratePartition_self {N : ℕ} (π : AllelicPartition N) (i : Fin N) :
    migratePartition π i i = π := by
  rw [allelicPartition_ext_iff]; intro u v; rw [sameBlock_migratePartition_iff, sameBlock_iff]
  by_cases hu : u = i <;> by_cases hv : v = i <;> simp [hu, hv, eq_comm]

/-- Migration from $i$ to $j$ leaves $\pi$ unchanged when $i$ and $j$ already share a block. -/
theorem migratePartition_eq_self_of_sameBlock {N : ℕ} {π : AllelicPartition N} {i j : Fin N}
    (hij : sameBlock π i j) : migratePartition π i j = π := by
  rw [allelicPartition_ext_iff]; intro u v; rw [sameBlock_migratePartition_iff, sameBlock_iff]
  have hlabel (w : Fin N) : (if w = j then π.part i else π.part w) = π.part w := by
    split_ifs with hw; · subst hw; exact hij
    · rfl
  rw [hlabel u, hlabel v]

/-- Any migration on the indiscrete partition $\top$ leaves $\top$ unchanged. -/
@[simp] theorem migratePartition_top {N : ℕ} (i j : Fin N) :
    migratePartition (⊤ : AllelicPartition N) i j = ⊤ :=
  migratePartition_eq_self_of_sameBlock (sameBlock_top i j)

/-- For $N = 2$, mutating either population in $\top$ produces $\bot$. -/
theorem isolatePartition_fin_two_top (i : Fin 2) :
    isolatePartition (⊤ : AllelicPartition 2) i = ⊥ := by
  rw [allelicPartition_ext_iff]; intro u v; rw [sameBlock_isolatePartition_iff, sameBlock_bot_iff]
  fin_cases i <;> fin_cases u <;> fin_cases v <;> decide

private lemma part_bot_fin_two (k : Fin 2) : (⊥ : AllelicPartition 2).part k = {k} :=
  Finpartition.part_eq_of_mem _ (Finpartition.mem_bot_iff.2 ⟨k, Finset.mem_univ k, rfl⟩)
    (Finset.mem_singleton_self k)

/-- For $N = 2$, migration $\sigma_{1 \to 0}(\bot)$ produces $\top$. -/
theorem migratePartition_fin_two_bot_zero_one :
    migratePartition (⊥ : AllelicPartition 2) 0 1 = ⊤ := by
  rw [allelicPartition_ext_iff]; intro u v; rw [sameBlock_migratePartition_iff]
  fin_cases u <;> fin_cases v <;> simp [part_bot_fin_two]

/-- For $N = 2$, migration $\sigma_{0 \to 1}(\bot)$ produces $\top$. -/
theorem migratePartition_fin_two_bot_one_zero :
    migratePartition (⊥ : AllelicPartition 2) 1 0 = ⊤ := by
  rw [allelicPartition_ext_iff]; intro u v; rw [sameBlock_migratePartition_iff]
  fin_cases u <;> fin_cases v <;> simp [part_bot_fin_two]

end PartitionOperators

/-! ### 3. Multi-locus configurations, empirical frequencies, and genetic proximities -/

section EmpiricalQuantities

/-- The multi-locus partition configuration space $\mathcal{P}_N^{\otimes L}$. -/
abbrev LocusPartitions (N L : ℕ) := Fin L → AllelicPartition N

/-- Empirical frequency $f_\pi(\vec{\sigma}) = \frac{1}{L}\sum_{K=1}^L
\mathbf{1}_{\{\sigma_K = \pi\}}$ of allelic partition $\pi$ across $L$ loci. -/
noncomputable def empiricalPartitionFreq {N L : ℕ} (σ : LocusPartitions N L)
    (π : AllelicPartition N) : ℝ :=
  ((Finset.univ.filter fun K ↦ σ K = π).card : ℝ) / L

/-- Definitional expansion of `empiricalPartitionFreq`. -/
theorem empiricalPartitionFreq_def {N L : ℕ} (σ : LocusPartitions N L) (π : AllelicPartition N) :
    empiricalPartitionFreq σ π = ((Finset.univ.filter fun K ↦ σ K = π).card : ℝ) / L := rfl

/-- Indicator-sum formula for `empiricalPartitionFreq`. -/
theorem empiricalPartitionFreq_eq_sum_ite {N L : ℕ} (σ : LocusPartitions N L)
    (π : AllelicPartition N) :
    empiricalPartitionFreq σ π = (∑ K : Fin L, if σ K = π then (1 : ℝ) else 0) / L := by
  rw [empiricalPartitionFreq_def, Finset.card_filter, Nat.cast_sum]; simp

/-- Every empirical partition frequency is nonnegative. -/
theorem empiricalPartitionFreq_nonneg {N L : ℕ} (σ : LocusPartitions N L) (π : AllelicPartition N) :
    0 ≤ empiricalPartitionFreq σ π := by rw [empiricalPartitionFreq_def]; positivity

/-- Every empirical partition frequency is at most $1$. -/
theorem empiricalPartitionFreq_le_one {N L : ℕ} (σ : LocusPartitions N L) (π : AllelicPartition N) :
    empiricalPartitionFreq σ π ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [empiricalPartitionFreq_def]
  · rw [empiricalPartitionFreq_def, div_le_one (Nat.cast_pos.2 hL)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Every empirical partition frequency lies in $[0, 1]$. -/
theorem empiricalPartitionFreq_mem_Icc {N L : ℕ} (σ : LocusPartitions N L)
    (π : AllelicPartition N) : empiricalPartitionFreq σ π ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empiricalPartitionFreq_nonneg σ π, empiricalPartitionFreq_le_one σ π⟩

/-- For $0 < L$, empirical partition frequencies sum to $1$ over $\mathcal{P}_N$. -/
theorem sum_empiricalPartitionFreq {N L : ℕ} (hL : 0 < L) (σ : LocusPartitions N L) :
    ∑ π : AllelicPartition N, empiricalPartitionFreq σ π = 1 := by
  simp only [empiricalPartitionFreq_def, ← Finset.sum_div]
  rw [show (∑ π : AllelicPartition N, ((Finset.univ.filter fun K ↦ σ K = π).card : ℝ)) = L by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)).symm.trans
      (by simp), div_self (Nat.cast_ne_zero.2 hL.ne')]

/-- Change in empirical frequency $f_\pi$ upon updating locus $K$ of $\vec{\sigma}$ to $\pi'$. -/
theorem empiricalPartitionFreq_update_sub {N L : ℕ} (σ : LocusPartitions N L) (K : Fin L)
    (π' π : AllelicPartition N) :
    empiricalPartitionFreq (Function.update σ K π') π - empiricalPartitionFreq σ π =
      ((if π' = π then (1 : ℝ) else 0) - (if σ K = π then 1 else 0)) / L := by
  simp only [empiricalPartitionFreq_eq_sum_ite, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ K), Function.update_self,
    Finset.sum_eq_zero fun K' hK' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hK'), sub_self], add_zero]

/-- Empirical genetic proximity $P^L_{ij}(\vec{\sigma}) = \frac{1}{L}\sum_{K=1}^L
\mathbf{1}_{\{i \sim_{\sigma_K} j\}}$ between populations $i$ and $j$. -/
noncomputable def empiricalProximity {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) : ℝ :=
  ((Finset.univ.filter fun K ↦ sameBlock (σ K) i j).card : ℝ) / L

/-- Definitional expansion of `empiricalProximity`. -/
theorem empiricalProximity_def {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    empiricalProximity σ i j = ((Finset.univ.filter fun K ↦ sameBlock (σ K) i j).card : ℝ) / L :=
  rfl

/-- Every empirical genetic proximity is nonnegative. -/
theorem empiricalProximity_nonneg {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    0 ≤ empiricalProximity σ i j := by rw [empiricalProximity_def]; positivity

/-- Every empirical genetic proximity is at most $1$. -/
theorem empiricalProximity_le_one {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    empiricalProximity σ i j ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [empiricalProximity_def]
  · rw [empiricalProximity_def, div_le_one (Nat.cast_pos.2 hL)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Every empirical genetic proximity lies in $[0, 1]$. -/
theorem empiricalProximity_mem_Icc {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    empiricalProximity σ i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empiricalProximity_nonneg σ i j, empiricalProximity_le_one σ i j⟩

/-- For $0 < L$, the diagonal empirical proximity $P^L_{ii}(\vec{\sigma})$ equals $1$. -/
theorem empiricalProximity_self {N L : ℕ} (hL : 0 < L) (σ : LocusPartitions N L) (i : Fin N) :
    empiricalProximity σ i i = 1 := by
  rw [empiricalProximity_def, show (Finset.univ.filter fun K : Fin L ↦ sameBlock (σ K) i i) =
    Finset.univ by ext K; simp, Finset.card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.2 hL.ne')]

/-- Empirical genetic proximity is symmetric in $i$ and $j$. -/
theorem empiricalProximity_symm {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    empiricalProximity σ i j = empiricalProximity σ j i := by
  simp only [empiricalProximity_def, sameBlock_comm _ i j]

/-- Total weight $\vec{\rho}(i \sim j) = \sum_{\pi \in \mathcal{P}_N : i \sim_\pi j} \rho_\pi$
assigned to partitions grouping $i$ and $j$ together. -/
def blockProb {N : ℕ} (ρ : AllelicPartition N → ℝ) (i j : Fin N) : ℝ :=
  ∑ π : AllelicPartition N, if sameBlock π i j then ρ π else 0

/-- Definitional expansion of `blockProb`. -/
theorem blockProb_def {N : ℕ} (ρ : AllelicPartition N → ℝ) (i j : Fin N) :
    blockProb ρ i j = ∑ π : AllelicPartition N, if sameBlock π i j then ρ π else 0 := rfl

/-- Product-indicator form of `blockProb`. -/
theorem blockProb_eq_sum_mul {N : ℕ} (ρ : AllelicPartition N → ℝ) (i j : Fin N) :
    blockProb ρ i j = ∑ π : AllelicPartition N, ρ π * (if sameBlock π i j then 1 else 0) :=
  Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> ring

/-- For nonnegative weights $\rho$, `blockProb ρ i j` is nonnegative. -/
theorem blockProb_nonneg {N : ℕ} {ρ : AllelicPartition N → ℝ} (hρ : ∀ π, 0 ≤ ρ π) (i j : Fin N) :
    0 ≤ blockProb ρ i j := Finset.sum_nonneg fun π _ ↦ by split_ifs <;> [exact hρ π; exact le_rfl]

/-- For a probability vector $\rho$ on $\mathcal{P}_N$, `blockProb ρ i j ≤ 1`. -/
theorem blockProb_le_one {N : ℕ} {ρ : AllelicPartition N → ℝ} (hρ_nn : ∀ π, 0 ≤ ρ π)
    (hρ_sum : ∑ π, ρ π = 1) (i j : Fin N) : blockProb ρ i j ≤ 1 :=
  (Finset.sum_le_sum fun π _ ↦ by split_ifs <;> [exact le_rfl; exact hρ_nn π]).trans_eq hρ_sum

/-- For a probability vector $\rho$ on $\mathcal{P}_N$, `blockProb ρ i j ∈ [0, 1]`. -/
theorem blockProb_mem_Icc {N : ℕ} {ρ : AllelicPartition N → ℝ} (hρ_nn : ∀ π, 0 ≤ ρ π)
    (hρ_sum : ∑ π, ρ π = 1) (i j : Fin N) : blockProb ρ i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨blockProb_nonneg hρ_nn i j, blockProb_le_one hρ_nn hρ_sum i j⟩

/-- On unit-sum weights $\rho$, `blockProb ρ i i = 1`. -/
theorem blockProb_self {N : ℕ} {ρ : AllelicPartition N → ℝ} (hρ_sum : ∑ π, ρ π = 1) (i : Fin N) :
    blockProb ρ i i = 1 := by simpa [blockProb_def] using hρ_sum

/-- Symmetry of `blockProb` in $i$ and $j$. -/
theorem blockProb_symm {N : ℕ} (ρ : AllelicPartition N → ℝ) (i j : Fin N) :
    blockProb ρ i j = blockProb ρ j i := by simp only [blockProb_def, sameBlock_comm _ i j]

/-- `L¹` Lipschitz bound for `blockProb` in the weight vector $\rho$. -/
theorem abs_blockProb_sub_le {N : ℕ} (ρ₁ ρ₂ : AllelicPartition N → ℝ) (i j : Fin N) :
    |blockProb ρ₁ i j - blockProb ρ₂ i j| ≤ ∑ π : AllelicPartition N, |ρ₁ π - ρ₂ π| := by
  rw [blockProb_def, blockProb_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ ↦ by split_ifs <;> simp)

/-- Exact link between empirical genetic proximity and empirical partition frequencies:
$P^L_{ij}(\vec{\sigma}) = \sum_{\pi \in \mathcal{P}_N : i \sim_\pi j} f_\pi(\vec{\sigma})$. -/
theorem empiricalProximity_eq_sum_sameBlock {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    empiricalProximity σ i j =
      ∑ π : AllelicPartition N, if sameBlock π i j then empiricalPartitionFreq σ π else 0 := by
  simp_rw [show ∀ π, (if sameBlock π i j then empiricalPartitionFreq σ π else 0) =
      (∑ K : Fin L, if sameBlock π i j then (if σ K = π then (1 : ℝ) else 0) else 0) / L from
      fun π ↦ by rw [empiricalPartitionFreq_eq_sum_ite]; split_ifs <;> simp,
    ← Finset.sum_div, empiricalProximity_def, Finset.card_filter, Nat.cast_sum]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hinner : (∑ π : AllelicPartition N,
      if sameBlock π i j then if σ K = π then (1 : ℝ) else 0 else 0) =
      ∑ π : AllelicPartition N,
        if σ K = π then (if sameBlock (σ K) i j then (1 : ℝ) else 0) else 0 :=
    Finset.sum_congr rfl fun π _ ↦ if hσ : σ K = π then (by subst hσ; simp) else (by simp [hσ])
  rw [hinner, Finset.sum_ite_eq Finset.univ (σ K)]; simp

/-- Empirical genetic proximity $P^L_{ij}(\vec{\sigma})$ equals `blockProb` evaluated at the
empirical partition frequency vector $f(\vec{\sigma})$. -/
theorem empiricalProximity_eq_blockProb {N L : ℕ} (σ : LocusPartitions N L) (i j : Fin N) :
    empiricalProximity σ i j = blockProb (empiricalPartitionFreq σ) i j :=
  empiricalProximity_eq_sum_sameBlock σ i j

end EmpiricalQuantities

/-! ### 4. Density-dependent rate matrix $A(\vec{\rho})$ and Erratum 1 counterexamples -/

section RateMatrix

/-- Summed off-diagonal transition rate kernel
$q_{\vec{\rho}}(\pi, \pi') = \sum_{i=1}^N \mu \mathbf{1}_{\{s_i(\pi) = \pi'\}} +
\sum_{i,j=1}^N M_{ij} h(\vec{\rho}(i \sim j)) \mathbf{1}_{\{\sigma_{j \to i}(\pi) = \pi'\}}$. -/
def partitionOffDiagRate {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition N → ℝ) (π π' : AllelicPartition N) : ℝ :=
  (∑ i : Fin N, if isolatePartition π i = π' then μ else 0) +
    ∑ i : Fin N, ∑ j : Fin N,
      if migratePartition π i j = π' then M i j * h (blockProb ρ i j) else 0

/-- Definitional expansion of `partitionOffDiagRate`. -/
theorem partitionOffDiagRate_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition N → ℝ) (π π' : AllelicPartition N) :
    partitionOffDiagRate μ M h ρ π π' =
      (∑ i : Fin N, if isolatePartition π i = π' then μ else 0) +
        ∑ i : Fin N, ∑ j : Fin N,
          if migratePartition π i j = π' then M i j * h (blockProb ρ i j) else 0 := rfl

/-- Nonnegativity of `partitionOffDiagRate` under nonnegative $\mu$, $M$, and
$h(\vec{\rho}(i \sim j))$. -/
theorem partitionOffDiagRate_nonneg {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {ρ : AllelicPartition N → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ i j, 0 ≤ h (blockProb ρ i j)) (π π' : AllelicPartition N) :
    0 ≤ partitionOffDiagRate μ M h ρ π π' :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hμ; exact le_rfl])
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact mul_nonneg (hM i j) (hh i j); exact le_rfl])

/-- Exact sum of `partitionOffDiagRate μ M h ρ π π'` over all target partitions $\pi'$. -/
theorem sum_partitionOffDiagRate_row {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition N → ℝ) (π : AllelicPartition N) :
    ∑ π' : AllelicPartition N, partitionOffDiagRate μ M h ρ π π' =
      (N : ℝ) * μ + ∑ i : Fin N, ∑ j : Fin N, M i j * h (blockProb ρ i j) := by
  simp only [partitionOffDiagRate_def, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (by rw [Finset.sum_comm]; simp) ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]; simp

/-- Upper bound on the row sum of `partitionOffDiagRate` when $h \le C_h$ on $[0, 1]$. -/
theorem sum_partitionOffDiagRate_row_le {N : ℕ} {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {ρ : AllelicPartition N → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hbp : ∀ i j, blockProb ρ i j ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, h x ≤ C_h) (π : AllelicPartition N) :
    ∑ π' : AllelicPartition N, partitionOffDiagRate μ M h ρ π π' ≤
      (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h := by
  rw [sum_partitionOffDiagRate_row, Finset.sum_mul]
  exact add_le_add_right (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      mul_le_mul_of_nonneg_left (hh _ (hbp i j)) (hM i j)) _

/-- The conservative transition rate matrix $A(\vec{\rho})$ on $\mathcal{P}_N$. -/
noncomputable def partitionRateMatrix {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (ρ : AllelicPartition N → ℝ) :
    Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
  ProbabilityTheory.jumpRateMatrix (partitionOffDiagRate μ M h ρ)

/-- Definitional expansion of `partitionRateMatrix`. -/
theorem partitionRateMatrix_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition N → ℝ) :
    partitionRateMatrix μ M h ρ = ProbabilityTheory.jumpRateMatrix (partitionOffDiagRate μ M h ρ) :=
  rfl

/-- Off-diagonal entries of `partitionRateMatrix` coincide with `partitionOffDiagRate`. -/
theorem partitionRateMatrix_of_ne {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition N → ℝ) {π π' : AllelicPartition N} (hπ : π ≠ π') :
    partitionRateMatrix μ M h ρ π π' = partitionOffDiagRate μ M h ρ π π' :=
  ProbabilityTheory.jumpRateMatrix_of_ne (partitionOffDiagRate μ M h ρ) hπ

/-- `partitionRateMatrix μ M h ρ` is a conservative Markov generator whenever $\mu \ge 0$,
$M_{ij} \ge 0$, and $h(\vec{\rho}(i \sim j)) \ge 0$. -/
theorem isMarkovGenerator_partitionRateMatrix {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {ρ : AllelicPartition N → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ i j, 0 ≤ h (blockProb ρ i j)) :
    (partitionRateMatrix μ M h ρ).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff _).mpr fun _ _ _ ↦
    partitionOffDiagRate_nonneg hμ hM hh _ _

/-- `partitionRateMatrix μ M h ρ` is a Markov generator for every $\rho$ in the probability
simplex when $\mu \ge 0$, $M_{ij} \ge 0$, and $h \ge 0$ on $[0, 1]$. -/
theorem isMarkovGenerator_partitionRateMatrix_of_simplex {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {ρ : AllelicPartition N → ℝ}
    (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hρ_nn : ∀ π, 0 ≤ ρ π) (hρ_sum : ∑ π, ρ π = 1) :
    (partitionRateMatrix μ M h ρ).IsMarkovGenerator :=
  isMarkovGenerator_partitionRateMatrix hμ hM fun i j ↦
    hh _ (blockProb_mem_Icc hρ_nn hρ_sum i j)

/-- Uniform upper bound on the departure rate of `partitionRateMatrix μ M h ρ` on the simplex. -/
theorem departureRate_partitionRateMatrix_le {N : ℕ} {μ C_h : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {ρ : AllelicPartition N → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hρ_nn : ∀ π, 0 ≤ ρ π) (hρ_sum : ∑ π, ρ π = 1) (π : AllelicPartition N) :
    Matrix.departureRate (partitionRateMatrix μ M h ρ) π ≤
      (N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h := by
  have hbp (i j : Fin N) := blockProb_mem_Icc hρ_nn hρ_sum i j
  rw [Matrix.departureRate_def, Finset.sum_congr rfl fun π' hπ' ↦
    partitionRateMatrix_of_ne μ M h ρ (Finset.ne_of_mem_erase hπ').symm]
  exact (Finset.sum_le_univ_sum_of_nonneg
    (partitionOffDiagRate_nonneg hμ hM (fun i j ↦ (hh _ (hbp i j)).1) π)).trans
    (sum_partitionOffDiagRate_row_le hM hbp (fun x hx ↦ (hh x hx).2) π)

/-- Uniform upper bound on `Matrix.totalOffDiagRate (partitionRateMatrix μ M h ρ)` on the
probability simplex when $h$ is bounded by $C_h$ on $[0, 1]$. -/
theorem totalOffDiagRate_partitionRateMatrix_le {N : ℕ} {μ C_h : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {ρ : AllelicPartition N → ℝ}
    (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (hρ_nn : ∀ π, 0 ≤ ρ π) (hρ_sum : ∑ π, ρ π = 1) :
    Matrix.totalOffDiagRate (partitionRateMatrix μ M h ρ) ≤
      (Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) := by
  rw [Matrix.totalOffDiagRate_eq_sum_departureRate]
  refine (Finset.sum_le_sum fun π _ ↦
    departureRate_partitionRateMatrix_le hμ hM hh hρ_nn hρ_sum π).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_allelicPartition, nsmul_eq_mul]

/-- Action of `ProbabilityTheory.jumpGenerator (partitionOffDiagRate μ M h ρ)` on an observable
$f : \mathcal{P}_N \to \mathbb{R}$. -/
theorem jumpGenerator_partitionOffDiagRate {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (ρ : AllelicPartition N → ℝ) (f : AllelicPartition N → ℝ)
    (π : AllelicPartition N) :
    ProbabilityTheory.jumpGenerator (partitionOffDiagRate μ M h ρ) f π =
      (∑ i : Fin N, μ * (f (isolatePartition π i) - f π)) +
        ∑ i : Fin N, ∑ j : Fin N,
          M i j * h (blockProb ρ i j) * (f (migratePartition π i j) - f π) := by
  rw [ProbabilityTheory.jumpGenerator_apply]
  simp only [partitionOffDiagRate_def, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  refine congrArg₂ (· + ·)
    (by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (∑ π' : AllelicPartition N,
              (if isolatePartition π i = π' then μ else 0) * (f π' - f π)) =
            ∑ π' : AllelicPartition N, if isolatePartition π i = π' then μ * (f π' - f π) else 0
            from Finset.sum_congr rfl fun π' _ ↦ by split_ifs <;> ring,
          Finset.sum_ite_eq Finset.univ (isolatePartition π i)]; simp)
    (by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (∑ π' : AllelicPartition N,
              (if migratePartition π i j = π' then M i j * h (blockProb ρ i j) else 0) *
                (f π' - f π)) =
            ∑ π' : AllelicPartition N, if migratePartition π i j = π' then
              M i j * h (blockProb ρ i j) * (f π' - f π) else 0
            from Finset.sum_congr rfl fun π' _ ↦ by split_ifs <;> ring,
          Finset.sum_ite_eq Finset.univ (migratePartition π i j)]; simp)

private noncomputable def mutRateMatrix (N : ℕ) (μ : ℝ) :
    Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
  ProbabilityTheory.jumpRateMatrix fun π π' ↦
    ∑ i : Fin N, if isolatePartition π i = π' then μ else 0

private noncomputable def migRateMatrix (N : ℕ) (i j : Fin N) :
    Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
  ProbabilityTheory.jumpRateMatrix fun π π' ↦
    if migratePartition π i j = π' then (1 : ℝ) else 0

private lemma partitionRateMatrix_eq_mut_add_mig {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (ρ : AllelicPartition N → ℝ) :
    partitionRateMatrix μ M h ρ =
      mutRateMatrix N μ +
        ∑ i : Fin N, ∑ j : Fin N, (M i j * h (blockProb ρ i j)) • migRateMatrix N i j := by
  let R : Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
    mutRateMatrix N μ +
      ∑ i : Fin N, ∑ j : Fin N, (M i j * h (blockProb ρ i j)) • migRateMatrix N i j
  have hrow : ∀ π, ∑ π', R π π' = 0 := fun π ↦ by
    have hmut_row : ∑ π', mutRateMatrix N μ π π' = 0 := ProbabilityTheory.sum_jumpRateMatrix_row _ π
    simp only [R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, hmut_row, zero_add]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmig_row : ∑ π', migRateMatrix N i j π π' = 0 :=
      ProbabilityTheory.sum_jumpRateMatrix_row _ π
    rw [← Finset.mul_sum, hmig_row, mul_zero]
  have hoff (π π' : AllelicPartition N) (hne : π ≠ π') :
      partitionOffDiagRate μ M h ρ π π' = R π π' := by
    simp only [R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mutRateMatrix, migRateMatrix, ProbabilityTheory.jumpRateMatrix_of_ne _ hne,
      partitionOffDiagRate_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  let rFn : AllelicPartition N → AllelicPartition N → ℝ := R
  change partitionRateMatrix μ M h ρ = R
  rw [← Matrix.jumpRateMatrix_eq_self_of_row_sum hrow, partitionRateMatrix_def]
  change ProbabilityTheory.jumpRateMatrix (partitionOffDiagRate μ M h ρ) =
    ProbabilityTheory.jumpRateMatrix rFn
  ext π π'
  by_cases hπ : π = π'
  · subst hπ; simp only [ProbabilityTheory.jumpRateMatrix_diag]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun π'' hπ'' ↦
      hoff π π'' (Finset.ne_of_mem_erase hπ'').symm)
  · rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hπ, ProbabilityTheory.jumpRateMatrix_of_ne _ hπ]
    exact hoff π π' hπ

private lemma lipschitzOnWith_finset_sum {E ι : Type*} [PseudoMetricSpace E]
    (t : Finset ι) {f : ι → E → ℝ} {s : Set E} {L : ι → ℝ≥0}
    (hf : ∀ i ∈ t, LipschitzOnWith (L i) (f i) s) :
    LipschitzOnWith (∑ i ∈ t, L i) (fun x ↦ ∑ i ∈ t, f i x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
    simpa only [Real.dist_eq] using (hf i hi).dist_le_mul x hx y hy)

private lemma lipschitzOnWith_mul_of_bdd {E : Type*} [PseudoMetricSpace E]
    {f₁ f₂ : E → ℝ} {s : Set E} {L₁ L₂ : ℝ≥0} {B₁ B₂ : ℝ}
    (h₁ : LipschitzOnWith L₁ f₁ s) (h₂ : LipschitzOnWith L₂ f₂ s)
    (hb₁ : 0 ≤ B₁) (hb₂ : 0 ≤ B₂) (hB₁ : ∀ x ∈ s, |f₁ x| ≤ B₁) (hB₂ : ∀ x ∈ s, |f₂ x| ≤ B₂) :
    LipschitzOnWith (Real.toNNReal (B₁ * L₂ + B₂ * L₁)) (fun x ↦ f₁ x * f₂ x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    show f₁ x * f₂ x - f₁ y * f₂ y = f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y by ring]
  have hadd := abs_add_le (f₁ x * (f₂ x - f₂ y)) ((f₁ x - f₁ y) * f₂ y)
  rw [abs_mul, abs_mul] at hadd
  exact hadd.trans ((add_le_add
    (mul_le_mul (hB₁ x hx) (by simpa only [Real.dist_eq] using h₂.dist_le_mul x hx y hy)
      (abs_nonneg _) hb₁)
    (mul_le_mul (by simpa only [Real.dist_eq] using h₁.dist_le_mul x hx y hy) (hB₂ y hy)
      (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg L₁) dist_nonneg))).trans_eq (by ring))

private lemma lipschitzOnWith_euclideanSpace {S : Type*} [Fintype S]
    {f : EuclideanSpace ℝ S → EuclideanSpace ℝ S} {s : Set (EuclideanSpace ℝ S)}
    {C : S → ℝ≥0} (hC : ∀ i, LipschitzOnWith (C i) (fun η ↦ f η i) s) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (∑ i : S, (C i : ℝ) ^ 2))) f s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [← sq, ← sq, EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
    rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  rw [PiLp.sub_apply, ← sq_abs]
  have hd : |f x i - f y i| ≤ C i * ‖x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using (hC i).dist_le_mul x hx y hy
  exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans_eq (by ring)

private abbrev ProbSimplex (S : Type*) [Fintype S] : Set (EuclideanSpace ℝ S) :=
  {η | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1}

private lemma lipschitzOnWith_simplex_lin {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (π : S) :
    LipschitzOnWith (∑ π' : S, Real.toNNReal |Q π' π|)
      (fun η : EuclideanSpace ℝ S ↦ ∑ π' : S, η π' * Q π' π) (ProbSimplex S) := by
  refine lipschitzOnWith_finset_sum Finset.univ fun π' _ ↦
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _), ← sub_mul, abs_mul, dist_eq_norm]
  have hπ := PiLp.norm_apply_le (x - y) π'
  rw [PiLp.sub_apply, Real.norm_eq_abs] at hπ
  exact (mul_le_mul_of_nonneg_right hπ (abs_nonneg _)).trans_eq (by ring)

private lemma abs_simplex_lin_le {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (π : S)
    {η : EuclideanSpace ℝ S} (hη : η ∈ ProbSimplex S) :
    |∑ π' : S, η π' * Q π' π| ≤ ∑ π' : S, |Q π' π| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun π' _ ↦ by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _) |>.trans_eq (one_mul _)
    rw [abs_of_nonneg (hη.1 π'), ← hη.2]
    exact Finset.single_le_sum (f := fun π'' ↦ η π'') (fun π'' _ ↦ hη.1 π'') (Finset.mem_univ π')

/-- When $h$ is Lipschitz on $[0, 1]$, the Kolmogorov drift
$\vec{\eta} \mapsto \vec{\eta} A(\vec{\eta})$ is Lipschitz on the probability simplex in
`EuclideanSpace ℝ (AllelicPartition N)`, so `Matrix.nonlinearMarkovFlow` applies directly. -/
theorem exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix {N : ℕ}
    (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (Matrix.kolmogorovDrift
        (fun η : EuclideanSpace ℝ (AllelicPartition N) ↦
          partitionRateMatrix μ M h (fun π ↦ η π)))
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1} := by
  let S := AllelicPartition N
  have hbp_lip (i j : Fin N) : LipschitzOnWith (Fintype.card S : ℝ≥0)
      (fun η : EuclideanSpace ℝ S ↦ blockProb (fun π ↦ η π) i j) (ProbSimplex S) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
      have hconst : ∑ _π : S, ‖x - y‖ = (Fintype.card S : ℝ) * ‖x - y‖ := by simp [S]
      exact (abs_blockProb_sub_le _ _ i j).trans ((Finset.sum_le_sum fun π _ ↦ by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) π).trans_eq
        hconst)
  have hh_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |h u| ≤ |h 0| + K := fun u hu ↦ by
    have hd : |h u - h 0| ≤ K * |u - 0| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul u hu 0 ⟨le_rfl, zero_le_one⟩
    have hK : K * |u - 0| ≤ K := by
      rw [sub_zero, abs_of_nonneg hu.1]; exact mul_le_of_le_one_right (NNReal.coe_nonneg K) hu.2
    linarith [abs_sub_abs_le_abs_sub (h u) (h 0)]
  have hcoord_drift (π : S) : ∃ C_π : ℝ≥0, LipschitzOnWith C_π
      (fun η : EuclideanSpace ℝ S ↦
        Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π' ↦ ξ π')) η π)
      (ProbSimplex S) := by
    have hmig_term (i j : Fin N) : ∃ L_ij : ℝ≥0, LipschitzOnWith L_ij
        (fun η : EuclideanSpace ℝ S ↦
          M i j * h (blockProb (fun π' ↦ η π') i j) *
            ∑ π' : S, η π' * migRateMatrix N i j π' π) (ProbSimplex S) := by
      obtain ⟨L_prod, hmul⟩ : ∃ L_prod : ℝ≥0, LipschitzOnWith L_prod
          (fun η : EuclideanSpace ℝ S ↦
            h (blockProb (fun π' ↦ η π') i j) * ∑ π' : S, η π' * migRateMatrix N i j π' π)
          (ProbSimplex S) :=
        ⟨_, lipschitzOnWith_mul_of_bdd
          (hh.comp (hbp_lip i j) fun η hη ↦ blockProb_mem_Icc hη.1 hη.2 i j)
          (lipschitzOnWith_simplex_lin (migRateMatrix N i j) π) (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (fun η hη ↦ hh_bdd _ (blockProb_mem_Icc hη.1 hη.2 i j))
          (fun _ hη ↦ abs_simplex_lin_le (migRateMatrix N i j) π hη)⟩
      refine ⟨Real.toNNReal |M i j| * L_prod, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
      rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _),
        mul_assoc _ _ (∑ _ : S, _), mul_assoc _ _ (∑ _ : S, _), ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.dist_eq] using hmul.dist_le_mul x hx y hy) (abs_nonneg _)
    choose L_ij hL_ij using hmig_term
    refine ⟨(∑ π' : S, Real.toNNReal |mutRateMatrix N μ π' π|) +
      ∑ i : Fin N, ∑ j : Fin N, L_ij i j, ?_⟩
    rw [show (fun η : EuclideanSpace ℝ S ↦
        Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π' ↦ ξ π')) η π) =
        fun η : EuclideanSpace ℝ S ↦ (∑ π' : S, η π' * mutRateMatrix N μ π' π) +
          ∑ i : Fin N, ∑ j : Fin N, M i j * h (blockProb (fun π' ↦ η π') i j) *
            (∑ π' : S, η π' * migRateMatrix N i j π' π) by
      ext η; rw [Matrix.kolmogorovDrift_apply]
      simp only [partitionRateMatrix_eq_mut_add_mig, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun π' _ ↦ by ring]
    exact (lipschitzOnWith_simplex_lin (mutRateMatrix N μ) π).add
      (lipschitzOnWith_finset_sum Finset.univ fun i _ ↦
        lipschitzOnWith_finset_sum Finset.univ fun j _ ↦ hL_ij i j)
  choose C hC using hcoord_drift; exact ⟨_, lipschitzOnWith_euclideanSpace hC⟩

/-- Corollary for $C^1$ feedback functions $h$: if $h$ has derivative $h'$ bounded on $[0, 1]$,
then the Kolmogorov drift is Lipschitz on the probability simplex. -/
theorem exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix_of_hasDerivAt {N : ℕ}
    (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) {h h' : ℝ → ℝ} {C : ℝ}
    (hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' x) x)
    (hh'_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖h' x‖ ≤ C) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (Matrix.kolmogorovDrift
        (fun η : EuclideanSpace ℝ (AllelicPartition N) ↦
          partitionRateMatrix μ M h (fun π ↦ η π)))
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1} :=
  exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M
    (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (𝕜 := ℝ) (convex_Icc 0 1)
      (fun x hx ↦ (hh_deriv x hx).hasDerivWithinAt) fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
        exact (hh'_bdd x hx).trans (le_max_left C 0))

/-! #### Erratum 1: Unsummed transition rate specification -/

/-- Unsummed off-diagonal rate obtained by interpreting the mutation and migration clauses
existentially rather than summing over $i$ and $(i, j)$. -/
noncomputable def unsummedPartitionOffDiagRate {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (ρ : AllelicPartition N → ℝ)
    (π π' : AllelicPartition N) : ℝ := by
  classical
  exact (if ∃ i : Fin N, isolatePartition π i = π' then μ else 0) +
    if hmig : ∃ p : Fin N × Fin N, migratePartition π p.1 p.2 = π' then
      M hmig.choose.1 hmig.choose.2 * h (blockProb ρ hmig.choose.1 hmig.choose.2)
    else 0

/-- Conservative rate matrix built from `unsummedPartitionOffDiagRate`. -/
noncomputable def unsummedPartitionRateMatrix {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (ρ : AllelicPartition N → ℝ) :
    Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
  ProbabilityTheory.jumpRateMatrix (unsummedPartitionOffDiagRate μ M h ρ)

private lemma blockProb_fin_two_top (p : ℝ) :
    blockProb (fun π : AllelicPartition 2 ↦ if π = ⊤ then p else 1 - p) 0 1 = p := by
  have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  rw [blockProb_def, univ_allelicPartition_fin_two, Finset.sum_pair hne]
  simp [show ¬ sameBlock (⊥ : AllelicPartition 2) 0 1 by simp]

private lemma partitionRateMatrix_fin_two_bot_top (μ m : ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition 2 → ℝ) :
    partitionRateMatrix μ !![0, m; m, 0] h ρ ⊥ ⊤ = 2 * (m * h (blockProb ρ 0 1)) := by
  have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  rw [partitionRateMatrix_of_ne _ _ _ _ hne, partitionOffDiagRate_def,
    Finset.sum_eq_zero fun i _ ↦ by rw [isolatePartition_bot, ite_eq_right hne],
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [migratePartition_self, migratePartition_fin_two_bot_zero_one,
    migratePartition_fin_two_bot_one_zero, hne, blockProb_symm ρ 1 0, two_mul]

private lemma partitionRateMatrix_fin_two_top_bot (μ m : ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition 2 → ℝ) :
    partitionRateMatrix μ !![0, m; m, 0] h ρ ⊤ ⊥ = 2 * μ := by
  have hne : (⊤ : AllelicPartition 2) ≠ ⊥ := (bot_ne_top_allelicPartition (by omega)).symm
  rw [partitionRateMatrix_of_ne _ _ _ _ hne, partitionOffDiagRate_def, Fin.sum_univ_two,
    isolatePartition_fin_two_top 0, isolatePartition_fin_two_top 1,
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [migratePartition_top, ite_eq_right hne]]
  simp [two_mul]

private lemma partitionRateMatrix_fin_two_top_top (μ m : ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition 2 → ℝ) :
    partitionRateMatrix μ !![0, m; m, 0] h ρ ⊤ ⊤ = -(2 * μ) := by
  have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  have h2 := partitionRateMatrix_fin_two_top_bot μ m h ρ
  rw [partitionRateMatrix_of_ne _ _ _ _ hne.symm] at h2
  rw [partitionRateMatrix_def, ProbabilityTheory.jumpRateMatrix_diag,
    erase_allelicPartition_fin_two hne.symm, Finset.sum_singleton, h2]

private lemma unsummedPartitionRateMatrix_fin_two_top_bot (μ m : ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition 2 → ℝ) :
    unsummedPartitionRateMatrix μ !![0, m; m, 0] h ρ ⊤ ⊥ = μ := by
  have hne : (⊤ : AllelicPartition 2) ≠ ⊥ := (bot_ne_top_allelicPartition (by omega)).symm
  change ProbabilityTheory.jumpRateMatrix (unsummedPartitionOffDiagRate μ _ h ρ) ⊤ ⊥ = μ
  rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hne, unsummedPartitionOffDiagRate,
    ite_eq_left ⟨0, isolatePartition_fin_two_top 0⟩,
    dite_eq_right (by rintro ⟨p, hp⟩; rw [migratePartition_top] at hp; exact hne hp), add_zero]

private lemma unsummedPartitionRateMatrix_fin_two_top_top (μ m : ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition 2 → ℝ) :
    unsummedPartitionRateMatrix μ !![0, m; m, 0] h ρ ⊤ ⊤ = -μ := by
  have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  have h1 := unsummedPartitionRateMatrix_fin_two_top_bot μ m h ρ
  change ProbabilityTheory.jumpRateMatrix (unsummedPartitionOffDiagRate μ _ h ρ) ⊤ ⊥ = μ at h1
  rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hne.symm] at h1
  change ProbabilityTheory.jumpRateMatrix (unsummedPartitionOffDiagRate μ _ h ρ) ⊤ ⊤ = -μ
  rw [ProbabilityTheory.jumpRateMatrix_diag, erase_allelicPartition_fin_two hne.symm,
    Finset.sum_singleton, h1]

/-- **Inconsistency of unsummed migration clauses when $M_{01} \ne M_{10}$**: on $N = 2$ with
$\mu = 1 > 0$, $M = !![0, 1; 2, 0]$, $h = \mathrm{id}$, and $\rho = \delta_\top$, the two witness
pairs $(0, 1)$ and $(1, 0)$ for $\sigma_{j \to i}(\bot) = \top$ yield conflicting rates $1 \ne 2$,
so no matrix $A$ satisfies both unsummed equations simultaneously. -/
theorem erratum_unsummed_bullet_inconsistent :
    let μ : ℝ := 1; let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 0]
    let h : ℝ → ℝ := id; let ρ : AllelicPartition 2 → ℝ := fun π ↦ if π = ⊤ then 1 else 0
    (0 < μ ∧ (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ Monotone h ∧ Continuous h ∧
      h 0 = 0 ∧ h 1 = 1 ∧ (∀ π, 0 ≤ ρ π) ∧ ∑ π, ρ π = 1) ∧
    ¬ ∃ A : Matrix (AllelicPartition 2) (AllelicPartition 2) ℝ,
      (∀ π π' i, π ≠ π' → isolatePartition π i = π' → A π π' = μ) ∧
      (∀ π π' i j, π ≠ π' → migratePartition π i j = π' →
        A π π' = M i j * h (blockProb ρ i j)) := by
  dsimp only; have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  refine ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> simp,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, monotone_id, continuous_id,
    rfl, rfl, fun π ↦ by split_ifs <;> norm_num,
    by rw [univ_allelicPartition_fin_two, Finset.sum_pair hne]; simp [hne]⟩, ?_⟩
  rintro ⟨A, _, hmig⟩
  have h1 := hmig ⊥ ⊤ 0 1 hne migratePartition_fin_two_bot_zero_one
  have h2 := hmig ⊥ ⊤ 1 0 hne migratePartition_fin_two_bot_one_zero
  have hbp01 : blockProb (fun π : AllelicPartition 2 ↦ if π = ⊤ then (1 : ℝ) else 0) 0 1 = 1 :=
    by simpa using blockProb_fin_two_top 1
  rw [hbp01] at h1; rw [blockProb_symm, hbp01] at h2
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, mul_one] at h1 h2
  linarith

/-- **Missing mutation multiplicity on $N = 2$**: for any $\mu, m, h, \rho$ on $N = 2$,
`unsummedPartitionRateMatrix` assigns off-diagonal rate $\mu$ from $\top$ to $\bot$, whereas
`partitionRateMatrix` assigns $2\mu$. -/
theorem erratum_unsummed_symm_rate_mismatch (μ m : ℝ) (h : ℝ → ℝ) (ρ : AllelicPartition 2 → ℝ) :
    unsummedPartitionRateMatrix μ !![0, m; m, 0] h ρ ⊤ ⊥ = μ ∧
      partitionRateMatrix μ !![0, m; m, 0] h ρ ⊤ ⊥ = 2 * μ :=
  ⟨unsummedPartitionRateMatrix_fin_two_top_bot μ m h ρ,
    partitionRateMatrix_fin_two_top_bot μ m h ρ⟩

/-- **Halved ODE drift in the symmetric $N = 2$ case**: for $M = !![0, m; m, 0]$
and $\rho(\top) = p, \rho(\bot) = 1 - p$, `unsummedPartitionRateMatrix` produces drift
$m h(p)(1 - p) - \mu p$ at $\top$ instead of $2 m h(p)(1 - p) - 2\mu p$. -/
theorem erratum_unsummed_symm_drift_mismatch (μ m p : ℝ) (h : ℝ → ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, m; m, 0]
    let ρ : AllelicPartition 2 → ℝ := fun π ↦ if π = ⊤ then p else 1 - p
    (ρ ᵥ* unsummedPartitionRateMatrix μ M h ρ) ⊤ = m * h p * (1 - p) - μ * p ∧
      (ρ ᵥ* partitionRateMatrix μ M h ρ) ⊤ = 2 * m * h p * (1 - p) - 2 * μ * p := by
  dsimp only; have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  let ρ : AllelicPartition 2 → ℝ := fun π ↦ if π = ⊤ then p else 1 - p
  have hbp01 : blockProb ρ 0 1 = p := blockProb_fin_two_top p
  have h_unsum_bot_top : unsummedPartitionRateMatrix μ !![0, m; m, 0] h ρ ⊥ ⊤ = m * h p := by
    have hexmig : ∃ q : Fin 2 × Fin 2, migratePartition (⊥ : AllelicPartition 2) q.1 q.2 = ⊤ :=
      ⟨(0, 1), migratePartition_fin_two_bot_zero_one⟩
    change ProbabilityTheory.jumpRateMatrix
      (unsummedPartitionOffDiagRate μ !![0, m; m, 0] h ρ) ⊥ ⊤ = m * h p
    rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hne, unsummedPartitionOffDiagRate,
      ite_eq_right (by rintro ⟨i, hi⟩; rw [isolatePartition_bot] at hi; exact hne hi), zero_add,
      dite_eq_left hexmig]
    rcases hq : hexmig.choose with ⟨i, j⟩
    rcases fin_two_eq_zero_one_or_one_zero i j (fun h_eq ↦ by
      have hc : migratePartition (⊥ : AllelicPartition 2) i j = ⊤ := by
        simpa [hq] using hexmig.choose_spec
      subst h_eq; rw [migratePartition_self] at hc; exact hne hc) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hbp01]
    · simp [blockProb_symm ρ 1 0, hbp01]
  refine ⟨by rw [Matrix.vecMul, dotProduct, univ_allelicPartition_fin_two, Finset.sum_pair hne,
      h_unsum_bot_top, unsummedPartitionRateMatrix_fin_two_top_top]; simp [hne]; ring,
    by
      rw [Matrix.vecMul, dotProduct, univ_allelicPartition_fin_two, Finset.sum_pair hne,
        partitionRateMatrix_fin_two_bot_top, hbp01, partitionRateMatrix_fin_two_top_top]
      simp [hne]; ring⟩

end RateMatrix

/-! ### 5. Multi-locus generator, `PropGen`, Erratum 2, and `MajGen` integrand bound -/

section LocusGenerator

/-- Off-diagonal jump rate $\tau(\vec{\sigma}, \vec{\sigma}')$ of the $L$-locus allelic partition
process, obtained by summing single-locus transitions over $K \in \{0, \dots, L - 1\}$. -/
noncomputable def locusJumpRate {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (σ σ' : LocusPartitions N L) : ℝ :=
  ∑ K : Fin L, if Function.update σ K (σ' K) = σ' ∧ σ' K ≠ σ K then
    partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) (σ' K) else 0

/-- Definitional expansion of `locusJumpRate`. -/
theorem locusJumpRate_def {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (σ σ' : LocusPartitions N L) :
    locusJumpRate μ M h σ σ' =
      ∑ K : Fin L, if Function.update σ K (σ' K) = σ' ∧ σ' K ≠ σ K then
        partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) (σ' K) else 0 := rfl

/-- Nonnegativity of `locusJumpRate` when $\mu \ge 0$, $M_{ij} \ge 0$, and $h \ge 0$ on $[0, 1]$. -/
theorem locusJumpRate_nonneg {N L : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j) (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (σ σ' : LocusPartitions N L) : 0 ≤ locusJumpRate μ M h σ σ' :=
  Finset.sum_nonneg fun K _ ↦ by
    split_ifs
    · refine partitionOffDiagRate_nonneg hμ hM (fun i j ↦ ?_) _ _
      rw [← empiricalProximity_eq_blockProb]; exact hh _ (empiricalProximity_mem_Icc σ i j)
    · exact le_rfl

/-- The Markov jump generator $Q^L$ of the $L$-locus allelic partition process. -/
noncomputable def locusGenerator {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (g : LocusPartitions N L → ℝ) (σ : LocusPartitions N L) : ℝ :=
  ProbabilityTheory.jumpGenerator (locusJumpRate μ M h) g σ

/-- Definitional expansion of `locusGenerator`. -/
theorem locusGenerator_def {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (g : LocusPartitions N L → ℝ) (σ : LocusPartitions N L) :
    locusGenerator μ M h g σ = ProbabilityTheory.jumpGenerator (locusJumpRate μ M h) g σ := rfl

/-- Pointwise evaluation of `locusGenerator`. -/
theorem locusGenerator_apply {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (g : LocusPartitions N L → ℝ) (σ : LocusPartitions N L) :
    locusGenerator μ M h g σ =
      ∑ σ' : LocusPartitions N L, locusJumpRate μ M h σ σ' * (g σ' - g σ) := rfl

private lemma sum_locusJumpRate_mul {N L : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (Φ : LocusPartitions N L → ℝ) (σ : LocusPartitions N L) (hΦ : Φ σ = 0) :
    ∑ σ' : LocusPartitions N L, locusJumpRate μ M h σ σ' * Φ σ' =
      ∑ K : Fin L, ∑ π' : AllelicPartition N,
        partitionRateMatrix μ M h (empiricalPartitionFreq σ) (σ K) π' *
          Φ (Function.update σ K π') := by
  simp only [locusJumpRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let F : AllelicPartition N → ℝ := fun π' ↦ if π' ≠ σ K then
    partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) π' * Φ (Function.update σ K π')
    else 0
  have hterm (σ' : LocusPartitions N L) :
      (if Function.update σ K (σ' K) = σ' ∧ σ' K ≠ σ K then
        partitionOffDiagRate μ M h (empiricalPartitionFreq σ) (σ K) (σ' K) else 0) * Φ σ' =
      ∑ π' : AllelicPartition N, if σ' = Function.update σ K π' then F π' else 0 := by
    by_cases hupd : Function.update σ K (σ' K) = σ'
    · have hiff (π' : AllelicPartition N) : (σ' = Function.update σ K π') ↔ π' = σ' K :=
        ⟨fun heq ↦ by simpa using (congrFun heq K).symm, fun heq ↦ heq ▸ hupd.symm⟩
      have hsum : (∑ π' : AllelicPartition N, if σ' = Function.update σ K π' then F π' else 0) =
          ∑ π' : AllelicPartition N, if π' = σ' K then F π' else 0 :=
        Finset.sum_congr rfl fun π' _ ↦ by
          by_cases hp : π' = σ' K
          · rw [ite_eq_left ((hiff π').2 hp), ite_eq_left hp]
          · rw [ite_eq_right (mt (hiff π').1 hp), ite_eq_right hp]
      rw [hsum, Finset.sum_ite_eq' Finset.univ (σ' K)]
      simp only [Finset.mem_univ, ite_true, hupd, true_and, F]; split_ifs <;> ring
    · rw [Finset.sum_eq_zero (fun π' _ ↦ ite_eq_right fun heq ↦ hupd (by
        have hk : σ' K = π' := by simpa only [Function.update_self] using congrFun heq K
        rw [hk]; exact heq.symm)), ite_eq_right (fun h ↦ hupd h.1), zero_mul]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π' _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ (Function.update σ K π')]
  simp only [Finset.mem_univ, ite_true, F]
  by_cases hπ : π' = σ K
  · subst hπ; simp [Function.update_eq_self, hΦ]
  · rw [ite_eq_left hπ, partitionRateMatrix_of_ne _ _ _ _ (Ne.symm hπ)]

/-- Single-locus decomposition of the $L$-locus generator $Q^L$:
$(Q^L g)(\vec{\sigma}) = \sum_{K=1}^L \sum_{\pi' \in \mathcal{P}_N}
A_{\sigma_K, \pi'}(f(\vec{\sigma})) (g(\vec{\sigma}_{K, \pi'}) - g(\vec{\sigma}))$. -/
theorem locusGenerator_apply_sum_single_locus {N L : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (g : LocusPartitions N L → ℝ)
    (σ : LocusPartitions N L) :
    locusGenerator μ M h g σ =
      ∑ K : Fin L, ∑ π' : AllelicPartition N,
        partitionRateMatrix μ M h (empiricalPartitionFreq σ) (σ K) π' *
          (g (Function.update σ K π') - g σ) :=
  sum_locusJumpRate_mul μ M h (fun σ' ↦ g σ' - g σ) σ (sub_self _)

/-- **Repaired generator action on empirical frequencies**: for every $\pi \in \mathcal{P}_N$ and
$\vec{\sigma} \in \mathcal{P}_N^{\otimes L}$,
$(Q^L f_\pi)(\vec{\sigma}) = \sum_{\pi' \in \mathcal{P}_N} f_{\pi'}(\vec{\sigma})
A_{\pi', \pi}(f(\vec{\sigma}))$. -/
theorem locusGenerator_empiricalPartitionFreq {N L : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (σ : LocusPartitions N L) (π : AllelicPartition N) :
    locusGenerator μ M h (fun σ' ↦ empiricalPartitionFreq σ' π) σ =
      ∑ π' : AllelicPartition N,
        empiricalPartitionFreq σ π' *
          partitionRateMatrix μ M h (empiricalPartitionFreq σ) π' π := by
  rw [locusGenerator_apply_sum_single_locus]
  let Q : AllelicPartition N → AllelicPartition N → ℝ :=
    partitionRateMatrix μ M h (empiricalPartitionFreq σ)
  change (∑ K : Fin L, ∑ π' : AllelicPartition N,
      Q (σ K) π' * (empiricalPartitionFreq (Function.update σ K π') π -
        empiricalPartitionFreq σ π)) =
    ∑ π' : AllelicPartition N, empiricalPartitionFreq σ π' * Q π' π
  have hinner (K : Fin L) :
      (∑ π' : AllelicPartition N,
        Q (σ K) π' * (empiricalPartitionFreq (Function.update σ K π') π -
          empiricalPartitionFreq σ π)) = Q (σ K) π / L := by
    have hrow : ∑ π' : AllelicPartition N, Q (σ K) π' = 0 :=
      ProbabilityTheory.sum_jumpRateMatrix_row
        (partitionOffDiagRate μ M h (empiricalPartitionFreq σ)) (σ K)
    rw [show (∑ π' : AllelicPartition N,
          Q (σ K) π' * (empiricalPartitionFreq (Function.update σ K π') π -
            empiricalPartitionFreq σ π)) =
        ((∑ π' : AllelicPartition N, if π' = π then Q (σ K) π' else 0) -
          (∑ π' : AllelicPartition N, Q (σ K) π') * (if σ K = π then (1 : ℝ) else 0)) / L by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      rw [empiricalPartitionFreq_update_sub, ← mul_div_assoc]; congr 1; split_ifs <;> ring,
      Finset.sum_ite_eq' Finset.univ π, hrow]; simp
  simp_rw [hinner, ← Finset.sum_div, empiricalPartitionFreq_eq_sum_ite, div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1; rw [show (∑ K : Fin L, Q (σ K) π) =
      ∑ K : Fin L, ∑ π' : AllelicPartition N, if σ K = π' then Q π' π else 0 from
    Finset.sum_congr rfl fun K _ ↦ by rw [Finset.sum_ite_eq Finset.univ (σ K)]; simp,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun π' _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> ring

/-- Coordinate form of the repaired generator identity in terms of `Matrix.kolmogorovDrift`. -/
theorem locusGenerator_empiricalPartitionFreq_eq_kolmogorovDrift {N L : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (σ : LocusPartitions N L) (π : AllelicPartition N) :
    locusGenerator μ M h (fun σ' ↦ empiricalPartitionFreq σ' π) σ =
      Matrix.kolmogorovDrift
        (fun η : EuclideanSpace ℝ (AllelicPartition N) ↦
          partitionRateMatrix μ M h (fun π' ↦ η π'))
        (WithLp.toLp 2 (empiricalPartitionFreq σ)) π := by
  rw [locusGenerator_empiricalPartitionFreq, Matrix.kolmogorovDrift_apply]

/-- **Generator mismatch for `unsummedPartitionRateMatrix`**: on $N = 2, L = 1$ with
$\mu = 1, M = !![0, 1; 1, 0], h = \mathrm{id}$, and $\sigma_0 = \top$, the true generator gives
$(Q^1 f_\top)(\sigma) = -2$, whereas `unsummedPartitionRateMatrix` gives $-1$. -/
theorem erratum_unsummed_symm_propGen_mismatch :
    let μ : ℝ := 1; let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let h : ℝ → ℝ := id; let σ : LocusPartitions 2 1 := fun _ ↦ ⊤
    locusGenerator μ M h (fun σ' ↦ empiricalPartitionFreq σ' ⊤) σ = -2 ∧
      (∑ π' : AllelicPartition 2,
        empiricalPartitionFreq σ π' *
          unsummedPartitionRateMatrix μ M h (empiricalPartitionFreq σ) π' ⊤) = -1 := by
  dsimp only; have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  let σ : LocusPartitions 2 1 := fun _ ↦ ⊤
  have hfreq_top : empiricalPartitionFreq σ ⊤ = 1 := by simp [empiricalPartitionFreq_eq_sum_ite, σ]
  have hfreq_bot : empiricalPartitionFreq σ ⊥ = 0 := by
    simp [empiricalPartitionFreq_eq_sum_ite, σ, hne.symm]
  exact ⟨by rw [locusGenerator_empiricalPartitionFreq, univ_allelicPartition_fin_two,
      Finset.sum_pair hne, hfreq_bot, hfreq_top, zero_mul, zero_add, one_mul,
      partitionRateMatrix_fin_two_top_top]; norm_num,
    by rw [univ_allelicPartition_fin_two, Finset.sum_pair hne, hfreq_bot, hfreq_top, zero_mul,
      zero_add, one_mul, unsummedPartitionRateMatrix_fin_two_top_top]⟩

/-- **Constant observable counterexample to arbitrary-scalar generator factorization**: on
$N = 2, L = 1$ with $\mu = 1, M = !![0, 1; 1, 0], h = \mathrm{id}$, the constant observable
$f \equiv 1$ satisfies $(Q^1 f)(\nu) = 0$ identically, whereas broadcasting $f(\nu) = 1$ to the
constant vector $\pi \mapsto f(\nu)$ yields
$f(\nu) \cdot (A(\text{const } f(\nu)))_{\top, \top} = -2 \ne 0$. -/
theorem erratum_scalar_propGen_const_counterexample :
    let μ : ℝ := 1; let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]; let h : ℝ → ℝ := id
    let f : LocusPartitions 2 1 → ℝ := fun _ ↦ 1; let ν : LocusPartitions 2 1 := fun _ ↦ ⊤
    locusGenerator μ M h f ν = 0 ∧
      f ν * partitionRateMatrix μ M h (fun _ ↦ f ν) ⊤ ⊤ = -2 := by
  refine ⟨by simp [locusGenerator_def], ?_⟩
  dsimp only; rw [one_mul, partitionRateMatrix_fin_two_top_top]; norm_num

/-- **Non-constant indicator counterexample to arbitrary-scalar generator factorization**: on
$N = 2, L = 1$ with $\mu = 1, M = !![0, 1; 1, 0], h = \mathrm{id}$, the indicator
$f(\sigma) = \mathbf{1}_{\{\sigma_0 = \bot\}}$ at $\nu = (\bot)$ satisfies $(Q^1 f)(\nu) = 0$,
whereas $f(\nu) \cdot (A(\text{const } f(\nu)))_{\bot, \bot} = -2 \ne 0$. -/
theorem erratum_scalar_propGen_indicator_counterexample :
    let μ : ℝ := 1; let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]; let h : ℝ → ℝ := id
    let f : LocusPartitions 2 1 → ℝ := fun σ ↦ if σ 0 = ⊥ then 1 else 0
    let ν : LocusPartitions 2 1 := fun _ ↦ ⊥
    locusGenerator μ M h f ν = 0 ∧
      f ν * partitionRateMatrix μ M h (fun _ ↦ f ν) ⊥ ⊥ = -2 := by
  dsimp only; have hne : (⊥ : AllelicPartition 2) ≠ ⊤ := bot_ne_top_allelicPartition (by omega)
  let f : LocusPartitions 2 1 → ℝ := fun σ ↦ if σ 0 = ⊥ then 1 else 0
  let ν : LocusPartitions 2 1 := fun _ ↦ ⊥
  have hbp_emp01 : blockProb (empiricalPartitionFreq ν) 0 1 = 0 := by
    rw [← empiricalProximity_eq_blockProb, empiricalProximity_def,
      show (Finset.univ.filter fun K : Fin 1 ↦ sameBlock (ν K) 0 1) = ∅ by
        ext K; fin_cases K; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, ν, sameBlock_bot_iff]; decide]; simp
  have hbot_top : partitionOffDiagRate 1 !![0, 1; 1, 0] id (fun _ ↦ (1 : ℝ)) ⊥ ⊤ = 2 := by
    rw [← partitionRateMatrix_of_ne _ _ _ _ hne, partitionRateMatrix_fin_two_bot_top,
      show blockProb (fun _ : AllelicPartition 2 ↦ (1 : ℝ)) 0 1 = 1 by
        rw [blockProb_def, univ_allelicPartition_fin_two, Finset.sum_pair hne]
        simp [sameBlock_bot_iff]]; norm_num
  exact ⟨by rw [locusGenerator_apply_sum_single_locus, Fin.sum_univ_one,
      univ_allelicPartition_fin_two, Finset.sum_pair hne,
      show f (Function.update ν 0 ⊥) - f ν = 0 by simp [f, ν], mul_zero, zero_add,
      show partitionRateMatrix 1 !![0, 1; 1, 0] id (empiricalPartitionFreq ν) (ν 0) ⊤ = 0 by
        change partitionRateMatrix 1 !![0, 1; 1, 0] id (empiricalPartitionFreq ν) ⊥ ⊤ = 0
        rw [partitionRateMatrix_fin_two_bot_top, hbp_emp01]; norm_num, zero_mul],
    by change f ν * partitionRateMatrix 1 !![0, 1; 1, 0] id (fun _ ↦ f ν) ⊥ ⊥ = -2;
       rw [show f ν = 1 by simp [f, ν], one_mul, partitionRateMatrix_def,
         ProbabilityTheory.jumpRateMatrix_diag, erase_allelicPartition_fin_two hne,
         Finset.sum_singleton, hbot_top]⟩

/-- Sharp quadratic variation integrand bound for $f_\pi(\vec{\sigma})$:
$\sum_{\vec{\sigma}'} \tau(\vec{\sigma}, \vec{\sigma}')
(f_\pi(\vec{\sigma}') - f_\pi(\vec{\sigma}))^2
\le \frac{N \mu + \sum_{i,j} M_{ij} C_h}{L}$. -/
theorem locusQuadVarIntegrand_le {N L : ℕ} (hL : 0 < L) {μ C_h : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (σ : LocusPartitions N L) (π : AllelicPartition N) :
    ∑ σ' : LocusPartitions N L,
        locusJumpRate μ M h σ σ' * (empiricalPartitionFreq σ' π - empiricalPartitionFreq σ π) ^ 2 ≤
      ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) / L := by
  rw [sum_locusJumpRate_mul μ M h
    (fun σ' ↦ (empiricalPartitionFreq σ' π - empiricalPartitionFreq σ π) ^ 2) σ (by simp)]
  have hbp (i j : Fin N) := blockProb_mem_Icc
    (empiricalPartitionFreq_nonneg σ) (sum_empiricalPartitionFreq hL σ) i j
  have hrate_nn := partitionOffDiagRate_nonneg hμ hM (fun i j ↦ (hh _ (hbp i j)).1)
  have hsq_le (K : Fin L) (π' : AllelicPartition N) :
      (empiricalPartitionFreq (Function.update σ K π') π - empiricalPartitionFreq σ π) ^ 2 ≤
        1 / (L : ℝ) ^ 2 := by
    rw [empiricalPartitionFreq_update_sub, div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have habs : |(if π' = π then (1 : ℝ) else 0) - (if σ K = π then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hinner (K : Fin L) :
      (∑ π' : AllelicPartition N,
        partitionRateMatrix μ M h (empiricalPartitionFreq σ) (σ K) π' *
          (empiricalPartitionFreq (Function.update σ K π') π - empiricalPartitionFreq σ π) ^ 2) ≤
        ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h) * (1 / (L : ℝ) ^ 2) :=
    ((Finset.sum_le_sum fun π' _ ↦ by
      by_cases hπ' : σ K = π'
      · subst hπ'; simp only [Function.update_eq_self, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (hrate_nn (σ K) (σ K)) (by positivity)
      · rw [partitionRateMatrix_of_ne _ _ _ _ hπ']
        exact mul_le_mul_of_nonneg_left (hsq_le K π') (hrate_nn (σ K) π')).trans_eq
      (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right
        (sum_partitionOffDiagRate_row_le hM hbp (fun x hx ↦ (hh x hx).2) (σ K)) (by positivity))
  refine (Finset.sum_le_sum fun K _ ↦ hinner K).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.2 hL.ne']

/-- Quadratic variation integrand bound with Bell-number factor $B_N$:
$\sum_{\vec{\sigma}'} \tau(\vec{\sigma}, \vec{\sigma}')
(f_\pi(\vec{\sigma}') - f_\pi(\vec{\sigma}))^2
\le \frac{B_N (N \mu + \sum_{i,j} M_{ij} C_h)}{L}$. -/
theorem locusQuadVarIntegrand_le_bell {N L : ℕ} (hL : 0 < L) {μ C_h : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h)
    (σ : LocusPartitions N L) (π : AllelicPartition N) :
    ∑ σ' : LocusPartitions N L,
        locusJumpRate μ M h σ σ' * (empiricalPartitionFreq σ' π - empiricalPartitionFreq σ π) ^ 2 ≤
      ((Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / L := by
  have hC_nn := (hh 0 ⟨le_rfl, zero_le_one⟩).1.trans (hh 0 ⟨le_rfl, zero_le_one⟩).2
  refine (locusQuadVarIntegrand_le hL hμ hM hh σ π).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (by exact_mod_cast one_le_bell N : (1 : ℝ) ≤ (Nat.bell N : ℝ))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg N) hμ)
      (mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM i j) hC_nn))

end LocusGenerator

/-! ### 6. Algebraic projection of the master drift onto genetic proximities -/

section MasterODEProjection

private lemma ite_sameBlock_isolate_of_ne {N : ℕ} (π : AllelicPartition N) {i j k : Fin N}
    (hij : i ≠ j) :
    (if sameBlock (isolatePartition π k) i j then (1 : ℝ) else 0) =
      if k = i ∨ k = j then 0 else if sameBlock π i j then 1 else 0 := by
  by_cases hki : k = i
  · subst hki; simp [show ¬ sameBlock (isolatePartition π k) k j by
      rw [sameBlock_isolatePartition_iff]; tauto]
  · by_cases hkj : k = j
    · subst hkj; simp [show ¬ sameBlock (isolatePartition π k) i k by
        rw [sameBlock_isolatePartition_iff]; tauto]
    · simp [hki, hkj, show sameBlock (isolatePartition π k) i j ↔ sameBlock π i j by
        rw [sameBlock_isolatePartition_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) hij) (fun h ↦ h.2.2),
          fun h ↦ Or.inr ⟨Ne.symm hki, Ne.symm hkj, h⟩⟩]

private lemma sum_sameBlock_isolate_sub {N : ℕ} (π : AllelicPartition N) {i j : Fin N}
    (hij : i ≠ j) :
    (∑ k : Fin N, ((if sameBlock (isolatePartition π k) i j then (1 : ℝ) else 0) -
        (if sameBlock π i j then 1 else 0))) = -2 * (if sameBlock π i j then (1 : ℝ) else 0) := by
  have hterm (k : Fin N) :
      (if sameBlock (isolatePartition π k) i j then (1 : ℝ) else 0) -
        (if sameBlock π i j then 1 else 0) =
        -(if k = i then (if sameBlock π i j then (1 : ℝ) else 0) else 0) -
          (if k = j then (if sameBlock π i j then (1 : ℝ) else 0) else 0) := by
    rw [ite_sameBlock_isolate_of_ne π hij]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq' Finset.univ]; simp only [Finset.mem_univ, ite_true]; ring

private lemma ite_sameBlock_migrate_of_ne {N : ℕ} (π : AllelicPartition N) {i j k l : Fin N}
    (hij : i ≠ j) :
    (if sameBlock (migratePartition π k l) i j then (1 : ℝ) else 0) =
      if l = i then (if sameBlock π k j then 1 else 0)
      else if l = j then (if sameBlock π k i then 1 else 0)
      else if sameBlock π i j then 1 else 0 := by
  by_cases hli : l = i
  · subst hli; simp [show sameBlock (migratePartition π k l) l j ↔ sameBlock π k j by
      rw [sameBlock_migratePartition_iff, ite_eq_left rfl, ite_eq_right hij.symm, sameBlock_iff]]
  · by_cases hlj : l = j
    · subst hlj; simp [hli, show sameBlock (migratePartition π k l) i l ↔ sameBlock π k i by
        rw [sameBlock_migratePartition_iff, ite_eq_right hij, ite_eq_left rfl, sameBlock_iff,
          eq_comm]]
    · simp [hli, hlj, show sameBlock (migratePartition π k l) i j ↔ sameBlock π i j by
        rw [sameBlock_migratePartition_iff, ite_eq_right (Ne.symm hli),
          ite_eq_right (Ne.symm hlj), sameBlock_iff]]

private lemma sum_rho_mul_mig_term {N : ℕ} (ρ : AllelicPartition N → ℝ) (i j a : Fin N)
    (c : Fin N → ℝ) :
    (∑ π' : AllelicPartition N, ρ π' *
      ∑ k : Fin N, c k * ((if sameBlock π' k a then (1 : ℝ) else 0) -
        (if sameBlock π' i j then 1 else 0))) =
      ∑ k : Fin N, (c k * blockProb ρ k a - c k * blockProb ρ i j) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [blockProb_eq_sum_mul ρ k a, blockProb_eq_sum_mul ρ i j, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun π' _ ↦ by ring

/-- **Algebraic projection of the master Kolmogorov drift onto pairwise genetic proximities**:
for any $i \ne j$ and any weight vector $\rho : \mathcal{P}_N \to \mathbb{R}$,
$\sum_{\pi \in \mathcal{P}_N} (\vec{\rho} A(\vec{\rho}))_\pi \mathbf{1}_{\{i \sim_\pi j\}} =
\sum_{k=1}^N (M_{ki} h(\vec{\rho}(k \sim i)) \vec{\rho}(k \sim j) +
M_{kj} h(\vec{\rho}(k \sim j)) \vec{\rho}(k \sim i)) -
\vec{\rho}(i \sim j) (\sum_{k=1}^N (M_{ki} h(\vec{\rho}(k \sim i)) +
M_{kj} h(\vec{\rho}(k \sim j))) + 2\mu)$. -/
theorem sum_sameBlock_vecMul_partitionRateMatrix {N : ℕ}
    (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (ρ : AllelicPartition N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ π : AllelicPartition N,
        (∑ π' : AllelicPartition N, ρ π' * partitionRateMatrix μ M h ρ π' π) *
          (if sameBlock π i j then 1 else 0) =
      (∑ k : Fin N,
        (M k i * h (blockProb ρ k i) * blockProb ρ k j +
          M k j * h (blockProb ρ k j) * blockProb ρ k i)) -
        blockProb ρ i j *
          ((∑ k : Fin N, (M k i * h (blockProb ρ k i) + M k j * h (blockProb ρ k j))) + 2 * μ) := by
  let ind : AllelicPartition N → ℝ := fun π ↦ if sameBlock π i j then 1 else 0
  rw [show (∑ π : AllelicPartition N,
      (∑ π' : AllelicPartition N, ρ π' * partitionRateMatrix μ M h ρ π' π) * ind π) =
      ∑ π' : AllelicPartition N,
        ρ π' * ProbabilityTheory.jumpGenerator (partitionOffDiagRate μ M h ρ) ind π' by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π' _ ↦ ?_
    rw [← ProbabilityTheory.jumpRateMatrix_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ ↦ by rw [← partitionRateMatrix_def, mul_assoc]]
  simp_rw [show ∀ π' : AllelicPartition N,
      ProbabilityTheory.jumpGenerator (partitionOffDiagRate μ M h ρ) ind π' =
        -2 * μ * ind π' +
          (∑ k : Fin N, M k i * h (blockProb ρ k i) *
            ((if sameBlock π' k j then (1 : ℝ) else 0) - ind π')) +
          (∑ k : Fin N, M k j * h (blockProb ρ k j) *
            ((if sameBlock π' k i then (1 : ℝ) else 0) - ind π')) from fun π' ↦ by
      rw [jumpGenerator_partitionOffDiagRate]
      have hmut : (∑ k : Fin N, μ * (ind (isolatePartition π' k) - ind π')) = -2 * μ * ind π' := by
        rw [← Finset.mul_sum]
        exact (congrArg (μ * ·) (sum_sameBlock_isolate_sub π' hij)).trans (by ring)
      have hmig : (∑ k : Fin N, ∑ l : Fin N,
          M k l * h (blockProb ρ k l) * (ind (migratePartition π' k l) - ind π')) =
          (∑ k : Fin N, M k i * h (blockProb ρ k i) *
            ((if sameBlock π' k j then (1 : ℝ) else 0) - ind π')) +
          (∑ k : Fin N, M k j * h (blockProb ρ k j) *
            ((if sameBlock π' k i then (1 : ℝ) else 0) - ind π')) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.sum_eq_zero fun l hl ↦ by
            dsimp only [ind]
            rw [ite_sameBlock_migrate_of_ne π' hij,
              ite_eq_right (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1,
              ite_eq_right (Finset.mem_erase.1 hl).1, sub_self, mul_zero], add_zero]
        dsimp only [ind]
        rw [ite_sameBlock_migrate_of_ne π' hij, ite_eq_left rfl,
          ite_sameBlock_migrate_of_ne π' hij, ite_eq_right hij.symm, ite_eq_left rfl]
      rw [hmut, hmig]; ring, mul_add, Finset.sum_add_distrib]
  rw [show (∑ π' : AllelicPartition N, ρ π' * (-2 * μ * ind π')) = -2 * μ * blockProb ρ i j by
      rw [blockProb_eq_sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π' _ ↦ by dsimp only [ind]; ring,
    sum_rho_mul_mig_term ρ i j j (fun k ↦ M k i * h (blockProb ρ k i)),
    sum_rho_mul_mig_term ρ i j i (fun k ↦ M k j * h (blockProb ρ k j)),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- Proximity projection of `Matrix.kolmogorovDrift` for `partitionRateMatrix` on
`EuclideanSpace ℝ (AllelicPartition N)`. -/
theorem sum_sameBlock_kolmogorovDrift {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η : EuclideanSpace ℝ (AllelicPartition N)) {i j : Fin N} (hij : i ≠ j) :
    ∑ π : AllelicPartition N,
        Matrix.kolmogorovDrift (fun ξ : EuclideanSpace ℝ (AllelicPartition N) ↦
          partitionRateMatrix μ M h (fun π' ↦ ξ π')) η π * (if sameBlock π i j then 1 else 0) =
      (∑ k : Fin N, (M k i * h (blockProb (fun π ↦ η π) k i) * blockProb (fun π ↦ η π) k j +
        M k j * h (blockProb (fun π ↦ η π) k j) * blockProb (fun π ↦ η π) k i)) -
        blockProb (fun π ↦ η π) i j * ((∑ k : Fin N,
          (M k i * h (blockProb (fun π ↦ η π) k i) +
            M k j * h (blockProb (fun π ↦ η π) k j))) + 2 * μ) :=
  (Finset.sum_congr rfl fun π _ ↦ by rw [Matrix.kolmogorovDrift_apply]).trans
    (sum_sameBlock_vecMul_partitionRateMatrix μ M h (fun π ↦ η π) hij)

end MasterODEProjection

end Papers.arxiv_2503_22784
