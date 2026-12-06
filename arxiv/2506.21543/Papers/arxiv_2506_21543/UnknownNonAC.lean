module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21543.Model
public import Papers.arxiv_2506_21543.RiskAndLikelihood

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Moments.SubGaussian

/-!
# Unknown Non-Absolutely-Continuous Distributions and the Interval Scan Test

This module formalizes the polynomial-time interval scan test `intervalScanTest` for detecting a
planted clique when the edge-weight distributions `P` and `Q` are unknown, together with its
distribution-free Type I error decay and its risk convergence under the separating-interval
condition.

## Main declarations

- **Interval scan test**:
  `intervalScanTest`, `intervalScanTest_def`, `measurable_intervalScanTest`,
  `intervalScanTest_eq_true_iff`.
- **Distribution-free Type I decay and total risk convergence**:
  `tendsto_typeI_intervalScanTest`, `tendsto_testRisk_intervalScanTest`,
  `testRisk_optimalTest_le_intervalScanTest`,
  `tendsto_testRisk_optimalTest_of_exists_ordConnected`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Section 3.2 (Theorem 3.7, `arxiv_draft_May28_2026.tex:280-284`) and Section 4.6
  (`arxiv_draft_May28_2026.tex:433-497`):
  - The literal optimal-risk statement (`R(T^*) → 0` when `¬ Q ≪ P` and `k n → ∞`, without
    requiring `k n ≤ n / 2`) is already proved in `RiskAndLikelihood.lean` as
    `tendsto_testRisk_optimalTest_of_not_absolutelyContinuous`.
  - The constructive interval scan test of Section 4.6 is formalized here as `intervalScanTest`,
    with distribution-free Type I error decay `tendsto_typeI_intervalScanTest`, total risk decay
    `tendsto_testRisk_intervalScanTest` under an explicit separating order-connected set `I`
    (`P I = 0` and `0 < Q.real I`), and risk comparison `testRisk_optimalTest_le_intervalScanTest`.

## Formalization Notes

In Section 4.6 (proof of Theorem 3.7, `arxiv_draft_May28_2026.tex:436-494`), the argument makes
three simplifications that are repaired in this formalization:
1. It claims (`arxiv_draft_May28_2026.tex:436,486`) that `¬ Q ≪ P` guarantees an interval `I`
   with `P I = 0` and `Q I > 0`, which fails when `P` is supported on `ℚ` and `Q = Unif(0, 1)`;
   hence `tendsto_testRisk_intervalScanTest` assumes
   `∃ I : Set ℝ, I.OrdConnected ∧ P I = 0 ∧ 0 < Q.real I`.
2. In the permutation-counting bound for a fixed interval hitting `m` edges
   (`arxiv_draft_May28_2026.tex:467-479`), the factor counting subsets of size `m` inside `E(S)` is
   omitted, and the union bound over all `S` overcounts small edge supports near `k = n / 2`;
   `tendsto_typeI_intervalScanTest` avoids both issues by summing directly over `k`-edge sets of
   vertex support at most `k` and treating `k ≤ n / 6` and `n / 6 < k ≤ n / 2` separately.
3. In the Type II error bound (`arxiv_draft_May28_2026.tex:487-494`), using threshold `Q(I) ≥ 1 / k`
   yields binomial mean `(k - 1) / 2 < k` rather than above `k`; using fixed `q₀ = Q.real I > 0`
   yields mean `k.choose 2 * q₀ ≫ k` and exponential Hoeffding decay `exp (-c * k^2)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators Nat NNReal

namespace Papers.arxiv_2506_21543

/-! ### Interval Scan Test and Measurability -/

section IntervalScanTest

/-- Constructive interval scan test: rejects the null hypothesis if and only if there exists a
`k`-vertex subset `S` and an observed endpoint interval `[x e₁, x e₂]` containing at least `k`
edges of `cliqueEdges S` and no edge outside `cliqueEdges S`. -/
@[expose] noncomputable def intervalScanTest (n k : ℕ) (x : Edge n → ℝ) : Bool := by
  classical
  exact decide (∃ S ∈ cliqueSubsets n k, ∃ e₁ e₂ : Edge n, x e₁ ≤ x e₂ ∧
    k ≤ ((cliqueEdges S).filter (fun e ↦ x e₁ ≤ x e ∧ x e ≤ x e₂)).card ∧
    ∀ e ∉ cliqueEdges S, ¬ (x e₁ ≤ x e ∧ x e ≤ x e₂))

/-- Unfolding identity for `intervalScanTest`. -/
theorem intervalScanTest_def (n k : ℕ) (x : Edge n → ℝ) :
    intervalScanTest n k x = by
      classical
      exact decide (∃ S ∈ cliqueSubsets n k, ∃ e₁ e₂ : Edge n, x e₁ ≤ x e₂ ∧
        k ≤ ((cliqueEdges S).filter (fun e ↦ x e₁ ≤ x e ∧ x e ≤ x e₂)).card ∧
        ∀ e ∉ cliqueEdges S, ¬ (x e₁ ≤ x e ∧ x e ≤ x e₂)) :=
  rfl

private lemma measurable_bool_of_measurableSet_true {α : Type*} [MeasurableSpace α]
    {f : α → Bool} (hf : MeasurableSet {x : α | f x = true}) : Measurable f := by
  classical
  intro s _
  have hpre : f ⁻¹' s = (if true ∈ s then {x : α | f x = true} else ∅) ∪
      (if false ∈ s then {x : α | f x = true}ᶜ else ∅) := by
    ext x
    cases hfx : f x <;> simp [hfx]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs <;> simp [hf, hf.compl]

/-- `intervalScanTest n k` is measurable for every `n` and `k`. -/
theorem measurable_intervalScanTest (n k : ℕ) :
    Measurable (intervalScanTest n k) := by
  classical
  refine measurable_bool_of_measurableSet_true ?_
  let goodWitness : Finset (Fin n) → Edge n → Edge n → Finset (Edge n) → Set (Edge n → ℝ) :=
    fun S e₁ e₂ A ↦
      {x : Edge n → ℝ | x e₁ ≤ x e₂} ∩
        (⋂ e ∈ A, {x : Edge n → ℝ | x e₁ ≤ x e ∧ x e ≤ x e₂}) ∩
        (⋂ e ∈ (cliqueEdges S)ᶜ, {x : Edge n → ℝ | ¬ (x e₁ ≤ x e ∧ x e ≤ x e₂)})
  have hset : {x : Edge n → ℝ | intervalScanTest n k x = true} =
      ⋃ S ∈ cliqueSubsets n k, ⋃ e₁ : Edge n, ⋃ e₂ : Edge n,
        ⋃ A ∈ (cliqueEdges S).powerset.filter (fun A ↦ k ≤ A.card), goodWitness S e₁ e₂ A := by
    ext x
    simp only [Set.mem_ofPred_eq, intervalScanTest_def, decide_eq_true_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_powerset, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_compl, goodWitness]
    constructor
    · rintro ⟨S, hS, e₁, e₂, h12, hcard, hout⟩
      refine ⟨S, hS, e₁, e₂, (cliqueEdges S).filter (fun e ↦ x e₁ ≤ x e ∧ x e ≤ x e₂),
        ⟨Finset.filter_subset _ _, hcard⟩, ⟨h12, fun e he ↦ (Finset.mem_filter.mp he).2⟩, hout⟩
    · rintro ⟨S, hS, e₁, e₂, A, ⟨hAS, hkA⟩, ⟨h12, hA⟩, hout⟩
      refine ⟨S, hS, e₁, e₂, h12, hkA.trans (Finset.card_le_card fun e he ↦ ?_), hout⟩
      exact Finset.mem_filter.mpr ⟨hAS he, hA e he⟩
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun S _ ↦ ?_
  refine MeasurableSet.iUnion fun e₁ ↦ MeasurableSet.iUnion fun e₂ ↦ ?_
  refine Finset.measurableSet_biUnion _ fun A _ ↦ ?_
  have h12 : MeasurableSet {x : Edge n → ℝ | x e₁ ≤ x e₂} :=
    measurableSet_le (measurable_pi_apply e₁) (measurable_pi_apply e₂)
  have hA : MeasurableSet (⋂ e ∈ A, {x : Edge n → ℝ | x e₁ ≤ x e ∧ x e ≤ x e₂}) :=
    Finset.measurableSet_biInter _ fun e _ ↦
      (measurableSet_le (measurable_pi_apply e₁) (measurable_pi_apply e)).inter
        (measurableSet_le (measurable_pi_apply e) (measurable_pi_apply e₂))
  have hout : MeasurableSet
      (⋂ e ∈ (cliqueEdges S)ᶜ, {x : Edge n → ℝ | ¬ (x e₁ ≤ x e ∧ x e ≤ x e₂)}) :=
    Finset.measurableSet_biInter _ fun e _ ↦
      ((measurableSet_le (measurable_pi_apply e₁) (measurable_pi_apply e)).inter
        (measurableSet_le (measurable_pi_apply e) (measurable_pi_apply e₂))).compl
  exact (h12.inter hA).inter hout

/-- When `1 ≤ k`, `intervalScanTest n k x = true` if and only if there exist a `k`-vertex subset
`S` and an order-connected set (interval) `I` containing at least `k` edges of `cliqueEdges S`
and no edges outside `cliqueEdges S`. -/
theorem intervalScanTest_eq_true_iff {n k : ℕ} (hk : 1 ≤ k) (x : Edge n → ℝ) :
    intervalScanTest n k x = true ↔
      ∃ S ∈ cliqueSubsets n k, ∃ I : Set ℝ, I.OrdConnected ∧
        k ≤ (by classical exact ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card) ∧
        ∀ e ∉ cliqueEdges S, x e ∉ I := by
  classical
  rw [intervalScanTest_def, decide_eq_true_eq]
  constructor
  · rintro ⟨S, hS, e₁, e₂, _, hcard, hout⟩
    refine ⟨S, hS, Set.Icc (x e₁) (x e₂), Set.ordConnected_Icc, ?_, hout⟩
    simpa [Set.mem_Icc] using hcard
  · rintro ⟨S, hS, I, hI, hcard, hout⟩
    let F := (cliqueEdges S).filter (fun e ↦ x e ∈ I)
    have hFne : F.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk hcard)
    obtain ⟨e₁, he₁, hmin⟩ := Finset.exists_min_image F x hFne
    obtain ⟨e₂, he₂, hmax⟩ := Finset.exists_max_image F x hFne
    have h12 : x e₁ ≤ x e₂ := hmin e₂ he₂
    have hIcc : Set.Icc (x e₁) (x e₂) ⊆ I :=
      hI.out (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    refine ⟨S, hS, e₁, e₂, h12, hcard.trans (Finset.card_le_card fun e he ↦ ?_), fun e he hmem ↦
      hout e he (hIcc hmem)⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hmin e he, hmax e he⟩

end IntervalScanTest

/-! ### Permutation Counting and Distribution-Free Type I Error -/

section TypeICounting

private def vertexSupport {n : ℕ} (B : Finset (Edge n)) : Finset (Fin n) :=
  B.biUnion fun e ↦ ({e.1.1, e.1.2} : Finset (Fin n))

private lemma vertexSupport_subset_of_subset_cliqueEdges {n : ℕ} {B : Finset (Edge n)}
    {S : Finset (Fin n)} (hBS : B ⊆ cliqueEdges S) : vertexSupport B ⊆ S := fun v hv ↦ by
  rcases Finset.mem_biUnion.mp hv with ⟨e, heB, hve⟩
  have heS := mem_cliqueEdges.mp (hBS heB)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hve
  rcases hve with rfl | rfl <;> [exact heS.1; exact heS.2]

private lemma two_le_card_vertexSupport {n : ℕ} {B : Finset (Edge n)} (hB : B.Nonempty) :
    2 ≤ (vertexSupport B).card := by
  rcases hB with ⟨e, he⟩
  exact (Finset.card_pair e.2.ne).symm.trans_le (Finset.card_le_card fun v hv ↦
    Finset.mem_biUnion.mpr ⟨e, he, hv⟩)

private lemma exists_cliqueSubset_of_card_vertexSupport_le {n k : ℕ} {B : Finset (Edge n)}
    (hV : (vertexSupport B).card ≤ k) (hkn : k ≤ n) :
    ∃ S ∈ cliqueSubsets n k, B ⊆ cliqueEdges S := by
  let V := vertexSupport B
  have hVk : V.card ≤ k := hV
  have hcompl : k - V.card ≤ (Vᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨T, hTV, hTcard⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint V T :=
    Finset.disjoint_left.mpr fun _ hv ht ↦ Finset.mem_compl.mp (hTV ht) hv
  refine ⟨V ∪ T, mem_cliqueSubsets.mpr (by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega),
    fun e he ↦ mem_cliqueEdges.mpr ⟨Finset.mem_union_left T (Finset.mem_biUnion.mpr
      ⟨e, he, Finset.mem_insert_self _ _⟩), Finset.mem_union_left T (Finset.mem_biUnion.mpr
      ⟨e, he, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩⟩

private def edgeFamilies (n k : ℕ) : Finset (Finset (Edge n)) :=
  ((Finset.univ : Finset (Edge n)).powersetCard k).filter fun B ↦ (vertexSupport B).card ≤ k

private lemma mem_edgeFamilies {n k : ℕ} {B : Finset (Edge n)} :
    B ∈ edgeFamilies n k ↔ B.card = k ∧ (vertexSupport B).card ≤ k := by
  simp [edgeFamilies]

private lemma card_equiv_eq_factorial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {m : ℕ}
    (ha : Fintype.card α = m) (hb : Fintype.card β = m) :
    Fintype.card (α ≃ β) = m ! := by
  have heq : α ≃ β := Fintype.equivOfCardEq (ha.trans hb.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl α) heq.symm), Fintype.card_perm, ha]

private lemma card_perm_preimage_le {α : Type*} [Fintype α] [DecidableEq α]
    (A₀ : Finset α) {k : ℕ} (hA₀ : A₀.card = k) (hk : k ≤ Fintype.card α)
    (ℬ : Finset (Finset α)) (hℬ : ∀ B ∈ ℬ, B.card = k) :
    (Finset.univ.filter (fun π : Equiv.Perm α ↦ A₀.map π.symm.toEmbedding ∈ ℬ)).card *
        (Fintype.card α).choose k ≤
      ℬ.card * Fintype.card (Equiv.Perm α) := by
  classical
  have hfiber : ∀ B ∈ ℬ,
      (Finset.univ.filter (fun π : Equiv.Perm α ↦ A₀.map π.symm.toEmbedding = B)).card ≤
        k ! * (Fintype.card α - k)! := by
    intro B hB
    have hBc : B.card = k := hℬ B hB
    have hiff : ∀ (π : Equiv.Perm α), A₀.map π.symm.toEmbedding = B →
        ∀ x : α, π x ∈ A₀ ↔ x ∈ B := fun π hπ x ↦ by
      have hx := Finset.ext_iff.mp hπ x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
      refine ⟨fun hpx ↦ hx.mp ⟨π x, hpx, π.symm_apply_apply x⟩, fun hxB ↦ ?_⟩
      rcases hx.mpr hxB with ⟨a, ha, rfl⟩
      simpa using ha
    let enc : {π : Equiv.Perm α // A₀.map π.symm.toEmbedding = B} →
        (↥B ≃ ↥A₀) × (↥(Bᶜ : Finset α) ≃ ↥(A₀ᶜ : Finset α)) := fun ⟨π, hπ⟩ ↦
      let h := hiff π hπ
      ({ toFun := fun b ↦ ⟨π b.1, (h b.1).mpr b.2⟩
         invFun := fun a ↦ ⟨π.symm a.1, (h (π.symm a.1)).mp (by simp [a.2])⟩
         left_inv := fun b ↦ Subtype.ext (π.symm_apply_apply b.1)
         right_inv := fun a ↦ Subtype.ext (π.apply_symm_apply a.1) },
       { toFun := fun b ↦ ⟨π b.1, Finset.mem_compl.mpr fun hm ↦
           Finset.mem_compl.mp b.2 ((h b.1).mp hm)⟩
         invFun := fun a ↦ ⟨π.symm a.1, Finset.mem_compl.mpr fun hm ↦
           Finset.mem_compl.mp a.2 (by simpa using (h (π.symm a.1)).mpr hm)⟩
         left_inv := fun b ↦ Subtype.ext (π.symm_apply_apply b.1)
         right_inv := fun a ↦ Subtype.ext (π.apply_symm_apply a.1) })
    have henc_inj : Function.Injective enc := fun ⟨π₁, _⟩ ⟨π₂, _⟩ heq ↦ Subtype.ext (Equiv.ext
      fun x ↦ by
        by_cases hx : x ∈ B
        · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst heq) ⟨x, hx⟩)
        · exact congrArg Subtype.val
            (Equiv.congr_fun (congrArg Prod.snd heq) ⟨x, Finset.mem_compl.mpr hx⟩))
    have hle := Fintype.card_le_of_injective enc henc_inj
    rw [Fintype.card_subtype, Fintype.card_prod,
      card_equiv_eq_factorial (m := k) (by simp [hBc]) (by simp [hA₀]),
      card_equiv_eq_factorial (m := Fintype.card α - k)
        (by rw [Fintype.card_coe, Finset.card_compl, hBc])
        (by rw [Fintype.card_coe, Finset.card_compl, hA₀])] at hle
    exact hle
  have hunion : Finset.univ.filter (fun π : Equiv.Perm α ↦ A₀.map π.symm.toEmbedding ∈ ℬ) ⊆
      ℬ.biUnion fun B ↦ Finset.univ.filter (fun π : Equiv.Perm α ↦
        A₀.map π.symm.toEmbedding = B) := fun π hπ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact Finset.mem_biUnion.mpr ⟨_, hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_le : (Finset.univ.filter (fun π : Equiv.Perm α ↦
      A₀.map π.symm.toEmbedding ∈ ℬ)).card ≤ ℬ.card * (k ! * (Fintype.card α - k)!) :=
    (Finset.card_le_card hunion).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hfiber).trans_eq (by rw [Finset.sum_const, smul_eq_mul])))
  calc (Finset.univ.filter (fun π : Equiv.Perm α ↦ A₀.map π.symm.toEmbedding ∈ ℬ)).card *
          (Fintype.card α).choose k
      ≤ ℬ.card * (k ! * (Fintype.card α - k)!) * (Fintype.card α).choose k :=
        Nat.mul_le_mul_right _ hcard_le
    _ = ℬ.card * ((Fintype.card α).choose k * k ! * (Fintype.card α - k)!) := by ring
    _ = ℬ.card * Fintype.card (Equiv.Perm α) := by
        rw [Nat.choose_mul_factorial_mul_factorial hk, Fintype.card_perm]

private lemma card_perm_intervalScanTest_le {n k : ℕ} (hkn : k ≤ n) (hn : 3 ≤ n)
    (x : Edge n → ℝ) :
    (Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
        intervalScanTest n k (fun e ↦ x (π e)) = true)).card * (n.choose 2).choose k ≤
      (n.choose 2) ^ 2 * (edgeFamilies n k).card * Fintype.card (Equiv.Perm (Edge n)) := by
  classical
  let pairEdges : Edge n × Edge n → Finset (Edge n) := fun p ↦
    Finset.univ.filter (fun e : Edge n ↦ x p.1 ≤ x e ∧ x e ≤ x p.2)
  let validPairs : Finset (Edge n × Edge n) :=
    Finset.univ.filter (fun p : Edge n × Edge n ↦ k ≤ (pairEdges p).card)
  let A₀ : Edge n × Edge n → Finset (Edge n) := fun p ↦
    if h : k ≤ (pairEdges p).card then (Finset.exists_subset_card_eq h).choose else ∅
  have hA₀_sub : ∀ p ∈ validPairs, A₀ p ⊆ pairEdges p := fun p hp ↦ by
    have hk := (Finset.mem_filter.mp hp).2
    dsimp only [A₀]; split_ifs; exact (Finset.exists_subset_card_eq hk).choose_spec.1
  have hA₀_card : ∀ p ∈ validPairs, (A₀ p).card = k := fun p hp ↦ by
    have hk := (Finset.mem_filter.mp hp).2
    dsimp only [A₀]; split_ifs; exact (Finset.exists_subset_card_eq hk).choose_spec.2
  have hcover : Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
        intervalScanTest n k (fun e ↦ x (π e)) = true) ⊆
      validPairs.biUnion fun p ↦ Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
        (A₀ p).map π.symm.toEmbedding ∈ edgeFamilies n k) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, intervalScanTest_def,
      decide_eq_true_eq] at hπ
    rcases hπ with ⟨S, hS, e₁', e₂', _, hcard, hout⟩
    let p : Edge n × Edge n := (π e₁', π e₂')
    let F : Finset (Edge n) := Finset.univ.filter (fun e : Edge n ↦ π e ∈ pairEdges p)
    have hFsub : F ⊆ cliqueEdges S := fun e he ↦ by
      by_contra heS
      have hmem := (Finset.mem_filter.mp he).2
      simp only [pairEdges, Finset.mem_filter, Finset.mem_univ, true_and, p] at hmem
      exact hout e heS hmem
    have hF_sub_card :
        (cliqueEdges S).filter (fun e ↦ x (π e₁') ≤ x (π e) ∧ x (π e) ≤ x (π e₂')) ⊆ F :=
      fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩
    have hFcard : F.card = (pairEdges p).card :=
      Finset.card_bij (fun e _ ↦ π e) (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ hab ↦ π.injective hab)
        (fun u hu ↦ ⟨π.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩,
          π.apply_symm_apply u⟩)
    have hp_valid : p ∈ validPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hFcard ▸ hcard.trans (Finset.card_le_card hF_sub_card)⟩
    have hB_sub : (A₀ p).map π.symm.toEmbedding ⊆ cliqueEdges S := fun e he ↦ by
      rcases Finset.mem_map.mp he with ⟨u, hu, rfl⟩
      exact hFsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hA₀_sub p hp_valid hu⟩)
    have hB_mem : (A₀ p).map π.symm.toEmbedding ∈ edgeFamilies n k := by
      rw [mem_edgeFamilies]
      exact ⟨by rw [Finset.card_map, hA₀_card p hp_valid],
        (Finset.card_le_card (vertexSupport_subset_of_subset_cliqueEdges hB_sub)).trans_eq
          (mem_cliqueSubsets.mp hS)⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp_valid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_mem⟩⟩
  have hcard_edge : k ≤ Fintype.card (Edge n) := by
    rw [card_edge, Nat.choose_two_right]
    exact hkn.trans ((Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by nlinarith [Nat.mul_le_mul_left n (by omega : 2 ≤ n - 1)]))
  have hℬ_card : ∀ B ∈ edgeFamilies n k, B.card = k := fun B hB ↦ (mem_edgeFamilies.mp hB).1
  have hvp : validPairs.card ≤ (n.choose 2) ^ 2 :=
    (Finset.card_filter_le _ _).trans_eq (by simp [card_edge, sq])
  calc (Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
          intervalScanTest n k (fun e ↦ x (π e)) = true)).card * (n.choose 2).choose k
      ≤ (validPairs.biUnion fun p ↦ Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
          (A₀ p).map π.symm.toEmbedding ∈ edgeFamilies n k)).card * (n.choose 2).choose k :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
    _ ≤ (∑ p ∈ validPairs, (Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
          (A₀ p).map π.symm.toEmbedding ∈ edgeFamilies n k)).card) * (n.choose 2).choose k :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ validPairs, (Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
          (A₀ p).map π.symm.toEmbedding ∈ edgeFamilies n k)).card * (n.choose 2).choose k :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ validPairs, (edgeFamilies n k).card * Fintype.card (Equiv.Perm (Edge n)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hperm := card_perm_preimage_le (A₀ p) (hA₀_card p hp) hcard_edge
          (edgeFamilies n k) hℬ_card
        rwa [card_edge] at hperm
    _ = validPairs.card * ((edgeFamilies n k).card * Fintype.card (Equiv.Perm (Edge n))) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n.choose 2) ^ 2 * (edgeFamilies n k).card * Fintype.card (Equiv.Perm (Edge n)) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hvp)

private lemma edgeFamilies_card_le_case1 {n k : ℕ} (hkn : k ≤ n) :
    (edgeFamilies n k).card ≤ n.choose k * (k.choose 2).choose k := by
  classical
  have hsub : edgeFamilies n k ⊆
      (cliqueSubsets n k).biUnion fun S ↦ (cliqueEdges S).powersetCard k := fun B hB ↦ by
    rw [mem_edgeFamilies] at hB
    obtain ⟨S, hS, hBS⟩ := exists_cliqueSubset_of_card_vertexSupport_le hB.2 hkn
    exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_powersetCard.mpr ⟨hBS, hB.1⟩⟩
  calc (edgeFamilies n k).card
      ≤ ((cliqueSubsets n k).biUnion fun S ↦ (cliqueEdges S).powersetCard k).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ cliqueSubsets n k, ((cliqueEdges S).powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ cliqueSubsets n k, (k.choose 2).choose k := Finset.sum_congr rfl fun S hS ↦ by
        rw [Finset.card_powersetCard, card_cliqueEdges, mem_cliqueSubsets.mp hS]
    _ = n.choose k * (k.choose 2).choose k := by
        rw [Finset.sum_const, card_cliqueSubsets, smul_eq_mul]

private lemma two_mul_choose_two_real {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hz : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by zify [hm] at h2; exact h2
  exact_mod_cast hz

private lemma choose_le_exp_mul {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  let x : ℝ := (k : ℝ) / n
  have hx_pos : 0 < x := div_pos hk_pos hn_pos
  have hsum : (n.choose k : ℝ) * x ^ k ≤ (x + 1) ^ n := by
    rw [add_pow]
    have hterm : (n.choose k : ℝ) * x ^ k = x ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
      ring
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ by positivity :
      ∀ j ∈ Finset.range (n + 1), 0 ≤ x ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have hexp : (x + 1) ^ n ≤ Real.exp 1 ^ k := by
    calc (x + 1) ^ n ≤ Real.exp x ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) n
      _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
      _ = Real.exp (k : ℝ) := by congr 1; dsimp only [x]; field_simp [hn_pos.ne']
      _ = Real.exp 1 ^ k := by simp
  have hdiv : (n.choose k : ℝ) ≤ Real.exp 1 ^ k / x ^ k :=
    (le_div_iff₀ (pow_pos hx_pos k)).mpr (hsum.trans hexp)
  refine hdiv.trans_eq ?_
  rw [← div_pow]; congr 1; dsimp only [x]; field_simp [hk_pos.ne', hn_pos.ne']

private lemma choose_choose_div_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    ((k.choose 2).choose k : ℝ) / ((n.choose 2).choose k : ℝ) ≤ ((k : ℝ) / n) ^ (2 * k) := by
  have hk_le_c2 : k ≤ k.choose 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by nlinarith [Nat.mul_le_mul_left k (by omega : 2 ≤ k - 1)])
  have hc2_le : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (n.choose 2).choose k := Nat.choose_pos (hk_le_c2.trans hc2_le)
  have hdesc_eq : ((k.choose 2).choose k : ℝ) / ((n.choose 2).choose k : ℝ) =
      ((k.choose 2).descFactorial k : ℝ) / ((n.choose 2).descFactorial k : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hden_pos.ne')
      (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hk_le_c2.trans hc2_le)).ne')]
    have hk1 := Nat.descFactorial_eq_factorial_mul_choose (k.choose 2) k
    have hn1 := Nat.descFactorial_eq_factorial_mul_choose (n.choose 2) k
    exact_mod_cast (by rw [hk1, hn1]; ring :
      (k.choose 2).choose k * (n.choose 2).descFactorial k =
        (k.choose 2).descFactorial k * (n.choose 2).choose k)
  rw [hdesc_eq, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hAB_ratio : (k.choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ ((k : ℝ) / n) ^ 2 := by
    have hB_pos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.mpr (by omega)
    rw [div_pow, div_le_div_iff₀ hB_pos (sq_pos_of_pos hn_pos)]
    have hk_le_n : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    nlinarith [two_mul_choose_two_real (by omega : 1 ≤ k),
      two_mul_choose_two_real (by omega : 1 ≤ n),
      mul_le_mul_of_nonneg_left hk_le_n (mul_nonneg (Nat.cast_nonneg k) hn_pos.le)]
  have hfactor : ∀ i ∈ Finset.range k,
      ((k.choose 2 - i : ℕ) : ℝ) / ((n.choose 2 - i : ℕ) : ℝ) ≤ ((k : ℝ) / n) ^ 2 := fun i hi ↦ by
    have hik : i < k := Finset.mem_range.mp hi
    have hiA : i ≤ k.choose 2 := hik.le.trans hk_le_c2
    have hiB : i ≤ n.choose 2 := hiA.trans hc2_le
    have hBi_pos : (0 : ℝ) < ((n.choose 2 - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_pos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub hiA, Nat.cast_sub hiB]
    rw [Nat.cast_sub hiB] at hBi_pos
    have hstep : ((k.choose 2 : ℝ) - i) / ((n.choose 2 : ℝ) - i) ≤
        (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
      rw [div_le_div_iff₀ hBi_pos hB_pos]
      have hle : (k.choose 2 : ℝ) ≤ n.choose 2 := Nat.cast_le.mpr hc2_le
      nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
    exact hstep.trans hAB_ratio
  calc ∏ i ∈ Finset.range k, ((k.choose 2 - i : ℕ) : ℝ) / ((n.choose 2 - i : ℕ) : ℝ)
      ≤ ∏ _i ∈ Finset.range k, ((k : ℝ) / n) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfactor
    _ = ((k : ℝ) / n) ^ (2 * k) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]

private lemma typeI_bound_case1 {n k : ℕ} (hk10 : 10 ≤ k) (hkn6 : k ≤ n / 6) :
    (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) ≤
      Real.exp 1 ^ 10 / n + (k : ℝ) ^ 8 * (1 / 2 : ℝ) ^ k := by
  have hkn : k ≤ n := hkn6.trans (Nat.div_le_self n 6)
  have hn60 : 60 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmain : (n.choose k : ℝ) * (((k.choose 2).choose k : ℝ) / ((n.choose 2).choose k : ℝ)) ≤
      (Real.exp 1 * k / n) ^ k := by
    calc (n.choose k : ℝ) * (((k.choose 2).choose k : ℝ) / ((n.choose 2).choose k : ℝ))
        ≤ (Real.exp 1 * n / k) ^ k * ((k : ℝ) / n) ^ (2 * k) :=
          mul_le_mul (choose_le_exp_mul (by omega) hkn) (choose_choose_div_le (by omega) hkn)
            (by positivity) (by positivity)
      _ = ((Real.exp 1 * n / k) * ((k : ℝ) / n)) ^ k * ((k : ℝ) / n) ^ k := by
          rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]
      _ = (Real.exp 1 * k / n) ^ k := by
          rw [← mul_pow]; congr 1; field_simp [hk_pos.ne', hn_pos.ne']
  have hfam : ((edgeFamilies n k).card : ℝ) ≤ (n.choose k : ℝ) * ((k.choose 2).choose k : ℝ) := by
    exact_mod_cast edgeFamilies_card_le_case1 hkn
  have hratio : (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) ≤
      (n : ℝ) ^ 4 * (Real.exp 1 * k / n) ^ k := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ)
        ≤ ((n.choose k : ℝ) * ((k.choose 2).choose k : ℝ)) / ((n.choose 2).choose k : ℝ) := by
          gcongr
      _ = (n.choose k : ℝ) * (((k.choose 2).choose k : ℝ) / ((n.choose 2).choose k : ℝ)) :=
          mul_div_assoc _ _ _
      _ ≤ (Real.exp 1 * k / n) ^ k := hmain
  have hbase_le_half : Real.exp 1 * k / n ≤ 1 / 2 := by
    have hk_div : (k : ℝ) / n ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      exact_mod_cast (by omega : k * 6 ≤ 1 * n)
    calc Real.exp 1 * k / n = Real.exp 1 * ((k : ℝ) / n) := by ring
      _ ≤ 3 * (1 / 6) := mul_le_mul Real.exp_one_lt_three.le hk_div (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  refine hratio.trans ?_
  by_cases hk2n : k ^ 2 ≤ n
  · have hpow10 := pow_le_pow_of_le_one (by positivity : 0 ≤ Real.exp 1 * k / n)
      (hbase_le_half.trans (by norm_num)) hk10
    have hkn2 : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hk2n
    have hdiv : (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith [hn_pos]
    have h10 : (n : ℝ) ^ 4 * (Real.exp 1 * k / n) ^ 10 ≤ Real.exp 1 ^ 10 / n := by
      calc (n : ℝ) ^ 4 * (Real.exp 1 * k / n) ^ 10
          = (n : ℝ) ^ 4 * (Real.exp 1 ^ 10 * ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ 5) := by ring
        _ ≤ (n : ℝ) ^ 4 * (Real.exp 1 ^ 10 * (1 / (n : ℝ)) ^ 5) := by gcongr
        _ = Real.exp 1 ^ 10 / n := by field_simp [hn_pos.ne']
    have hsub1 := (mul_le_mul_of_nonneg_left hpow10 (by positivity)).trans h10
    linarith [(by positivity : 0 ≤ (k : ℝ) ^ 8 * (1 / 2 : ℝ) ^ k)]
  · have hn4 : (n : ℝ) ^ 4 ≤ (k : ℝ) ^ 8 := by
      have h1 : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_of_not_ge hk2n).le
      exact (pow_le_pow_left₀ hn_pos.le h1 4).trans_eq (by ring)
    have hsub2 := mul_le_mul hn4 (pow_le_pow_left₀ (by positivity) hbase_le_half k)
      (by positivity) (by positivity)
    linarith [(by positivity : 0 ≤ Real.exp 1 ^ 10 / n)]

private lemma card_fiber_mul_prod_factorial_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (V : Finset α) (d : ↥V → ℕ) (hd : ∑ y : ↥V, d y = Fintype.card ι) :
    Fintype.card {f : ι → ↥V // ∀ y : ↥V,
        (Finset.univ.filter (fun x : ι ↦ f x = y)).card = d y} *
      (∏ y : ↥V, (d y)!) ≤ (Fintype.card ι)! := by
  classical
  let Fd := {f : ι → ↥V // ∀ y : ↥V, (Finset.univ.filter (fun x : ι ↦ f x = y)).card = d y}
  have hgcard : Fintype.card (Σ y : ↥V, Fin (d y)) = Fintype.card ι := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hd
  let Ψ : (Σ f : Fd, ∀ y : ↥V, Fin (d y) ≃ {x : ι // f.1 x = y}) →
      ((Σ y : ↥V, Fin (d y)) ≃ ι) := fun ⟨f, τ⟩ ↦
    Equiv.ofBijective (fun ⟨y, j⟩ ↦ (τ y j).1) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        rintro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h12
        have hy : y₁ = y₂ := ((τ y₁ j₁).2.symm.trans (congrArg f.1 h12)).trans (τ y₂ j₂).2
        subst hy
        exact congrArg (Sigma.mk y₁) ((τ y₁).injective (Subtype.ext h12)), hgcard⟩)
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨f₁, τ₁⟩ ⟨f₂, τ₂⟩ heq
    have hfun : ∀ y j, (τ₁ y j).1 = (τ₂ y j).1 := fun y j ↦
      congrFun (congrArg Equiv.toFun heq) ⟨y, j⟩
    have hf : f₁ = f₂ := Subtype.ext (funext fun x ↦ by
      obtain ⟨⟨y, j⟩, hyj⟩ := (Ψ ⟨f₁, τ₁⟩).surjective x
      have hx1 : (τ₁ y j).1 = x := hyj
      have hx2 : (τ₂ y j).1 = x := (hfun y j).symm.trans hx1
      exact (hx1 ▸ (τ₁ y j).2).trans (hx2 ▸ (τ₂ y j).2).symm)
    subst hf
    exact congrArg (Sigma.mk f₁) (funext fun y ↦ Equiv.ext fun j ↦ Subtype.ext (hfun y j))
  have hle := Fintype.card_le_of_injective Ψ hΨ_inj
  rw [Fintype.card_sigma] at hle
  have hcard_each : ∀ f : Fd,
      Fintype.card (∀ y : ↥V, Fin (d y) ≃ {x : ι // f.1 x = y}) = ∏ y : ↥V, (d y)! := fun f ↦ by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun y _ ↦ card_equiv_eq_factorial (Fintype.card_fin (d y)) ?_
    rw [Fintype.card_subtype]; convert f.2 y
  simp_rw [hcard_each, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  exact hle.trans_eq (card_equiv_eq_factorial hgcard rfl)

private lemma card_surjective_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (V : Finset α) (r : ℝ) (hr : 0 < r) :
    (Fintype.card {f : ι → ↥V // Function.Surjective f} : ℝ) ≤
      ((Fintype.card ι)! : ℝ) * (Real.exp r - 1) ^ V.card / r ^ Fintype.card ι := by
  classical
  let m := Fintype.card ι
  let G := Fintype.piFinset (fun _ : ↥V ↦ Finset.Icc 1 m)
  let D := G.filter (fun d ↦ ∑ y : ↥V, d y = m)
  let fiberCount : {f : ι → ↥V // Function.Surjective f} → (↥V → ℕ) := fun f y ↦
    (Finset.univ.filter (fun x : ι ↦ f.1 x = y)).card
  have hmemD : ∀ f : {f : ι → ↥V // Function.Surjective f}, fiberCount f ∈ D := fun f ↦ by
    have hsum : ∑ y : ↥V, fiberCount f y = m := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := f.1) (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset ↥V))
        (fun x _ ↦ Finset.mem_univ (f.1 x))
      rw [Finset.card_univ] at hcard; exact hcard.symm
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun y ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsum⟩
    · obtain ⟨x, hx⟩ := f.2 y
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans_eq hsum
  have hsum_fib := Finset.card_eq_sum_card_fiberwise
    (f := fiberCount) (s := Finset.univ) (t := D) (fun f _ ↦ hmemD f)
  rw [Finset.card_univ] at hsum_fib
  have hfib_le : ∀ d ∈ D,
      ((Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
        fiberCount f = d)).card : ℝ) * (r ^ m / (m ! : ℝ)) ≤
      ∏ y : ↥V, r ^ (d y) / ((d y)! : ℝ) := fun d hd ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hd
    let e : {f : {f : ι → ↥V // Function.Surjective f} // fiberCount f = d} ≃
        {f : ι → ↥V // ∀ y : ↥V, (Finset.univ.filter (fun x : ι ↦ f x = y)).card = d y} :=
      { toFun := fun ⟨⟨f, _⟩, hfd⟩ ↦ ⟨f, fun y ↦ congrFun hfd y⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨⟨f, fun y ↦ by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp
              (by rw [hf y]; exact (Finset.mem_Icc.mp (hd.1 y)).1)
            exact ⟨x, (Finset.mem_filter.mp hx).2⟩⟩, funext hf⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hmul_r : ((Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
        fiberCount f = d)).card : ℝ) * ∏ y : ↥V, ((d y)! : ℝ) ≤ (m ! : ℝ) := by
      have hcard_eq : (Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
          fiberCount f = d)).card =
          Fintype.card {f : ι → ↥V // ∀ y : ↥V,
            (Finset.univ.filter (fun x : ι ↦ f x = y)).card = d y} := by
        rw [← Fintype.card_subtype, Fintype.card_congr e]
      exact_mod_cast hcard_eq ▸ card_fiber_mul_prod_factorial_le V d hd.2
    have hprod_pos : 0 < ∏ y : ↥V, ((d y)! : ℝ) :=
      Finset.prod_pos fun y _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd.2, mul_div_assoc',
      div_le_div_iff₀ hm_pos hprod_pos]
    calc ((Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
            fiberCount f = d)).card : ℝ) * r ^ m * ∏ y : ↥V, ((d y)! : ℝ)
        = (((Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
            fiberCount f = d)).card : ℝ) * ∏ y : ↥V, ((d y)! : ℝ)) * r ^ m := by ring
      _ ≤ (m ! : ℝ) * r ^ m := mul_le_mul_of_nonneg_right hmul_r (by positivity)
      _ = r ^ m * (m ! : ℝ) := by ring
  have hIcc_le : ∑ j ∈ Finset.Icc 1 m, r ^ j / (j ! : ℝ) ≤ Real.exp r - 1 := by
    have hbij : ∑ j ∈ Finset.Icc 1 m, r ^ j / (j ! : ℝ) =
        ∑ j ∈ Finset.range m, r ^ (j + 1) / ((j + 1)! : ℝ) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h12 ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1])
    have hsplit : 1 + ∑ j ∈ Finset.range m, r ^ (j + 1) / ((j + 1)! : ℝ) =
        ∑ j ∈ Finset.range (m + 1), r ^ j / (j ! : ℝ) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    linarith [Real.sum_le_exp_of_nonneg hr.le (m + 1), hbij, hsplit]
  have hG_le : ∑ d ∈ G, (∏ y : ↥V, r ^ (d y) / ((d y)! : ℝ)) ≤ (Real.exp r - 1) ^ V.card := by
    have hps := Finset.prod_univ_sum (fun _ : ↥V ↦ Finset.Icc 1 m)
      (fun (_ : ↥V) (j : ℕ) ↦ r ^ j / (j ! : ℝ))
    rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hIcc_le V.card
  have hmul_le : (Fintype.card {f : ι → ↥V // Function.Surjective f} : ℝ) * (r ^ m / (m ! : ℝ)) ≤
      (Real.exp r - 1) ^ V.card := by
    calc (Fintype.card {f : ι → ↥V // Function.Surjective f} : ℝ) * (r ^ m / (m ! : ℝ))
        = (∑ d ∈ D, ((Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
            fiberCount f = d)).card : ℝ)) * (r ^ m / (m ! : ℝ)) := by
          congr 1; exact_mod_cast hsum_fib
      _ = ∑ d ∈ D, ((Finset.univ.filter (fun f : {f : ι → ↥V // Function.Surjective f} ↦
            fiberCount f = d)).card : ℝ) * (r ^ m / (m ! : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ d ∈ D, ∏ y : ↥V, r ^ (d y) / ((d y)! : ℝ) := Finset.sum_le_sum hfib_le
      _ ≤ ∑ d ∈ G, ∏ y : ↥V, r ^ (d y) / ((d y)! : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ by positivity
      _ ≤ (Real.exp r - 1) ^ V.card := hG_le
  exact ((le_div_iff₀ (by positivity : 0 < r ^ m / (m ! : ℝ))).mpr hmul_le).trans_eq (by
    dsimp only [m]; field_simp [(pow_pos hr (Fintype.card ι)).ne'])

private lemma edgeFamilies_card_fiber_le {n k : ℕ} (V : Finset (Fin n)) :
    ((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card * (k ! * 2 ^ k) ≤
      Fintype.card {f : Fin k × Bool → ↥V // Function.Surjective f} := by
  classical
  let ℬV := (edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)
  let Φ : (Σ B : ↥ℬV, (Fin k ≃ ↥B.1) × (Fin k → Bool)) →
      {f : Fin k × Bool → ↥V // Function.Surjective f} := fun ⟨B, σ, ε⟩ ↦
    have hBV : vertexSupport B.1 = V := (Finset.mem_filter.mp B.2).2
    have hmemV : ∀ i : Fin k, (σ i).1.1.1 ∈ V ∧ (σ i).1.1.2 ∈ V := fun i ↦ by
      rw [← hBV]
      exact ⟨Finset.mem_biUnion.mpr ⟨(σ i).1, (σ i).2, Finset.mem_insert_self _ _⟩,
        Finset.mem_biUnion.mpr
          ⟨(σ i).1, (σ i).2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
    let f : Fin k × Bool → ↥V := fun p ↦
      if ε p.1 = false then
        if p.2 = false then ⟨(σ p.1).1.1.1, (hmemV p.1).1⟩ else ⟨(σ p.1).1.1.2, (hmemV p.1).2⟩
      else
        if p.2 = false then ⟨(σ p.1).1.1.2, (hmemV p.1).2⟩ else ⟨(σ p.1).1.1.1, (hmemV p.1).1⟩
    ⟨f, fun v ↦ by
      have hv : v.1 ∈ vertexSupport B.1 := by rw [hBV]; exact v.2
      rw [vertexSupport, Finset.mem_biUnion] at hv
      rcases hv with ⟨e, heB, hve⟩
      let i : Fin k := σ.symm ⟨e, heB⟩
      have hei : (σ i).1 = e := congrArg Subtype.val (σ.apply_symm_apply ⟨e, heB⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with h1 | h2 <;> by_cases hε : ε i = false
      · exact ⟨(i, false), Subtype.ext (by simp [f, hε, hei, h1])⟩
      · exact ⟨(i, true), Subtype.ext (by simp [f, hε, hei, h1])⟩
      · exact ⟨(i, true), Subtype.ext (by simp [f, hε, hei, h2])⟩
      · exact ⟨(i, false), Subtype.ext (by simp [f, hε, hei, h2])⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨B₁, hB₁⟩, σ₁, ε₁⟩ ⟨⟨B₂, hB₂⟩, σ₂, ε₂⟩ heq
    have hfun : ∀ p : Fin k × Bool,
        ((Φ ⟨⟨B₁, hB₁⟩, σ₁, ε₁⟩).1 p).1 = ((Φ ⟨⟨B₂, hB₂⟩, σ₂, ε₂⟩).1 p).1 := fun p ↦
      congrArg Subtype.val (congrFun (congrArg Subtype.val heq) p)
    have hσ_val : ∀ i : Fin k, (σ₁ i).1 = (σ₂ i).1 := fun i ↦ by
      let e₁ := (σ₁ i).1; let e₂ := (σ₂ i).1
      have hset : ({e₁.1.1, e₁.1.2} : Finset (Fin n)) = {e₂.1.1, e₂.1.2} := by
        let p₁ : Fin n × Fin n :=
          (((Φ ⟨⟨B₁, hB₁⟩, σ₁, ε₁⟩).1 (i, false)).1, ((Φ ⟨⟨B₁, hB₁⟩, σ₁, ε₁⟩).1 (i, true)).1)
        let p₂ : Fin n × Fin n :=
          (((Φ ⟨⟨B₂, hB₂⟩, σ₂, ε₂⟩).1 (i, false)).1, ((Φ ⟨⟨B₂, hB₂⟩, σ₂, ε₂⟩).1 (i, true)).1)
        have hf := congrArg (fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n)))
          (Prod.ext (hfun (i, false)) (hfun (i, true)) : p₁ = p₂)
        dsimp only [p₁, p₂, Φ] at hf
        cases hc1 : ε₁ i <;> cases hc2 : ε₂ i <;> simp only [hc1, hc2, ↓reduceIte] at hf
        · exact hf
        · simpa [Finset.pair_comm e₂.1.1 e₂.1.2] using hf
        · simpa [Finset.pair_comm e₁.1.1 e₁.1.2] using hf
        · simpa [Finset.pair_comm] using hf
      have ha : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
      have hb : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      ext : 1
      rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
      · exact False.elim (e₁.2.ne (ha1.trans hb1.symm))
      · exact Prod.ext ha1 hb2
      · exact False.elim (lt_asymm e₁.2 (ha2 ▸ hb1 ▸ e₂.2))
      · exact False.elim (e₁.2.ne (ha2.trans hb2.symm))
    have hB_eq : B₁ = B₂ := by
      ext e
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · let i := σ₁.symm ⟨e, he⟩
        have hei : e = (σ₁ i).1 := (congrArg Subtype.val (σ₁.apply_symm_apply ⟨e, he⟩)).symm
        rw [hei, hσ_val i]; exact (σ₂ i).2
      · let i := σ₂.symm ⟨e, he⟩
        have hei : e = (σ₂ i).1 := (congrArg Subtype.val (σ₂.apply_symm_apply ⟨e, he⟩)).symm
        rw [hei, ← hσ_val i]; exact (σ₁ i).2
    subst hB_eq
    have hσ_eq : σ₁ = σ₂ := Equiv.ext fun i ↦ Subtype.ext (hσ_val i)
    have hε_eq : ε₁ = ε₂ := funext fun i ↦ by
      have hf0 := hfun (i, false); dsimp only [Φ] at hf0
      cases hc1 : ε₁ i <;> cases hc2 : ε₂ i <;> simp only [hc1, hc2, ↓reduceIte] at hf0
      · rfl
      · exact False.elim ((σ₁ i).1.2.ne (by simpa [hσ_val i] using hf0))
      · exact False.elim ((σ₁ i).1.2.ne' (by simpa [hσ_val i] using hf0))
      · rfl
    subst hσ_eq hε_eq; rfl
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_sigma] at hle
  have hcard_each : ∀ B : ↥ℬV, Fintype.card ((Fin k ≃ ↥B.1) × (Fin k → Bool)) = k ! * 2 ^ k := by
    intro B
    have hBc : B.1.card = k := (mem_edgeFamilies.mp (Finset.mem_filter.mp B.2).1).1
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      card_equiv_eq_factorial (Fintype.card_fin k) ((Fintype.card_coe B.1).trans hBc)]
  simp_rw [hcard_each, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hle
  exact hle

private lemma factorial_le_exp_mul {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp 1 * m * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    simp [hexp]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < m + 1 := by positivity
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    have hlog_inv : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / m) := by
      have h1 : Real.log (((m : ℝ) + 1) / m) = -Real.log ((m : ℝ) / (m + 1)) := by
        rw [Real.log_div hm1_pos.ne' hm_pos.ne', Real.log_div hm_pos.ne' hm1_pos.ne']; ring
      have hfrac : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']; ring
      linarith
    have h1_le : 1 ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / m) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_inv hm1_pos.le
      rwa [mul_one_div_cancel hm1_pos.ne'] at hmul
    have hexp_pow : Real.exp 1 ≤ (((m : ℝ) + 1) / m) ^ (m + 1) := by
      calc Real.exp 1 ≤ Real.exp (((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / m)) :=
            Real.exp_le_exp.mpr h1_le
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log (((m : ℝ) + 1) / m)) := by norm_cast
        _ = Real.exp (Real.log (((m : ℝ) + 1) / m)) ^ (m + 1) := Real.exp_nat_mul _ _
        _ = (((m : ℝ) + 1) / m) ^ (m + 1) := by rw [Real.exp_log (div_pos hm1_pos hm_pos)]
    have hpow_step : Real.exp 1 * (m : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 1) := by
      rw [div_pow] at hexp_pow
      exact (le_div_iff₀ (pow_pos hm_pos (m + 1))).mp hexp_pow
    rw [Nat.factorial_succ]
    push_cast
    calc ((m : ℝ) + 1) * (m ! : ℝ)
        ≤ ((m : ℝ) + 1) * (Real.exp 1 * m * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left ih hm1_pos.le
      _ = ((m : ℝ) + 1) * (Real.exp 1 * (m : ℝ) ^ (m + 1) / Real.exp 1 ^ m) := by
          rw [div_pow, pow_succ (m : ℝ)]; ring
      _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ (m + 1) / Real.exp 1 ^ m) := by gcongr
      _ = Real.exp 1 * ((m : ℝ) + 1) * (((m : ℝ) + 1) / Real.exp 1) ^ (m + 1) := by
          rw [div_pow, pow_succ (Real.exp 1) m]
          field_simp [hexp_pos.ne']

private lemma choose_le_of_le_half {n v k : ℕ} (hvk : v ≤ k) (hkn : k ≤ n / 2) :
    n.choose v ≤ n.choose k := by
  induction k, hvk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have heq := Nat.choose_succ_right_eq n m
    have hle : m + 1 ≤ n - m := by omega
    have hmul : n.choose m * (m + 1) ≤ n.choose (m + 1) * (m + 1) :=
      (Nat.mul_le_mul_left _ hle).trans_eq heq.symm
    exact (ih (by omega)).trans (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m))

private lemma choose_mul_ratio_le_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    (n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k) ≤ 1 := by
  have hk_le_n : k ≤ n := hkn.trans (Nat.div_le_self n 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let g : ℝ → ℝ := fun x ↦ x * Real.log x - (1 - x) * Real.log (1 - x)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    (Real.continuous_mul_log.sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn
  have hg_deriv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivAt g (Real.log x + Real.log (1 - x) + 2) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        ((Real.log (1 - x) + 1) * (-1)) x := (Real.hasDerivAt_mul_log hx1).comp x hd
    have h3 := (Real.hasDerivAt_mul_log hx0).fun_sub h2
    rwa [show (Real.log x + 1) - (Real.log (1 - x) + 1) * (-1) =
        Real.log x + Real.log (1 - x) + 2 from by ring] at h3
  have hg_mono : MonotoneOn (deriv g) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    intro x hx y hy hxy
    rw [(hg_deriv x hx).deriv, (hg_deriv y hy).deriv]
    rw [interior_Icc] at hx hy
    have hmul_le : x * (1 - x) ≤ y * (1 - y) := by
      have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith [hx.2, hy.2] : 0 ≤ 1 - x - y)]
    have hlog := Real.log_le_log (mul_pos hx.1 (by linarith [hx.2])) hmul_le
    rw [Real.log_mul hx.1.ne' (by linarith [hx.2]),
      Real.log_mul hy.1.ne' (by linarith [hy.2])] at hlog
    linarith
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) g :=
    hg_mono.convexOn_of_deriv (convex_Icc 0 (1 / 2)) hg_cont
      fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
  let x : ℝ := (k : ℝ) / n
  have hx0 : 0 < x := div_pos hk_pos hn_pos
  have hx_half : x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    exact_mod_cast (by omega : k * 2 ≤ 1 * n)
  have hg_le_zero : g x ≤ 0 := by
    have h0 : g 0 = 0 := by simp [g]
    have hhalf : g (1 / 2) = 0 := by norm_num [g]
    have hconv := hg_conv.2 (Set.left_mem_Icc.mpr (by norm_num))
      (Set.right_mem_Icc.mpr (by norm_num))
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
    have hpt : (1 - 2 * x) * (0 : ℝ) + (2 * x) * (1 / 2 : ℝ) = x := by ring
    simp only [smul_eq_mul] at hconv
    rw [hpt, h0, hhalf, mul_zero, mul_zero, add_zero] at hconv
    exact hconv
  have h1x_pos : 0 < 1 - x := by linarith
  have hlog_ratio : (k : ℝ) * Real.log x ≤ ((n - k : ℕ) : ℝ) * Real.log (1 - x) := by
    have hmul := mul_le_mul_of_nonneg_left hg_le_zero hn_pos.le
    have hnx : (n : ℝ) * x = k := by dsimp only [x]; field_simp [hn_pos.ne']
    have hn1x : (n : ℝ) * (1 - x) = ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hk_le_n]; linarith
    have hmul' : (n : ℝ) * x * Real.log x - (n : ℝ) * (1 - x) * Real.log (1 - x) ≤ 0 := by
      dsimp only [g] at hmul; linarith
    rw [hnx, hn1x] at hmul'; linarith
  have hpow_ratio : x ^ k ≤ (1 - x) ^ (n - k) := by
    have hexp := Real.exp_le_exp.mpr hlog_ratio
    rwa [← Real.exp_log (pow_pos hx0 k), ← Real.exp_log (pow_pos h1x_pos (n - k)),
      Real.log_pow, Real.log_pow]
  have hbinom : (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) ≤ 1 := by
    have hterm : (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) =
        x ^ k * (1 - x) ^ (n - k) * (n.choose k : ℝ) := by ring
    have hsum := Finset.single_le_sum (fun j _ ↦ by positivity :
        ∀ j ∈ Finset.range (n + 1), 0 ≤ x ^ j * (1 - x) ^ (n - j) * (n.choose j : ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_n))
    rw [← add_pow, add_sub_cancel, one_pow] at hsum; linarith
  calc (n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k)
      = ((n.choose k : ℝ) * x ^ k) * x ^ k := by dsimp only [x]; rw [two_mul, pow_add]; ring
    _ ≤ ((n.choose k : ℝ) * x ^ k) * (1 - x) ^ (n - k) :=
        mul_le_mul_of_nonneg_left hpow_ratio (by positivity)
    _ ≤ 1 := hbinom

private lemma exp_three_halves_bounds :
    1 ≤ Real.exp (3 / 2 : ℝ) - 1 ∧
      4 * (Real.exp (3 / 2 : ℝ) - 1) / (Real.exp 1 ^ 2 * (3 / 2 : ℝ) ^ 2) ≤ 17 / 20 := by
  have hexp_sq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hlo : 2.718 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp32_gt4 : 4 < Real.exp (3 / 2 : ℝ) := by
    have : (4 : ℝ) ^ 2 < Real.exp (3 / 2 : ℝ) ^ 2 := by
      rw [hexp_sq]; nlinarith [hlo, sq_nonneg (Real.exp 1)]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hexp32_lt : Real.exp (3 / 2 : ℝ) < 4.49 := by
    have : Real.exp (3 / 2 : ℝ) ^ 2 < 4.49 ^ 2 := by
      rw [hexp_sq]; nlinarith [hhi, sq_nonneg (Real.exp 1)]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by positivity)]; nlinarith [hlo, hexp32_lt]

private lemma typeI_bound_case2 {n k : ℕ} (hn12 : 12 ≤ n) (hn6k : n / 6 < k) (hkn2 : k ≤ n / 2) :
    (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) ≤
      2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6) := by
  have hkn : k ≤ n := hkn2.trans (Nat.div_le_self n 2)
  have hk_le_c2 : k ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    exact hkn.trans ((Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by nlinarith [Nat.mul_le_mul_left n (by omega : 2 ≤ n - 1)]))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    linarith
  let r : ℝ := 3 / 2
  have her1 : 1 ≤ Real.exp r - 1 := exp_three_halves_bounds.1
  have hfam_real : ((edgeFamilies n k).card : ℝ) ≤
      (k : ℝ) * (n.choose k : ℝ) * ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) *
        ((Real.exp r - 1) ^ k / r ^ (2 * k)) := by
    classical
    let U := (Finset.univ : Finset (Fin n))
    have hsub : edgeFamilies n k ⊆ (Finset.Icc 2 k).biUnion fun v ↦
        (U.powersetCard v).biUnion fun V ↦
          (edgeFamilies n k).filter (fun B ↦ vertexSupport B = V) := fun B hB ↦ by
      rw [mem_edgeFamilies] at hB
      exact Finset.mem_biUnion.mpr ⟨(vertexSupport B).card,
        Finset.mem_Icc.mpr ⟨two_le_card_vertexSupport (Finset.card_pos.mp (by omega)), hB.2⟩,
        Finset.mem_biUnion.mpr ⟨vertexSupport B, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, rfl⟩, Finset.mem_filter.mpr ⟨mem_edgeFamilies.mpr hB, rfl⟩⟩⟩
    have hfam_r : ((edgeFamilies n k).card : ℝ) ≤ ∑ v ∈ Finset.Icc 2 k,
        ∑ V ∈ U.powersetCard v,
          (((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    have hfib : ∀ (v : ℕ) (V : Finset (Fin n)), V ∈ U.powersetCard v →
        (((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card : ℝ) ≤
          ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ v / r ^ (2 * k)) := by
      intro v V hV
      have h1 : (((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card : ℝ) *
            ((k ! : ℝ) * 2 ^ k) ≤
          (Fintype.card {f : Fin k × Bool → ↥V // Function.Surjective f} : ℝ) := by
        exact_mod_cast edgeFamilies_card_fiber_le V
      have h2 := card_surjective_le (ι := Fin k × Bool) V r (by norm_num)
      have hcp : Fintype.card (Fin k × Bool) = 2 * k := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
      rw [hcp, (Finset.mem_powersetCard.mp hV).2] at h2
      have hden_pos : (0 : ℝ) < (k ! : ℝ) * 2 ^ k := by positivity
      calc (((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card : ℝ)
          ≤ (Fintype.card {f : Fin k × Bool → ↥V // Function.Surjective f} : ℝ) /
              ((k ! : ℝ) * 2 ^ k) := (le_div_iff₀ hden_pos).mpr h1
        _ ≤ (((2 * k)! : ℝ) * (Real.exp r - 1) ^ v / r ^ (2 * k)) / ((k ! : ℝ) * 2 ^ k) :=
            div_le_div_of_nonneg_right h2 hden_pos.le
        _ = ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ v / r ^ (2 * k)) := by ring
    have hterm : ∀ v ∈ Finset.Icc 2 k,
        ∑ V ∈ U.powersetCard v,
          (((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card : ℝ) ≤
        (n.choose k : ℝ) * (((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) *
          ((Real.exp r - 1) ^ k / r ^ (2 * k))) := fun v hv ↦ by
      have hvk : v ≤ k := (Finset.mem_Icc.mp hv).2
      have hcv : (n.choose v : ℝ) ≤ n.choose k := Nat.cast_le.mpr (choose_le_of_le_half hvk hkn2)
      have hpow : (Real.exp r - 1) ^ v ≤ (Real.exp r - 1) ^ k := pow_le_pow_right₀ her1 hvk
      calc ∑ V ∈ U.powersetCard v,
              (((edgeFamilies n k).filter (fun B ↦ vertexSupport B = V)).card : ℝ)
          ≤ ∑ _V ∈ U.powersetCard v,
              ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ v / r ^ (2 * k)) :=
            Finset.sum_le_sum fun V hV ↦ hfib v V hV
        _ = (n.choose v : ℝ) *
              (((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ v / r ^ (2 * k))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ _ := by gcongr
    calc ((edgeFamilies n k).card : ℝ)
        ≤ ∑ _v ∈ Finset.Icc 2 k, (n.choose k : ℝ) *
            (((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ k / r ^ (2 * k))) :=
          hfam_r.trans (Finset.sum_le_sum hterm)
      _ = ((Finset.Icc 2 k).card : ℝ) * ((n.choose k : ℝ) *
            (((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ k / r ^ (2 * k)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((n.choose k : ℝ) *
            (((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) * ((Real.exp r - 1) ^ k / r ^ (2 * k)))) := by
          gcongr; exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 k).card ≤ k)
      _ = (k : ℝ) * (n.choose k : ℝ) * ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) *
            ((Real.exp r - 1) ^ k / r ^ (2 * k)) := by ring
  let A : ℝ := ((n : ℝ) * ((n : ℝ) - 2)) ^ k
  have hA_pos : 0 < A := by positivity
  have hdesc_ge : A ≤ 2 ^ k * ((n.choose 2).descFactorial k : ℝ) := by
    have hc2_eq := two_mul_choose_two_real (by omega : 1 ≤ n)
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    have hprod : ((n : ℝ) * ((n : ℝ) - 2) / 2) ^ k ≤
        ∏ i ∈ Finset.range k, ((n.choose 2 - i : ℕ) : ℝ) := by
      have hfac : ∀ i ∈ Finset.range k,
          (n : ℝ) * ((n : ℝ) - 2) / 2 ≤ ((n.choose 2 - i : ℕ) : ℝ) := fun i hi ↦ by
        rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hk_le_c2)]
        have hi_real : (2 : ℝ) * i ≤ n := by
          exact_mod_cast (by have := Finset.mem_range.mp hi; omega : 2 * i ≤ n)
        linarith
      calc ((n : ℝ) * ((n : ℝ) - 2) / 2) ^ k
          = ∏ _i ∈ Finset.range k, ((n : ℝ) * ((n : ℝ) - 2) / 2) := by
              rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range k, ((n.choose 2 - i : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
    calc A = 2 ^ k * ((n : ℝ) * ((n : ℝ) - 2) / 2) ^ k := by
          dsimp only [A]; rw [← mul_pow]; congr 1; ring
      _ ≤ 2 ^ k * ∏ i ∈ Finset.range k, ((n.choose 2 - i : ℕ) : ℝ) := by gcongr
  have hn2_pow : ((n : ℝ) / ((n : ℝ) - 2)) ^ k ≤ Real.exp 1 ^ 2 := by
    have hle_exp : (n : ℝ) / ((n : ℝ) - 2) ≤ Real.exp (2 / ((n : ℝ) - 2)) := by
      have h1 : (n : ℝ) / ((n : ℝ) - 2) = 2 / ((n : ℝ) - 2) + 1 := by
        field_simp [hn2_pos.ne']; ring
      linarith [Real.add_one_le_exp (2 / ((n : ℝ) - 2))]
    have hexp_arg : (k : ℝ) * (2 / ((n : ℝ) - 2)) ≤ 2 := by
      have h2k : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
      have hcast : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n - 2))
      rw [Nat.cast_sub (by omega : 2 ≤ n)] at hcast
      norm_num at hcast; rw [mul_div_assoc', div_le_iff₀ hn2_pos]; linarith
    calc ((n : ℝ) / ((n : ℝ) - 2)) ^ k ≤ Real.exp (2 / ((n : ℝ) - 2)) ^ k := by gcongr
      _ = Real.exp ((k : ℝ) * (2 / ((n : ℝ) - 2))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp 1 ^ 2 := by simp
  have hfact2k : ((2 * k)! : ℝ) ≤
      Real.exp 1 * (2 * k) * ((2 * k : ℝ) / Real.exp 1) ^ (2 * k) := by
    have h := factorial_le_exp_mul (by omega : 1 ≤ 2 * k); push_cast at h; exact h
  have hA_eq : A = (n : ℝ) ^ (2 * k) / ((n : ℝ) / ((n : ℝ) - 2)) ^ k := by
    dsimp only [A]; rw [div_pow, mul_pow, two_mul, pow_add]; field_simp [hn_pos.ne', hn2_pos.ne']
  have hdiv_desc : ((2 * k)! : ℝ) / (2 ^ k * ((n.choose 2).descFactorial k : ℝ)) ≤
      (2 * Real.exp 1 ^ 3 * (k : ℝ)) * ((k : ℝ) / n) ^ (2 * k) * (4 / Real.exp 1 ^ 2) ^ k := by
    have hpow2 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    have hpowe : Real.exp 1 ^ (2 * k) = (Real.exp 1 ^ 2) ^ k := by rw [pow_mul]
    calc ((2 * k)! : ℝ) / (2 ^ k * ((n.choose 2).descFactorial k : ℝ))
        ≤ ((2 * k)! : ℝ) / A := div_le_div_of_nonneg_left (by positivity) hA_pos hdesc_ge
      _ ≤ (Real.exp 1 * (2 * k) * ((2 * k : ℝ) / Real.exp 1) ^ (2 * k)) / A := by gcongr
      _ = (Real.exp 1 * (2 * k) * ((2 * k : ℝ) / Real.exp 1) ^ (2 * k)) / (n : ℝ) ^ (2 * k) *
            ((n : ℝ) / ((n : ℝ) - 2)) ^ k := by
          rw [hA_eq, div_div_eq_mul_div, mul_div_right_comm]
      _ ≤ (Real.exp 1 * (2 * k) * ((2 * k : ℝ) / Real.exp 1) ^ (2 * k)) / (n : ℝ) ^ (2 * k) *
            Real.exp 1 ^ 2 := by gcongr
      _ = (2 * Real.exp 1 ^ 3 * (k : ℝ)) * ((k : ℝ) / n) ^ (2 * k) *
            (4 / Real.exp 1 ^ 2) ^ k := by
          rw [div_pow, mul_pow, div_pow, div_pow, hpow2, hpowe]; ring
  have hden_pos : (0 : ℝ) < (n.choose 2).choose k := Nat.cast_pos.mpr (Nat.choose_pos hk_le_c2)
  have hdesc_eq : (k ! : ℝ) * ((n.choose 2).choose k : ℝ) = ((n.choose 2).descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n.choose 2) k).symm
  have hmul_den : ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) ≤
      (k : ℝ) * (n.choose k : ℝ) *
        ((2 * Real.exp 1 ^ 3 * (k : ℝ)) * ((k : ℝ) / n) ^ (2 * k) * (4 / Real.exp 1 ^ 2) ^ k) *
        ((Real.exp r - 1) ^ k / r ^ (2 * k)) := by
    calc ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ)
        ≤ ((k : ℝ) * (n.choose k : ℝ) * ((2 * k)! : ℝ) / ((k ! : ℝ) * 2 ^ k) *
            ((Real.exp r - 1) ^ k / r ^ (2 * k))) / ((n.choose 2).choose k : ℝ) :=
          div_le_div_of_nonneg_right hfam_real hden_pos.le
      _ = (k : ℝ) * (n.choose k : ℝ) * (((2 * k)! : ℝ) /
            (2 ^ k * ((n.choose 2).descFactorial k : ℝ))) *
            ((Real.exp r - 1) ^ k / r ^ (2 * k)) := by rw [← hdesc_eq]; ring
      _ ≤ _ := by gcongr
  have hpowr : r ^ (2 * k) = (r ^ 2) ^ k := by rw [pow_mul]
  have h4 : (4 * (Real.exp r - 1) / (Real.exp 1 ^ 2 * r ^ 2)) ^ k =
      4 ^ k * (Real.exp r - 1) ^ k / ((Real.exp 1 ^ 2) ^ k * (r ^ 2) ^ k) := by
    rw [div_pow, mul_pow, mul_pow]
  have hmain_ratio :
      (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) ≤
        (n : ℝ) ^ 4 * (k : ℝ) * (2 * Real.exp 1 ^ 3 * (k : ℝ)) *
          ((n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k)) *
          (4 * (Real.exp r - 1) / (Real.exp 1 ^ 2 * r ^ 2)) ^ k := by
    calc (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ)
        = (n : ℝ) ^ 4 * (((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ 4 * ((k : ℝ) * (n.choose k : ℝ) *
            ((2 * Real.exp 1 ^ 3 * (k : ℝ)) * ((k : ℝ) / n) ^ (2 * k) *
              (4 / Real.exp 1 ^ 2) ^ k) * ((Real.exp r - 1) ^ k / r ^ (2 * k))) := by gcongr
      _ = (n : ℝ) ^ 4 * (k : ℝ) * (2 * Real.exp 1 ^ 3 * (k : ℝ)) *
            ((n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k)) *
            (4 * (Real.exp r - 1) / (Real.exp 1 ^ 2 * r ^ 2)) ^ k := by
          rw [hpowr, div_pow, div_pow, h4]; ring
  have hk_le_n : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
  have hchoose_le := choose_mul_ratio_le_one (by omega : 1 ≤ k) hkn2
  have hbase_le := exp_three_halves_bounds.2
  have her_nn : 0 ≤ Real.exp r - 1 := by linarith
  have hbase_nn : 0 ≤ 4 * (Real.exp r - 1) / (Real.exp 1 ^ 2 * r ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) her_nn) (by positivity)
  have hpow_le : (4 * (Real.exp r - 1) / (Real.exp 1 ^ 2 * r ^ 2)) ^ k ≤
      (17 / 20 : ℝ) ^ (n / 6) :=
    (pow_le_pow_left₀ hbase_nn hbase_le k).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hn6k))
  calc (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ)
      ≤ (n : ℝ) ^ 4 * (k : ℝ) * (2 * Real.exp 1 ^ 3 * (k : ℝ)) *
          ((n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k)) *
          (4 * (Real.exp r - 1) / (Real.exp 1 ^ 2 * r ^ 2)) ^ k := hmain_ratio
    _ ≤ (n : ℝ) ^ 4 * (n : ℝ) * (2 * Real.exp 1 ^ 3 * (n : ℝ)) * 1 * (17 / 20 : ℝ) ^ (n / 6) := by
        gcongr
    _ = 2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6) := by ring

private lemma typeI_intervalScanTest_le {n k : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (hkn : k ≤ n) (hn3 : 3 ≤ n) :
    (nullMeasure n P).real {x | intervalScanTest n k x = true} ≤
      (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) := by
  classical
  have hmeas_evt : MeasurableSet {x : Edge n → ℝ | intervalScanTest n k x = true} :=
    (measurable_intervalScanTest n k) (measurableSet_singleton true)
  let ind : Equiv.Perm (Edge n) → (Edge n → ℝ) → ℝ := fun π x ↦
    if intervalScanTest n k (fun e ↦ x (π e)) = true then 1 else 0
  have hind_eq : ∀ π : Equiv.Perm (Edge n),
      ind π = ({x : Edge n → ℝ | intervalScanTest n k (fun e ↦ x (π e)) = true}).indicator 1 :=
    fun π ↦ by ext x; simp [ind, Set.indicator_apply]
  have hmeas_perm : ∀ π : Equiv.Perm (Edge n), Measurable (fun (x : Edge n → ℝ) e ↦ x (π e)) :=
    fun π ↦ measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (π e)
  have hmeas_perm_evt : ∀ π : Equiv.Perm (Edge n),
      MeasurableSet {x : Edge n → ℝ | intervalScanTest n k (fun e ↦ x (π e)) = true} :=
    fun π ↦ ((measurable_intervalScanTest n k).comp (hmeas_perm π)) (measurableSet_singleton true)
  have hind_int : ∀ π : Equiv.Perm (Edge n), Integrable (ind π) (nullMeasure n P) := fun π ↦ by
    rw [hind_eq π, integrable_indicator_iff (hmeas_perm_evt π)]
    exact (integrable_const (1 : ℝ)).integrableOn
  have hpi : ∀ π : Equiv.Perm (Edge n),
      ∫ x, ind π x ∂(nullMeasure n P) =
        (nullMeasure n P).real {x | intervalScanTest n k x = true} := fun π ↦ by
    rw [hind_eq π, integral_indicator_one (hmeas_perm_evt π)]
    have hpre : {x : Edge n → ℝ | intervalScanTest n k (fun e ↦ x (π e)) = true} =
        (fun (x : Edge n → ℝ) e ↦ x (π e)) ⁻¹' {x | intervalScanTest n k x = true} := rfl
    rw [measureReal_def, hpre, ← Measure.map_apply (hmeas_perm π) hmeas_evt,
      nullMeasure_map_perm, ← measureReal_def]
  have hcard_edge : k ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    exact hkn.trans ((Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by nlinarith [Nat.mul_le_mul_left n (by omega : 2 ≤ n - 1)]))
  have hden_pos : (0 : ℝ) < (n.choose 2).choose k := Nat.cast_pos.mpr (Nat.choose_pos hcard_edge)
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Edge n)) := by
    rw [Fintype.card_perm]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpt : ∀ x : Edge n → ℝ,
      ((Fintype.card (Equiv.Perm (Edge n)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Edge n), ind π x) ≤
      (n : ℝ) ^ 4 * ((edgeFamilies n k).card : ℝ) / ((n.choose 2).choose k : ℝ) := fun x ↦ by
    have hsum_card : ∑ π : Equiv.Perm (Edge n), ind π x =
        ((Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
          intervalScanTest n k (fun e ↦ x (π e)) = true)).card : ℝ) := by
      simp only [ind, Finset.sum_boole]
    have hle_real : ((Finset.univ.filter (fun π : Equiv.Perm (Edge n) ↦
          intervalScanTest n k (fun e ↦ x (π e)) = true)).card : ℝ) *
          ((n.choose 2).choose k : ℝ) ≤
        ((n.choose 2 : ℝ) ^ 2) * ((edgeFamilies n k).card : ℝ) *
          (Fintype.card (Equiv.Perm (Edge n)) : ℝ) := by
      exact_mod_cast card_perm_intervalScanTest_le hkn hn3 x
    have hc2_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (show n.choose 2 ≤ n ^ 2 by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans
          (by nlinarith [Nat.sub_le n 1, show n ^ 2 = n * n by ring]))
    have hc2_sq : (n.choose 2 : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hc2_le 2).trans_eq (by ring)
    rw [hsum_card, mul_comm _ (((Finset.univ.filter _).card : ℝ)), ← div_eq_mul_inv,
      div_le_div_iff₀ hperm_pos hden_pos]
    exact hle_real.trans (by gcongr)
  have hsum_int : Integrable
      (fun x ↦ (Fintype.card (Equiv.Perm (Edge n)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Edge n), ind π x) (nullMeasure n P) :=
    (integrable_finsetSum _ fun π _ ↦ hind_int π).const_mul _
  have hint_eq : ∫ x, (Fintype.card (Equiv.Perm (Edge n)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Edge n), ind π x ∂(nullMeasure n P) =
      (nullMeasure n P).real {x | intervalScanTest n k x = true} := by
    rw [integral_const_mul, integral_finsetSum _ fun π _ ↦ hind_int π]
    simp_rw [hpi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hperm_pos.ne', one_mul]
  rw [← hint_eq]
  exact (integral_mono hsum_int (integrable_const _) hpt).trans_eq (by
    simp [integral_const, probReal_univ])

private lemma tendsto_pow_mul_const_pow_zero (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ m * r ^ n) atTop (nhds 0) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega), mul_zero]
  · let δ : ℝ := 1 / r - 1
    have hδ : 0 < δ := by have : 1 < 1 / r := (one_lt_div hr_pos).mpr hr1; linarith
    have hinv_r : 1 / r = 1 + δ := by dsimp only [δ]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := ((m + 1)! : ℝ) / (δ / 2) ^ (m + 1))).div_atTop
        tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (2 * (m + 1))] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hmn : m + 1 ≤ n := by omega
    have hdesc : ((n : ℝ) / 2) ^ (m + 1) ≤ (n.descFactorial (m + 1) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]; push_cast
      have hfac : ∀ i ∈ Finset.range (m + 1), (n : ℝ) / 2 ≤ ((n - i : ℕ) : ℝ) := fun i hi ↦ by
        rw [Nat.cast_sub ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (by omega))]
        have : (2 : ℝ) * i ≤ n := by
          exact_mod_cast (by have := Finset.mem_range.mp hi; omega : 2 * i ≤ n)
        linarith
      calc ((n : ℝ) / 2) ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), ((n : ℝ) / 2) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (m + 1), ((n - i : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
    have hchoose_ge : ((n : ℝ) / 2) ^ (m + 1) / ((m + 1)! : ℝ) ≤ (n.choose (m + 1) : ℝ) := by
      have hspec_r : ((m + 1)! : ℝ) * (n.choose (m + 1) : ℝ) = (n.descFactorial (m + 1) : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n (m + 1)).symm
      rw [div_le_iff₀ (by positivity), mul_comm]; exact hdesc.trans_eq hspec_r.symm
    have hadd : (n.choose (m + 1) : ℝ) * δ ^ (m + 1) ≤ (1 + δ) ^ n := by
      rw [add_comm 1 δ, add_pow]
      have hterm : (n.choose (m + 1) : ℝ) * δ ^ (m + 1) =
          δ ^ (m + 1) * (1 : ℝ) ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ) := by ring
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ by positivity :
        ∀ j ∈ Finset.range (n + 1), 0 ≤ δ ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
    have hpow_ge : ((n : ℝ) / 2) ^ (m + 1) / ((m + 1)! : ℝ) * δ ^ (m + 1) ≤ (1 + δ) ^ n :=
      (mul_le_mul_of_nonneg_right hchoose_ge (by positivity)).trans hadd
    have hpow_r : r ^ n = ((1 + δ) ^ n)⁻¹ := by rw [← hinv_r, one_div, inv_pow, inv_inv]
    calc (n : ℝ) ^ m * r ^ n = (n : ℝ) ^ m * ((1 + δ) ^ n)⁻¹ := by rw [hpow_r]
      _ ≤ (n : ℝ) ^ m * (((n : ℝ) / 2) ^ (m + 1) / ((m + 1)! : ℝ) * δ ^ (m + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_ge) (by positivity)
      _ = ((m + 1)! : ℝ) / (δ / 2) ^ (m + 1) / (n : ℝ) := by
          rw [div_pow, div_pow, pow_succ (n : ℝ) m]; field_simp [hn_pos.ne', hδ.ne']

/-- Unconditional distribution-free Type I error decay: for every probability measure `P` on `ℝ`
and every sequence `k n → ∞` with `k n ≤ n / 2` eventually, the Type I error probability of
`intervalScanTest` under `nullMeasure n P` converges to `0`. -/
theorem tendsto_typeI_intervalScanTest (P : Measure ℝ) [IsProbabilityMeasure P]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hkn : ∀ᶠ n in atTop, k n ≤ n / 2) :
    Tendsto (fun n ↦ (nullMeasure n P).real {x | intervalScanTest n (k n) x = true})
      atTop (nhds 0) := by
  let bound : ℕ → ℝ := fun n ↦
    Real.exp 1 ^ 10 / n + (k n : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (k n) +
      2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6)
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp 1 ^ 10 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n ↦ (k n : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (k n)) atTop (nhds 0) :=
    (tendsto_pow_mul_const_pow_zero 8 (by norm_num) (by norm_num)).comp hk
  have h3 : Tendsto (fun n : ℕ ↦ 2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6))
      atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 6) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦
        ⟨6 * B, fun n hn ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)⟩
    have hbase :=
      (tendsto_pow_mul_const_pow_zero 6 (r := (17 / 20 : ℝ)) (by norm_num) (by norm_num)).comp hdiv
    have hscaled : Tendsto (fun n : ℕ ↦ (2 * Real.exp 1 ^ 3 * 12 ^ 6) *
        (((n / 6 : ℕ) : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6))) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using hbase.const_mul (2 * Real.exp 1 ^ 3 * 12 ^ 6)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 6] with n hn6
    have hn_le : (n : ℝ) ≤ 12 * ((n / 6 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 12 * (n / 6))
    have hn6_pow : (n : ℝ) ^ 6 ≤ 12 ^ 6 * ((n / 6 : ℕ) : ℝ) ^ 6 :=
      (pow_le_pow_left₀ (by positivity) hn_le 6).trans_eq (by ring)
    calc 2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6)
        ≤ 2 * Real.exp 1 ^ 3 * (12 ^ 6 * ((n / 6 : ℕ) : ℝ) ^ 6) * (17 / 20 : ℝ) ^ (n / 6) := by
          gcongr
      _ = (2 * Real.exp 1 ^ 3 * 12 ^ 6) *
            (((n / 6 : ℕ) : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6)) := by ring
  have hbound_tend : Tendsto bound atTop (nhds 0) := by
    simpa only [bound, add_zero] using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 60, hkn, hk.eventually_ge_atTop 10] with n hn60 hkn2 hk10
  have hle_perm := typeI_intervalScanTest_le P (hkn2.trans (Nat.div_le_self n 2)) (by omega)
  by_cases hkn6 : k n ≤ n / 6
  · have hcase1 := typeI_bound_case1 hk10 hkn6
    dsimp only [bound]
    linarith [hle_perm, hcase1, (by positivity :
      0 ≤ 2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 6 * (17 / 20 : ℝ) ^ (n / 6))]
  · have hcase2 := typeI_bound_case2 (by omega) (Nat.lt_of_not_ge hkn6) hkn2
    dsimp only [bound]
    linarith [hle_perm, hcase2, (by positivity : 0 ≤ Real.exp 1 ^ 10 / n),
      (by positivity : 0 ≤ (k n : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (k n))]

end TypeICounting

/-! ### Type II Error, Total Risk Convergence, and Optimal-Test Comparison -/

section TypeIIAndMain

private lemma plantedMeasureGiven_typeII_intervalScanTest_le {n k : ℕ}
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hk4 : 4 ≤ k) {I : Set ℝ} (hI_ord : I.OrdConnected) (hPI : P I = 0)
    (hQI_le : 4 ≤ ((k : ℝ) - 1) * Q.real I) (S : Finset (Fin n)) (hS : S ∈ cliqueSubsets n k) :
    (plantedMeasureGiven P Q S).real {x | intervalScanTest n k x = false} ≤
      Real.exp (-((Q.real I) ^ 2 / 2) * (k.choose 2 : ℝ)) := by
  classical
  let μS := plantedMeasureGiven P Q S
  have hI_meas : MeasurableSet I := hI_ord.measurableSet
  have houtside_null : μS (⋃ e ∈ (cliqueEdges S)ᶜ, {x : Edge n → ℝ | x e ∈ I}) = 0 := by
    rw [show (⋃ e ∈ (cliqueEdges S)ᶜ, {x : Edge n → ℝ | x e ∈ I}) =
        ⋃ e : {e : Edge n // e ∈ (cliqueEdges S)ᶜ}, {x | x e.1 ∈ I} from by ext x; simp]
    refine measure_iUnion_null fun ⟨e, he⟩ ↦ ?_
    have he' : e ∉ cliqueEdges S := Finset.mem_compl.mp he
    rw [show {x : Edge n → ℝ | x e ∈ I} = (fun x ↦ x e) ⁻¹' I from rfl,
      ← Measure.map_apply (measurable_pi_apply e) hI_meas,
      (hasLaw_eval_plantedMeasureGiven_of_notMem P Q he').map_eq]
    exact hPI
  have hsub : {x : Edge n → ℝ | intervalScanTest n k x = false} ⊆
      {x : Edge n → ℝ | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} ∪
        (⋃ e ∈ (cliqueEdges S)ᶜ, {x : Edge n → ℝ | x e ∈ I}) := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    by_cases hout : ∃ e ∈ (cliqueEdges S)ᶜ, x e ∈ I
    · exact Or.inr hout
    · left
      push Not at hout
      by_contra hge
      have htrue := (intervalScanTest_eq_true_iff (by omega : 1 ≤ k) x).mpr
        ⟨S, hS, I, hI_ord, not_lt.mp hge, fun e he ↦ hout e (Finset.mem_compl.mpr he)⟩
      rw [Set.mem_ofPred_eq] at hx; rw [hx] at htrue; exact absurd htrue (by decide)
  have hle_count : μS.real {x | intervalScanTest n k x = false} ≤
      μS.real {x | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top μS _) ?_
    calc μS {x | intervalScanTest n k x = false}
        ≤ μS ({x | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} ∪
            ⋃ e ∈ (cliqueEdges S)ᶜ, {x | x e ∈ I}) := measure_mono hsub
      _ ≤ μS {x | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} +
            μS (⋃ e ∈ (cliqueEdges S)ᶜ, {x | x e ∈ I}) := measure_union_le _ _
      _ = μS {x | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} := by
          rw [houtside_null, add_zero]
  let q₀ := Q.real I
  let fI : ℝ → ℝ := I.indicator 1
  have hfI_meas : Measurable fI := measurable_const.indicator hI_meas
  let g : ℝ → ℝ := fun t ↦ q₀ - fI t
  have hg_indep : iIndepFun (fun e x ↦ g (x e)) μS :=
    (iIndepFun_eval_plantedMeasureGiven P Q S).comp (fun _ ↦ g) fun _ ↦
      measurable_const.sub hfI_meas
  let c₀ : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hc₀_val : (c₀ : ℝ) = 1 / 4 := by dsimp [c₀]; norm_num
  have hsubG : ∀ e ∈ cliqueEdges S, HasSubgaussianMGF (fun x ↦ g (x e)) c₀ μS := by
    intro e he
    have heval_meas : Measurable (fun x : Edge n → ℝ ↦ fI (x e)) :=
      hfI_meas.comp (measurable_pi_apply e)
    have hmean : μS[fun x ↦ fI (x e)] = q₀ := by
      change ∫ x, fI ((fun y ↦ y e) x) ∂μS = q₀
      rw [← integral_map (measurable_pi_apply e).aemeasurable hfI_meas.aestronglyMeasurable,
        (hasLaw_eval_plantedMeasureGiven_of_mem P Q he).map_eq, integral_indicator_one hI_meas]
    have hbd : ∀ᵐ x ∂μS, fI (x e) ∈ Set.Icc (0 : ℝ) 1 := Eventually.of_forall fun x ↦ by
      dsimp only [fI]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hpos : HasSubgaussianMGF (fun x ↦ fI (x e) - q₀) c₀ μS := by
      simpa only [hmean] using hasSubgaussianMGF_of_mem_Icc heval_meas.aemeasurable hbd
    have hneg : (fun x : Edge n → ℝ ↦ g (x e)) = -(fun x : Edge n → ℝ ↦ fI (x e) - q₀) := by
      ext x; dsimp [g]; ring
    rw [hneg]; exact hpos.neg
  let m := k.choose 2
  have hm_card : (cliqueEdges S).card = m := by rw [card_cliqueEdges, mem_cliqueSubsets.mp hS]
  have hm_eq := two_mul_choose_two_real (by omega : 1 ≤ k)
  have hk_half : (k : ℝ) ≤ (m : ℝ) * q₀ / 2 := by
    have h1 : 4 * (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) * q₀ := by
      nlinarith [hQI_le, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2m : (k : ℝ) * ((k : ℝ) - 1) * q₀ = 2 * (m : ℝ) * q₀ := by dsimp only [m]; rw [← hm_eq]
    linarith
  let ε : ℝ := (m : ℝ) * q₀ - (k : ℝ)
  have hε_nn : 0 ≤ ε := by
    dsimp only [ε]; linarith [mul_nonneg (Nat.cast_nonneg m) (measureReal_nonneg : 0 ≤ q₀)]
  have hε_ge : (m : ℝ) * q₀ / 2 ≤ ε := by dsimp only [ε]; linarith
  have hcount_sub : {x : Edge n → ℝ | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} ⊆
      {x : Edge n → ℝ | ε ≤ ∑ e ∈ cliqueEdges S, g (x e)} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hlt_real : (((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card : ℝ) ≤ k :=
      (Nat.cast_lt.mpr hx).le
    have hsum_ind : ∑ e ∈ cliqueEdges S, fI (x e) =
        (((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card : ℝ) := by
      have hite : ∀ e : Edge n, fI (x e) = if x e ∈ I then (1 : ℝ) else 0 := fun e ↦ by
        simp [fI, Set.indicator_apply]
      simp_rw [hite, Finset.sum_boole]
    have hsum_g : ∑ e ∈ cliqueEdges S, g (x e) =
        (m : ℝ) * q₀ - ∑ e ∈ cliqueEdges S, fI (x e) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, hm_card, nsmul_eq_mul]
    rw [hsum_g, hsum_ind]; dsimp only [ε]; linarith
  have hsum_c : (2 : ℝ) * ∑ _e ∈ cliqueEdges S, (c₀ : ℝ) = (m : ℝ) / 2 := by
    rw [Finset.sum_const, hm_card, nsmul_eq_mul, hc₀_val]; ring
  have hexp_le : -ε ^ 2 / (2 * ∑ _e ∈ cliqueEdges S, (c₀ : ℝ)) ≤ -(q₀ ^ 2 / 2) * (m : ℝ) := by
    rw [hsum_c]
    have h1m : 1 ≤ m := by
      dsimp only [m]; rw [Nat.choose_two_right]
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr
        (Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 2 ≤ k - 1))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr h1m
    have hε2 : ((m : ℝ) * q₀ / 2) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg m)
        (measureReal_nonneg : 0 ≤ q₀)) (by norm_num)) hε_ge 2
    rw [div_le_iff₀ (by positivity)]
    have : -(q₀ ^ 2 / 2) * (m : ℝ) * ((m : ℝ) / 2) = -(((m : ℝ) * q₀ / 2) ^ 2) := by ring
    linarith
  calc μS.real {x | intervalScanTest n k x = false}
      ≤ μS.real {x | ((cliqueEdges S).filter (fun e ↦ x e ∈ I)).card < k} := hle_count
    _ ≤ μS.real {x | ε ≤ ∑ e ∈ cliqueEdges S, g (x e)} := measureReal_mono hcount_sub
    _ ≤ Real.exp (-ε ^ 2 / (2 * ∑ _e ∈ cliqueEdges S, (c₀ : ℝ))) := by
        simpa only [NNReal.coe_sum] using
          HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hg_indep hsubG hε_nn
    _ ≤ Real.exp (-(q₀ ^ 2 / 2) * (m : ℝ)) := Real.exp_le_exp.mpr hexp_le

/-- Constructive risk convergence theorem for unknown distributions: if there exists an
order-connected set (interval) `I` with `P I = 0` and `0 < Q.real I`, and `k n → ∞` with
`k n ≤ n / 2` eventually, then the total risk of `intervalScanTest n (k n)` converges to `0`. -/
theorem tendsto_testRisk_intervalScanTest {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hI : ∃ I : Set ℝ, I.OrdConnected ∧ P I = 0 ∧ 0 < Q.real I)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hkn : ∀ᶠ n in atTop, k n ≤ n / 2) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (intervalScanTest n (k n))) atTop (nhds 0) := by
  rcases hI with ⟨I, hI_ord, hPI, hQI_pos⟩
  let q₀ := Q.real I
  have htypeI := tendsto_typeI_intervalScanTest P hk hkn
  have hchoose_tend : Tendsto (fun n ↦ (k n).choose 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk (max B 3)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hkn' := hN n hn
    have hk3 : 3 ≤ k n := (le_max_right B 3).trans hkn'
    have hchoose_ge : k n ≤ (k n).choose 2 := by
      rw [Nat.choose_two_right]
      exact (show k n ≤ k n * 2 / 2 by omega).trans
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega : 2 ≤ k n - 1)))
    exact ((le_max_left B 3).trans hkn').trans hchoose_ge
  have hexp_tend : Tendsto (fun n ↦ Real.exp (-(q₀ ^ 2 / 2) * ((k n).choose 2 : ℝ)))
      atTop (nhds 0) := by
    have hpos : 0 < q₀ ^ 2 / 2 := div_pos (sq_pos_of_pos hQI_pos) (by norm_num)
    simpa only [Function.comp_def, ← neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
        ((tendsto_natCast_atTop_atTop.comp hchoose_tend).const_mul_atTop hpos))
  have htypeII : Tendsto (fun n ↦ (altMeasure n (k n) P Q).real
      {x | intervalScanTest n (k n) x = false}) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / q₀ + 1)
    filter_upwards [hkn, hk.eventually_ge_atTop (max K₀ 4)] with n hkn2 hk_ge
    have hk4 : 4 ≤ k n := (le_max_right K₀ 4).trans hk_ge
    have hK₀_le : 4 / q₀ + 1 < (k n : ℝ) :=
      lt_of_lt_of_le hK₀ (Nat.cast_le.mpr ((le_max_left K₀ 4).trans hk_ge))
    have hQI_le : 4 ≤ ((k n : ℝ) - 1) * q₀ := ((div_lt_iff₀ hQI_pos).mp (by linarith)).le
    have hk_le_n : k n ≤ n := hkn2.trans (Nat.div_le_self n 2)
    rw [altMeasure_real_apply n (k n) P Q]
    calc (n.choose (k n) : ℝ)⁻¹ * ∑ S ∈ cliqueSubsets n (k n),
            (plantedMeasureGiven P Q S).real {x | intervalScanTest n (k n) x = false}
        ≤ (n.choose (k n) : ℝ)⁻¹ * ∑ _S ∈ cliqueSubsets n (k n),
            Real.exp (-(q₀ ^ 2 / 2) * ((k n).choose 2 : ℝ)) := by
          gcongr with S hS
          exact plantedMeasureGiven_typeII_intervalScanTest_le hk4 hI_ord hPI hQI_le S hS
      _ = Real.exp (-(q₀ ^ 2 / 2) * ((k n).choose 2 : ℝ)) := by
          rw [Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le_n).ne'), one_mul]
  simpa [testRisk_def] using htypeI.add htypeII

/-- For all `n` and `k`, the risk of the likelihood-ratio test `optimalTest` is at most the risk
of `intervalScanTest`. -/
theorem testRisk_optimalTest_le_intervalScanTest (n k : ℕ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
        (optimalTest (nullMeasure n P) (altMeasure n k P Q)) ≤
      testRisk (nullMeasure n P) (altMeasure n k P Q) (intervalScanTest n k) := by
  by_cases hk : k ≤ n
  · have : IsProbabilityMeasure (altMeasure n k P Q) := isProbabilityMeasure_altMeasure hk P Q
    exact testRisk_optimalTest_le (nullMeasure n P) (altMeasure n k P Q)
      (measurable_intervalScanTest n k)
  · have halt0 : altMeasure n k P Q = 0 := by
      have hcard : (cliqueSubsets n k).card = 0 := by
        rw [card_cliqueSubsets, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
      rw [altMeasure_def, Finset.card_eq_zero.mp hcard]; simp
    have hae_false : ∀ᵐ x ∂(nullMeasure n P),
        optimalTest (nullMeasure n P) (altMeasure n k P Q) x = false := by
      filter_upwards [(nullMeasure n P).rnDeriv_self,
        Measure.rnDeriv_zero (nullMeasure n P)] with x hx1 hx0
      rw [optimalTest_eq_false_iff, halt0, add_zero, hx0, hx1]; exact zero_le_one
    have hzero : (nullMeasure n P)
        {x | optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_false)
      change optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true at hx
      change ¬ optimalTest (nullMeasure n P) (altMeasure n k P Q) x = false
      rw [hx]; decide
    have hopt0 : testRisk (nullMeasure n P) (altMeasure n k P Q)
        (optimalTest (nullMeasure n P) (altMeasure n k P Q)) = 0 := by
      rw [testRisk_def, measureReal_def, hzero, ENNReal.toReal_zero]
      simp [halt0, measureReal_def]
    rw [hopt0]; exact testRisk_nonneg _ _ _

/-- Constructive corollary for `optimalTest`: under the separating-interval hypothesis
`∃ I : Set ℝ, I.OrdConnected ∧ P I = 0 ∧ 0 < Q.real I`, `k n → ∞`, and `k n ≤ n / 2` eventually,
the optimal risk converges to `0` by domination by `intervalScanTest`. -/
theorem tendsto_testRisk_optimalTest_of_exists_ordConnected {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hI : ∃ I : Set ℝ, I.OrdConnected ∧ P I = 0 ∧ 0 < Q.real I)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hkn : ∀ᶠ n in atTop, k n ≤ n / 2) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_testRisk_intervalScanTest hI hk hkn)
    (Eventually.of_forall fun _ ↦ testRisk_nonneg _ _ _)
    (Eventually.of_forall fun n ↦ testRisk_optimalTest_le_intervalScanTest n (k n) P Q)

end TypeIIAndMain

end Papers.arxiv_2506_21543
