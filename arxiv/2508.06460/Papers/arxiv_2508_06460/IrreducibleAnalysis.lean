module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, Supratim Shit, "A Simple PTAS
   for Weighted $k$-means and Sensor Coverage", arXiv:2508.06460,
   https://arxiv.org/abs/2508.06460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06460.Defs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irreducible Cluster Analysis and Source Claim Refutations

This module formalizes the Section 3.1 analysis of Akash Pareek and Supratim Shit,
*"A Simple PTAS for Weighted $k$-means and Sensor Coverage"* (`arXiv:2508.06460`), together with
machine-checked refutations of the claims in Section 3.1 that fail under all standing and local
hypotheses of the paper:

* **Lemma 3** (`lem:distanceoptimalcenter`, `main.tex:857-859`): `lemma_distanceOptimalCenter`
  proves `‖c_i - c_j‖² ≥ ε (r_i + r_j)` for distinct optimal clusters under `(k, ε)`-irreducibility.
* **Lemma 4** (`lem:cost`, `main.tex:888-895`, Appendix A `main.tex:1245-1258`):
  * `lemma_cost_universal`: proves the sharp universal lower bound `19 ε / (20 (1 + ε))` for all
    `ε ≥ 0`.
  * `lemma_cost_repaired`: proves the paper's bound `≥ ε / 2` under the sharp condition
    `0 ≤ ε ≤ 9 / 10`.
  * `counterexample_lemma_cost`: refutes `≥ ε / 2` at `ε = 99 / 100 ∈ (0, 1)` on a 4-point
    instance in `ℝ¹` with weights `≥ 1`.
* **Corollary 1** (`cor:atleastpr1`, `main.tex:901-907`): `corollary_atLeastPr1` and
  `exists_uncovered_cluster_ge_eps_div_two_k`.
* **Observation 1** (`obs:atleastpr2`, `main.tex:912-914`) — **Refuted**:
  `refutation_obs_atLeastPr2` disproves the claimed lower bound `≥ 1 / W_l` on weighted
  $D^2$-sampling probability for every `ε ∈ (0, 1)` on a 3-point instance in `ℝ¹` with `w_p ≥ 1`.
* **Lemma 6** (`lem:main`, `main.tex:949-953`) and **Algorithm 1** (`alg:PTASkmeans`,
  `main.tex:768-786`) — **Refuted**: `refutation_lemma_main` and
  `refutation_algorithm1_weighted_centroid` show that weighted centroids of size-`M` samples fail
  with probability `1` (success probability `0 < 3/4`) on a `(2, ε)`-irreducible family in `ℝ¹`
  with weights `≥ 1`, for every `ε ∈ (0, 1)` and every `M ≥ 1`.
* **Standing-hypothesis non-vacuity**: `standingHypotheses_nonvacuous` witnesses joint
  satisfiability of all standing and local Section 3.1 hypotheses on a non-degenerate instance.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_06460

open scoped BigOperators

section IrreducibleLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3** (`lem:distanceoptimalcenter`, `main.tex:857-859`): under `(k, ε)`-irreducibility,
any two distinct positive-weight optimal clusters satisfy `‖c_i - c_j‖² ≥ ε (r_i + r_j)`. -/
theorem lemma_distanceOptimalCenter {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    (hirr : IsWeightedIrreducible P w k ε) (oc : OptimalClustering P w k)
    {i j : Fin k} (hij : i ≠ j) (hWi : 0 < oc.weight i) (hWj : 0 < oc.weight j) :
    ε * (oc.avgCost i + oc.avgCost j) ≤ ‖oc.centroid i - oc.centroid j‖ ^ 2 := by
  wlog hW : oc.weight j ≤ oc.weight i generalizing i j
  · have hswap := this hij.symm hWj hWi (le_of_not_ge hW)
    rw [add_comm, norm_sub_rev]
    exact hswap
  have hk : 2 ≤ k := hirr.two_le
  have hsub1 : NeZero (k - 1) := ⟨by omega⟩
  have hbound' : (1 + ε) * optWeightedCost P w k ≤ optWeightedCost P w (k - 1) := hirr.cost_le
  by_contra hlt
  push Not at hlt
  let e : Fin (k - 1) → Fin k := fun idx ↦
    if _ : idx.1 < j.1 then ⟨idx.1, by omega⟩ else ⟨idx.1 + 1, by omega⟩
  let C' : Fin (k - 1) → E := fun idx ↦ oc.centroid (e idx)
  have hcover : ∀ l : Fin k, l ≠ j → ∃ idx : Fin (k - 1), e idx = l := fun l hlj ↦ by
    by_cases hl : l.1 < j.1
    · refine ⟨⟨l.1, by omega⟩, ?_⟩
      ext
      simp only [e, hl, ↓reduceDIte]
    · have hgt : j.1 < l.1 := lt_of_le_of_ne (not_lt.mp hl) (fun h ↦ hlj (Fin.ext h.symm))
      refine ⟨⟨l.1 - 1, by omega⟩, ?_⟩
      ext
      have hnot : ¬ (l.1 - 1 < j.1) := by omega
      simp only [e, hnot, ↓reduceDIte]
      omega
  obtain ⟨i', hi'⟩ := hcover i hij
  have hWj_ne : weightedWeight (oc.cluster j) w ≠ 0 := by
    rw [← oc.weight_eq j]
    exact hWj.ne'
  have hterm_j :
      weightedCost (oc.cluster j) w C' ≤
        weightedCostOne (oc.cluster j) w (oc.centroid j) +
          oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2 := by
    calc
      weightedCost (oc.cluster j) w C'
          ≤ weightedCostOne (oc.cluster j) w (C' i') :=
            weightedCost_le_weightedCostOne
              (fun p hp ↦ hw p (oc.cluster_subset j hp)) C' i'
      _ = weightedCostOne (oc.cluster j) w (oc.centroid i) := by simp [C', hi']
      _ = weightedCostOne (oc.cluster j) w (oc.centroid j) +
            oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2 := by
            rw [oc.centroid_eq j, oc.weight_eq j]
            exact weightedCostOne_eq_centroid_add (oc.centroid i) hWj_ne
  have hterm_ne : ∀ l : Fin k, l ≠ j →
      weightedCost (oc.cluster l) w C' ≤ weightedCostOne (oc.cluster l) w (oc.centroid l) := by
    intro l hlj
    obtain ⟨idx, hidx⟩ := hcover l hlj
    calc
      weightedCost (oc.cluster l) w C'
          ≤ weightedCostOne (oc.cluster l) w (C' idx) :=
            weightedCost_le_weightedCostOne
              (fun p hp ↦ hw p (oc.cluster_subset l hp)) C' idx
      _ = weightedCostOne (oc.cluster l) w (oc.centroid l) := by simp [C', hidx]
  have htotal :
      weightedCost P w C' ≤
        optWeightedCost P w k + oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2 := by
    rw [← oc.sum_weightedCost_eq, ← oc.sum_weightedCostOne_centroid]
    let f : Fin k → ℝ := fun l ↦ weightedCostOne (oc.cluster l) w (oc.centroid l)
    calc
      ∑ l : Fin k, weightedCost (oc.cluster l) w C'
          = weightedCost (oc.cluster j) w C' +
              ∑ l ∈ Finset.univ.erase j, weightedCost (oc.cluster l) w C' :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
      _ ≤ (f j + oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2) +
              ∑ l ∈ Finset.univ.erase j, f l := by
            refine add_le_add hterm_j (Finset.sum_le_sum fun l hl ↦ ?_)
            exact hterm_ne l (Finset.ne_of_mem_erase hl)
      _ = (f j + ∑ l ∈ Finset.univ.erase j, f l) +
            oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2 := by ring
      _ = (∑ l : Fin k, f l) + oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2 := by
            rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
  have hsum_ij :
      weightedCostOne (oc.cluster i) w (oc.centroid i) +
        weightedCostOne (oc.cluster j) w (oc.centroid j) ≤ optWeightedCost P w k := by
    rw [← oc.sum_weightedCostOne_centroid]
    have hpair : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun l _ _ ↦
      weightedCostOne_nonneg (fun p hp ↦ hw p (oc.cluster_subset l hp)) (oc.centroid l)
    rwa [Finset.sum_pair hij] at hle
  have havg_i_nn : 0 ≤ oc.avgCost i := oc.avgCost_nonneg hw i
  have hstrict : weightedCost P w C' < (1 + ε) * optWeightedCost P w k := by
    calc
      weightedCost P w C'
          ≤ optWeightedCost P w k + oc.weight j * ‖oc.centroid i - oc.centroid j‖ ^ 2 := htotal
      _ < optWeightedCost P w k + oc.weight j * (ε * (oc.avgCost i + oc.avgCost j)) := by
            gcongr
      _ = optWeightedCost P w k + ε * (oc.weight j * oc.avgCost i + oc.weight j * oc.avgCost j) :=
            by ring
      _ ≤ optWeightedCost P w k +
            ε * (oc.weight i * oc.avgCost i + oc.weight j * oc.avgCost j) := by
            gcongr
      _ = optWeightedCost P w k +
            ε * (weightedCostOne (oc.cluster i) w (oc.centroid i) +
              weightedCostOne (oc.cluster j) w (oc.centroid j)) := by
            rw [oc.weight_mul_avgCost hWi.ne', oc.weight_mul_avgCost hWj.ne']
      _ ≤ optWeightedCost P w k + ε * optWeightedCost P w k := by gcongr
      _ = (1 + ε) * optWeightedCost P w k := by ring
  have hopt_le : optWeightedCost P w (k - 1) ≤ weightedCost P w C' := optWeightedCost_le hw C'
  linarith

/-- Universal sharp form of **Lemma 4** (`lem:cost`, `main.tex:888-895`, Appendix A
`main.tex:1245-1258`): for every `ε ≥ 0`, under `(k, ε)`-irreducibility and the iteration
invariant on `M'`, the uncovered clusters account for at least `19 ε / (20 (1 + ε))` of the
current clustering cost. -/
theorem lemma_cost_universal {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    (hirr : IsWeightedIrreducible P w k ε) (oc : OptimalClustering P w k)
    {m : ℕ} [NeZero m] (hm : m ≤ k - 1) (C : Fin m → E) (hpos : 0 < weightedCost P w C)
    (M' : Finset (Fin k))
    (hinv : ∀ l ∈ M', weightedCost (oc.cluster l) w C ≤
      (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l)) :
    19 * ε / (20 * (1 + ε)) ≤
      (∑ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C) / weightedCost P w C := by
  have hk : 2 ≤ k := hirr.two_le
  have hsub1 : NeZero (k - 1) := ⟨by omega⟩
  have hbound' : (1 + ε) * optWeightedCost P w k ≤ optWeightedCost P w (k - 1) := hirr.cost_le
  set A := ∑ l ∈ M', weightedCost (oc.cluster l) w C
  set B := ∑ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C
  have hAB : A + B = weightedCost P w C := by
    rw [← oc.sum_weightedCost_eq]
    exact Finset.sum_add_sum_compl M' (fun l ↦ weightedCost (oc.cluster l) w C)
  have hA_le : A ≤ (1 + ε / 20) * optWeightedCost P w k := by
    calc
      A ≤ ∑ l ∈ M', (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l) :=
            Finset.sum_le_sum hinv
      _ = (1 + ε / 20) * ∑ l ∈ M', weightedCostOne (oc.cluster l) w (oc.centroid l) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + ε / 20) * ∑ l : Fin k, weightedCostOne (oc.cluster l) w (oc.centroid l) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M') fun l _ _ ↦
              weightedCostOne_nonneg (fun p hp ↦ hw p (oc.cluster_subset l hp)) (oc.centroid l)
      _ = (1 + ε / 20) * optWeightedCost P w k := by rw [oc.sum_weightedCostOne_centroid]
  have hAB_ge : (1 + ε) * optWeightedCost P w k ≤ A + B := by
    rw [hAB]
    exact hbound'.trans ((optWeightedCost_anti hw hm).trans (optWeightedCost_le hw C))
  have h1eps_pos : 0 < 1 + ε := by linarith
  have hcross : (1 + ε) * A ≤ (1 + ε / 20) * (A + B) := by nlinarith
  have hB_ge : (19 * ε / 20) * (A + B) ≤ (1 + ε) * B := by nlinarith
  rw [div_le_div_iff₀ (by positivity) hpos, ← hAB]
  linarith

/-- Repaired **Lemma 4** (`lem:cost`, `main.tex:888-895`): for `0 ≤ ε ≤ 9 / 10` (the sharp range
where `(1 + ε / 20) / (1 - ε / 2) ≤ 1 + ε`), the uncovered clusters contribute at least an
`ε / 2` fraction of the total clustering cost. -/
theorem lemma_cost_repaired {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] {ε : ℝ} (hε0 : 0 ≤ ε) (hε9 : ε ≤ 9 / 10)
    (hirr : IsWeightedIrreducible P w k ε) (oc : OptimalClustering P w k)
    {m : ℕ} [NeZero m] (hm : m ≤ k - 1) (C : Fin m → E) (hpos : 0 < weightedCost P w C)
    (M' : Finset (Fin k))
    (hinv : ∀ l ∈ M', weightedCost (oc.cluster l) w C ≤
      (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l)) :
    ε / 2 ≤ (∑ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C) / weightedCost P w C := by
  have huniv := lemma_cost_universal hw hε0 hirr oc hm C hpos M' hinv
  have hcmp : ε / 2 ≤ 19 * ε / (20 * (1 + ε)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  exact hcmp.trans huniv

/-- **Corollary 1** (`cor:atleastpr1`, `main.tex:901-907`): if `mᵢ` maximizes `Δ^w(O_l, C)` among
uncovered clusters `l ∈ M'ᶜ` (with `0 ≤ ε ≤ 9 / 10`), then
`Δ^w(O_{mᵢ}, C) / Δ^w(P, C) ≥ ε / (2 k)`. -/
theorem corollary_atLeastPr1 {P : Finset E} {w : E → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {k : ℕ} [NeZero k] {ε : ℝ} (hε0 : 0 ≤ ε) (hε9 : ε ≤ 9 / 10)
    (hirr : IsWeightedIrreducible P w k ε) (oc : OptimalClustering P w k)
    {m : ℕ} [NeZero m] (hm : m ≤ k - 1) (C : Fin m → E) (hpos : 0 < weightedCost P w C)
    (M' : Finset (Fin k))
    (hinv : ∀ l ∈ M', weightedCost (oc.cluster l) w C ≤
      (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l))
    {mᵢ : Fin k}
    (hmax : ∀ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C ≤ weightedCost (oc.cluster mᵢ) w C) :
    ε / (2 * k) ≤ weightedCost (oc.cluster mᵢ) w C / weightedCost P w C := by
  have hcost := lemma_cost_repaired hw hε0 hε9 hirr oc hm C hpos M' hinv
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsum_le :
      ∑ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C ≤ (k : ℝ) * weightedCost (oc.cluster mᵢ) w C := by
    calc
      ∑ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C
          ≤ ∑ _l ∈ M'ᶜ, weightedCost (oc.cluster mᵢ) w C := Finset.sum_le_sum hmax
      _ = (M'ᶜ.card : ℝ) * weightedCost (oc.cluster mᵢ) w C := by
            simp [nsmul_eq_mul]
      _ ≤ (k : ℝ) * weightedCost (oc.cluster mᵢ) w C := by
            refine mul_le_mul_of_nonneg_right ?_
              (weightedCost_nonneg (fun p hp ↦ hw p (oc.cluster_subset mᵢ hp)) C)
            have hcard : M'ᶜ.card ≤ k := by
              simpa [Fintype.card_fin] using Finset.card_le_univ M'ᶜ
            exact_mod_cast hcard
  have hdiv :
      (∑ l ∈ M'ᶜ, weightedCost (oc.cluster l) w C) / weightedCost P w C ≤
        (k : ℝ) * (weightedCost (oc.cluster mᵢ) w C / weightedCost P w C) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hpos.le
  have h1 : ε / 2 ≤ (k : ℝ) * (weightedCost (oc.cluster mᵢ) w C / weightedCost P w C) :=
    hcost.trans hdiv
  rw [div_le_iff₀ (by positivity)]
  have h2 := (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp h1
  linarith

/-- Existential form of Corollary 1: whenever `M'ᶜ` is nonempty (e.g. `M'.card < k`), there
exists an uncovered cluster `mᵢ ∉ M'` accounting for at least an `ε / (2 k)` fraction of the
total cost. -/
theorem exists_uncovered_cluster_ge_eps_div_two_k {P : Finset E} {w : E → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {k : ℕ} [NeZero k] {ε : ℝ} (hε0 : 0 ≤ ε) (hε9 : ε ≤ 9 / 10)
    (hirr : IsWeightedIrreducible P w k ε) (oc : OptimalClustering P w k)
    {m : ℕ} [NeZero m] (hm : m ≤ k - 1) (C : Fin m → E) (hpos : 0 < weightedCost P w C)
    (M' : Finset (Fin k)) (hM' : M'ᶜ.Nonempty)
    (hinv : ∀ l ∈ M', weightedCost (oc.cluster l) w C ≤
      (1 + ε / 20) * weightedCostOne (oc.cluster l) w (oc.centroid l)) :
    ∃ mᵢ ∈ M'ᶜ, ε / (2 * k) ≤ weightedCost (oc.cluster mᵢ) w C / weightedCost P w C := by
  obtain ⟨mᵢ, hmᵢ, hmax⟩ :=
    Finset.exists_max_image M'ᶜ (fun l ↦ weightedCost (oc.cluster l) w C) hM'
  exact ⟨mᵢ, hmᵢ, corollary_atLeastPr1 hw hε0 hε9 hirr oc hm C hpos M' hinv hmax⟩

end IrreducibleLemmas

section OneDimHelpers

/-- Embed a real number into 1-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def pt1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ x

private theorem pt1_injective : Function.Injective pt1 := by
  intro x y h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simpa [pt1] using this

private theorem pt1_norm_sub_sq (x y : ℝ) : ‖pt1 x - pt1 y‖ ^ 2 = (x - y) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pt1, Real.norm_eq_abs, sq_abs]

private theorem pt1_norm_sub_sq_any (x : ℝ) (c : EuclideanSpace ℝ (Fin 1)) :
    ‖pt1 x - c‖ ^ 2 = (x - c 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pt1, Real.norm_eq_abs, sq_abs]

private theorem pt1_apply (x : ℝ) : (pt1 x) 0 = x := rfl

private theorem ofLp_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 1)) :
    (∑ i ∈ s, f i) 0 = ∑ i ∈ s, (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Elementary two-point weighted 1-means lower bound in `ℝ¹`: for any center `c`,
`w₁ (x₁ - c)² + w₂ (x₂ - c)² ≥ (w₁ w₂ / (w₁ + w₂)) (x₁ - x₂)²`. -/
private theorem two_point_cost_ge {w₁ w₂ x₁ x₂ c : ℝ} (hsum : 0 < w₁ + w₂) :
    w₁ * w₂ / (w₁ + w₂) * (x₁ - x₂) ^ 2 ≤ w₁ * (x₁ - c) ^ 2 + w₂ * (x₂ - c) ^ 2 := by
  have hsq : 0 ≤ (w₁ * (x₁ - c) + w₂ * (x₂ - c)) ^ 2 := sq_nonneg _
  have hid :
      (w₁ + w₂) * (w₁ * (x₁ - c) ^ 2 + w₂ * (x₂ - c) ^ 2) -
        w₁ * w₂ * (x₁ - x₂) ^ 2 = (w₁ * (x₁ - c) + w₂ * (x₂ - c)) ^ 2 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum]
  nlinarith

end OneDimHelpers

section CounterexamplesAndRefutations

/-- Helper constructor for a 2-cluster `OptimalClustering P w 2` from two disjoint clusters
`O0, O1` partitioning `P` whose centroid 1-means costs sum to `optWeightedCost P w 2`. -/
private def mkOptimalClusteringTwo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Finset E} {w : E → ℝ} (O0 O1 : Finset E)
    (hdisj : Disjoint O0 O1)
    (hmem : ∀ p : E, p ∈ P ↔ p ∈ O0 ∨ p ∈ O1)
    (hopt : weightedCostOne O0 w (weightedCentroid O0 w) +
      weightedCostOne O1 w (weightedCentroid O1 w) = optWeightedCost P w 2) :
    OptimalClustering P w 2 where
  cluster := ![O0, O1]
  pairwise_disjoint := by
    intro i j hij
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  mem_iff_exists := fun p ↦ by
    simpa [Fin.exists_fin_two] using hmem p
  cost_eq_opt := by
    simpa [Fin.sum_univ_two] using hopt

/-- Counterexample to the unrestricted **Lemma 4** (`lem:cost`, `main.tex:888-895`) for
`ε = 99 / 100 ∈ (0, 1)`: on a 4-point weighted instance in `ℝ¹` satisfying all standing and local
hypotheses (`w_p ≥ 1`, `(2, 99/100)`-irreducibility, optimal clustering with `W_0 ≥ W_1`, and the
iteration-1 invariant), the uncovered cluster's cost share is strictly below `ε / 2`. -/
theorem counterexample_lemma_cost :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (oc : OptimalClustering P w 2) (C : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      (∀ p ∈ P, (1 : ℝ) ≤ w p) ∧
      oc.weight 1 ≤ oc.weight 0 ∧
      IsWeightedIrreducible P w 2 (99 / 100) ∧
      0 < weightedCost P w C ∧
      weightedCost (oc.cluster 0) w C ≤
        (1 + (99 / 100 : ℝ) / 20) * weightedCostOne (oc.cluster 0) w (oc.centroid 0) ∧
      (∑ l ∈ ({(0 : Fin 2)} : Finset (Fin 2))ᶜ, weightedCost (oc.cluster l) w C) /
          weightedCost P w C < (99 / 100 : ℝ) / 2 := by
  classical
  let p0 := pt1 (-1 / 100)
  let p1 := pt1 0
  let p2 := pt1 (1 / 100)
  let p3 := pt1 (141 / 100)
  have h01 : p0 ≠ p1 := fun h ↦ by linarith [pt1_injective h]
  have h02 : p0 ≠ p2 := fun h ↦ by linarith [pt1_injective h]
  have h03 : p0 ≠ p3 := fun h ↦ by linarith [pt1_injective h]
  have h12 : p1 ≠ p2 := fun h ↦ by linarith [pt1_injective h]
  have h13 : p1 ≠ p3 := fun h ↦ by linarith [pt1_injective h]
  have h23 : p2 ≠ p3 := fun h ↦ by linarith [pt1_injective h]
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := {p0, p1, p2, p3}
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
    if p = p0 then 10000 else if p = p1 then 1000000 else if p = p2 then 10000 else 1
  have hwp0 : w p0 = 10000 := by simp [w]
  have hwp1 : w p1 = 1000000 := by simp [w, h01.symm]
  have hwp2 : w p2 = 10000 := by simp [w, h02.symm, h12.symm]
  have hwp3 : w p3 = 1 := by simp [w, h03.symm, h13.symm, h23.symm]
  have hw1 : ∀ p ∈ P, (1 : ℝ) ≤ w p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hwp0]; norm_num
    · rw [hwp1]; norm_num
    · rw [hwp2]; norm_num
    · rw [hwp3]
  have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ by linarith [hw1 p hp]
  let O0 : Finset (EuclideanSpace ℝ (Fin 1)) := {p0, p1, p2}
  let O1 : Finset (EuclideanSpace ℝ (Fin 1)) := {p3}
  have hW0 : weightedWeight O0 w = 1020000 := by
    rw [weightedWeight_eq_sum]
    simp only [O0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, hwp0, hwp1, hwp2]
    norm_num
  have hW1 : weightedWeight O1 w = 1 := by simp [O1, hwp3]
  have hc0 : weightedCentroid O0 w = p1 := by
    rw [weightedCentroid_eq_smul_sum, hW0]
    ext i
    fin_cases i
    change ((1020000 : ℝ)⁻¹ • ∑ p ∈ O0, w p • p) 0 = p1 0
    rw [PiLp.smul_apply, smul_eq_mul, ofLp_sum_apply]
    simp only [O0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, PiLp.smul_apply,
      smul_eq_mul, hwp0, hwp1, hwp2, p0, p1, p2, pt1_apply]
    norm_num
  have hc1 : weightedCentroid O1 w = p3 := by
    rw [weightedCentroid_eq_smul_sum, hW1]
    simp [O1, hwp3]
  have hcostO0 : weightedCostOne O0 w p1 = 2 := by
    rw [weightedCostOne_eq_sum]
    simp only [O0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, hwp0, hwp1, hwp2,
      p0, p1, p2, pt1_norm_sub_sq]
    norm_num
  have hcostO1 : weightedCostOne O1 w p3 = 0 := by simp [O1]
  have hopt2 : optWeightedCost P w 2 = 2 := by
    apply le_antisymm
    · let Copt : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![p1, p3]
      have hle : weightedCost P w Copt ≤ 2 := by
        have hP : weightedCost P w Copt =
            10000 * pointDistSq p0 Copt + 1000000 * pointDistSq p1 Copt +
            10000 * pointDistSq p2 Copt + 1 * pointDistSq p3 Copt := by
          rw [weightedCost_eq_sum]
          simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton, h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true,
            hwp0, hwp1, hwp2, hwp3]
          ring
        rw [hP]
        have hd0 : pointDistSq p0 Copt ≤ (1 / 100 : ℝ) ^ 2 := by
          calc pointDistSq p0 Copt ≤ ‖p0 - Copt 0‖ ^ 2 := pointDistSq_le p0 Copt 0
            _ = (-1 / 100 - 0) ^ 2 := by simpa [Copt, p0, p1] using pt1_norm_sub_sq (-1 / 100) 0
            _ = (1 / 100 : ℝ) ^ 2 := by ring
        have hd1 : pointDistSq p1 Copt ≤ 0 := by
          calc pointDistSq p1 Copt ≤ ‖p1 - Copt 0‖ ^ 2 := pointDistSq_le p1 Copt 0
            _ = 0 := by simp [Copt]
        have hd2 : pointDistSq p2 Copt ≤ (1 / 100 : ℝ) ^ 2 := by
          calc pointDistSq p2 Copt ≤ ‖p2 - Copt 0‖ ^ 2 := pointDistSq_le p2 Copt 0
            _ = (1 / 100 - 0) ^ 2 := by simpa [Copt, p2, p1] using pt1_norm_sub_sq (1 / 100) 0
            _ = (1 / 100 : ℝ) ^ 2 := by ring
        have hd3 : pointDistSq p3 Copt ≤ 0 := by
          calc pointDistSq p3 Copt ≤ ‖p3 - Copt 1‖ ^ 2 := pointDistSq_le p3 Copt 1
            _ = 0 := by simp [Copt]
        nlinarith
      exact (optWeightedCost_le hwnn Copt).trans hle
    · refine le_optWeightedCost fun C2 ↦ ?_
      obtain ⟨i0, hi0⟩ := exists_eq_pointDistSq p0 C2
      obtain ⟨i1, hi1⟩ := exists_eq_pointDistSq p1 C2
      obtain ⟨i2, hi2⟩ := exists_eq_pointDistSq p2 C2
      obtain ⟨i3, hi3⟩ := exists_eq_pointDistSq p3 C2
      have hP : weightedCost P w C2 =
          10000 * (-1 / 100 - C2 i0 0) ^ 2 + 1000000 * (0 - C2 i1 0) ^ 2 +
          10000 * (1 / 100 - C2 i2 0) ^ 2 + 1 * (141 / 100 - C2 i3 0) ^ 2 := by
        rw [weightedCost_eq_sum]
        simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true,
          hwp0, hwp1, hwp2, hwp3, hi0, hi1, hi2, hi3, p0, p1, p2, p3, pt1_norm_sub_sq_any]
        ring
      rw [hP]
      by_cases h02eq : i0 = i2
      · rw [h02eq]
        have h := two_point_cost_ge (w₁ := 10000) (w₂ := 10000) (x₁ := -1 / 100) (x₂ := 1 / 100)
          (c := C2 i2 0) (by norm_num)
        linarith only [h, sq_nonneg (0 - C2 i1 0), sq_nonneg (141 / 100 - C2 i3 0)]
      · by_cases h30 : i3 = i0
        · rw [h30]
          have h := two_point_cost_ge (w₁ := 10000) (w₂ := 1) (x₁ := -1 / 100) (x₂ := 141 / 100)
            (c := C2 i0 0) (by norm_num)
          linarith only [h, sq_nonneg (0 - C2 i1 0), sq_nonneg (1 / 100 - C2 i2 0)]
        · have h32 : i3 = i2 := by fin_cases i0 <;> fin_cases i2 <;> fin_cases i3 <;> simp_all
          rw [h32]
          have h1cases : i1 = i0 ∨ i1 = i2 := by
            fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
          rcases h1cases with h10 | h12
          · rw [h10]
            have ha := two_point_cost_ge (w₁ := 10000) (w₂ := 1000000) (x₁ := -1 / 100) (x₂ := 0)
              (c := C2 i0 0) (by norm_num)
            have hb := two_point_cost_ge (w₁ := 10000) (w₂ := 1) (x₁ := 1 / 100) (x₂ := 141 / 100)
              (c := C2 i2 0) (by norm_num)
            linarith only [ha, hb]
          · rw [h12]
            have hsq : 0 ≤ (1010001 * C2 i2 0 - 10141 / 100) ^ 2 := sq_nonneg _
            have h3 : (2 : ℝ) ≤ 1000000 * (0 - C2 i2 0) ^ 2 + 10000 * (1 / 100 - C2 i2 0) ^ 2 +
                1 * (141 / 100 - C2 i2 0) ^ 2 := by nlinarith only [hsq]
            linarith only [h3, sq_nonneg (-1 / 100 - C2 i0 0)]
  have hopt1 : (1 + (99 / 100 : ℝ)) * 2 ≤ optWeightedCost P w 1 := by
    refine le_optWeightedCost fun C1 ↦ ?_
    rw [weightedCost_one_eq]
    have hP1 : weightedCostOne P w (C1 0) =
        10000 * (-1 / 100 - C1 0 0) ^ 2 + 1000000 * (0 - C1 0 0) ^ 2 +
        10000 * (1 / 100 - C1 0 0) ^ 2 + 1 * (141 / 100 - C1 0 0) ^ 2 := by
      rw [weightedCostOne_eq_sum]
      simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true,
        hwp0, hwp1, hwp2, hwp3, p0, p1, p2, p3, pt1_norm_sub_sq_any]
      ring
    rw [hP1]
    nlinarith [sq_nonneg (1020001 * C1 0 0 - 141 / 100)]
  let oc : OptimalClustering P w 2 :=
    mkOptimalClusteringTwo O0 O1
      (by simp [O0, O1, h03.symm, h13.symm, h23.symm])
      (fun p ↦ by simp only [P, O0, O1, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (by rw [hopt2, hc0, hc1, hcostO0, hcostO1, add_zero])
  let C : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1 (3 / 10000)
  have hcostC0 : weightedCost (oc.cluster 0) w C = 2 + 1020000 * (3 / 10000 : ℝ) ^ 2 := by
    change weightedCost O0 w C = _
    rw [weightedCost_one_eq, weightedCostOne_eq_sum]
    simp only [O0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, hwp0, hwp1, hwp2,
      C, p0, p1, p2, pt1_norm_sub_sq]
    norm_num
  have hcostC1 : weightedCost (oc.cluster 1) w C = (141 / 100 - 3 / 10000 : ℝ) ^ 2 := by
    change weightedCost O1 w C = _
    rw [weightedCost_one_eq, weightedCostOne_eq_sum]
    simp only [O1, Finset.sum_singleton, hwp3, C, p3, pt1_norm_sub_sq]
    norm_num
  have hcostCP : weightedCost P w C =
      (2 + 1020000 * (3 / 10000 : ℝ) ^ 2) + (141 / 100 - 3 / 10000 : ℝ) ^ 2 := by
    rw [← oc.sum_weightedCost_eq, Fin.sum_univ_two, hcostC0, hcostC1]
  refine ⟨P, w, oc, C, hw1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oc.weight_eq 1, oc.weight_eq 0]
    change weightedWeight O1 w ≤ weightedWeight O0 w
    rw [hW0, hW1]
    norm_num
  · rw [isWeightedIrreducible_iff P w (by norm_num : 2 ≤ 2) (99 / 100), hopt2]
    exact hopt1
  · rw [hcostCP]
    norm_num
  · rw [oc.centroid_eq 0]
    change weightedCost (oc.cluster 0) w C ≤
      (1 + (99 / 100 : ℝ) / 20) * weightedCostOne O0 w (weightedCentroid O0 w)
    rw [hcostC0, hc0, hcostO0]
    norm_num
  · have hcompl : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
    rw [hcompl, Finset.sum_singleton, hcostC1, hcostCP]
    norm_num

/-- **Case-2 Refutation of Observation 1** (`obs:atleastpr2`, `main.tex:912-914`):
For every `ε ∈ (0, 1)`, there exists a finite weighted point set `P ⊂ ℝ¹` with `w_p ≥ 1`, an
optimal 2-clustering `(O₀, O₁)` with `W₀ ≥ W₁`, `(2, ε)`-irreducibility, and an exact iteration-1
center `C = (c₀)` (satisfying the invariant with factor `1 ≤ 1 + ε / 20`), together with a point
`p ∈ O₁` whose conditional weighted $D^2$-sampling probability given `O₁` (and hence also its
unconditional weighted $D^2$-sampling probability) is strictly less than `1 / W₁`. -/
theorem refutation_obs_atLeastPr2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (hw : ∀ p ∈ P, (1 : ℝ) ≤ w p)
      (oc : OptimalClustering P w 2)
      (C : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (hpos : 0 < weightedCost P w C)
      (p : {q // q ∈ P}),
      oc.weight 1 ≤ oc.weight 0 ∧
      IsWeightedIrreducible P w 2 ε ∧
      weightedCost (oc.cluster 0) w C ≤
        (1 + ε / 20) * weightedCostOne (oc.cluster 0) w (oc.centroid 0) ∧
      p.1 ∈ oc.cluster 1 ∧
      weightedD2CondProb (oc.cluster 1) w C p.1 < 1 / oc.weight 1 ∧
      (weightedD2PMF P w C (fun q hq ↦ zero_le_one.trans (hw q hq)) hpos p).toReal <
        1 / oc.weight 1 := by
  classical
  let p0 := pt1 0
  let p1 := pt1 6
  let p2 := pt1 10
  have h01 : p0 ≠ p1 := fun h ↦ by linarith [pt1_injective h]
  have h02 : p0 ≠ p2 := fun h ↦ by linarith [pt1_injective h]
  have h12 : p1 ≠ p2 := fun h ↦ by linarith [pt1_injective h]
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := {p0, p1, p2}
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
    if p = p0 then 1000000 else if p = p1 then 1 else 1000
  have hwp0 : w p0 = 1000000 := by simp [w]
  have hwp1 : w p1 = 1 := by simp [w, h01.symm]
  have hwp2 : w p2 = 1000 := by simp [w, h02.symm, h12.symm]
  have hw1 : ∀ p ∈ P, (1 : ℝ) ≤ w p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hwp0]; norm_num
    · rw [hwp1]
    · rw [hwp2]; norm_num
  have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ by linarith [hw1 p hp]
  let O0 : Finset (EuclideanSpace ℝ (Fin 1)) := {p0}
  let O1 : Finset (EuclideanSpace ℝ (Fin 1)) := {p1, p2}
  have hW0 : weightedWeight O0 w = 1000000 := by simp [O0, hwp0]
  have hW1 : weightedWeight O1 w = 1001 := by
    rw [weightedWeight_eq_sum]
    simp only [O1, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, h12,
      not_false_eq_true, hwp1, hwp2]
    norm_num
  have hc0 : weightedCentroid O0 w = p0 := by
    rw [weightedCentroid_eq_smul_sum, hW0]
    simp only [O0, Finset.sum_singleton, hwp0, smul_smul]
    norm_num
  have hc1 : weightedCentroid O1 w = pt1 (10006 / 1001) := by
    rw [weightedCentroid_eq_smul_sum, hW1]
    ext i
    fin_cases i
    change ((1001 : ℝ)⁻¹ • ∑ p ∈ O1, w p • p) 0 = (pt1 (10006 / 1001)) 0
    rw [PiLp.smul_apply, smul_eq_mul, ofLp_sum_apply]
    simp only [O1, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, h12,
      not_false_eq_true, PiLp.smul_apply, smul_eq_mul, hwp1, hwp2, p1, p2, pt1_apply]
    norm_num
  have hcostO0 : weightedCostOne O0 w p0 = 0 := by simp [O0]
  have hcostO1 : weightedCostOne O1 w (pt1 (10006 / 1001)) = 16000 / 1001 := by
    rw [weightedCostOne_eq_sum]
    simp only [O1, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, h12,
      not_false_eq_true, hwp1, hwp2, p1, p2, pt1_norm_sub_sq]
    norm_num
  have hopt2 : optWeightedCost P w 2 = 16000 / 1001 := by
    apply le_antisymm
    · let Copt : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![p0, pt1 (10006 / 1001)]
      have hle : weightedCost P w Copt ≤ 16000 / 1001 := by
        have hP : weightedCost P w Copt =
            1000000 * pointDistSq p0 Copt + 1 * pointDistSq p1 Copt +
            1000 * pointDistSq p2 Copt := by
          rw [weightedCost_eq_sum]
          simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, hwp0, hwp1, hwp2]
          ring
        rw [hP]
        have hd0 : pointDistSq p0 Copt ≤ 0 := by
          calc pointDistSq p0 Copt ≤ ‖p0 - Copt 0‖ ^ 2 := pointDistSq_le p0 Copt 0
            _ = 0 := by simp [Copt]
        have hd1 : pointDistSq p1 Copt ≤ (6 - 10006 / 1001 : ℝ) ^ 2 := by
          calc pointDistSq p1 Copt ≤ ‖p1 - Copt 1‖ ^ 2 := pointDistSq_le p1 Copt 1
            _ = (6 - 10006 / 1001 : ℝ) ^ 2 := by
                simpa [Copt, p1] using pt1_norm_sub_sq 6 (10006 / 1001)
        have hd2 : pointDistSq p2 Copt ≤ (10 - 10006 / 1001 : ℝ) ^ 2 := by
          calc pointDistSq p2 Copt ≤ ‖p2 - Copt 1‖ ^ 2 := pointDistSq_le p2 Copt 1
            _ = (10 - 10006 / 1001 : ℝ) ^ 2 := by
                simpa [Copt, p2] using pt1_norm_sub_sq 10 (10006 / 1001)
        nlinarith
      exact (optWeightedCost_le hwnn Copt).trans hle
    · refine le_optWeightedCost fun C2 ↦ ?_
      obtain ⟨i0, hi0⟩ := exists_eq_pointDistSq p0 C2
      obtain ⟨i1, hi1⟩ := exists_eq_pointDistSq p1 C2
      obtain ⟨i2, hi2⟩ := exists_eq_pointDistSq p2 C2
      have hP : weightedCost P w C2 =
          1000000 * (0 - C2 i0 0) ^ 2 + 1 * (6 - C2 i1 0) ^ 2 + 1000 * (10 - C2 i2 0) ^ 2 := by
        rw [weightedCost_eq_sum]
        simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, hwp0, hwp1, hwp2,
          hi0, hi1, hi2, p0, p1, p2, pt1_norm_sub_sq_any]
        ring
      rw [hP]
      have hpig : i0 = i1 ∨ i0 = i2 ∨ i1 = i2 := by
        fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp
      rcases hpig with rfl | rfl | rfl
      · have h := two_point_cost_ge (w₁ := 1000000) (w₂ := 1) (x₁ := 0) (x₂ := 6)
          (c := C2 i0 0) (by norm_num)
        linarith only [h, sq_nonneg (10 - C2 i2 0)]
      · have h := two_point_cost_ge (w₁ := 1000000) (w₂ := 1000) (x₁ := 0) (x₂ := 10)
          (c := C2 i0 0) (by norm_num)
        linarith only [h, sq_nonneg (6 - C2 i1 0)]
      · have h := two_point_cost_ge (w₁ := 1) (w₂ := 1000) (x₁ := 6) (x₂ := 10)
          (c := C2 i1 0) (by norm_num)
        linarith only [h, sq_nonneg (0 - C2 i0 0)]
  have hopt1 : (1 + ε) * (16000 / 1001) ≤ optWeightedCost P w 1 := by
    refine le_optWeightedCost fun C1 ↦ ?_
    rw [weightedCost_one_eq]
    have hP1 : weightedCostOne P w (C1 0) =
        1000000 * (0 - C1 0 0) ^ 2 + 1 * (6 - C1 0 0) ^ 2 + 1000 * (10 - C1 0 0) ^ 2 := by
      rw [weightedCostOne_eq_sum]
      simp only [P, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h01, h02, h12, or_self, not_false_eq_true, hwp0, hwp1, hwp2,
        p0, p1, p2, pt1_norm_sub_sq_any]
      ring
    rw [hP1]
    have h2pt := two_point_cost_ge (w₁ := 1000000) (w₂ := 1000) (x₁ := 0) (x₂ := 10)
      (c := C1 0 0) (by norm_num)
    nlinarith [sq_nonneg (6 - C1 0 0)]
  let oc : OptimalClustering P w 2 :=
    mkOptimalClusteringTwo O0 O1
      (by simp [O0, O1, h01, h02])
      (fun p ↦ by simp only [P, O0, O1, Finset.mem_insert, Finset.mem_singleton])
      (by rw [hopt2, hc0, hc1, hcostO0, hcostO1, zero_add])
  let C : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ p0
  have hcostC0 : weightedCost (oc.cluster 0) w C = 0 := by
    change weightedCost O0 w C = 0
    simp [O0, C]
  have hcostC1 : weightedCost (oc.cluster 1) w C = 100036 := by
    change weightedCost O1 w C = 100036
    rw [weightedCost_one_eq, weightedCostOne_eq_sum]
    simp only [O1, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, h12,
      not_false_eq_true, hwp1, hwp2, C, p0, p1, p2, pt1_norm_sub_sq]
    norm_num
  have hcostCP : weightedCost P w C = 100036 := by
    rw [← oc.sum_weightedCost_eq, Fin.sum_univ_two, hcostC0, hcostC1, zero_add]
  have hpos : 0 < weightedCost P w C := by rw [hcostCP]; norm_num
  have hp1P : p1 ∈ P := by simp [P]
  refine ⟨P, w, hw1, oc, C, hpos, ⟨p1, hp1P⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oc.weight_eq 1, oc.weight_eq 0]
    change weightedWeight O1 w ≤ weightedWeight O0 w
    rw [hW0, hW1]
    norm_num
  · rw [isWeightedIrreducible_iff P w (by norm_num : 2 ≤ 2) ε, hopt2]
    exact hopt1
  · rw [oc.centroid_eq 0]
    change weightedCost (oc.cluster 0) w C ≤
      (1 + ε / 20) * weightedCostOne O0 w (weightedCentroid O0 w)
    rw [hcostC0, hc0, hcostO0, mul_zero]
  · simp [oc, mkOptimalClusteringTwo, O1]
  · rw [weightedD2CondProb_eq, hcostC1, oc.weight_eq 1]
    change w p1 * pointDistSq p1 C / 100036 < 1 / weightedWeight O1 w
    rw [hW1, pointDistSq_one, hwp1]
    simp only [C, p1, p0, pt1_norm_sub_sq]
    norm_num
  · rw [weightedD2PMF_apply_toReal, hcostCP, oc.weight_eq 1]
    change w p1 * pointDistSq p1 C / 100036 < 1 / weightedWeight O1 w
    rw [hW1, pointDistSq_one, hwp1]
    simp only [C, p1, p0, pt1_norm_sub_sq]
    norm_num

/-- Coordinate localization for Algorithm-1 weighted centroids on the failure family: any weighted
centroid of an `M`-tuple from `P = {0} ∪ {100} ∪ Uset` lies in
`[0, 1] ∪ [100, 100 + δ] ∪ [101, 101 + δ]`. -/
private theorem failure_family_cand_loc {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < 1 / 8)
    {M R : ℕ} (hM : 1 ≤ M) (hR1 : (1 : ℝ) < R) (hMR : 2 * (M : ℝ) / R < δ)
    (Uset : Finset (EuclideanSpace ℝ (Fin 1)))
    (hUrange : ∀ p ∈ Uset, 101 ≤ p 0 ∧ p 0 < 101 + δ) :
    let p0 : EuclideanSpace ℝ (Fin 1) := pt1 0
    let q : EuclideanSpace ℝ (Fin 1) := pt1 100
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := insert p0 (insert q Uset)
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
      if p = p0 then 1000 * (M : ℝ) * (R : ℝ) else if p = q then (R : ℝ) else 1
    ∀ T : Fin M → {p // p ∈ P},
      let x := (weightedTupleCentroid w (fun j ↦ (T j : _))) 0
      (0 ≤ x ∧ x ≤ 1) ∨ (100 ≤ x ∧ x ≤ 100 + δ) ∨ (101 ≤ x ∧ x ≤ 101 + δ) := by
  classical
  intro p0 q P w T x
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp0_ne_q : p0 ≠ q := fun h ↦ by linarith [pt1_injective h]
  have hx_eq : x = (∑ j : Fin M, w (T j).1 * (T j).1 0) / (∑ j : Fin M, w (T j).1) := by
    dsimp [x]
    rw [weightedTupleCentroid_eq_smul_sum, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul,
      ofLp_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
  have hcoord : ∀ j : Fin M, 0 ≤ (T j).1 0 ∧ (T j).1 0 ≤ 101 + δ := fun j ↦ by
    have hmem := (T j).2
    rcases Finset.mem_insert.mp hmem with h0 | h1
    · rw [h0]; simp [p0, pt1]; linarith
    · rcases Finset.mem_insert.mp h1 with hq | hU
      · rw [hq]; simp [q, pt1]; linarith
      · have := hUrange (T j).1 hU
        exact ⟨by linarith, this.2.le⟩
  have hw_ge1 : ∀ j : Fin M, (1 : ℝ) ≤ w (T j).1 := fun j ↦ by
    dsimp [w]; split_ifs <;> nlinarith
  have hden_pos : 0 < ∑ j : Fin M, w (T j).1 := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hge : (M : ℝ) ≤ ∑ j : Fin M, w (T j).1 := by
      calc (M : ℝ) = ∑ _j : Fin M, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin M, w (T j).1 := Finset.sum_le_sum fun j _ ↦ hw_ge1 j
    linarith
  have hx_nn : 0 ≤ x := by
    rw [hx_eq]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by linarith [hw_ge1 j]) (hcoord j).1) hden_pos.le
  by_cases h0 : ∃ j₀ : Fin M, (T j₀).1 = p0
  · left
    refine ⟨hx_nn, ?_⟩
    obtain ⟨j₀, hj₀⟩ := h0
    rw [hx_eq, div_le_one hden_pos]
    have hden_ge : 1000 * (M : ℝ) * (R : ℝ) ≤ ∑ j : Fin M, w (T j).1 := by
      have hle := Finset.single_le_sum (f := fun j : Fin M ↦ w (T j).1)
        (fun j _ ↦ by linarith [hw_ge1 j]) (Finset.mem_univ j₀)
      simpa [hj₀, w] using hle
    have hnum_le : ∑ j : Fin M, w (T j).1 * (T j).1 0 ≤ (M : ℝ) * (R : ℝ) * 102 := by
      calc
        ∑ j : Fin M, w (T j).1 * (T j).1 0
            ≤ ∑ _j : Fin M, (R : ℝ) * 102 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hjp0 : (T j).1 = p0
              · rw [hjp0]; simp only [p0, pt1_apply, mul_zero]; positivity
              · have hwle : w (T j).1 ≤ R := by
                  dsimp [w]; simp only [hjp0, ↓reduceIte]; split_ifs <;> linarith
                have hcle : (T j).1 0 ≤ 102 := by linarith [(hcoord j).2]
                exact mul_le_mul hwle hcle (hcoord j).1 (by linarith)
        _ = (M : ℝ) * (R : ℝ) * 102 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    nlinarith
  · push Not at h0
    by_cases hq : ∃ j₁ : Fin M, (T j₁).1 = q
    · right; left
      obtain ⟨j₁, hj₁⟩ := hq
      have h100_le : ∀ j : Fin M, 100 ≤ (T j).1 0 := fun j ↦ by
        have hmem := (T j).2
        rcases Finset.mem_insert.mp hmem with h0' | h1'
        · exact absurd h0' (h0 j)
        · rcases Finset.mem_insert.mp h1' with hq' | hU'
          · rw [hq']; simp [q, pt1]
          · linarith [(hUrange (T j).1 hU').1]
      have hx_ge : 100 ≤ x := by
        rw [hx_eq, le_div_iff₀ hden_pos]
        calc
          100 * ∑ j : Fin M, w (T j).1 = ∑ j : Fin M, w (T j).1 * 100 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ j : Fin M, w (T j).1 * (T j).1 0 :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (h100_le j) (by linarith [hw_ge1 j])
      have hden_ge : (R : ℝ) ≤ ∑ j : Fin M, w (T j).1 := by
        have hle := Finset.single_le_sum (f := fun j : Fin M ↦ w (T j).1)
          (fun j _ ↦ by linarith [hw_ge1 j]) (Finset.mem_univ j₁)
        simpa [hj₁, w, hp0_ne_q.symm] using hle
      have hdiff_le : ∑ j : Fin M, w (T j).1 * ((T j).1 0 - 100) ≤ (M : ℝ) * (1 + δ) := by
        calc
          ∑ j : Fin M, w (T j).1 * ((T j).1 0 - 100)
              ≤ ∑ _j : Fin M, (1 + δ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                by_cases hjq : (T j).1 = q
                · rw [hjq]; simp only [q, pt1_apply, sub_self, mul_zero]; linarith
                · have hw1j : w (T j).1 = 1 := by simp [w, h0 j, hjq]
                  rw [hw1j, one_mul]
                  linarith [(hcoord j).2]
          _ = (M : ℝ) * (1 + δ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hx_le : x ≤ 100 + δ := by
        rw [hx_eq, div_le_iff₀ hden_pos]
        have hsplit : ∑ j : Fin M, w (T j).1 * (T j).1 0 =
            100 * ∑ j : Fin M, w (T j).1 + ∑ j : Fin M, w (T j).1 * ((T j).1 0 - 100) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit]
        have hMR_mul : (M : ℝ) * (1 + δ) ≤ δ * R := by
          have h2M : 2 * (M : ℝ) < δ * R := (div_lt_iff₀ (by linarith)).mp hMR
          nlinarith
        nlinarith
      exact ⟨hx_ge, hx_le⟩
    · right; right
      push Not at hq
      have hU_all : ∀ j : Fin M, 101 ≤ (T j).1 0 ∧ (T j).1 0 ≤ 101 + δ := fun j ↦ by
        have hmem := (T j).2
        rcases Finset.mem_insert.mp hmem with h0' | h1'
        · exact absurd h0' (h0 j)
        · rcases Finset.mem_insert.mp h1' with hq' | hU'
          · exact absurd hq' (hq j)
          · have := hUrange (T j).1 hU'
            exact ⟨this.1, this.2.le⟩
      refine ⟨?_, ?_⟩
      · rw [hx_eq, le_div_iff₀ hden_pos]
        calc
          101 * ∑ j : Fin M, w (T j).1 = ∑ j : Fin M, w (T j).1 * 101 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ j : Fin M, w (T j).1 * (T j).1 0 :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hU_all j).1 (by linarith [hw_ge1 j])
      · rw [hx_eq, div_le_iff₀ hden_pos]
        calc
          ∑ j : Fin M, w (T j).1 * (T j).1 0
              ≤ ∑ j : Fin M, w (T j).1 * (101 + δ) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hU_all j).2 (by linarith [hw_ge1 j])
          _ = (101 + δ) * ∑ j : Fin M, w (T j).1 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Shared parameterized family in `ℝ¹` used to refute both **Lemma 6** (`lem:main`) and
**Algorithm 1** (`alg:PTASkmeans`): `O₀ = {0}` with weight `1000 M R`, and `O₁` consisting of
`q = 100` (weight `R`) together with `R` distinct unit-weight points in `[101, 101 + δ)`. -/
private theorem weighted_centroid_failure_family {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (_ : ∀ p ∈ P, (1 : ℝ) ≤ w p)
      (oc : OptimalClustering P w 2)
      (C₁ : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      3 ≤ P.card ∧
      oc.weight 1 ≤ oc.weight 0 ∧
      IsWeightedIrreducible P w 2 ε ∧
      0 < optWeightedCost P w 2 ∧
      weightedCost (oc.cluster 0) w C₁ ≤
        (1 + ε / 20) * weightedCostOne (oc.cluster 0) w (oc.centroid 0) ∧
      (∀ T : Fin M → {p // p ∈ P},
        (1 + ε / 20) * weightedCostOne (oc.cluster 1) w (oc.centroid 1) <
          weightedCostOne (oc.cluster 1) w (weightedTupleCentroid w (fun j ↦ (T j : _)))) ∧
      (∀ C' : Fin 2 → EuclideanSpace ℝ (Fin 1),
        (∀ i : Fin 2, Alg1CandidateCenter P w M (C' i)) →
          (1 + ε) * optWeightedCost P w 2 < weightedCost P w C') := by
  classical
  set δ : ℝ := (1 - ε) / 8
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδlt : δ < 1 / 8 := by dsimp [δ]; linarith
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * (M : ℝ) / δ + 1)
  have hRpos_r : (1 : ℝ) < R := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have : 0 < 2 * (M : ℝ) / δ := div_pos (by positivity) hδpos
    linarith
  have hRge1 : 1 ≤ R := by exact_mod_cast hRpos_r.le
  have hMR : 2 * (M : ℝ) / R < δ := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 := (div_lt_iff₀ hδpos).mp (show 2 * (M : ℝ) / δ < R by linarith)
    linarith
  let p0 : EuclideanSpace ℝ (Fin 1) := pt1 0
  let q : EuclideanSpace ℝ (Fin 1) := pt1 100
  let u : Fin R → EuclideanSpace ℝ (Fin 1) := fun j ↦ pt1 (101 + (j.1 : ℝ) * (δ / R))
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ h
    have heq := pt1_injective h
    have hstep : 0 < δ / (R : ℝ) := div_pos hδpos (by linarith)
    have hcast : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
      have : ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * (δ / (R : ℝ)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hstep.ne'
      linarith
    exact Fin.ext (Nat.cast_injective hcast)
  have hu_range : ∀ j : Fin R, 101 ≤ (u j) 0 ∧ (u j) 0 < 101 + δ := fun j ↦ by
    have hj : (j.1 : ℝ) < R := Nat.cast_lt.mpr j.2
    have hstep : 0 ≤ (j.1 : ℝ) * (δ / (R : ℝ)) := by positivity
    have hlt : (j.1 : ℝ) * (δ / (R : ℝ)) < δ := by
      calc
        (j.1 : ℝ) * (δ / (R : ℝ)) = ((j.1 : ℝ) / R) * δ := by ring
        _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hj) hδpos
        _ = δ := one_mul δ
    simp only [u, pt1_apply]
    exact ⟨by linarith, by linarith⟩
  have hp0_ne_q : p0 ≠ q := fun h ↦ by linarith [pt1_injective h]
  let Uset : Finset (EuclideanSpace ℝ (Fin 1)) := Finset.univ.image u
  have hUrange : ∀ p ∈ Uset, 101 ≤ p 0 ∧ p 0 < 101 + δ := fun p hp ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact hu_range j
  have hp0_notU : p0 ∉ Uset := fun h ↦ by
    have := (hUrange p0 h).1
    simp only [p0, pt1_apply] at this
    linarith
  have hq_notU : q ∉ Uset := fun h ↦ by
    have := (hUrange q h).1
    simp only [q, pt1_apply] at this
    linarith
  have hUcard : Uset.card = R := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  let O0 : Finset (EuclideanSpace ℝ (Fin 1)) := {p0}
  let O1 : Finset (EuclideanSpace ℝ (Fin 1)) := insert q Uset
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := insert p0 O1
  let W0val : ℝ := 1000 * (M : ℝ) * (R : ℝ)
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
    if p = p0 then W0val else if p = q then (R : ℝ) else 1
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hw1 : ∀ p ∈ P, (1 : ℝ) ≤ w p := fun p _ ↦ by
    dsimp [w, W0val]; split_ifs <;> nlinarith
  have hwnn : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ by linarith [hw1 p hp]
  have hwU : ∀ p ∈ Uset, w p = 1 := fun p hp ↦ by
    have hne0 : p ≠ p0 := fun h ↦ hp0_notU (h ▸ hp)
    have hneq : p ≠ q := fun h ↦ hq_notU (h ▸ hp)
    simp [w, hne0, hneq]
  have hW0 : weightedWeight O0 w = W0val := by simp [O0, w]
  have hWU : weightedWeight Uset w = R := by
    rw [weightedWeight_eq_sum, Finset.sum_congr rfl hwU, Finset.sum_const, nsmul_eq_mul, mul_one,
      hUcard]
  have hW1 : weightedWeight O1 w = 2 * R := by
    rw [weightedWeight_insert hq_notU, hWU]
    simp only [w, hp0_ne_q.symm, ↓reduceIte]
    ring
  have hc0 : weightedCentroid O0 w = p0 := by
    rw [weightedCentroid_eq_smul_sum, hW0]
    have hW0ne : W0val ≠ 0 := by dsimp [W0val]; positivity
    simp [O0, w, smul_smul, inv_mul_cancel₀ hW0ne]
  have hO1_upper : weightedCostOne O1 w (weightedCentroid O1 w) ≤ (R : ℝ) / 2 * (1 + δ) ^ 2 := by
    calc
      weightedCostOne O1 w (weightedCentroid O1 w)
          ≤ weightedCostOne O1 w (pt1 (100 + (1 + δ) / 2)) :=
            weightedCostOne_centroid_le (fun p hp ↦ hwnn p (Finset.mem_insert_of_mem hp)) _
      _ = (R : ℝ) * (100 - (100 + (1 + δ) / 2)) ^ 2 +
            ∑ p ∈ Uset, 1 * (p 0 - (100 + (1 + δ) / 2)) ^ 2 := by
            rw [weightedCostOne_insert hq_notU, weightedCostOne_eq_sum]
            congr 1
            · simp only [w, hp0_ne_q.symm, ↓reduceIte, q, pt1_norm_sub_sq]
            · refine Finset.sum_congr rfl fun p hp ↦ ?_
              rw [hwU p hp]
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
              simpa [u, pt1_apply] using
                pt1_norm_sub_sq (101 + (j.1 : ℝ) * (δ / R)) (100 + (1 + δ) / 2)
      _ ≤ (R : ℝ) * ((1 + δ) / 2) ^ 2 + ∑ _p ∈ Uset, ((1 + δ) / 2) ^ 2 := by
            refine add_le_add ?_ (Finset.sum_le_sum fun p hp ↦ ?_)
            · have heq : (100 - (100 + (1 + δ) / 2)) ^ 2 = ((1 + δ) / 2) ^ 2 := by ring
              rw [heq]
            · have := hUrange p hp
              nlinarith
      _ = (R : ℝ) / 2 * (1 + δ) ^ 2 := by
            rw [Finset.sum_const, hUcard, nsmul_eq_mul]
            ring
  have hO1_lower : (R : ℝ) / 2 ≤ weightedCostOne O1 w (weightedCentroid O1 w) := by
    let g := weightedCentroid O1 w
    have hcost :
        weightedCostOne O1 w g =
          (R : ℝ) * (100 - g 0) ^ 2 + ∑ p ∈ Uset, (p 0 - g 0) ^ 2 := by
      rw [weightedCostOne_insert hq_notU, weightedCostOne_eq_sum]
      congr 1
      · simp only [w, hp0_ne_q.symm, ↓reduceIte, q, pt1_norm_sub_sq_any]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hwU p hp, one_mul]
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
        simpa [u, pt1_apply] using pt1_norm_sub_sq_any (101 + (j.1 : ℝ) * (δ / R)) g
    rw [hcost]
    by_cases hg : g 0 ≤ 101
    · have hUge : (R : ℝ) * (101 - g 0) ^ 2 ≤ ∑ p ∈ Uset, (p 0 - g 0) ^ 2 := by
        calc
          (R : ℝ) * (101 - g 0) ^ 2 = ∑ _p ∈ Uset, (101 - g 0) ^ 2 := by
            rw [Finset.sum_const, hUcard, nsmul_eq_mul]
          _ ≤ ∑ p ∈ Uset, (p 0 - g 0) ^ 2 :=
            Finset.sum_le_sum fun p hp ↦ by nlinarith [(hUrange p hp).1]
      have hsq : (1 / 2 : ℝ) ≤ (100 - g 0) ^ 2 + (101 - g 0) ^ 2 := by
        nlinarith only [sq_nonneg (g 0 - 100.5)]
      nlinarith only [hUge, hsq, hRpos_r]
    · have hU0 : 0 ≤ ∑ p ∈ Uset, (p 0 - g 0) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : (1 : ℝ) ≤ (100 - g 0) ^ 2 := by nlinarith only [hg]
      nlinarith only [hU0, hsq, hRpos_r]
  have hO1_opt_lt : weightedCostOne O1 w (weightedCentroid O1 w) < R := by
    have : (1 + δ) ^ 2 < 2 := by nlinarith
    nlinarith
  have hopt1_ge : 9000 * (R : ℝ) ≤ optWeightedCost P w 1 := by
    refine le_optWeightedCost fun C1 ↦ ?_
    rw [weightedCost_one_eq, weightedCostOne_eq_sum]
    have hsub : ({p0, q} : Finset (EuclideanSpace ℝ (Fin 1))) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p ↦ w p * ‖p - C1 0‖ ^ 2) hsub
      fun p hp _ ↦ mul_nonneg (hwnn p hp) (sq_nonneg _)
    rw [Finset.sum_pair hp0_ne_q] at hle
    have hw_p0 : w p0 = W0val := by simp [w]
    have hw_q : w q = R := by simp [w, hp0_ne_q.symm]
    rw [hw_p0, hw_q, pt1_norm_sub_sq_any, pt1_norm_sub_sq_any] at hle
    have h2 := two_point_cost_ge (w₁ := W0val) (w₂ := (R : ℝ)) (x₁ := 0) (x₂ := 100)
      (c := C1 0 0) (by dsimp [W0val]; positivity)
    have hratio : 9000 * (R : ℝ) ≤ W0val * (R : ℝ) / (W0val + R) * (0 - 100) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by dsimp [W0val]; positivity)]
      dsimp [W0val]
      have hdiff :
          1000 * (M : ℝ) * (R : ℝ) * (R : ℝ) * (0 - 100) ^ 2 -
            9000 * (R : ℝ) * (1000 * (M : ℝ) * (R : ℝ) + (R : ℝ)) =
          (R : ℝ) ^ 2 * (1000000 * (M : ℝ) - 9000) := by ring
      have hnn : 0 ≤ (R : ℝ) ^ 2 * (1000000 * (M : ℝ) - 9000) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith only [hdiff, hnn]
    exact hratio.trans (h2.trans hle)
  have hopt2 : optWeightedCost P w 2 = weightedCostOne O1 w (weightedCentroid O1 w) := by
    apply le_antisymm
    · let Copt : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![p0, weightedCentroid O1 w]
      have hle : weightedCost P w Copt ≤ weightedCostOne O1 w (weightedCentroid O1 w) := by
        rw [weightedCost_insert (by
          simp only [O1, Finset.mem_insert, not_or]
          exact ⟨hp0_ne_q, hp0_notU⟩)]
        have hd0 : pointDistSq p0 Copt = 0 := by
          apply le_antisymm
          · calc pointDistSq p0 Copt ≤ ‖p0 - Copt 0‖ ^ 2 := pointDistSq_le p0 Copt 0
              _ = 0 := by simp [Copt]
          · exact pointDistSq_nonneg p0 Copt
        rw [hd0, mul_zero, zero_add]
        exact weightedCost_le_weightedCostOne
          (fun p hp ↦ hwnn p (Finset.mem_insert_of_mem hp)) Copt 1
      exact (optWeightedCost_le hwnn Copt).trans hle
    · refine le_optWeightedCost fun C2 ↦ ?_
      obtain ⟨i0, hi0⟩ := exists_eq_pointDistSq p0 C2
      by_cases hfar0 : 1 ≤ |C2 i0 0|
      · have hp0_cost : W0val ≤ weightedCost P w C2 := by
          rw [weightedCost_eq_sum]
          have hle := Finset.single_le_sum (f := fun p ↦ w p * pointDistSq p C2)
            (fun p hp ↦ mul_nonneg (hwnn p hp) (pointDistSq_nonneg p C2))
            (Finset.mem_insert_self p0 O1)
          rw [hi0, pt1_norm_sub_sq_any] at hle
          have hw0 : w p0 = W0val := by simp [w]
          rw [hw0] at hle
          have hsq1 : (1 : ℝ) ≤ (0 - C2 i0 0) ^ 2 := by
            have : (1 : ℝ) ^ 2 ≤ |C2 i0 0| ^ 2 := sq_le_sq' (by linarith) hfar0
            rw [sq_abs] at this
            linarith
          nlinarith [show (0 : ℝ) < W0val by dsimp [W0val]; positivity]
        have : (R : ℝ) ≤ W0val := by dsimp [W0val]; nlinarith
        linarith
      · push Not at hfar0
        have hi0_abs : -1 < C2 i0 0 ∧ C2 i0 0 < 1 := abs_lt.mp hfar0
        let i1 : Fin 2 := 1 - i0
        by_cases hsmall1 : C2 i1 0 ≤ 50
        · have hq_cost : 2500 * (R : ℝ) ≤ weightedCost P w C2 := by
            rw [weightedCost_eq_sum]
            have hle := Finset.single_le_sum (f := fun p ↦ w p * pointDistSq p C2)
              (fun p hp ↦ mul_nonneg (hwnn p hp) (pointDistSq_nonneg p C2))
              (Finset.mem_insert_of_mem (Finset.mem_insert_self q Uset))
            obtain ⟨iq, hiq⟩ := exists_eq_pointDistSq q C2
            rw [hiq, pt1_norm_sub_sq_any] at hle
            have hwq : w q = R := by simp [w, hp0_ne_q.symm]
            rw [hwq] at hle
            have hcases : iq = i0 ∨ iq = i1 := by fin_cases i0 <;> fin_cases iq <;> simp [i1]
            rcases hcases with rfl | rfl
            · have hsq : (2500 : ℝ) ≤ (100 - C2 iq 0) ^ 2 := by nlinarith only [hi0_abs.2]
              nlinarith only [hle, hsq, hRpos_r]
            · have hsq : (2500 : ℝ) ≤ (100 - C2 i1 0) ^ 2 := by nlinarith only [hsmall1]
              nlinarith only [hle, hsq, hRpos_r]
          linarith
        · push Not at hsmall1
          by_cases hhuge1 : 199 ≤ C2 i1 0
          · have hq_cost : 9801 * (R : ℝ) ≤ weightedCost P w C2 := by
              rw [weightedCost_eq_sum]
              have hle := Finset.single_le_sum (f := fun p ↦ w p * pointDistSq p C2)
                (fun p hp ↦ mul_nonneg (hwnn p hp) (pointDistSq_nonneg p C2))
                (Finset.mem_insert_of_mem (Finset.mem_insert_self q Uset))
              obtain ⟨iq, hiq⟩ := exists_eq_pointDistSq q C2
              rw [hiq, pt1_norm_sub_sq_any] at hle
              have hwq : w q = R := by simp [w, hp0_ne_q.symm]
              rw [hwq] at hle
              have hcases : iq = i0 ∨ iq = i1 := by fin_cases i0 <;> fin_cases iq <;> simp [i1]
              rcases hcases with rfl | rfl
              · have hsq : (9801 : ℝ) ≤ (100 - C2 iq 0) ^ 2 := by nlinarith only [hi0_abs.2]
                nlinarith only [hle, hsq, hRpos_r]
              · have hsq : (9801 : ℝ) ≤ (100 - C2 i1 0) ^ 2 := by nlinarith only [hhuge1]
                nlinarith only [hle, hsq, hRpos_r]
            linarith
          · push Not at hhuge1
            have hO1_eq : weightedCost O1 w C2 = weightedCostOne O1 w (C2 i1) := by
              rw [weightedCost_eq_sum, weightedCostOne_eq_sum]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              congr 1
              have hp_range : 100 ≤ p 0 ∧ p 0 < 102 := by
                rcases Finset.mem_insert.mp hp with rfl | hpU
                · simp only [q, pt1_apply]; norm_num
                · have := hUrange p hpU
                  exact ⟨by linarith, by linarith⟩
              apply le_antisymm
              · exact pointDistSq_le p C2 i1
              · obtain ⟨j, hj⟩ := exists_eq_pointDistSq p C2
                rw [hj]
                have hcases : j = i0 ∨ j = i1 := by fin_cases i0 <;> fin_cases j <;> simp [i1]
                rcases hcases with rfl | rfl
                · have h1 : ‖p - C2 i1‖ ^ 2 = (p 0 - C2 i1 0) ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
                  have h0 : ‖p - C2 j‖ ^ 2 = (p 0 - C2 j 0) ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
                  rw [h1, h0]
                  nlinarith only [hp_range.1, hp_range.2, hi0_abs.1, hi0_abs.2, hsmall1, hhuge1]
                · exact le_rfl
            calc
              weightedCostOne O1 w (weightedCentroid O1 w)
                  ≤ weightedCostOne O1 w (C2 i1) :=
                    weightedCostOne_centroid_le
                      (fun p hp ↦ hwnn p (Finset.mem_insert_of_mem hp)) (C2 i1)
              _ = weightedCost O1 w C2 := hO1_eq.symm
              _ ≤ weightedCost P w C2 :=
                    weightedCost_mono_subset (Finset.subset_insert p0 O1) hwnn C2
  let oc : OptimalClustering P w 2 :=
    mkOptimalClusteringTwo O0 O1
      (by simp [O0, O1, hp0_ne_q, hp0_notU])
      (fun p ↦ by simp only [P, O0, O1, Finset.mem_insert, Finset.mem_singleton])
      (by
        rw [hopt2, hc0]
        simp only [O0, weightedCostOne_singleton, sub_self, norm_zero, sq, mul_zero, zero_add])
  have hcand_loc := failure_family_cand_loc hδpos hδlt hM hRpos_r hMR Uset hUrange
  have hkey_alg : (1 + ε) * ((1 + δ) ^ 2 / 2) < (1 - δ) ^ 2 := by
    have hdiff : (1 - δ) ^ 2 - (1 + ε) * ((1 + δ) ^ 2 / 2) =
        (1 - ε) ^ 2 / 8 + (1 - ε) ^ 3 / 128 := by
      dsimp [δ]; ring
    have hpos_diff : 0 < (1 - ε) ^ 2 / 8 + (1 - ε) ^ 3 / 128 := by
      have h1e : 0 < 1 - ε := by linarith
      positivity
    linarith
  have hO1_bad : ∀ c : EuclideanSpace ℝ (Fin 1),
      ((0 ≤ c 0 ∧ c 0 ≤ 1) ∨ (100 ≤ c 0 ∧ c 0 ≤ 100 + δ) ∨ (101 ≤ c 0 ∧ c 0 ≤ 101 + δ)) →
        (R : ℝ) * (1 - δ) ^ 2 ≤ weightedCostOne O1 w c := by
    intro c hc
    rw [weightedCostOne_eq_sum]
    rcases hc with ⟨_, hc1⟩ | ⟨_, hc1⟩ | ⟨hc0', _⟩
    · have hle := Finset.single_le_sum (f := fun p ↦ w p * ‖p - c‖ ^ 2)
        (fun p hp ↦ mul_nonneg (hwnn p (Finset.mem_insert_of_mem hp)) (sq_nonneg _))
        (Finset.mem_insert_self q Uset)
      have hwq : w q = R := by simp [w, hp0_ne_q.symm]
      rw [hwq, pt1_norm_sub_sq_any] at hle
      have hsq : (1 - δ) ^ 2 ≤ (100 - c 0) ^ 2 := by nlinarith only [hc1, hδpos, hδlt]
      nlinarith only [hle, hsq, hRpos_r]
    · have hle : ∑ p ∈ Uset, w p * ‖p - c‖ ^ 2 ≤ ∑ p ∈ O1, w p * ‖p - c‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert q Uset) fun p hp _ ↦
          mul_nonneg (hwnn p (Finset.mem_insert_of_mem hp)) (sq_nonneg _)
      have hUge : (R : ℝ) * (1 - δ) ^ 2 ≤ ∑ p ∈ Uset, w p * ‖p - c‖ ^ 2 := by
        calc
          (R : ℝ) * (1 - δ) ^ 2 = ∑ _p ∈ Uset, (1 - δ) ^ 2 := by
            rw [Finset.sum_const, hUcard, nsmul_eq_mul]
          _ ≤ ∑ p ∈ Uset, w p * ‖p - c‖ ^ 2 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [hwU p hp, one_mul]
            rw [show ‖p - c‖ ^ 2 = (p 0 - c 0) ^ 2 by
              rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
            nlinarith only [(hUrange p hp).1, hc1, hδpos, hδlt]
      exact hUge.trans hle
    · have hle := Finset.single_le_sum (f := fun p ↦ w p * ‖p - c‖ ^ 2)
        (fun p hp ↦ mul_nonneg (hwnn p (Finset.mem_insert_of_mem hp)) (sq_nonneg _))
        (Finset.mem_insert_self q Uset)
      have hwq : w q = R := by simp [w, hp0_ne_q.symm]
      rw [hwq, pt1_norm_sub_sq_any] at hle
      have hsq : (1 - δ) ^ 2 ≤ (100 - c 0) ^ 2 := by nlinarith only [hc0', hδpos, hδlt]
      nlinarith only [hle, hsq, hRpos_r]
  let C₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ p0
  have hPcard : 3 ≤ P.card := by
    have hp0_notO1 : p0 ∉ O1 := by
      simp only [O1, Finset.mem_insert, not_or]
      exact ⟨hp0_ne_q, hp0_notU⟩
    rw [show P.card = (insert p0 (insert q Uset)).card from rfl,
      Finset.card_insert_of_notMem hp0_notO1, Finset.card_insert_of_notMem hq_notU, hUcard]
    omega
  refine ⟨P, w, hw1, oc, C₁, hPcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oc.weight_eq 1, oc.weight_eq 0]
    change weightedWeight O1 w ≤ weightedWeight O0 w
    rw [hW0, hW1]
    dsimp [W0val]
    nlinarith only [hM1, hRpos_r]
  · rw [isWeightedIrreducible_iff P w (by norm_num : 2 ≤ 2) ε, hopt2]
    nlinarith only [hopt1_ge, hO1_opt_lt, hε0, hε1, hRpos_r]
  · rw [hopt2]
    linarith only [hO1_lower, hRpos_r]
  · rw [oc.centroid_eq 0]
    change weightedCost O0 w C₁ ≤ (1 + ε / 20) * weightedCostOne O0 w (weightedCentroid O0 w)
    rw [hc0]
    simp [O0, C₁]
  · intro T
    rw [oc.centroid_eq 1]
    change (1 + ε / 20) * weightedCostOne O1 w (weightedCentroid O1 w) <
      weightedCostOne O1 w (weightedTupleCentroid w (fun j ↦ (T j : _)))
    have hge := hO1_bad _ (hcand_loc T)
    have hlt1 : (1 + ε / 20) * ((1 + δ) ^ 2 / 2) < (1 - δ) ^ 2 := by
      nlinarith only [hkey_alg, hε0, sq_nonneg (1 + δ)]
    have hlt : (1 + ε / 20) * ((R : ℝ) / 2 * (1 + δ) ^ 2) < (R : ℝ) * (1 - δ) ^ 2 := by
      have heq : (1 + ε / 20) * ((R : ℝ) / 2 * (1 + δ) ^ 2) =
          (R : ℝ) * ((1 + ε / 20) * ((1 + δ) ^ 2 / 2)) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hlt1 (by linarith)
    have hmul : (1 + ε / 20) * weightedCostOne O1 w (weightedCentroid O1 w) ≤
        (1 + ε / 20) * ((R : ℝ) / 2 * (1 + δ) ^ 2) :=
      mul_le_mul_of_nonneg_left hO1_upper (by linarith)
    linarith only [hge, hlt, hmul]
  · intro C' hC'
    obtain ⟨T0, hT0⟩ := (alg1CandidateCenter_iff P w M (C' 0)).mp (hC' 0)
    obtain ⟨T1, hT1⟩ := (alg1CandidateCenter_iff P w M (C' 1)).mp (hC' 1)
    have hloc0 := hT0 ▸ hcand_loc T0
    have hloc1 := hT1 ▸ hcand_loc T1
    rw [hopt2]
    have hgoal_lt : (1 + ε) * weightedCostOne O1 w (weightedCentroid O1 w) <
        (R : ℝ) * (1 - δ) ^ 2 := by
      have hmul : (1 + ε) * weightedCostOne O1 w (weightedCentroid O1 w) ≤
          (1 + ε) * ((R : ℝ) / 2 * (1 + δ) ^ 2) :=
        mul_le_mul_of_nonneg_left hO1_upper (by linarith)
      have hlt2 : (1 + ε) * ((R : ℝ) / 2 * (1 + δ) ^ 2) < (R : ℝ) * (1 - δ) ^ 2 := by
        have heq : (1 + ε) * ((R : ℝ) / 2 * (1 + δ) ^ 2) =
            (R : ℝ) * ((1 + ε) * ((1 + δ) ^ 2 / 2)) := by ring
        rw [heq]
        exact mul_lt_mul_of_pos_left hkey_alg (by linarith)
      linarith only [hmul, hlt2]
    by_cases hnear0 : (0 ≤ C' 0 0 ∧ C' 0 0 ≤ 1) ∨ (0 ≤ C' 1 0 ∧ C' 1 0 ≤ 1)
    · by_cases hboth0 : (0 ≤ C' 0 0 ∧ C' 0 0 ≤ 1) ∧ (0 ≤ C' 1 0 ∧ C' 1 0 ≤ 1)
      · have hq_cost : 9801 * (R : ℝ) ≤ weightedCost P w C' := by
          rw [weightedCost_eq_sum]
          have hle := Finset.single_le_sum (f := fun p ↦ w p * pointDistSq p C')
            (fun p hp ↦ mul_nonneg (hwnn p hp) (pointDistSq_nonneg p C'))
            (Finset.mem_insert_of_mem (Finset.mem_insert_self q Uset))
          obtain ⟨iq, hiq⟩ := exists_eq_pointDistSq q C'
          rw [hiq, pt1_norm_sub_sq_any] at hle
          have hwq : w q = R := by simp [w, hp0_ne_q.symm]
          rw [hwq] at hle
          have hiq_cases : iq = 0 ∨ iq = 1 := by fin_cases iq <;> simp
          rcases hiq_cases with rfl | rfl
          · have hsq : (9801 : ℝ) ≤ (100 - C' 0 0) ^ 2 := by nlinarith only [hboth0.1.2]
            nlinarith only [hle, hsq, hRpos_r]
          · have hsq : (9801 : ℝ) ≤ (100 - C' 1 0) ^ 2 := by nlinarith only [hboth0.2.2]
            nlinarith only [hle, hsq, hRpos_r]
        have h1d : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδpos, hδlt]
        nlinarith only [hq_cost, hgoal_lt, h1d, hRpos_r]
      · have hO1_cost : (R : ℝ) * (1 - δ) ^ 2 ≤ weightedCost O1 w C' := by
          have hex : ∃ i_hi : Fin 2,
              ((100 ≤ C' i_hi 0 ∧ C' i_hi 0 ≤ 100 + δ) ∨
                (101 ≤ C' i_hi 0 ∧ C' i_hi 0 ≤ 101 + δ)) ∧
              (∀ j : Fin 2, j ≠ i_hi → 0 ≤ C' j 0 ∧ C' j 0 ≤ 1) := by
            rcases hnear0 with h0in | h1in
            · have h1out : ¬ (0 ≤ C' 1 0 ∧ C' 1 0 ≤ 1) := fun h1in ↦ hboth0 ⟨h0in, h1in⟩
              refine ⟨1, hloc1.resolve_left h1out, fun j hj ↦ ?_⟩
              fin_cases j
              · exact h0in
              · exact absurd rfl hj
            · have h0out : ¬ (0 ≤ C' 0 0 ∧ C' 0 0 ≤ 1) := fun h0in ↦ hboth0 ⟨h0in, h1in⟩
              refine ⟨0, hloc0.resolve_left h0out, fun j hj ↦ ?_⟩
              fin_cases j
              · exact absurd rfl hj
              · exact h1in
          obtain ⟨i_hi, hhi_loc, hlo_loc⟩ := hex
          have hO1_eq : weightedCost O1 w C' = weightedCostOne O1 w (C' i_hi) := by
            rw [weightedCost_eq_sum, weightedCostOne_eq_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            congr 1
            have hp_range : 100 ≤ p 0 ∧ p 0 < 102 := by
              rcases Finset.mem_insert.mp hp with rfl | hpU
              · simp only [q, pt1_apply]; norm_num
              · have := hUrange p hpU
                exact ⟨by linarith, by linarith⟩
            apply le_antisymm
            · exact pointDistSq_le p C' i_hi
            · obtain ⟨j, hj⟩ := exists_eq_pointDistSq p C'
              rw [hj]
              by_cases hji : j = i_hi
              · subst hji; exact le_rfl
              · have hlo := hlo_loc j hji
                have h1 : ‖p - C' i_hi‖ ^ 2 = (p 0 - C' i_hi 0) ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
                have h0' : ‖p - C' j‖ ^ 2 = (p 0 - C' j 0) ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
                rw [h1, h0']
                rcases hhi_loc with ⟨h1l, h1u⟩ | ⟨h1l, h1u⟩ <;>
                  nlinarith only [hp_range.1, hp_range.2, hlo.1, hlo.2, h1l, h1u, hδpos, hδlt]
          rw [hO1_eq]
          exact hO1_bad (C' i_hi) (Or.inr hhi_loc)
        have hmono := weightedCost_mono_subset (Finset.subset_insert p0 O1) hwnn C'
        linarith only [hgoal_lt, hO1_cost, hmono]
    · push Not at hnear0
      have h0ge : 100 ≤ C' 0 0 := by
        rcases hloc0.resolve_left (fun h ↦ not_le_of_gt (hnear0.1 h.1) h.2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith
      have h1ge : 100 ≤ C' 1 0 := by
        rcases hloc1.resolve_left (fun h ↦ not_le_of_gt (hnear0.2 h.1) h.2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith
      have hp0_cost : 10000 * W0val ≤ weightedCost P w C' := by
        rw [weightedCost_eq_sum]
        have hle := Finset.single_le_sum (f := fun p ↦ w p * pointDistSq p C')
          (fun p hp ↦ mul_nonneg (hwnn p hp) (pointDistSq_nonneg p C'))
          (Finset.mem_insert_self p0 O1)
        obtain ⟨i0, hi0⟩ := exists_eq_pointDistSq p0 C'
        rw [hi0, pt1_norm_sub_sq_any] at hle
        have hw0 : w p0 = W0val := by simp [w]
        rw [hw0] at hle
        have hW0pos : 0 < W0val := by dsimp [W0val]; positivity
        have hi0_cases : i0 = 0 ∨ i0 = 1 := by fin_cases i0 <;> simp
        rcases hi0_cases with rfl | rfl
        · have hsq : (10000 : ℝ) ≤ (0 - C' 0 0) ^ 2 := by nlinarith only [h0ge]
          nlinarith only [hle, hsq, hW0pos]
        · have hsq : (10000 : ℝ) ≤ (0 - C' 1 0) ^ 2 := by nlinarith only [h1ge]
          nlinarith only [hle, hsq, hW0pos]
      have hRW0 : (R : ℝ) ≤ W0val := by dsimp [W0val]; nlinarith only [hM1, hRpos_r]
      have h1d : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδpos, hδlt]
      nlinarith only [hp0_cost, hgoal_lt, hRW0, h1d, hRpos_r]

/-- Probability under `N` i.i.d. weighted $D^2$-samples from `(P, w, C₁)` that some size-`M`
subtuple has weighted centroid within factor `1 + ε / 20` of `Δ₁^w(O)`. -/
noncomputable def alg1D2GoodProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P O : Finset E) (w : E → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) {m : ℕ} [NeZero m]
    (C₁ : Fin m → E) (hpos : 0 < weightedCost P w C₁) (ε : ℝ) (M N : ℕ) : ℝ :=
  ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ weightedD2PMF P w C₁ hw hpos)).toOuterMeasure
    {S : Fin N → {p // p ∈ P} |
      ∃ idx : Fin M → Fin N,
        weightedCostOne O w (weightedTupleCentroid w (fun j ↦ (S (idx j) : _))) ≤
          (1 + ε / 20) * weightedCostOne O w (weightedCentroid O w)}).toReal

/-- **Case-2 Refutation of Lemma 6** (`lem:main`, `main.tex:949-953`):
For every `ε ∈ (0, 9 / 10]` and every subset size `M ≥ 1` (in particular `M = 100 / ε`), there
exists a finite weighted point set `P ⊂ ℝ¹` with `w_p ≥ 1`, an optimal 2-clustering `(O₀, O₁)`
with `W₀ ≥ W₁`, `(2, ε)`-irreducibility, and exact iteration-1 center `C₁` satisfying the
invariant, such that **no** `M`-element sample (tuple or subset) `T` from `P` has weighted centroid
`G(T)` within factor `1 + ε / 20` of `Δ₁^w(O₁)`. Consequently, for every sample size `N`, the
probability under weighted $D^2$-sampling that `S^{(2)}` contains a good size-`M` sample is `0`
(strictly less than `3 / 4`). -/
theorem refutation_lemma_main {ε : ℝ} (hε0 : 0 < ε) (hε9 : ε ≤ 9 / 10)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (hw : ∀ p ∈ P, (1 : ℝ) ≤ w p) (oc : OptimalClustering P w 2)
      (C₁ : Fin 1 → EuclideanSpace ℝ (Fin 1)) (hpos : 0 < weightedCost P w C₁),
      oc.weight 1 ≤ oc.weight 0 ∧ IsWeightedIrreducible P w 2 ε ∧
      weightedCost (oc.cluster 0) w C₁ ≤
        (1 + ε / 20) * weightedCostOne (oc.cluster 0) w (oc.centroid 0) ∧
      (∀ T : Fin M → {p // p ∈ P},
        (1 + ε / 20) * weightedCostOne (oc.cluster 1) w (oc.centroid 1) <
          weightedCostOne (oc.cluster 1) w (weightedTupleCentroid w (fun j ↦ (T j : _)))) ∧
      ∀ N : ℕ,
        alg1D2GoodProb P (oc.cluster 1) w (fun q hq ↦ zero_le_one.trans (hw q hq)) C₁ hpos ε M N =
          0 ∧
        alg1D2GoodProb P (oc.cluster 1) w (fun q hq ↦ zero_le_one.trans (hw q hq)) C₁ hpos ε M N <
          3 / 4 := by
  obtain ⟨P, w, hw, oc, C₁, _, hW, hirr, hopt_pos, hinv, hfail_main, _⟩ :=
    weighted_centroid_failure_family hε0 (by linarith : ε < 1) hM
  have hpos : 0 < weightedCost P w C₁ := by
    have hwnn : ∀ q ∈ P, 0 ≤ w q := fun q hq ↦ zero_le_one.trans (hw q hq)
    have hle : optWeightedCost P w 2 ≤ optWeightedCost P w 1 :=
      optWeightedCost_anti hwnn (by norm_num : 1 ≤ 2)
    have h1 : optWeightedCost P w 1 ≤ weightedCost P w C₁ := optWeightedCost_le hwnn C₁
    linarith
  refine ⟨P, w, hw, oc, C₁, hpos, hW, hirr, hinv, hfail_main, fun N ↦ ?_⟩
  have hzero : alg1D2GoodProb P (oc.cluster 1) w (fun q hq ↦ zero_le_one.trans (hw q hq))
      C₁ hpos ε M N = 0 := by
    dsimp [alg1D2GoodProb]
    have hemp :
        {S : Fin N → {p // p ∈ P} |
          ∃ (idx : Fin M → Fin N),
            weightedCostOne (oc.cluster 1) w
              (weightedTupleCentroid w (fun j ↦ (S (idx j) : _))) ≤
              (1 + ε / 20) * weightedCostOne (oc.cluster 1) w
                (weightedCentroid (oc.cluster 1) w)} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      intro idx
      simpa only [← oc.centroid_eq 1] using hfail_main (fun j ↦ S (idx j))
    rw [hemp]
    simp
  exact ⟨hzero, by rw [hzero]; norm_num⟩

/-- **Case-2 Refutation of Algorithm 1's Weighted-Centroid Guarantee** (`alg:PTASkmeans`,
`main.tex:768-786`): for every `ε ∈ (0, 1)` and every subset size `M ≥ 1`, there exists a
`(2, ε)`-irreducible finite weighted point set `P ⊂ ℝ¹` with `w_p ≥ 1` on which **every** pair of
centers produced by Algorithm 1 (using weighted centroids of size-`M` sample tuples or subsets) has
clustering cost strictly greater than `(1 + ε) Δ₂^w(P)`. -/
theorem refutation_algorithm1_weighted_centroid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ p ∈ P, (1 : ℝ) ≤ w p) ∧
      IsWeightedIrreducible P w 2 ε ∧
      0 < optWeightedCost P w 2 ∧
      ∀ C' : Fin 2 → EuclideanSpace ℝ (Fin 1),
        (∀ i : Fin 2, Alg1CandidateCenter P w M (C' i)) →
          (1 + ε) * optWeightedCost P w 2 < weightedCost P w C' := by
  obtain ⟨P, w, hw, _, _, _, _, hirr, hopt_pos, _, _, hfail_alg1⟩ :=
    weighted_centroid_failure_family hε0 hε1 hM
  exact ⟨P, w, hw, hirr, hopt_pos, hfail_alg1⟩

/-- Public standing-hypothesis non-vacuity witness for Section 3.1: there exists a non-degenerate
weighted instance in `ℝ¹` (`|P| ≥ 3`) with `w_p ≥ 1`, positive optimal 2-means cost,
`(2, 1 / 2)`-irreducibility, an optimal clustering with `W₀ ≥ W₁`, and an iteration-1 center
satisfying the invariant and positive residual cost. -/
theorem standingHypotheses_nonvacuous :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (oc : OptimalClustering P w 2) (C : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      3 ≤ P.card ∧
      (∀ p ∈ P, (1 : ℝ) ≤ w p) ∧
      0 < optWeightedCost P w 2 ∧
      oc.weight 1 ≤ oc.weight 0 ∧
      IsWeightedIrreducible P w 2 (1 / 2) ∧
      0 < weightedCost P w C ∧
      weightedCost (oc.cluster 0) w C ≤
        (1 + (1 / 2 : ℝ) / 20) * weightedCostOne (oc.cluster 0) w (oc.centroid 0) := by
  obtain ⟨P, w, hw, oc, C, hcard, hW, hirr, hopt_pos, hinv, _, _⟩ :=
    weighted_centroid_failure_family (ε := 1 / 2) (by norm_num) (by norm_num) (M := 1) le_rfl
  have hwnn : ∀ q ∈ P, 0 ≤ w q := fun q hq ↦ by linarith [hw q hq]
  have hpos : 0 < weightedCost P w C := by
    have hle : optWeightedCost P w 2 ≤ optWeightedCost P w 1 :=
      optWeightedCost_anti hwnn (by norm_num : 1 ≤ 2)
    have h1 : optWeightedCost P w 1 ≤ weightedCost P w C := optWeightedCost_le hwnn C
    linarith
  exact ⟨P, w, oc, C, hcard, hw, hopt_pos, hW, hirr, hpos, hinv⟩

end CounterexamplesAndRefutations

end Papers.arxiv_2508_06460
