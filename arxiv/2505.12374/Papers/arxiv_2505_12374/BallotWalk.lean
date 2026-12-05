module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2505_12374.Ballot
public import Papers.arxiv_2505_12374.PoissonAndLaplace
public import TauCeti.Probability.ProductMeasure

/-!
# Rademacher Walk Hitting Time and Weak Ballot Theorem Conditioning (`arXiv:2505.12374`)

This module formalizes the colored-ball / Rademacher random walk argument in the Second Step
(`main2.tex:140-153`) and Remark 6 (`main2.tex:178-184`) of Helmut H. Pitters, *Lévy's second
arcsine law via the ballot theorem* (`arXiv:2505.12374`):

1. **Negative Binomial Law of $\tau_m$** (`main2.tex:144-147, 179`):
   For an i.i.d. sequence $(Y_k)_{k \ge 0}$ with law `rademacherBiasMeasure p` ($p \in [0, 1]$),
   the first time $\tau_m$ at which $m$ black balls ($+1$) have been drawn satisfies
   $$\mathbb{P}\{\tau_m = m + w\} = p^m (1 - p)^w \binom{m + w - 1}{m - 1}
     = \mathrm{negativeBinomialWeightReal}(m, p, w).$$
2. **Weak Ballot Theorem Conditioning on $\{\tau_m = m + w\}$** (`main2.tex:148, 152`):
   For $p \in (0, 1)$, $m \ge 1$, and $0 \le w \le m - 1$,
   $$\mathbb{P}\{S_1 \ge 0, \dots, S_{m + w - 1} \ge 0 \mid \tau_m = m + w\} = \frac{m - w}{m},$$
   derived directly from `weak_ballot_prob_hitting_slice_prefix` (`Ballot.lean`).
3. **Total Survival Probability up to $\tau_m$ & Shift Recursion** (`main2.tex:151-153, 181`):
   Summing over $0 \le w \le m - 1$ gives
   $$\mathbb{P}\{\exists N,\, \tau_m = N \wedge \forall k \le N,\, 0 \le S_k\} =
     p^m \sum_{w=0}^{m-1} (1 - p)^w \frac{m - w}{m} \binom{m + w - 1}{m - 1},$$
   and `walkSurviveProb p m r` satisfies the shift recursion used in `ClockRace.lean` to equate
   the competing exponential clocks with the Rademacher walk.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

attribute [local instance] instMeasurableSpaceListInt

/-! ### Section 1: Prefix-Cylinder Probabilities, Negative Binomial $\tau_m$, and Weak Ballot
Conditioning (`main2.tex:140-153, 179-182`) -/

private theorem measurable_prefixList (N : ℕ) :
    Measurable (fun Y : ℕ → ℤ ↦ List.ofFn (fun i : Fin N ↦ Y i.val)) := by
  let f : (Fin N → ℤ) → List ℤ := List.ofFn
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable (fun (Y : ℕ → ℤ) (i : Fin N) ↦ Y i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  exact hf.comp hg

private theorem measurable_walkPrefixSum_eval (k : ℕ) :
    Measurable (fun y : ℕ → ℤ ↦ walkPrefixSum y k) := by
  have heq : (fun y : ℕ → ℤ ↦ walkPrefixSum y k) = fun y ↦ ∑ j ∈ Finset.range k, y j := by
    funext y; exact walkPrefixSum_def y k
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j

private theorem prod_rademacherBiasMeasure_list {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {l : List ℤ} (hl : ∀ x ∈ l, x = (1 : ℤ) ∨ x = -1) :
    (∏ k ∈ Finset.range l.length, rademacherBiasMeasure p {l.getD k 0}) =
      ENNReal.ofReal (p ^ l.count 1 * (1 - p) ^ l.count (-1)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
      have hl' : ∀ y ∈ l, y = (1 : ℤ) ∨ y = -1 := fun y hy ↦ hl y (by simp [hy])
      have hx : x = 1 ∨ x = -1 := hl x (by simp)
      rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
      have hcongr : (∏ k ∈ Finset.range l.length,
            rademacherBiasMeasure p {(l ++ [x]).getD k 0}) =
          ∏ k ∈ Finset.range l.length, rademacherBiasMeasure p {l.getD k 0} := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      have hlast : (l ++ [x]).getD l.length 0 = x := by
        simp [List.getD_eq_getElem?_getD]
      rw [hcongr, hlast, ih hl']
      have h1m : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      rcases hx with rfl | rfl
      · rw [rademacherBiasMeasure_singleton_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [List.count_append, List.count_cons, List.count_nil, zero_add]
        have h1 : (if ((1 : ℤ) == 1) = true then 1 else 0) = 1 := rfl
        have h2 : (if ((1 : ℤ) == -1) = true then 1 else 0) = 0 := rfl
        rw [h1, h2, add_zero, pow_succ]
        ring
      · rw [rademacherBiasMeasure_singleton_neg_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [List.count_append, List.count_cons, List.count_nil, zero_add]
        have h1 : (if ((-1 : ℤ) == 1) = true then 1 else 0) = 0 := rfl
        have h2 : (if ((-1 : ℤ) == -1) = true then 1 else 0) = 1 := rfl
        rw [h1, h2, add_zero, pow_succ]
        ring

private theorem infinitePi_prefix_eq_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {a b : ℕ} {l : List ℤ} (hl : l ∈ countedSequence a b) :
    (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p)
        {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) = l} =
      ENNReal.ofReal (p ^ a * (1 - p) ^ b) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  have hlen : l.length = a + b := length_of_mem_countedSequence hl
  have hset : {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) = l} =
      Set.pi (Finset.range (a + b) : Set ℕ) (fun k ↦ {l.getD k 0}) := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
      Set.mem_singleton_iff]
    constructor
    · intro h k hk
      have h1 : (List.ofFn (fun i : Fin (a + b) ↦ Y i.val)).getD k 0 = l.getD k 0 := by rw [h]
      have h2 : (List.ofFn (fun i : Fin (a + b) ↦ Y i.val)).getD k 0 = Y k := by
        simp [List.getD_eq_getElem?_getD, hk]
      rwa [h2] at h1
    · intro h
      refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_ofFn]
      have hk' : k < a + b := by simpa [hlen] using hk2
      rw [h k hk']
      simp [List.getD_eq_getElem?_getD, hk2]
  rw [hset, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ rademacherBiasMeasure p)
    (fun k _ ↦ measurableSet_singleton _), ← hlen,
    prod_rademacherBiasMeasure_list hp0 hp1 (fun x hx ↦ mem_of_mem_countedSequence hl hx)]
  obtain ⟨ha, hb, _⟩ := mem_countedSequence_iff.mp hl
  rw [ha, hb]

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ rademacherBiasMeasure p)`, every subset
$S \subseteq \mathrm{countedSequence}(a, b)$ of length-$(a + b)$ prefixes has probability equal to
`|S| * p ^ a * (1 - p) ^ b` (`main2.tex:144-148, 179`). -/
theorem infinitePi_prefix_mem_countedSequence_subset {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {a b : ℕ} {S : Set (List ℤ)} (hS : S ⊆ countedSequence a b) :
    (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p)
        {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) ∈ S} =
      Measure.count S * ENNReal.ofReal (p ^ a * (1 - p) ^ b) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  have hfin : S.Finite := (countedSequence_finite a b).subset hS
  have hunion : {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) ∈ S} =
      ⋃ l ∈ hfin.toFinset, {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) = l} := by
    ext Y
    simp
  have hdisj : PairwiseDisjoint (hfin.toFinset : Set (List ℤ))
      (fun l ↦ {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) = l}) := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro Y h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ l ∈ hfin.toFinset,
      MeasurableSet {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) = l} := fun l _ ↦
    (measurable_prefixList (a + b)) (measurableSet_singleton l)
  rw [hunion, measure_biUnion_finset hdisj hmeas]
  have hterm : ∀ l ∈ hfin.toFinset,
      (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p)
          {Y : ℕ → ℤ | List.ofFn (fun i : Fin (a + b) ↦ Y i.val) = l} =
        ENNReal.ofReal (p ^ a * (1 - p) ^ b) := fun l hl ↦
    infinitePi_prefix_eq_singleton hp0 hp1 (hS (hfin.mem_toFinset.mp hl))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Measure.count_apply_finite S hfin]

private theorem ae_rademacherBiasMeasure_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x : ℤ ∂rademacherBiasMeasure p, x = 1 ∨ x = -1 := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  rw [ae_iff]
  have hsub : {x : ℤ | ¬ (x = 1 ∨ x = -1)} = ({(1 : ℤ), (-1 : ℤ)} : Set ℤ)ᶜ := by
    ext x; simp
  rw [hsub, prob_compl_eq_zero_iff (by simp : MeasurableSet ({(1 : ℤ), (-1 : ℤ)} : Set ℤ))]
  rw [rademacherBiasMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (by simp : MeasurableSet ({(1 : ℤ), (-1 : ℤ)} : Set ℤ)),
    Set.indicator_of_mem (by simp : (1 : ℤ) ∈ ({(1 : ℤ), (-1 : ℤ)} : Set ℤ)),
    Set.indicator_of_mem (by simp : (-1 : ℤ) ∈ ({(1 : ℤ), (-1 : ℤ)} : Set ℤ)),
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Almost surely under `Measure.infinitePi (fun _ : ℕ ↦ rademacherBiasMeasure p)`, every entry
of the sequence takes values in $\{-1, 1\}$. -/
theorem ae_all_rademacher_infinitePi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ Y : ℕ → ℤ ∂(Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p),
      ∀ j : ℕ, Y j = 1 ∨ Y j = -1 := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  rw [ae_all_iff]
  intro j
  have hmp : MeasurePreserving (fun Y : ℕ → ℤ ↦ Y j)
      (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p) (rademacherBiasMeasure p) :=
    ⟨measurable_pi_apply j, Measure.infinitePi_map_eval _ j⟩
  exact hmp.quasiMeasurePreserving.ae (ae_rademacherBiasMeasure_mem hp0 hp1)

private theorem count_ofFn_eq_blackBallCount (Y : ℕ → ℤ) (N : ℕ) :
    (List.ofFn (fun i : Fin N ↦ Y i.val)).count (1 : ℤ) = blackBallCount Y N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.count_append, List.count_cons,
        List.count_nil, zero_add]
      change (List.ofFn (fun i : Fin N ↦ Y i.val)).count (1 : ℤ) +
          (if (Y N == 1) = true then 1 else 0) = blackBallCount Y (N + 1)
      rw [ih, blackBallCount_succ]
      by_cases h : Y N = 1
      · simp [h]
      · simp [h]

private theorem sum_take_ofFn_eq_walkPrefixSum (Y : ℕ → ℤ) {N k : ℕ} (hk : k ≤ N) :
    ((List.ofFn (fun i : Fin N ↦ Y i.val)).take k).sum = walkPrefixSum Y k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkN : k < N := by omega
      have htake : (List.ofFn (fun i : Fin N ↦ Y i.val)).take (k + 1) =
          (List.ofFn (fun i : Fin N ↦ Y i.val)).take k ++ [Y k] := by
        rw [List.take_succ_eq_append_getElem (by simp [hkN])]
        simp
      rw [htake, List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih hkN.le,
        walkPrefixSum_succ]

private theorem prefix_ofFn_iff_walkPrefixSum_nonneg (Y : ℕ → ℤ) (N : ℕ) :
    List.ofFn (fun i : Fin N ↦ Y i.val) ∈ staysNonnegPrefix ↔
      ∀ k ≤ N, 0 ≤ walkPrefixSum Y k := by
  rw [mem_staysNonnegPrefix_iff]
  constructor
  · intro h k hk
    rw [← sum_take_ofFn_eq_walkPrefixSum Y hk]
    exact h _ (List.take_prefix k _)
  · intro h l₁ hl₁
    have hlen : l₁.length ≤ N := by
      have := hl₁.length_le
      simpa using this
    have hl₁_eq : l₁ = (List.ofFn (fun i : Fin N ↦ Y i.val)).take l₁.length := by
      rcases hl₁ with ⟨t, ht⟩
      rw [← ht, List.take_left]
    rw [hl₁_eq, sum_take_ofFn_eq_walkPrefixSum Y hlen]
    exact h l₁.length hlen

private theorem ofFn_mem_countedSequence_iff {Y : ℕ → ℤ} {a b : ℕ}
    (hY : ∀ j < a + b, Y j = 1 ∨ Y j = -1) :
    List.ofFn (fun i : Fin (a + b) ↦ Y i.val) ∈ countedSequence a b ↔
      blackBallCount Y (a + b) = a := by
  rw [mem_countedSequence_iff, count_ofFn_eq_blackBallCount]
  have hmem : ∀ x ∈ List.ofFn (fun i : Fin (a + b) ↦ Y i.val), x = (1 : ℤ) ∨ x = -1 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact hY i.val i.isLt
  constructor
  · intro h; exact h.1
  · intro hcnt
    refine ⟨hcnt, ?_, hmem⟩
    have hlen : (List.ofFn (fun i : Fin (a + b) ↦ Y i.val)).length = a + b := List.length_ofFn
    have hsum_counts : ∀ l : List ℤ, (∀ x ∈ l, x = (1 : ℤ) ∨ x = -1) →
        l.count 1 + l.count (-1) = l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
          have hxs : ∀ y ∈ xs, y = (1 : ℤ) ∨ y = -1 := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
          have hih := ih hxs
          rcases hl x List.mem_cons_self with rfl | rfl
          · simp; omega
          · simp; omega
    have htot := hsum_counts _ hmem
    rw [count_ofFn_eq_blackBallCount, hcnt, hlen] at htot
    omega

private theorem hittingTime_eq_add_iff_ofFn_mem_image {Y : ℕ → ℤ} {m w : ℕ} (hm : 1 ≤ m)
    (hY : ∀ j < m + w, Y j = 1 ∨ Y j = -1) :
    blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞) ↔
      List.ofFn (fun i : Fin (m + w) ↦ Y i.val) ∈
        (fun l : List ℤ ↦ l ++ [1]) '' countedSequence (m - 1) w := by
  have hmw : m - 1 + w = m + w - 1 := by omega
  have hofFn : List.ofFn (fun i : Fin (m + w) ↦ Y i.val) =
      List.ofFn (fun i : Fin (m - 1 + w) ↦ Y i.val) ++ [Y (m + w - 1)] := by
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_ofFn]
    by_cases hk : k < m - 1 + w
    · rw [List.getElem_append_left (by simp [hk])]
      simp
    · have hkeq : k = m + w - 1 := by simp at hk1; omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [hkeq]
  rw [blackBallHittingTime_eq_add_iff hm w, hofFn]
  constructor
  · rintro ⟨hcnt, hlast⟩
    refine ⟨List.ofFn (fun i : Fin (m - 1 + w) ↦ Y i.val), ?_, by rw [hlast]⟩
    rw [ofFn_mem_countedSequence_iff (fun j hj ↦ hY j (by omega)), hmw]
    exact hcnt
  · rintro ⟨l, hl, heq⟩
    have hlen : l.length = m - 1 + w := length_of_mem_countedSequence hl
    have hlen2 : (List.ofFn (fun i : Fin (m - 1 + w) ↦ Y i.val)).length = m - 1 + w :=
      List.length_ofFn
    obtain ⟨hl_eq, hlast_eq⟩ := List.append_inj heq (by omega)
    have hlast : Y (m + w - 1) = 1 := by simpa using hlast_eq.symm
    have hcnt : blackBallCount Y (m + w - 1) = m - 1 := by
      rw [← hmw, ← ofFn_mem_countedSequence_iff (fun j hj ↦ hY j (by omega)), ← hl_eq]
      exact hl
    exact ⟨hcnt, hlast⟩

private theorem hittingTime_and_nonneg_iff_ofFn_mem_image {Y : ℕ → ℤ} {m w : ℕ} (hm : 1 ≤ m)
    (hY : ∀ j < m + w, Y j = 1 ∨ Y j = -1) :
    (blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞) ∧
        ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum Y k) ↔
      List.ofFn (fun i : Fin (m + w) ↦ Y i.val) ∈
        (fun l : List ℤ ↦ l ++ [1]) '' (countedSequence (m - 1) w ∩ staysNonnegPrefix) := by
  have hmw : m - 1 + w = m + w - 1 := by omega
  have hofFn : List.ofFn (fun i : Fin (m + w) ↦ Y i.val) =
      List.ofFn (fun i : Fin (m - 1 + w) ↦ Y i.val) ++ [Y (m + w - 1)] := by
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_ofFn]
    by_cases hk : k < m - 1 + w
    · rw [List.getElem_append_left (by simp [hk])]
      simp
    · have hkeq : k = m + w - 1 := by simp at hk1; omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [hkeq]
  rw [blackBallHittingTime_eq_add_iff hm w, hofFn]
  constructor
  · rintro ⟨⟨hcnt, hlast⟩, hnonneg⟩
    refine ⟨List.ofFn (fun i : Fin (m - 1 + w) ↦ Y i.val), ⟨?_, ?_⟩, by rw [hlast]⟩
    · rw [ofFn_mem_countedSequence_iff (fun j hj ↦ hY j (by omega)), hmw]
      exact hcnt
    · rw [prefix_ofFn_iff_walkPrefixSum_nonneg]
      intro k hk
      exact hnonneg k (by omega)
  · rintro ⟨l, ⟨hl, hst⟩, heq⟩
    have hlen : l.length = m - 1 + w := length_of_mem_countedSequence hl
    have hlen2 : (List.ofFn (fun i : Fin (m - 1 + w) ↦ Y i.val)).length = m - 1 + w :=
      List.length_ofFn
    obtain ⟨hl_eq, hlast_eq⟩ := List.append_inj heq (by omega)
    have hlast : Y (m + w - 1) = 1 := by simpa using hlast_eq.symm
    have hcnt : blackBallCount Y (m + w - 1) = m - 1 := by
      rw [← hmw, ← ofFn_mem_countedSequence_iff (fun j hj ↦ hY j (by omega)), ← hl_eq]
      exact hl
    have hnonneg : ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum Y k := by
      rw [← hmw, ← prefix_ofFn_iff_walkPrefixSum_nonneg, ← hl_eq]
      exact hst
    exact ⟨⟨hcnt, hlast⟩, hnonneg⟩

private theorem measurableSet_hittingTime_eq_add {m : ℕ} (hm : 1 ≤ m) (w : ℕ) :
    MeasurableSet {y : ℕ → ℤ | blackBallHittingTime y m = ((m + w : ℕ) : ℕ∞)} := by
  have heq : {y : ℕ → ℤ | blackBallHittingTime y m = ((m + w : ℕ) : ℕ∞)} =
      {y : ℕ → ℤ | blackBallCount y (m + w - 1) = m - 1 ∧ y (m + w - 1) = 1} := by
    ext y; exact blackBallHittingTime_eq_add_iff hm w
  rw [heq]
  have hcnt : Measurable (fun y : ℕ → ℤ ↦ blackBallCount y (m + w - 1)) := by
    have : (fun y : ℕ → ℤ ↦ blackBallCount y (m + w - 1)) =
        (fun l : List ℤ ↦ l.count (1 : ℤ)) ∘
          (fun y : ℕ → ℤ ↦ List.ofFn (fun i : Fin (m + w - 1) ↦ y i.val)) := by
      funext y; exact (count_ofFn_eq_blackBallCount y (m + w - 1)).symm
    rw [this]
    exact (measurable_of_countable _).comp (measurable_prefixList (m + w - 1))
  exact (hcnt (measurableSet_singleton (m - 1))).inter
    ((measurable_pi_apply (m + w - 1)) (measurableSet_singleton (1 : ℤ)))

private theorem measurableSet_walkPrefixSum_nonneg_le (N : ℕ) (c : ℤ) :
    MeasurableSet {y : ℕ → ℤ | ∀ k ≤ N, c ≤ walkPrefixSum y k} := by
  have heq : {y : ℕ → ℤ | ∀ k ≤ N, c ≤ walkPrefixSum y k} =
      ⋂ k ∈ (Finset.range (N + 1) : Set ℕ), {y : ℕ → ℤ | c ≤ walkPrefixSum y k} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ h k (by omega), fun h k hk ↦ h k (by omega)⟩
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
    (measurable_walkPrefixSum_eval k) measurableSet_Ici

/-- **Negative binomial law of $\tau_m$ on the canonical product space** (`main2.tex:146, 179`):
for $p \in [0, 1]$, $m \ge 1$, and $w \ge 0$,
$$\mathbb{P}\{\tau_m = m + w\} = p^m (1 - p)^w \binom{m + w - 1}{m - 1}.$$ -/
theorem infinitePi_blackBallHittingTime_eq_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (w : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p)
        {Y : ℕ → ℤ | blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞)} =
      ENNReal.ofReal (p ^ m * (1 - p) ^ w * ((m + w - 1).choose (m - 1) : ℝ)) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  have hae : {Y : ℕ → ℤ | blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞)} =ᵐ[
      Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p]
      {Y : ℕ → ℤ | List.ofFn (fun i : Fin (m + w) ↦ Y i.val) ∈
        (fun l : List ℤ ↦ l ++ [1]) '' countedSequence (m - 1) w} := by
    filter_upwards [ae_all_rademacher_infinitePi hp0 hp1] with Y hY
    exact hittingTime_eq_add_iff_ofFn_mem_image hm (fun j _ ↦ hY j)
  have hsub : (fun l : List ℤ ↦ l ++ [1]) '' countedSequence (m - 1) w ⊆ countedSequence m w := by
    rintro _ ⟨l, hl, rfl⟩
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [← hm1]
    exact append_singleton_one_mem_countedSequence_iff.mpr hl
  rw [measure_congr hae, infinitePi_prefix_mem_countedSequence_subset hp0 hp1 hsub,
    Measure.count_injective_image (List.append_left_injective [1]), count_countedSequence]
  have hmw : m - 1 + w = m + w - 1 := by omega
  have h1m : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [hmw, mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-- **Negative binomial distribution of $\tau_m$ for any i.i.d. biased Rademacher sequence**
(`main2.tex:146, 179`):
$$\mathbb{P}\{\tau_m = m + w\} = p^m (1 - p)^w \binom{m + w - 1}{m - 1}
  = \mathrm{negativeBinomialWeightReal}(m, p, w).$$ -/
theorem prob_blackBallHittingTime_eq_add {P : Measure Ω}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Y : ℕ → Ω → ℤ}
    (hY_indep : iIndepFun Y P) (hY_law : ∀ k, HasLaw (Y k) (rademacherBiasMeasure p) P)
    {m : ℕ} (hm : 1 ≤ m) (w : ℕ) :
    P.real {ω | blackBallHittingTime (fun j ↦ Y j ω) m = ((m + w : ℕ) : ℕ∞)} =
      p ^ m * (1 - p) ^ w * ((m + w - 1).choose (m - 1) : ℝ) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  have hmap : P.map (fun ω j ↦ Y j ω) =
      Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p := by
    rw [hY_indep.map_fun_eq_infinitePi_map₀' (fun k ↦ (hY_law k).aemeasurable)]
    congr 1; funext k; exact (hY_law k).map_eq
  have hY_aem : AEMeasurable (fun ω j ↦ Y j ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hY_law k).aemeasurable
  have h1m : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpre : {ω | blackBallHittingTime (fun j ↦ Y j ω) m = ((m + w : ℕ) : ℕ∞)} =
      (fun ω j ↦ Y j ω) ⁻¹' {y : ℕ → ℤ | blackBallHittingTime y m = ((m + w : ℕ) : ℕ∞)} := rfl
  rw [measureReal_def, hpre,
    ← Measure.map_apply_of_aemeasurable hY_aem (measurableSet_hittingTime_eq_add hm w), hmap,
    infinitePi_blackBallHittingTime_eq_add hp0 hp1 hm w, ENNReal.toReal_ofReal (by positivity)]

/-- **Joint probability of $\{\tau_m = m + w \wedge S_1 \ge 0, \dots, S_{m+w-1} \ge 0\}$ via the
weak ballot theorem (`Ballot.lean`)** (`main2.tex:148-153, 179-182`). -/
theorem infinitePi_walkPrefixSum_nonneg_inter_blackBallHittingTime {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {m w : ℕ} (hm : 1 ≤ m) (hw : w ≤ m - 1) :
    (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p).real
        {Y : ℕ → ℤ | blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞) ∧
          ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum Y k} =
      p ^ m * (1 - p) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  have hae : {Y : ℕ → ℤ | blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞) ∧
        ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum Y k} =ᵐ[
      Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p]
      {Y : ℕ → ℤ | List.ofFn (fun i : Fin (m + w) ↦ Y i.val) ∈
        (fun l : List ℤ ↦ l ++ [1]) '' (countedSequence (m - 1) w ∩ staysNonnegPrefix)} := by
    filter_upwards [ae_all_rademacher_infinitePi hp0 hp1] with Y hY
    exact hittingTime_and_nonneg_iff_ofFn_mem_image hm (fun j _ ↦ hY j)
  have hsub : (fun l : List ℤ ↦ l ++ [1]) '' (countedSequence (m - 1) w ∩ staysNonnegPrefix) ⊆
      countedSequence m w := by
    rintro _ ⟨l, ⟨hl, _⟩, rfl⟩
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [← hm1]
    exact append_singleton_one_mem_countedSequence_iff.mpr hl
  have h1m : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [measureReal_def, measure_congr hae,
    infinitePi_prefix_mem_countedSequence_subset hp0 hp1 hsub,
    Measure.count_injective_image (List.append_left_injective [1]),
    ENNReal.toReal_mul, count_countedSequence_inter_staysNonnegPrefix_toReal hm hw,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Conditional weak ballot theorem on the hitting-time slice $\{\tau_m = m + w\}$**
(`main2.tex:148, 152`): for any i.i.d. biased Rademacher sequence $(Y_k)$ with $p \in (0, 1)$,
$m \ge 1$, and $0 \le w \le m - 1$,
$$\mathbb{P}\{S_1 \ge 0, \dots, S_{m + w - 1} \ge 0 \mid \tau_m = m + w\} = \frac{m - w}{m}.$$ -/
theorem cond_prob_walkPrefixSum_nonneg_given_blackBallHittingTime {P : Measure Ω}
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Y : ℕ → Ω → ℤ}
    (hY_indep : iIndepFun Y P) (hY_law : ∀ k, HasLaw (Y k) (rademacherBiasMeasure p) P)
    {m w : ℕ} (hm : 1 ≤ m) (hw : w ≤ m - 1) :
    (P[{ω | ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum (fun j ↦ Y j ω) k} |
        {ω | blackBallHittingTime (fun j ↦ Y j ω) m = ((m + w : ℕ) : ℕ∞)}]).toReal =
      ((m : ℝ) - w) / m := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0.le hp1.le
  have hmap : P.map (fun ω j ↦ Y j ω) =
      Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p := by
    rw [hY_indep.map_fun_eq_infinitePi_map₀' (fun k ↦ (hY_law k).aemeasurable)]
    congr 1; funext k; exact (hY_law k).map_eq
  have hY_aem : AEMeasurable (fun ω j ↦ Y j ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hY_law k).aemeasurable
  let A : Set (ℕ → ℤ) := {y | blackBallHittingTime y m = ((m + w : ℕ) : ℕ∞)}
  let B : Set (ℕ → ℤ) := {y | ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum y k}
  have hA_meas : MeasurableSet A := measurableSet_hittingTime_eq_add hm w
  have hB_meas : MeasurableSet B := measurableSet_walkPrefixSum_nonneg_le (m + w - 1) 0
  have hA_null : NullMeasurableSet ((fun ω j ↦ Y j ω) ⁻¹' A) P :=
    (hY_aem.nullMeasurable : NullMeasurable (fun ω j ↦ Y j ω) P) hA_meas
  have hA_val : (P ((fun ω j ↦ Y j ω) ⁻¹' A)).toReal =
      p ^ m * (1 - p) ^ w * ((m + w - 1).choose (m - 1) : ℝ) :=
    prob_blackBallHittingTime_eq_add hp0.le hp1.le hY_indep hY_law hm w
  have hAB_val : (P ((fun ω j ↦ Y j ω) ⁻¹' (A ∩ B))).toReal =
      p ^ m * (1 - p) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) := by
    rw [← Measure.map_apply_of_aemeasurable hY_aem (hA_meas.inter hB_meas), hmap]
    exact infinitePi_walkPrefixSum_nonneg_inter_blackBallHittingTime hp0.le hp1.le hm hw
  have h1m : 0 < 1 - p := sub_pos.mpr hp1
  have hch : (0 : ℝ) < ((m + w - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ m + w - 1)
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  change (P[(fun ω j ↦ Y j ω) ⁻¹' B | (fun ω j ↦ Y j ω) ⁻¹' A]).toReal = _
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hA_null,
    Set.inter_comm, ← Set.preimage_inter, ENNReal.toReal_mul, ENNReal.toReal_inv, hA_val, hAB_val]
  field_simp [hp0.ne', h1m.ne', hch.ne', hm0.ne']

/-- **Total survival probability up to $\tau_m$ on the canonical product space**
(`main2.tex:151-153, 181`): summing the weak-ballot slices over $0 \le w \le m - 1$ gives
$$\mathbb{P}\{\exists N,\, \tau_m = N \wedge \forall k \le N,\, 0 \le S_k\} =
  p^m \sum_{w=0}^{m-1} (1 - p)^w \frac{m - w}{m} \binom{m + w - 1}{m - 1}.$$ -/
theorem infinitePi_walkPrefixSum_nonneg_upto_hittingTime {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p).real
        {Y : ℕ → ℤ | ∃ N : ℕ, blackBallHittingTime Y m = (N : ℕ∞) ∧
          ∀ k ≤ N, 0 ≤ walkPrefixSum Y k} =
      p ^ m * ∑ w ∈ Finset.range m,
        (1 - p) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  let μ := Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p
  let E : ℕ → Set (ℕ → ℤ) := fun w ↦
    {Y | blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞) ∧
      ∀ k ≤ m + w - 1, 0 ≤ walkPrefixSum Y k}
  have hae : {Y : ℕ → ℤ | ∃ N : ℕ, blackBallHittingTime Y m = (N : ℕ∞) ∧
        ∀ k ≤ N, 0 ≤ walkPrefixSum Y k} =ᵐ[μ] ⋃ w ∈ Finset.range m, E w := by
    filter_upwards [ae_all_rademacher_infinitePi hp0 hp1] with Y hY
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, E]
    constructor
    · rintro ⟨N, hN, hS⟩
      have hge : m ≤ N := by
        have hle : ((m : ℕ) : ℕ∞) ≤ blackBallHittingTime Y m := by
          rw [blackBallHittingTime_def]
          refine le_iInf₂ fun k hk ↦ ?_
          rw [Nat.cast_le]
          exact hk.trans (blackBallCount_le Y k)
        exact Nat.cast_le.mp (hle.trans hN.le)
      let w : ℕ := N - m
      have hmw : m + w = N := Nat.add_sub_of_le hge
      rw [← hmw] at hN hS
      have hwlt : w < m :=
        lt_of_blackBallHittingTime_eq_add_of_walkPrefixSum_nonneg hm
          (fun j _ ↦ hY j) hN (hS (m + w - 1) (by omega))
      exact ⟨w, hwlt, hN, fun k hk ↦ hS k (by omega)⟩
    · rintro ⟨w, _, hN, hS⟩
      refine ⟨m + w, hN, fun k hk ↦ ?_⟩
      by_cases hlt : k ≤ m + w - 1
      · exact hS k hlt
      · have hkeq : k = m + w := by omega
        subst hkeq
        have hlast := ((blackBallHittingTime_eq_add_iff hm w).mp hN).2
        have hmw : m + w - 1 + 1 = m + w := by omega
        rw [← hmw, walkPrefixSum_succ, hlast]
        have := hS (m + w - 1) le_rfl
        omega
  have hdisj : PairwiseDisjoint (Finset.range m : Set ℕ) E := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro Y h1 h2
    have heq : m + w₁ = m + w₂ := Nat.cast_inj.mp (h1.1.symm.trans h2.1)
    exact hne (by omega)
  have hmeas : ∀ w ∈ Finset.range m, MeasurableSet (E w) := fun w _ ↦
    (measurableSet_hittingTime_eq_add hm w).inter
      (measurableSet_walkPrefixSum_nonneg_le (m + w - 1) 0)
  change μ.real _ = _
  rw [measureReal_congr hae, measureReal_biUnion_finset hdisj hmeas, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mem_range] at hw
  rw [infinitePi_walkPrefixSum_nonneg_inter_blackBallHittingTime hp0 hp1 hm (by omega)]
  ring

/-! ### Section 2: Shift Recursion of the Rademacher Walk with Head-Start $m - r$ -/

/-- Event that a $\{-1, 1\}$-valued walk hits $r$ black balls in finite time while staying at or
above $-(m - r)$ throughout $[0, \tau_r]$. At $r = m$ this is the survival event
$\{S_1 \ge 0, \dots, S_{\tau_m} \ge 0\}$. -/
def walkSurviveSet (m r : ℕ) : Set (ℕ → ℤ) :=
  {Y | (∀ j, Y j = 1 ∨ Y j = -1) ∧
    ∃ N : ℕ, blackBallHittingTime Y r = (N : ℕ∞) ∧
      ∀ k ≤ N, -((m - r : ℕ) : ℤ) ≤ walkPrefixSum Y k}

/-- Survival probability of `walkSurviveSet m r` under `rademacherBiasMeasure p`. -/
def walkSurviveProb (p : ℝ) (m r : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p).real (walkSurviveSet m r)

private theorem infinitePi_map_head_tail (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1))) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let e : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ Option.rec 0 Nat.succ o
      invFun := fun n ↦ Nat.casesOn n none some
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  have h1 := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ ↦ ℤ)
    (μ := fun _ : ℕ ↦ ν) e
  have h2 := TauCeti.MeasureTheory.Measure.infinitePi_map_none_some
    (X := fun _ : Option ℕ ↦ ℤ) (μ := fun _ : Option ℕ ↦ ν)
  have hcomp : (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1))) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e) =
      fun x : Option ℕ → ℤ ↦ (x none, fun i : ℕ ↦ x (some i)) := by
    funext x
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · change (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e x) (e none) = x none
      simp [MeasurableEquiv.piCongrLeft]
    · change (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e x) (e (some i)) = x (some i)
      simp [MeasurableEquiv.piCongrLeft]
  have hm : Measurable (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  calc
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1)))
      = ((Measure.infinitePi fun _ : Option ℕ ↦ ν).map
            (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℤ) e)).map
          (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1))) := by rw [h1]
    _ = (Measure.infinitePi fun _ : Option ℕ ↦ ν).map
          (fun x : Option ℕ → ℤ ↦ (x none, fun i : ℕ ↦ x (some i))) := by
        rw [Measure.map_map hm (MeasurableEquiv.piCongrLeft _ e).measurable, hcomp]
    _ = ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := h2

private theorem walkPrefixSum_succ_shift (Y : ℕ → ℤ) (k : ℕ) :
    walkPrefixSum Y (k + 1) = Y 0 + walkPrefixSum (fun j ↦ Y (j + 1)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [walkPrefixSum_succ Y (k + 1), ih, walkPrefixSum_succ (fun j ↦ Y (j + 1)) k, add_assoc]

private theorem blackBallCount_succ_shift (Y : ℕ → ℤ) (k : ℕ) :
    blackBallCount Y (k + 1) =
      (if Y 0 = 1 then 1 else 0) + blackBallCount (fun j ↦ Y (j + 1)) k := by
  induction k with
  | zero => simp [blackBallCount_succ]
  | succ k ih =>
      rw [blackBallCount_succ Y (k + 1), ih, blackBallCount_succ (fun j ↦ Y (j + 1)) k, add_assoc]

private theorem blackBallHittingTime_zero (Y : ℕ → ℤ) :
    blackBallHittingTime Y 0 = (0 : ℕ∞) := by
  rw [blackBallHittingTime_def]
  apply le_antisymm
  · exact iInf₂_le (f := fun (k : ℕ) (_ : 0 ≤ blackBallCount Y k) ↦ (k : ℕ∞)) 0 (Nat.zero_le _)
  · exact zero_le

private theorem blackBallHittingTime_succ_shift_of_eq_one {Y : ℕ → ℤ} (h0 : Y 0 = 1)
    (r N : ℕ) :
    blackBallHittingTime Y (r + 1) = ((N + 1 : ℕ) : ℕ∞) ↔
      blackBallHittingTime (fun j ↦ Y (j + 1)) r = (N : ℕ∞) := by
  have hcnt : ∀ k : ℕ, blackBallCount Y (k + 1) = 1 + blackBallCount (fun j ↦ Y (j + 1)) k := by
    intro k; rw [blackBallCount_succ_shift, ite_eq_left h0]
  have hle_iff : ∀ k : ℕ, r + 1 ≤ blackBallCount Y (k + 1) ↔
      r ≤ blackBallCount (fun j ↦ Y (j + 1)) k := by
    intro k; rw [hcnt k]; omega
  constructor
  · intro h
    apply le_antisymm
    · have hN : r + 1 ≤ blackBallCount Y (N + 1) := by
        by_contra hlt
        have hgt : ((N + 2 : ℕ) : ℕ∞) ≤ blackBallHittingTime Y (r + 1) := by
          rw [blackBallHittingTime_def]
          refine le_iInf₂ fun k hk ↦ ?_
          rw [Nat.cast_le]
          by_contra hkle
          have := hk.trans (blackBallCount_mono Y (by omega : k ≤ N + 1))
          omega
        have : N + 2 ≤ N + 1 := Nat.cast_le.mp (hgt.trans h.le)
        omega
      rw [blackBallHittingTime_def]
      exact iInf₂_le N ((hle_iff N).mp hN)
    · rw [blackBallHittingTime_def]
      refine le_iInf₂ fun k hk ↦ ?_
      have h1 : blackBallHittingTime Y (r + 1) ≤ ((k + 1 : ℕ) : ℕ∞) := by
        rw [blackBallHittingTime_def]
        exact iInf₂_le (k + 1) ((hle_iff k).mpr hk)
      have : N + 1 ≤ k + 1 := Nat.cast_le.mp (h.ge.trans h1)
      exact Nat.cast_le.mpr (by omega)
  · intro h
    apply le_antisymm
    · have hN : r ≤ blackBallCount (fun j ↦ Y (j + 1)) N := by
        by_contra hlt
        have hgt : ((N + 1 : ℕ) : ℕ∞) ≤ blackBallHittingTime (fun j ↦ Y (j + 1)) r := by
          rw [blackBallHittingTime_def]
          refine le_iInf₂ fun k hk ↦ ?_
          rw [Nat.cast_le]
          by_contra hkle
          have := hk.trans (blackBallCount_mono (fun j ↦ Y (j + 1)) (by omega : k ≤ N))
          omega
        have : N + 1 ≤ N := Nat.cast_le.mp (hgt.trans h.le)
        omega
      rw [blackBallHittingTime_def]
      exact iInf₂_le (N + 1) ((hle_iff N).mpr hN)
    · rw [blackBallHittingTime_def]
      refine le_iInf₂ fun k hk ↦ ?_
      rcases k with _ | k
      · simp at hk
      · have h1 : blackBallHittingTime (fun j ↦ Y (j + 1)) r ≤ (k : ℕ∞) := by
          rw [blackBallHittingTime_def]
          exact iInf₂_le k ((hle_iff k).mp hk)
        have : N ≤ k := Nat.cast_le.mp (h.ge.trans h1)
        exact Nat.cast_le.mpr (by omega)

private theorem blackBallHittingTime_succ_shift_of_ne_one {Y : ℕ → ℤ} (h0 : Y 0 ≠ 1)
    (r N : ℕ) :
    blackBallHittingTime Y (r + 1) = ((N + 1 : ℕ) : ℕ∞) ↔
      blackBallHittingTime (fun j ↦ Y (j + 1)) (r + 1) = (N : ℕ∞) := by
  have hcnt : ∀ k : ℕ, blackBallCount Y (k + 1) = blackBallCount (fun j ↦ Y (j + 1)) k := by
    intro k; rw [blackBallCount_succ_shift, ite_eq_right h0, zero_add]
  constructor
  · intro h
    apply le_antisymm
    · have hN : r + 1 ≤ blackBallCount Y (N + 1) := by
        by_contra hlt
        have hgt : ((N + 2 : ℕ) : ℕ∞) ≤ blackBallHittingTime Y (r + 1) := by
          rw [blackBallHittingTime_def]
          refine le_iInf₂ fun k hk ↦ ?_
          rw [Nat.cast_le]
          by_contra hkle
          have := hk.trans (blackBallCount_mono Y (by omega : k ≤ N + 1))
          omega
        have : N + 2 ≤ N + 1 := Nat.cast_le.mp (hgt.trans h.le)
        omega
      rw [blackBallHittingTime_def]
      exact iInf₂_le N (hcnt N ▸ hN)
    · rw [blackBallHittingTime_def]
      refine le_iInf₂ fun k hk ↦ ?_
      have h1 : blackBallHittingTime Y (r + 1) ≤ ((k + 1 : ℕ) : ℕ∞) := by
        rw [blackBallHittingTime_def]
        exact iInf₂_le (k + 1) (by rwa [hcnt k])
      have : N + 1 ≤ k + 1 := Nat.cast_le.mp (h.ge.trans h1)
      exact Nat.cast_le.mpr (by omega)
  · intro h
    apply le_antisymm
    · have hN : r + 1 ≤ blackBallCount (fun j ↦ Y (j + 1)) N := by
        by_contra hlt
        have hgt : ((N + 1 : ℕ) : ℕ∞) ≤ blackBallHittingTime (fun j ↦ Y (j + 1)) (r + 1) := by
          rw [blackBallHittingTime_def]
          refine le_iInf₂ fun k hk ↦ ?_
          rw [Nat.cast_le]
          by_contra hkle
          have := hk.trans (blackBallCount_mono (fun j ↦ Y (j + 1)) (by omega : k ≤ N))
          omega
        have : N + 1 ≤ N := Nat.cast_le.mp (hgt.trans h.le)
        omega
      rw [blackBallHittingTime_def]
      exact iInf₂_le (N + 1) (by rwa [hcnt N])
    · rw [blackBallHittingTime_def]
      refine le_iInf₂ fun k hk ↦ ?_
      rcases k with _ | k
      · simp at hk
      · have h1 : blackBallHittingTime (fun j ↦ Y (j + 1)) (r + 1) ≤ (k : ℕ∞) := by
          rw [blackBallHittingTime_def]
          exact iInf₂_le k (hcnt k ▸ hk)
        have : N ≤ k := Nat.cast_le.mp (h.ge.trans h1)
        exact Nat.cast_le.mpr (by omega)

private theorem blackBallHittingTime_ne_zero_of_pos (Y : ℕ → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    blackBallHittingTime Y r ≠ (0 : ℕ∞) := by
  intro h
  have h1 : ((1 : ℕ) : ℕ∞) ≤ blackBallHittingTime Y r := by
    rw [blackBallHittingTime_def]
    refine le_iInf₂ fun k hk ↦ ?_
    rw [Nat.cast_le]
    have := hk.trans (blackBallCount_le Y k)
    omega
  have : 1 ≤ 0 := Nat.cast_le.mp (h1.trans h.le)
  omega

private theorem measurableSet_walkSurviveSet (m r : ℕ) :
    MeasurableSet (walkSurviveSet m r) := by
  have heq : walkSurviveSet m r =
      (⋂ j : ℕ, {Y : ℕ → ℤ | Y j = 1 ∨ Y j = -1}) ∩
      (⋃ N : ℕ, {Y : ℕ → ℤ | blackBallHittingTime Y r = (N : ℕ∞)} ∩
        {Y : ℕ → ℤ | ∀ k ≤ N, -((m - r : ℕ) : ℤ) ≤ walkPrefixSum Y k}) := by
    ext Y
    simp [walkSurviveSet]
  rw [heq]
  refine (MeasurableSet.iInter fun j ↦
    ((measurable_pi_apply j) (measurableSet_singleton (1 : ℤ))).union
      ((measurable_pi_apply j) (measurableSet_singleton (-1 : ℤ)))).inter
    (MeasurableSet.iUnion fun N ↦ ?_)
  have hhit : MeasurableSet {Y : ℕ → ℤ | blackBallHittingTime Y r = (N : ℕ∞)} := by
    rcases r with _ | r'
    · by_cases hN : N = 0
      · subst hN
        have : {Y : ℕ → ℤ | blackBallHittingTime Y 0 = ((0 : ℕ) : ℕ∞)} = Set.univ := by
          ext Y; simp [blackBallHittingTime_zero]
        rw [this]; exact MeasurableSet.univ
      · have : {Y : ℕ → ℤ | blackBallHittingTime Y 0 = (N : ℕ∞)} = ∅ := by
          ext Y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            blackBallHittingTime_zero]
          exact fun h ↦ hN (by simpa using h.symm)
        rw [this]; exact MeasurableSet.empty
    · by_cases hle : r' + 1 ≤ N
      · let w : ℕ := N - (r' + 1)
        have hN_eq : (r' + 1) + w = N := Nat.add_sub_of_le hle
        rw [← hN_eq]
        exact measurableSet_hittingTime_eq_add (Nat.succ_le_succ (Nat.zero_le r')) w
      · have : {Y : ℕ → ℤ | blackBallHittingTime Y (r' + 1) = (N : ℕ∞)} = ∅ := by
          ext Y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have hge : ((r' + 1 : ℕ) : ℕ∞) ≤ blackBallHittingTime Y (r' + 1) := by
            rw [blackBallHittingTime_def]
            refine le_iInf₂ fun k hk ↦ ?_
            rw [Nat.cast_le]
            exact hk.trans (blackBallCount_le Y k)
          have : r' + 1 ≤ N := Nat.cast_le.mp (hge.trans h.le)
          omega
        rw [this]; exact MeasurableSet.empty
  exact hhit.inter (measurableSet_walkPrefixSum_nonneg_le N _)

theorem walkSurviveProb_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    walkSurviveProb p m 0 = 1 := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  unfold walkSurviveProb
  have hae : walkSurviveSet m 0 =ᵐ[Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p]
      Set.univ := by
    rw [ae_eq_univ]
    filter_upwards [ae_all_rademacher_infinitePi hp0 hp1] with Y hY
    refine ⟨hY, 0, blackBallHittingTime_zero Y, fun k hk ↦ ?_⟩
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simp
  rw [measureReal_def, measure_congr hae, measure_univ, ENNReal.toReal_one]

private theorem walkSurviveSet_succ_eq_preimage_self (m : ℕ) :
    walkSurviveSet (m + 1) (m + 1) =
      (fun Y : ℕ → ℤ ↦ (Y 0, fun j ↦ Y (j + 1))) ⁻¹'
        ({(1 : ℤ)} ×ˢ walkSurviveSet (m + 1) m) := by
  ext Y
  simp only [walkSurviveSet, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Nat.sub_self, Nat.cast_zero, neg_zero]
  constructor
  · rintro ⟨hY, N, hN, hS⟩
    rcases N with _ | N'
    · exact (blackBallHittingTime_ne_zero_of_pos Y (Nat.succ_pos m) hN).elim
    · have h0 : Y 0 = 1 := by
        have h1 := hS 1 (by omega)
        simp only [walkPrefixSum_succ, walkPrefixSum_zero, zero_add] at h1
        rcases hY 0 with h | h
        · exact h
        · omega
      refine ⟨h0, fun j ↦ hY (j + 1), N',
        (blackBallHittingTime_succ_shift_of_eq_one h0 m N').mp hN, fun k hk ↦ ?_⟩
      have h1 := hS (k + 1) (Nat.succ_le_succ hk)
      rw [walkPrefixSum_succ_shift, h0] at h1
      omega
  · rintro ⟨h0, hY', N', hN', hS'⟩
    refine ⟨fun j ↦ by cases j with | zero => exact Or.inl h0 | succ j => exact hY' j,
      N' + 1, (blackBallHittingTime_succ_shift_of_eq_one h0 m N').mpr hN', fun k hk ↦ ?_⟩
    rcases k with _ | k'
    · simp
    · rw [walkPrefixSum_succ_shift, h0]
      have h1 := hS' k' (Nat.le_of_succ_le_succ hk)
      omega

private theorem walkSurviveSet_succ_eq_preimage_lt {m r : ℕ} (hr : r < m) :
    walkSurviveSet (m + 1) (r + 1) =
      (fun Y : ℕ → ℤ ↦ (Y 0, fun j ↦ Y (j + 1))) ⁻¹'
        (({(1 : ℤ)} ×ˢ walkSurviveSet (m + 1) r) ∪
          ({(-1 : ℤ)} ×ˢ walkSurviveSet m (r + 1))) := by
  ext Y
  simp only [walkSurviveSet, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hY, N, hN, hS⟩
    rcases N with _ | N'
    · exact (blackBallHittingTime_ne_zero_of_pos Y (Nat.succ_pos r) hN).elim
    · rcases hY 0 with h0 | h0
      · left
        refine ⟨h0, fun j ↦ hY (j + 1), N',
          (blackBallHittingTime_succ_shift_of_eq_one h0 r N').mp hN, fun k hk ↦ ?_⟩
        have h1 := hS (k + 1) (Nat.succ_le_succ hk)
        rw [walkPrefixSum_succ_shift, h0] at h1
        omega
      · right
        have hne : Y 0 ≠ 1 := by omega
        refine ⟨h0, fun j ↦ hY (j + 1), N',
          (blackBallHittingTime_succ_shift_of_ne_one hne r N').mp hN, fun k hk ↦ ?_⟩
        have h1 := hS (k + 1) (Nat.succ_le_succ hk)
        rw [walkPrefixSum_succ_shift, h0] at h1
        omega
  · rintro (⟨h0, hY', N', hN', hS'⟩ | ⟨h0, hY', N', hN', hS'⟩)
    · refine ⟨fun j ↦ by cases j with | zero => exact Or.inl h0 | succ j => exact hY' j,
        N' + 1, (blackBallHittingTime_succ_shift_of_eq_one h0 r N').mpr hN', fun k hk ↦ ?_⟩
      rcases k with _ | k'
      · simp
      · rw [walkPrefixSum_succ_shift, h0]
        have h1 := hS' k' (Nat.le_of_succ_le_succ hk)
        omega
    · have hne : Y 0 ≠ 1 := by omega
      refine ⟨fun j ↦ by cases j with | zero => exact Or.inr h0 | succ j => exact hY' j,
        N' + 1, (blackBallHittingTime_succ_shift_of_ne_one hne r N').mpr hN', fun k hk ↦ ?_⟩
      rcases k with _ | k'
      · simp
      · rw [walkPrefixSum_succ_shift, h0]
        have h1 := hS' k' (Nat.le_of_succ_le_succ hk)
        omega

theorem walkSurviveProb_succ_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    walkSurviveProb p (m + 1) (m + 1) = p * walkSurviveProb p (m + 1) m := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  let μ := Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p
  have hm : Measurable (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  have hS : MeasurableSet ({(1 : ℤ)} ×ˢ walkSurviveSet (m + 1) m) :=
    (measurableSet_singleton _).prod (measurableSet_walkSurviveSet (m + 1) m)
  unfold walkSurviveProb
  change μ.real (walkSurviveSet (m + 1) (m + 1)) = p * μ.real (walkSurviveSet (m + 1) m)
  rw [walkSurviveSet_succ_eq_preimage_self m, measureReal_def, ← Measure.map_apply hm hS,
    infinitePi_map_head_tail, Measure.prod_prod, rademacherBiasMeasure_singleton_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, measureReal_def]

theorem walkSurviveProb_succ_succ_of_lt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m r : ℕ} (hr : r < m) :
    walkSurviveProb p (m + 1) (r + 1) =
      p * walkSurviveProb p (m + 1) r + (1 - p) * walkSurviveProb p m (r + 1) := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  let μ := Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p
  have hm : Measurable (fun Y : ℕ → ℤ ↦ (Y 0, fun j : ℕ ↦ Y (j + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  have hS₁ : MeasurableSet ({(1 : ℤ)} ×ˢ walkSurviveSet (m + 1) r) :=
    (measurableSet_singleton _).prod (measurableSet_walkSurviveSet (m + 1) r)
  have hS₂ : MeasurableSet ({(-1 : ℤ)} ×ˢ walkSurviveSet m (r + 1)) :=
    (measurableSet_singleton _).prod (measurableSet_walkSurviveSet m (r + 1))
  have hdisj : Disjoint ({(1 : ℤ)} ×ˢ walkSurviveSet (m + 1) r)
      ({(-1 : ℤ)} ×ˢ walkSurviveSet m (r + 1)) := by
    rw [Set.disjoint_left]
    rintro ⟨z, _⟩ ⟨h1, _⟩ ⟨h2, _⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    omega
  unfold walkSurviveProb
  change μ.real (walkSurviveSet (m + 1) (r + 1)) =
    p * μ.real (walkSurviveSet (m + 1) r) + (1 - p) * μ.real (walkSurviveSet m (r + 1))
  rw [walkSurviveSet_succ_eq_preimage_lt hr, measureReal_def,
    ← Measure.map_apply hm (hS₁.union hS₂), infinitePi_map_head_tail,
    measure_union hdisj hS₂, Measure.prod_prod, Measure.prod_prod,
    rademacherBiasMeasure_singleton_one, rademacherBiasMeasure_singleton_neg_one,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), measureReal_def, measureReal_def]

theorem walkSurviveProb_self_eq_upto_hittingTime {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    walkSurviveProb p m m =
      (Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p).real
        {Y : ℕ → ℤ | ∃ N : ℕ, blackBallHittingTime Y m = (N : ℕ∞) ∧
          ∀ k ≤ N, 0 ≤ walkPrefixSum Y k} := by
  have : IsProbabilityMeasure (rademacherBiasMeasure p) :=
    isProbabilityMeasure_rademacherBiasMeasure hp0 hp1
  have hae_walk : walkSurviveSet m m =ᵐ[Measure.infinitePi fun _ : ℕ ↦ rademacherBiasMeasure p]
      {Y : ℕ → ℤ | ∃ N : ℕ, blackBallHittingTime Y m = (N : ℕ∞) ∧
        ∀ k ≤ N, 0 ≤ walkPrefixSum Y k} := by
    filter_upwards [ae_all_rademacher_infinitePi hp0 hp1] with Y hY
    simp [walkSurviveSet, hY]
  unfold walkSurviveProb
  rw [measureReal_congr hae_walk]

end Papers.arxiv_2505_12374
