module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Drapeau, Shreya Banerjee, Stefanos
   Kourtis, "Counting with the quantum alternating operator ansatz", arXiv:2503.07720,
   https://arxiv.org/abs/2503.07720, DOI: https://doi.org/10.1088/2058-9565/ae57d6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Postselected Batch Sampling and Finite-Product Concentration

Elementary finite-space second-moment tools and exact postselection batch-sampling laws used by
VQCount (`Papers.arxiv_2503_07720.VQCount`, `main.tex` Algorithm 1 `alg:vqcount` lines 5–11).

## Main definitions

* `Papers.arxiv_2503_07720.collectHits`: extracts all shots falling in a solution set `G`.
* `Papers.arxiv_2503_07720.firstHits`: returns the first `n_s` postselected hits in `K` raw
  shots (or `none` on underflow).
* `Papers.arxiv_2503_07720.postselectBatchPMF`: distribution of `firstHits G n_s` under `K`
  independent draws from `μ`.
* `Papers.arxiv_2503_07720.splitBatch`: splits a batch of `m₁ + m₂` samples into two sub-batches.

## Main results

* `Papers.arxiv_2503_07720.sum_pi_sub_mean_sq`: exact variance formula `|ι| · Var(f)` for i.i.d.
  sums under `Cslib.Probability.PMF.pi`.
* `Papers.arxiv_2503_07720.toOuterMeasure_ge_le_div_sum` and
  `toOuterMeasure_pi_indicator_abs_ge_le`: finite-space Markov and Bernoulli Chebyshev bounds.
* `Papers.arxiv_2503_07720.prob_hits_lt_le_chebyshev`: postselection underflow probability
  `Pr[hits < n_s] ≤ 4 / (K · r)` whenever `2 n_s ≤ K r`.
* `Papers.arxiv_2503_07720.postselectBatchPMF_some_toReal`: exact conditional product law
  `postselectBatchPMF G n_s K μ (some v) = Pr[hits ≥ n_s] · (pi (μ.filter G)) v`.
* `Papers.arxiv_2503_07720.pi_map_splitBatch`: independence of the two sub-batches returned by
  `splitBatch`.
-/

public section

namespace Papers.arxiv_2503_07720

open Finset

/-! ### Finite-product expectation, variance, and Chebyshev inequality -/

private theorem sum_pi_mul_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (h : ι → α → ℝ) :
    ∑ ω : ι → α, (Cslib.Probability.PMF.pi p ω).toReal * ∏ i : ι, h i (ω i) =
      ∏ i : ι, ∑ a : α, (p i a).toReal * h i a := by
  calc
    ∑ ω : ι → α, (Cslib.Probability.PMF.pi p ω).toReal * ∏ i : ι, h i (ω i)
        = ∑ ω : ι → α, ∏ i : ι, ((p i (ω i)).toReal * h i (ω i)) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∑ a : α, (p i a).toReal * h i a :=
          (Fintype.prod_sum fun i a ↦ (p i a).toReal * h i a).symm

/-- Exact variance of a sum of `|ι|` i.i.d. bounded functions under `Cslib.Probability.PMF.pi`. -/
theorem sum_pi_sub_mean_sq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (f : α → ℝ) :
    let M : ℝ := ∑ a : α, (μ a).toReal * f a
    let V : ℝ := ∑ a : α, (μ a).toReal * (f a - M) ^ 2
    ∑ ω : ι → α, (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal *
        ((∑ i : ι, f (ω i)) - (Fintype.card ι : ℝ) * M) ^ 2 =
      (Fintype.card ι : ℝ) * V := by
  intro M V
  let Y : α → ℝ := fun a ↦ f a - M
  have hmeanY : ∑ a : α, (μ a).toReal * Y a = 0 := by
    simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    exact sub_self M
  have hrewrite : ∀ ω : ι → α,
      ((∑ i : ι, f (ω i)) - (Fintype.card ι : ℝ) * M) ^ 2 =
        ∑ i : ι, ∑ j : ι, Y (ω i) * Y (ω j) := by
    intro ω
    have hsub : (∑ i : ι, f (ω i)) - (Fintype.card ι : ℝ) * M = ∑ i : ι, Y (ω i) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsub, sq, Finset.sum_mul_sum]
  have hcross : ∀ (i j : ι), i ≠ j →
      ∑ ω : ι → α, (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal *
        (Y (ω i) * Y (ω j)) = 0 := by
    intro i j hij
    let h : ι → α → ℝ := fun k a ↦ if k = i then Y a else if k = j then Y a else 1
    have hprod : ∀ ω : ι → α, ∏ k : ι, h k (ω k) = Y (ω i) * Y (ω j) := by
      intro ω
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, h k (ω k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h, hki, hkj]
      simp [h, hij.symm, hrest]
    calc
      ∑ ω : ι → α, (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal * (Y (ω i) * Y (ω j))
          = ∑ ω : ι → α, (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal *
              ∏ k : ι, h k (ω k) := by
                refine Finset.sum_congr rfl fun ω _ ↦ by rw [hprod ω]
      _ = ∏ k : ι, ∑ a : α, (μ a).toReal * h k a := sum_pi_mul_prod (fun _ ↦ μ) h
      _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hmeanY])
  calc
    ∑ ω : ι → α, (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal *
        ((∑ i : ι, f (ω i)) - (Fintype.card ι : ℝ) * M) ^ 2
        = ∑ ω : ι → α, ∑ i : ι, ∑ j : ι,
            (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal * (Y (ω i) * Y (ω j)) := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [hrewrite ω, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i : ι, ∑ j : ι, ∑ ω : ι → α,
          (Cslib.Probability.PMF.pi (fun _ : ι ↦ μ) ω).toReal * (Y (ω i) * Y (ω j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : ι, V := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · have hsq : ∀ ω : ι → α, Y (ω i) * Y (ω i) = (f (ω i) - M) ^ 2 := fun ω ↦ by
              simp [Y, sq]
            simp_rw [hsq]
            exact Cslib.Probability.PMF.sum_pi_mul_eval (fun _ : ι ↦ μ) i (fun a ↦ (f a - M) ^ 2)
          · intro j _ hji; exact hcross i j hji.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = (Fintype.card ι : ℝ) * V := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Finite-space Markov inequality for a nonnegative score `g` under a finite `PMF`. -/
theorem toOuterMeasure_ge_le_div_sum {β : Type*} [Fintype β] (p : PMF β)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {b | t ≤ g b}).toReal ≤ (∑ b : β, (p b).toReal * g b) / t := by
  rw [le_div_iff₀ ht, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hb : t ≤ g b
  · simp only [hb, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
  · simp only [hb, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hg b)

/-- Finite-space Chebyshev bound for the number of hits in `S` among `|ι|` i.i.d. draws from `μ`. -/
theorem toOuterMeasure_pi_indicator_abs_ge_le {ι α : Type*} [Fintype ι]
    [Finite α] [DecidableEq α] (μ : PMF α) (S : Finset α) {t : ℝ} (ht : 0 < t) :
    let r : ℝ := (μ.toOuterMeasure (S : Set α)).toReal
    ((Cslib.Probability.PMF.pi fun _ : ι ↦ μ).toOuterMeasure
      {ω : ι → α | t ≤ |((Finset.univ.filter fun i : ι ↦ ω i ∈ S).card : ℝ) -
        (Fintype.card ι : ℝ) * r|}).toReal ≤
      (Fintype.card ι : ℝ) * (r * (1 - r)) / t ^ 2 := by
  classical
  let _ := Fintype.ofFinite α
  intro r
  let f : α → ℝ := fun a ↦ if a ∈ S then 1 else 0
  have hM : ∑ a : α, (μ a).toReal * f a = r := by
    rw [show r = (μ.toOuterMeasure (S : Set α)).toReal from rfl,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  have hV : ∑ a : α, (μ a).toReal * (f a - r) ^ 2 = r * (1 - r) := by
    have hsq : ∀ a : α, (μ a).toReal * (f a - r) ^ 2 =
        (μ a).toReal * f a * (1 - 2 * r) + (μ a).toReal * r ^ 2 := by
      intro a
      by_cases ha : a ∈ S <;> simp only [f, ha, ↓reduceIte] <;> ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    ring
  have hvar := sum_pi_sub_mean_sq (ι := ι) μ f
  dsimp only [] at hvar
  rw [hM, hV] at hvar
  have hevent : {ω : ι → α | t ≤ |((Finset.univ.filter fun i : ι ↦ ω i ∈ S).card : ℝ) -
        (Fintype.card ι : ℝ) * r|} =
      {ω : ι → α | t ^ 2 ≤ ((∑ i : ι, f (ω i)) - (Fintype.card ι : ℝ) * r) ^ 2} := by
    ext ω
    have hcount : (∑ i : ι, f (ω i)) =
        ((Finset.univ.filter fun i : ι ↦ ω i ∈ S).card : ℝ) := by
      simp [f]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcount,
      ← sq_abs (((Finset.univ.filter fun i : ι ↦ ω i ∈ S).card : ℝ) - (Fintype.card ι : ℝ) * r)]
    constructor
    · intro h; nlinarith [abs_nonneg (((Finset.univ.filter fun i : ι ↦ ω i ∈ S).card : ℝ) -
        (Fintype.card ι : ℝ) * r)]
    · intro h; nlinarith [abs_nonneg (((Finset.univ.filter fun i : ι ↦ ω i ∈ S).card : ℝ) -
        (Fintype.card ι : ℝ) * r)]
  rw [hevent]
  have hmarkov := toOuterMeasure_ge_le_div_sum
    (Cslib.Probability.PMF.pi fun _ : ι ↦ μ)
    (fun ω ↦ ((∑ i : ι, f (ω i)) - (Fintype.card ι : ℝ) * r) ^ 2)
    (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ht)
  rwa [hvar] at hmarkov

/-! ### Bounded-budget postselected batch sampling (`alg:vqcount` lines 5–11) -/

/-- Collect all shots in a batch `ω : Fin K → α` that fall in the solution set `G`. -/
def collectHits {α : Type*} [DecidableEq α] (G : Finset α) {K : ℕ} (ω : Fin K → α) : List α :=
  (List.finRange K).filterMap fun j ↦ if ω j ∈ G then some (ω j) else none

/-- Take the first `n_s` postselected hits in `ω`, or return `none` if fewer than `n_s` hits
occurred in `K` raw shots (`alg:vqcount`, lines 5–11). -/
def firstHits {α : Type*} [DecidableEq α] (G : Finset α) (n_s : ℕ) {K : ℕ} (ω : Fin K → α) :
    Option (Fin n_s → α) :=
  let hits := collectHits G ω
  if h : n_s ≤ hits.length then
    some fun i : Fin n_s ↦ hits[i.1]'(lt_of_lt_of_le i.2 h)
  else
    none

/-- Distribution of the first `n_s` postselected solutions collected from `K` independent draws of
`μ` (returning `none` on underflow). -/
noncomputable def postselectBatchPMF {α : Type*} [Finite α] [DecidableEq α]
    (G : Finset α) (n_s K : ℕ) (μ : PMF α) : PMF (Option (Fin n_s → α)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).map (firstHits G n_s)

/-- Split a batch of `m₁ + m₂` samples into the `m₁`-sample branch-selection sub-batch and the
`m₂`-sample probability-estimation sub-batch. -/
def splitBatch {α : Type*} (m₁ m₂ : ℕ) (v : Fin (m₁ + m₂) → α) :
    (Fin m₁ → α) × (Fin m₂ → α) :=
  (fun i ↦ v (Fin.castAdd m₂ i), fun j ↦ v (Fin.natAdd m₁ j))

/-- Splitting an i.i.d. batch of size `m₁ + m₂` yields independent sub-batches of sizes `m₁` and
`m₂`. -/
theorem pi_map_splitBatch {α : Type*} [Finite α] (m₁ m₂ : ℕ) (μ : PMF α) :
    (Cslib.Probability.PMF.pi fun _ : Fin (m₁ + m₂) ↦ μ).map (splitBatch m₁ m₂) =
      (Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ μ).bind fun v₁ ↦
        (Cslib.Probability.PMF.pi fun _ : Fin m₂ ↦ μ).map fun v₂ ↦ (v₁, v₂) := by
  let _ := Fintype.ofFinite α
  ext ⟨v₁, v₂⟩
  rw [PMF.map_apply, Cslib.Probability.PMF.bind_map_prodMk_apply, tsum_fintype]
  have huniq : ∀ v : Fin (m₁ + m₂) → α,
      (v₁, v₂) = splitBatch m₁ m₂ v ↔ v = Fin.addCases v₁ v₂ := by
    intro v
    constructor
    · intro h
      have h1 : v₁ = fun i ↦ v (Fin.castAdd m₂ i) := congrArg Prod.fst h
      have h2 : v₂ = fun j ↦ v (Fin.natAdd m₁ j) := congrArg Prod.snd h
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [h1]
      · simp [h2]
    · rintro rfl
      ext i <;> simp [splitBatch]
  rw [Finset.sum_eq_single (Fin.addCases v₁ v₂)]
  · have hself : (v₁, v₂) = splitBatch m₁ m₂ (Fin.addCases v₁ v₂) := (huniq _).mpr rfl
    simp only [hself, ↓reduceIte, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_add,
      Fin.addCases_left, Fin.addCases_right]
  · intro v _ hv
    have hne : ¬ (v₁, v₂) = splitBatch m₁ m₂ v := fun h ↦ hv ((huniq v).mp h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem filterMap_hit_eq_map_filter {α β : Type*} [DecidableEq α] (G : Finset α)
    (ω : β → α) (l : List β) :
    l.filterMap (fun j ↦ if ω j ∈ G then some (ω j) else none) =
      (l.filter fun j ↦ decide (ω j ∈ G)).map ω := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : ω a ∈ G <;> simp [ha, ih]

private theorem collectHits_eq_map_filter {α : Type*} [DecidableEq α] (G : Finset α) {K : ℕ}
    (ω : Fin K → α) :
    collectHits G ω = ((List.finRange K).filter fun j ↦ decide (ω j ∈ G)).map ω :=
  filterMap_hit_eq_map_filter G ω (List.finRange K)

private theorem collectHits_length_eq_card {α : Type*} [DecidableEq α] (G : Finset α) {K : ℕ}
    (ω : Fin K → α) :
    (collectHits G ω).length = (Finset.univ.filter fun j : Fin K ↦ ω j ∈ G).card := by
  rw [collectHits_eq_map_filter, List.length_map]
  have hnd : ((List.finRange K).filter fun j ↦ decide (ω j ∈ G)).Nodup :=
    (List.nodup_finRange K).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  simp

private theorem mem_G_of_mem_collectHits {α : Type*} [DecidableEq α] (G : Finset α) {K : ℕ}
    (ω : Fin K → α) {a : α} (ha : a ∈ collectHits G ω) : a ∈ G := by
  rw [collectHits_eq_map_filter, List.mem_map] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  simp only [List.mem_filter, decide_eq_true_eq] at hj
  exact hj.2

/-- **Chebyshev postselection underflow bound**: when `2 n_s ≤ K r` for `r ≤ μ(G)` and `0 < K`,
fewer than `n_s` hits occur in `K` i.i.d. draws from `μ` with probability at most `4 / (K r)`. -/
theorem prob_hits_lt_le_chebyshev {α : Type*} [Finite α] [DecidableEq α]
    (G : Finset α) (n_s K : ℕ) (μ : PMF α) {r : ℝ} (hr : 0 < r)
    (hμr : r ≤ (μ.toOuterMeasure (G : Set α)).toReal)
    (hK : 2 * (n_s : ℝ) ≤ (K : ℝ) * r) (hKpos : 0 < K) :
    ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
      {ω | (collectHits G ω).length < n_s}).toReal ≤ 4 / ((K : ℝ) * r) := by
  set p : ℝ := (μ.toOuterMeasure (G : Set α)).toReal
  have hp_pos : 0 < p := lt_of_lt_of_le hr hμr
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have ht_pos : 0 < (K : ℝ) * p / 2 := by positivity
  have hsub : {ω : Fin K → α | (collectHits G ω).length < n_s} ⊆
      {ω : Fin K → α | (K : ℝ) * p / 2 ≤
        |((Finset.univ.filter fun j : Fin K ↦ ω j ∈ G).card : ℝ) - (K : ℝ) * p|} := by
    intro ω hlt
    simp only [Set.mem_ofPred_eq] at hlt ⊢
    rw [collectHits_length_eq_card] at hlt
    have hltR : ((Finset.univ.filter fun j : Fin K ↦ ω j ∈ G).card : ℝ) < (n_s : ℝ) := by
      exact_mod_cast hlt
    have hKp : 2 * (n_s : ℝ) ≤ (K : ℝ) * p := hK.trans (by gcongr)
    rw [le_abs]
    right
    linarith
  have hcheb := toOuterMeasure_pi_indicator_abs_ge_le (ι := Fin K) μ G ht_pos
  dsimp only [] at hcheb
  rw [Fintype.card_fin] at hcheb
  calc
    ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
        {ω | (collectHits G ω).length < n_s}).toReal
        ≤ ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
            {ω : Fin K → α | (K : ℝ) * p / 2 ≤
              |((Finset.univ.filter fun j : Fin K ↦ ω j ∈ G).card : ℝ) - (K : ℝ) * p|}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub
    _ ≤ (K : ℝ) * (p * (1 - p)) / ((K : ℝ) * p / 2) ^ 2 := hcheb
    _ = 4 * (1 - p) / ((K : ℝ) * p) := by field_simp; ring
    _ ≤ 4 / ((K : ℝ) * p) := by
          have h1mp : 4 * (1 - p) ≤ 4 := by linarith
          exact div_le_div_of_nonneg_right h1mp (by positivity)
    _ ≤ 4 / ((K : ℝ) * r) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)

/-- Underflow probability `postselectBatchPMF G n_s K μ none` equals the probability of fewer than
`n_s` hits in `K` shots. -/
theorem postselectBatchPMF_none_toReal {α : Type*} [Finite α] [DecidableEq α]
    (G : Finset α) (n_s K : ℕ) (μ : PMF α) :
    (postselectBatchPMF G n_s K μ none).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
        {ω | (collectHits G ω).length < n_s}).toReal := by
  have h1 : postselectBatchPMF G n_s K μ none =
      (Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
        {ω | (collectHits G ω).length < n_s} := by
    rw [postselectBatchPMF, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hlt : (collectHits G ω).length < n_s
    · have hnot : ¬ n_s ≤ (collectHits G ω).length := not_le.mpr hlt
      simp [firstHits, hnot, hlt]
    · have hge : n_s ≤ (collectHits G ω).length := not_lt.mp hlt
      simp [firstHits, hge, hlt]
  rw [h1]

/-- **Exact conditional product law for postselected batches**: the probability that `K` i.i.d.
draws from `μ` contain at least `n_s` hits in `G` and their first `n_s` hits equal `v` factors as
`Pr[hits ≥ n_s] · (pi (μ.filter G)) v`. -/
theorem postselectBatchPMF_some_toReal {α : Type*} [Finite α] [DecidableEq α]
    (G : Finset α) (n_s K : ℕ) (μ : PMF α)
    (hμG : ∃ a ∈ (G : Set α), a ∈ μ.support) (v : Fin n_s → α) :
    (postselectBatchPMF G n_s K μ (some v)).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
        {ω | n_s ≤ (collectHits G ω).length}).toReal *
      (Cslib.Probability.PMF.pi (fun _ : Fin n_s ↦ μ.filter (G : Set α) hμG) v).toReal := by
  let _ := Fintype.ofFinite α
  let P := Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ
  let ν := μ.filter (G : Set α) hμG
  let r : ℝ := (μ.toOuterMeasure (G : Set α)).toReal
  have hr_pos : 0 < r := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ (G : Set α)).mpr hμG
  by_cases hv : ∀ i : Fin n_s, v i ∈ G
  · have hmap_eq : (postselectBatchPMF G n_s K μ (some v)).toReal =
        ∑ ω : Fin K → α, if firstHits G n_s ω = some v then (P ω).toReal else 0 := by
      have h1 : postselectBatchPMF G n_s K μ (some v) =
          P.toOuterMeasure {ω | firstHits G n_s ω = some v} := by
        rw [postselectBatchPMF, PMF.map_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases h : firstHits G n_s ω = some v
        · simp [h, P]
        · simp [h, Ne.symm h]
      rw [h1, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : firstHits G n_s ω = some v <;> simp [h]
    let pat : (Fin K → α) → (Fin K → Bool) := fun ω j ↦ decide (ω j ∈ G)
    let posList : (Fin K → Bool) → List (Fin K) := fun π ↦ (List.finRange K).filter fun j ↦ π j
    have hpat_len : ∀ ω : Fin K → α, (collectHits G ω).length = (posList (pat ω)).length := by
      intro ω
      rw [collectHits_eq_map_filter, List.length_map]
    have hfiber : ∀ (π : Fin K → Bool),
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ pat ω = π),
          if firstHits G n_s ω = some v then (P ω).toReal else 0) =
        (if n_s ≤ (posList π).length then
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ pat ω = π), (P ω).toReal else 0) *
          (Cslib.Probability.PMF.pi (fun _ : Fin n_s ↦ ν) v).toReal := by
      intro π
      by_cases hπ : n_s ≤ (posList π).length
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hπ hc]
        let idx : Fin n_s → Fin K := fun i ↦ (posList π)[i.1]'(lt_of_lt_of_le i.2 hπ)
        have hnd : (posList π).Nodup := (List.nodup_finRange K).filter _
        have hidx_inj : Function.Injective idx := fun _ _ heq ↦
          Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
        have hidx_true : ∀ i : Fin n_s, π (idx i) = true := fun i ↦
          (List.mem_filter.mp (List.getElem_mem _)).2
        let S_hits : Finset (Fin K) := Finset.univ.image idx
        let g : Fin K → α → ℝ := fun j a ↦
          if h : ∃ i : Fin n_s, idx i = j then
            if a = v (Classical.choose h) then (μ a).toReal else 0
          else
            if decide (a ∈ G) = π j then (μ a).toReal else 0
        let gAll : Fin K → α → ℝ := fun j a ↦
          if decide (a ∈ G) = π j then (μ a).toReal else 0
        have hprod_g : ∀ ω : Fin K → α,
            (∏ j : Fin K, g j (ω j)) =
              if pat ω = π ∧ firstHits G n_s ω = some v then (P ω).toReal else 0 := by
          intro ω
          by_cases hcond : pat ω = π ∧ firstHits G n_s ω = some v
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
            obtain ⟨hωπ, hfh⟩ := hcond
            have hvals : ∀ i : Fin n_s, ω (idx i) = v i := by
              intro i
              have hlen : n_s ≤ (collectHits G ω).length := by
                rw [hpat_len, hωπ]; exact hπ
              simp only [firstHits, hlen, ↓reduceDIte, Option.some.injEq] at hfh
              have hi := congr_fun hfh i
              have hch : collectHits G ω = (posList π).map ω := by
                rw [collectHits_eq_map_filter]
                have hfeq : (fun j : Fin K ↦ decide (ω j ∈ G)) = π := hωπ
                simp only [posList, hfeq]
              have hget : (collectHits G ω)[i.1]'(lt_of_lt_of_le i.2 hlen) = ω (idx i) := by
                simp only [hch, List.getElem_map, idx]
              exact hget.symm.trans hi
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            by_cases hj : ∃ i : Fin n_s, idx i = j
            · simp only [g, hj, ↓reduceDIte]
              have hspec : idx (Classical.choose hj) = j := Classical.choose_spec hj
              have hch_eq : ω j = v (Classical.choose hj) := by
                have := hvals (Classical.choose hj)
                rwa [hspec] at this
              simp [hch_eq]
            · simp only [g, hj, ↓reduceDIte]
              have hpeq : decide (ω j ∈ G) = π j := congr_fun hωπ j
              simp [hpeq]
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]
            by_cases hvals : ∀ i : Fin n_s, ω (idx i) = v i
            · have hne_pat : pat ω ≠ π := by
                intro hωπ
                apply hcond
                refine ⟨hωπ, ?_⟩
                have hlen : n_s ≤ (collectHits G ω).length := by
                  rw [hpat_len, hωπ]; exact hπ
                simp only [firstHits, hlen, ↓reduceDIte, Option.some.injEq]
                ext i
                have hch : collectHits G ω = (posList π).map ω := by
                  rw [collectHits_eq_map_filter]
                  have hfeq : (fun j : Fin K ↦ decide (ω j ∈ G)) = π := hωπ
                  simp only [posList, hfeq]
                have hget : (collectHits G ω)[i.1]'(lt_of_lt_of_le i.2 hlen) = ω (idx i) := by
                  simp only [hch, List.getElem_map, idx]
                rw [hget, hvals i]
              have ⟨j, hj⟩ : ∃ j : Fin K, decide (ω j ∈ G) ≠ π j := by
                by_contra hall
                push Not at hall
                exact hne_pat (funext hall)
              have hj_not : ¬ ∃ i : Fin n_s, idx i = j := by
                rintro ⟨i, rfl⟩
                apply hj
                rw [hvals i, hidx_true i, decide_eq_true_eq]
                exact hv i
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hj_not, hj])
            · push Not at hvals
              obtain ⟨i, hi⟩ := hvals
              have hj : ∃ i' : Fin n_s, idx i' = idx i := ⟨i, rfl⟩
              have hch : Classical.choose hj = i := hidx_inj (Classical.choose_spec hj)
              exact Finset.prod_eq_zero (Finset.mem_univ (idx i)) (by simp [g, hj, hch, hi])
        have hprod_gAll : ∀ ω : Fin K → α,
            (∏ j : Fin K, gAll j (ω j)) = if pat ω = π then (P ω).toReal else 0 := by
          intro ω
          by_cases hωπ : pat ω = π
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hωπ hc,
              Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hpeq : decide (ω j ∈ G) = π j := congr_fun hωπ j
            simp [gAll, hpeq]
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hωπ]
            have ⟨j, hj⟩ : ∃ j : Fin K, decide (ω j ∈ G) ≠ π j := by
              by_contra hall
              push Not at hall
              exact hωπ (funext hall)
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [gAll, hj])
        have hLHS : (∑ ω ∈ Finset.univ.filter (fun ω ↦ pat ω = π),
            if firstHits G n_s ω = some v then (P ω).toReal else 0) =
            ∏ j : Fin K, ∑ a : α, g j a := by
          calc
            (∑ ω ∈ Finset.univ.filter (fun ω ↦ pat ω = π),
                if firstHits G n_s ω = some v then (P ω).toReal else 0)
                = ∑ ω : Fin K → α,
                    if pat ω = π ∧ firstHits G n_s ω = some v then (P ω).toReal else 0 := by
                      rw [Finset.sum_filter]
                      refine Finset.sum_congr rfl fun ω _ ↦ ?_
                      by_cases h1 : pat ω = π <;> by_cases h2 : firstHits G n_s ω = some v <;>
                        simp [h1, h2]
            _ = ∑ ω : Fin K → α, ∏ j : Fin K, g j (ω j) :=
                  Finset.sum_congr rfl fun ω _ ↦ (hprod_g ω).symm
            _ = ∏ j : Fin K, ∑ a : α, g j a := (Fintype.prod_sum g).symm
        have hAll : (∑ ω ∈ Finset.univ.filter (fun ω ↦ pat ω = π), (P ω).toReal) =
            ∏ j : Fin K, ∑ a : α, gAll j a := by
          calc
            (∑ ω ∈ Finset.univ.filter (fun ω ↦ pat ω = π), (P ω).toReal)
                = ∑ ω : Fin K → α, if pat ω = π then (P ω).toReal else 0 := by
                    rw [Finset.sum_filter]
            _ = ∑ ω : Fin K → α, ∏ j : Fin K, gAll j (ω j) :=
                  Finset.sum_congr rfl fun ω _ ↦ (hprod_gAll ω).symm
            _ = ∏ j : Fin K, ∑ a : α, gAll j a := (Fintype.prod_sum gAll).symm
        rw [hLHS, hAll, ← Finset.prod_mul_prod_compl S_hits (fun j ↦ ∑ a : α, g j a),
          ← Finset.prod_mul_prod_compl S_hits (fun j ↦ ∑ a : α, gAll j a)]
        have hcompl_eq : ∏ j ∈ S_hitsᶜ, ∑ a : α, g j a = ∏ j ∈ S_hitsᶜ, ∑ a : α, gAll j a := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjnot : ¬ ∃ i : Fin n_s, idx i = j := by
            rintro ⟨i, rfl⟩
            exact (Finset.mem_compl.mp hj) (Finset.mem_image_of_mem idx (Finset.mem_univ i))
          refine Finset.sum_congr rfl fun a _ ↦ by simp [g, gAll, hjnot]
        have hhits_g : ∏ j ∈ S_hits, ∑ a : α, g j a =
            r ^ n_s * (Cslib.Probability.PMF.pi (fun _ : Fin n_s ↦ ν) v).toReal := by
          rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hidx_inj h),
            Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
            show r ^ n_s = ∏ _i : Fin n_s, r by simp, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hj : ∃ i' : Fin n_s, idx i' = idx i := ⟨i, rfl⟩
          have hch : Classical.choose hj = i := hidx_inj (Classical.choose_spec hj)
          have hsum_single : ∑ a : α, g (idx i) a = (μ (v i)).toReal := by
            rw [Finset.sum_eq_single (v i)]
            · simp [g, hj, hch]
            · intro a _ hav; simp [g, hj, hch, hav]
            · intro h; exact absurd (Finset.mem_univ (v i)) h
          rw [hsum_single, Cslib.Probability.PMF.filter_apply_toReal]
          have hvi : v i ∈ (G : Set α) := hv i
          simp only [hvi, ↓reduceIte]
          rw [show (μ.toOuterMeasure (G : Set α)).toReal = r from rfl]
          field_simp [hr_pos.ne']
        have hhits_gAll : ∏ j ∈ S_hits, ∑ a : α, gAll j a = r ^ n_s := by
          rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hidx_inj h),
            show r ^ n_s = ∏ _i : Fin n_s, r by simp]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have htrue : π (idx i) = true := hidx_true i
          rw [show r = (μ.toOuterMeasure (G : Set α)).toReal from rfl,
            Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [gAll, htrue]
        rw [hcompl_eq, hhits_g, hhits_gAll]
        ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hπ, zero_mul]
        refine Finset.sum_eq_zero fun ω hω ↦ ?_
        have hωπ : pat ω = π := (Finset.mem_filter.mp hω).2
        have hlt : ¬ n_s ≤ (collectHits G ω).length := by rwa [hpat_len, hωπ]
        simp [firstHits, hlt]
    rw [hmap_eq, ← Finset.sum_fiberwise Finset.univ pat
      (fun ω ↦ if firstHits G n_s ω = some v then (P ω).toReal else 0)]
    simp_rw [hfiber]
    rw [← Finset.sum_mul]
    congr 1
    change _ = (P.toOuterMeasure {ω | n_s ≤ (collectHits G ω).length}).toReal
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ pat _)
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases hπ : n_s ≤ (posList π).length
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hπ hc]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hωπ : pat ω = π := (Finset.mem_filter.mp hω).2
      have hge : n_s ≤ (collectHits G ω).length := by rw [hpat_len, hωπ]; exact hπ
      simp [hge]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hπ]
      symm
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hωπ : pat ω = π := (Finset.mem_filter.mp hω).2
      have hge : ¬ n_s ≤ (collectHits G ω).length := by rwa [hpat_len, hωπ]
      simp [hge]
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    have hlhs : postselectBatchPMF G n_s K μ (some v) = 0 := by
      rw [postselectBatchPMF, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases h : some v = firstHits G n_s ω
      · exfalso
        dsimp only [firstHits] at h
        split_ifs at h with hlen
        simp only [Option.some.injEq] at h
        have hvi : v i = (collectHits G ω)[i.1]'(lt_of_lt_of_le i.2 hlen) := congr_fun h i
        exact hi (hvi ▸ mem_G_of_mem_collectHits G ω (List.getElem_mem _))
      · simp [h]
    have hrhs : (Cslib.Probability.PMF.pi (fun _ : Fin n_s ↦ ν) v).toReal = 0 := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Cslib.Probability.PMF.filter_apply_toReal]
      have hnot : v i ∉ (G : Set α) := hi
      simp [hnot]
    rw [hlhs, ENNReal.toReal_zero, hrhs, mul_zero]

end Papers.arxiv_2503_07720
