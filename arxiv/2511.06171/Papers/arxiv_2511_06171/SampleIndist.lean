module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
public import Papers.arxiv_2511_06171.SampleBasics
public import Papers.arxiv_2511_06171.SampleCoupling
public import Cslib.Probability.StatisticalDistance
import Papers.arxiv_2511_06171.Params
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Indistinguishability Between Yes- and No-Distributions

Formalization of Claim 6 (`claim:hehe2`), Claim 7, and Lemma 5 (`claim:samp-distribution-similar`)
of `arXiv:2511.06171` (`sections/Boolean-lower-bound.tex:407-610`).

## Main results

* `Papers.arxiv_2511_06171.claim_hehe2_dist`,
  `Papers.arxiv_2511_06171.claim_hehe2_wellSeparated`: Claim 6 (`claim:hehe2`).
* `Papers.arxiv_2511_06171.claim_vStar_wStar_dist`: Claim 7
  (`sections/Boolean-lower-bound.tex:596-598`).
* `Papers.arxiv_2511_06171.lemma_samp_distribution_similar`: Lemma 5
  (`claim:samp-distribution-similar`), proving both `eq:uv-close` and `eq:vw-close`
  uniformly over all centers `z ∈ {0, 1}^n`.
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology Cslib.Probability.PMF

private theorem card_lt_pairs (m : ℕ) :
    ((univ : Finset (Fin m × Fin m)).filter fun pq => pq.1 < pq.2).card = m.choose 2 := by
  classical
  have hbij := Finset.card_bij (fun pq _ => ({pq.1, pq.2} : Finset (Fin m)))
    (s := (univ : Finset (Fin m × Fin m)).filter fun pq => pq.1 < pq.2)
    (t := (univ : Finset (Fin m)).powersetCard 2)
    (fun pq hpq => mem_powersetCard.2 ⟨subset_univ _,
      card_pair (ne_of_lt (mem_filter.1 hpq).2)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := (mem_filter.1 hp₁).2
      have h2 := (mem_filter.1 hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset _) := heq.symm ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hm1 hm2 hm3
      refine Prod.ext ?_ ?_
      · rcases hm1 with h | h
        · exact h
        · rcases hm3 with h' | h'
          · exact h'.symm
          · exact absurd (h.symm ▸ h' ▸ h1) (not_lt.2 (le_of_lt h2))
      · rcases hm2 with h | h
        · rcases hm1 with h' | h'
          · exact absurd (h.trans h'.symm) (ne_of_gt h1)
          · exact absurd (h ▸ h' ▸ h1) (not_lt.2 (le_of_lt h2))
        · exact h)
    (fun T hT => by
      rw [mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hT.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_filter.2 ⟨mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), mem_filter.2 ⟨mem_univ _, hgt⟩, pair_comm b a⟩)
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

private theorem toOuterMeasure_toReal_le_sum_of_subset_biUnion {α β : Type*}
    (P : PMF α) {s : Finset β} {E : Set α} {F : β → Set α} (hcov : E ⊆ ⋃ b ∈ s, F b) :
    (P.toOuterMeasure E).toReal ≤ ∑ b ∈ s, (P.toOuterMeasure (F b)).toReal := by
  have henn := (MeasureTheory.measure_mono hcov).trans
    (MeasureTheory.measure_biUnion_finset_le (μ := P.toOuterMeasure) s F)
  have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ =>
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
  rwa [ENNReal.toReal_sum (fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htr

private theorem prob_bad1_le (n r s : ℕ) (hr : 10 * r ≤ n) :
    let Pxs := Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
        (hammingBall_nonempty (zeroBitString n) r)) (3 * s)
    (Pxs.toOuterMeasure {xs | ∃ j, xs j ∉ hammingSphere (zeroBitString n) r}).toReal ≤
      3 * (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) := by
  classical
  intro Pxs
  let pB := Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
    (hammingBall_nonempty (zeroBitString n) r)
  have hcov : {xs : Fin (3 * s) → BitString n | ∃ j, xs j ∉ hammingSphere (zeroBitString n) r} ⊆
      ⋃ j ∈ (univ : Finset (Fin (3 * s))), {xs | xs j ∉ hammingSphere (zeroBitString n) r} := by
    intro xs ⟨j, hj⟩; exact Set.mem_iUnion₂.2 ⟨j, mem_univ j, hj⟩
  refine (toOuterMeasure_toReal_le_sum_of_subset_biUnion Pxs hcov).trans ?_
  have hcoord : ∀ j : Fin (3 * s),
      (Pxs.toOuterMeasure {xs | xs j ∉ hammingSphere (zeroBitString n) r}).toReal ≤
        (r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) := by
    intro j
    have hmarg : Pxs.map (fun xs => xs j) = pB := by
      let emb : Fin 1 ↪ Fin (3 * s) := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
      have := iid_map_comp_embedding pB emb
      have h1 : Pxs.map (fun xs => xs j) =
        (Pxs.map (fun xs i => xs (emb i))).map (fun f => f 0) := by
        rw [PMF.map_comp]; rfl
      rw [h1, this]
      ext x; rw [PMF.map_apply, tsum_fintype, sum_eq_single (fun _ => x)]
      · simp [Cslib.Probability.PMF.iid_apply]
      · intro g _ hg
        have hne : x ≠ g 0 := fun h => hg (by funext i; fin_cases i; exact h.symm)
        simp [hne]
      · intro h; exact absurd (mem_univ _) h
    rw [show {xs : Fin (3 * s) → BitString n | xs j ∉ hammingSphere (zeroBitString n) r} =
          (fun xs => xs j) ⁻¹' {x | x ∉ hammingSphere (zeroBitString n) r} from rfl,
      ← PMF.toOuterMeasure_map_apply, hmarg]
    exact prob_ball_not_mem_sphere_le (by omega) (zeroBitString n)
  calc ∑ j : Fin (3 * s),
    (Pxs.toOuterMeasure {xs | xs j ∉ hammingSphere (zeroBitString n) r}).toReal
      ≤ ∑ _j : Fin (3 * s), (r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) :=
        sum_le_sum fun j _ => hcoord j
    _ = 3 * (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

private theorem prob_bad2_le (n r s : ℕ) (hr : 10 * r ≤ n) :
    let Pxs := Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
        (hammingBall_nonempty (zeroBitString n) r)) (3 * s)
    let k₁ := (5 * r ^ 2) / n + 1
    let m := r ^ 2 / n
    (Pxs.toOuterMeasure
      {xs | (∀ j, xs j ∈ hammingSphere (zeroBitString n) r) ∧
        ∃ j₁ j₂ : Fin (3 * s), j₁ < j₂ ∧
          k₁ + m ≤ (bitSupport (xs j₁) ∩ bitSupport (xs j₂)).card}).toReal ≤
      (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
  classical
  intro Pxs k₁ m
  let pB := Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
    (hammingBall_nonempty (zeroBitString n) r)
  let pS := Cslib.Probability.PMF.uniformOfFinset (hammingSphere (zeroBitString n) r)
    (hammingSphere_nonempty (zeroBitString n) (by omega))
  let pairs : Finset (Fin (3 * s) × Fin (3 * s)) := univ.filter fun pq => pq.1 < pq.2
  have hpairs : pairs.card = (3 * s).choose 2 := card_lt_pairs (3 * s)
  have hcov : {xs : Fin (3 * s) → BitString n |
        (∀ j, xs j ∈ hammingSphere (zeroBitString n) r) ∧
        ∃ j₁ j₂ : Fin (3 * s), j₁ < j₂ ∧
          k₁ + m ≤ (bitSupport (xs j₁) ∩ bitSupport (xs j₂)).card} ⊆
      ⋃ pq ∈ pairs,
        {xs | xs pq.1 ∈ hammingSphere (zeroBitString n) r ∧
              xs pq.2 ∈ hammingSphere (zeroBitString n) r ∧
              k₁ + m ≤ (bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card} := by
    intro xs ⟨hall, j₁, j₂, hlt, hov⟩
    exact Set.mem_iUnion₂.2 ⟨(j₁, j₂), mem_filter.2 ⟨mem_univ _, hlt⟩, hall j₁, hall j₂, hov⟩
  refine (toOuterMeasure_toReal_le_sum_of_subset_biUnion Pxs hcov).trans ?_
  have hpair_bound : ∀ pq ∈ pairs,
      (Pxs.toOuterMeasure {xs | xs pq.1 ∈ hammingSphere (zeroBitString n) r ∧
        xs pq.2 ∈ hammingSphere (zeroBitString n) r ∧
        k₁ + m ≤ (bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card}).toReal ≤
        (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := ne_of_lt (mem_filter.1 hpq).2
    let emb : Fin 2 ↪ Fin (3 * s) :=
      ⟨![pq.1, pq.2], fun a b heq => by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hmarg := iid_map_comp_embedding pB emb
    let E2 : Set (Fin 2 → BitString n) :=
      {y | y 0 ∈ hammingSphere (zeroBitString n) r ∧ y 1 ∈ hammingSphere (zeroBitString n) r ∧
        k₁ + m ≤ (bitSupport (y 0) ∩ bitSupport (y 1)).card}
    have hpull : (Pxs.toOuterMeasure {xs | xs pq.1 ∈ hammingSphere (zeroBitString n) r ∧
          xs pq.2 ∈ hammingSphere (zeroBitString n) r ∧
          k₁ + m ≤ (bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card}).toReal =
        ((Cslib.Probability.PMF.iid pB 2).toOuterMeasure E2).toReal := by
      rw [← hmarg, PMF.toOuterMeasure_map_apply]; rfl
    rw [hpull]
    have hcard_ball_ge : (hammingSphere (zeroBitString n) r).card ≤
        (hammingBall (zeroBitString n) r).card :=
      card_le_card (hammingSphere_subset_hammingBall _ _)
    have hle_sphere : ((Cslib.Probability.PMF.iid pB 2).toOuterMeasure E2).toReal ≤
        ((Cslib.Probability.PMF.iid pS 2).toOuterMeasure
          {y | k₁ + m ≤ (bitSupport (y 0) ∩ bitSupport (y 1)).card}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_ofPred_eq]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ E2
      · have hy0 : y 0 ∈ hammingSphere (zeroBitString n) r := hy.1
        have hy1 : y 1 ∈ hammingSphere (zeroBitString n) r := hy.2.1
        have hyB0 : y 0 ∈ hammingBall (zeroBitString n) r :=
          hammingSphere_subset_hammingBall _ _ hy0
        have hyB1 : y 1 ∈ hammingBall (zeroBitString n) r :=
          hammingSphere_subset_hammingBall _ _ hy1
        have hov : k₁ + m ≤ (bitSupport (y 0) ∩ bitSupport (y 1)).card := hy.2.2
        simp only [hy, hov, ↓reduceIte, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_two,
          pB, pS, Cslib.Probability.PMF.uniformOfFinset_apply, hy0, hy1, hyB0, hyB1,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        have hposS : (0 : ℝ) < (hammingSphere (zeroBitString n) r).card := by
          rw [card_hammingSphere]; exact_mod_cast Nat.choose_pos (by omega)
        have hleR : ((hammingSphere (zeroBitString n) r).card : ℝ) ≤
            (hammingBall (zeroBitString n) r).card := by exact_mod_cast hcard_ball_ge
        gcongr
      · simp only [hy, ↓reduceIte]; split_ifs <;> positivity
    refine hle_sphere.trans ?_
    have havg : ((Cslib.Probability.PMF.iid pS 2).toOuterMeasure
        {y | k₁ + m ≤ (bitSupport (y 0) ∩ bitSupport (y 1)).card}).toReal =
        ∑ x₁ : BitString n, (pS x₁).toReal *
          (pS.toOuterMeasure {x₂ | k₁ + m ≤ (bitSupport x₁ ∩ bitSupport x₂).card}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_ofPred_eq]
      let e2 : (Fin 2 → BitString n) ≃ BitString n × BitString n :=
        { toFun := fun y => (y 0, y 1)
          invFun := fun q => ![q.1, q.2]
          left_inv := fun y => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.sum_equiv e2 _ (fun q => if k₁ + m ≤ (bitSupport q.1 ∩ bitSupport q.2).card
          then (pS q.1).toReal * (pS q.2).toReal else 0) (fun y => by
        simp [e2, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_two, ENNReal.toReal_mul]),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun x₁ _ => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
      refine sum_congr rfl fun x₂ _ => by
        simp only [Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [havg]
    calc ∑ x₁ : BitString n, (pS x₁).toReal *
            (pS.toOuterMeasure {x₂ | k₁ + m ≤ (bitSupport x₁ ∩ bitSupport x₂).card}).toReal
        ≤ ∑ x₁ : BitString n, (pS x₁).toReal * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m) := by
          refine sum_le_sum fun x₁ _ => ?_
          by_cases hx₁ : x₁ ∈ hammingSphere (zeroBitString n) r
          · exact mul_le_mul_of_nonneg_left (prob_sphere_overlap_ge_le hr x₁ hx₁)
              ENNReal.toReal_nonneg
          · have h0 : (pS x₁).toReal = 0 := by
              simp [pS, Cslib.Probability.PMF.uniformOfFinset_apply, hx₁]
            simp [h0]
      _ = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
          rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  calc ∑ pq ∈ pairs, (Pxs.toOuterMeasure {xs | xs pq.1 ∈ hammingSphere (zeroBitString n) r ∧
          xs pq.2 ∈ hammingSphere (zeroBitString n) r ∧
          k₁ + m ≤ (bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card}).toReal
      ≤ ∑ _pq ∈ pairs, (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := sum_le_sum hpair_bound
    _ = (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by
        rw [sum_const, hpairs, nsmul_eq_mul]; ring

private theorem prob_bad3_le (n r s t : ℕ) (hn : 4 ≤ n) (hr40 : 40000 ≤ r)
    (hsq : (n : ℝ) ^ (0.5 : ℝ) ≤ (r : ℝ) ^ 2 / (n : ℝ))
    (h7δ : (7 : ℝ) * deltaParam n ≤ 1 / 100000)
    (hrle : (r : ℝ) ≤ deltaParam n * (n : ℝ))
    (xs : Fin (3 * s) → BitString n)
    (hall : ∀ j, xs j ∈ hammingSphere (zeroBitString n) r)
    (hover : ∀ j₁ j₂ : Fin (3 * s), j₁ < j₂ →
      (bitSupport (xs j₁) ∩ bitSupport (xs j₂)).card < (5 * r ^ 2) / n + 1 + r ^ 2 / n) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).toOuterMeasure
      {ζs | ¬ Function.Injective
        (fun j : Fin (3 * s) => partitionIndex (zeroBitString n) ζs (xs j))}).toReal ≤
      (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ t := by
  classical
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let k₁ := (5 * r ^ 2) / n + 1
  let m := r ^ 2 / n
  let pairs : Finset (Fin (3 * s) × Fin (3 * s)) := univ.filter fun pq => pq.1 < pq.2
  have hpairs : pairs.card = (3 * s).choose 2 := card_lt_pairs (3 * s)
  have hcov : {ζs : Fin t → BitString n | ¬ Function.Injective
      (fun j : Fin (3 * s) => partitionIndex (zeroBitString n) ζs (xs j))} ⊆
      ⋃ pq ∈ pairs, {ζs | partitionIndex (zeroBitString n) ζs (xs pq.1) =
        partitionIndex (zeroBitString n) ζs (xs pq.2)} := by
    intro ζs hζs
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hζs
    rcases hζs with ⟨j₁, j₂, heq, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.mem_iUnion₂.2 ⟨(j₁, j₂), mem_filter.2 ⟨mem_univ _, hlt⟩, heq⟩
    · exact Set.mem_iUnion₂.2 ⟨(j₂, j₁), mem_filter.2 ⟨mem_univ _, hgt⟩, heq.symm⟩
  refine (toOuterMeasure_toReal_le_sum_of_subset_biUnion Pζ hcov).trans ?_
  have hpair_sep : ∀ pq ∈ pairs,
      (Pζ.toOuterMeasure {ζs | partitionIndex (zeroBitString n) ζs (xs pq.1) =
        partitionIndex (zeroBitString n) ζs (xs pq.2)}).toReal ≤ (4 / 5 : ℝ) ^ t := by
    intro pq hpq
    have hlt := (mem_filter.1 hpq).2
    have hS1 : (bitSupport (xs pq.1)).card = r := by
      rw [card_bitSupport]; exact mem_hammingSphere.1 (hall pq.1)
    have hS2 : (bitSupport (xs pq.2)).card = r := by
      rw [card_bitSupport]; exact mem_hammingSphere.1 (hall pq.2)
    have hov_le : ((bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card : ℝ) ≤ (r : ℝ) / 100000 := by
      have hlt_nat : (bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card ≤ k₁ + m :=
        (hover pq.1 pq.2 hlt).le
      have hltR : ((bitSupport (xs pq.1) ∩ bitSupport (xs pq.2)).card : ℝ) ≤
        (k₁ : ℝ) + (m : ℝ) := by exact_mod_cast hlt_nat
      have hk1_le : (k₁ : ℝ) ≤ 5 * (r : ℝ) ^ 2 / (n : ℝ) + 1 := by
        have hdiv : (((5 * r ^ 2) / n : ℕ) : ℝ) ≤ 5 * (r : ℝ) ^ 2 / (n : ℝ) := by
          have := Nat.div_mul_le_self (5 * r ^ 2) n
          have hR : (((5 * r ^ 2) / n : ℕ) : ℝ) * (n : ℝ) ≤ 5 * (r : ℝ) ^ 2 := by
            exact_mod_cast this
          exact (le_div_iff₀ (by positivity)).2 hR
        dsimp only [k₁]; push_cast; linarith
      have hm_le : (m : ℝ) ≤ (r : ℝ) ^ 2 / (n : ℝ) := by
        have := Nat.div_mul_le_self (r ^ 2) n
        have hR : ((r ^ 2 / n : ℕ) : ℝ) * (n : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast this
        exact (le_div_iff₀ (by positivity)).2 hR
      have h1_le : (1 : ℝ) ≤ (r : ℝ) ^ 2 / (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (0.5 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        linarith
      have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have h7_le : 7 * ((r : ℝ) ^ 2 / (n : ℝ)) ≤ 7 * deltaParam n * (r : ℝ) := by
        have hdiv : (r : ℝ) ^ 2 / (n : ℝ) ≤ deltaParam n * (r : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have hsum_le : (k₁ : ℝ) + (m : ℝ) ≤ 7 * ((r : ℝ) ^ 2 / (n : ℝ)) := by
        rw [mul_div_assoc] at hk1_le; linarith
      have hmul : 7 * deltaParam n * (r : ℝ) ≤ (r : ℝ) / 100000 := by
        have := mul_le_mul_of_nonneg_right h7δ hrnn; linarith
      linarith
    have hsingle := rademacher_small_overlap_sep_prob hS1 hS2 hr40 hov_le
    have hdot (x : BitString n) (ζ : BitString n) :
        rademacherDot ζ x = ∑ i ∈ bitSupport x, (if ζ i then (1 : ℤ) else -1) :=
      rademacherDot_eq_sum_bitSupport ζ x
    let E : Finset (BitString n) := univ.filter fun ζ =>
      decide (0 ≤ rademacherDot ζ (xs pq.1)) = decide (0 ≤ rademacherDot ζ (xs pq.2))
    have hE_le : (E.card : ℝ) / (Fintype.card (BitString n) : ℝ) ≤ 4 / 5 := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.uniformOfFintype (BitString n))
        {ζ | decide (0 ≤ rademacherDot ζ (xs pq.1)) ≠ decide (0 ≤ rademacherDot ζ (xs pq.2))}
      have hc : ({ζ : BitString n | decide (0 ≤ rademacherDot ζ (xs pq.1)) ≠
          decide (0 ≤ rademacherDot ζ (xs pq.2))})ᶜ = {ζ | ζ ∈ E} := by ext ζ; simp [E]
      have hE_eq : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | ζ ∈ E}).toReal = (E.card : ℝ) / (Fintype.card (BitString n) : ℝ) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
        simp only [Set.mem_ofPred_eq]
        rw [show (univ.filter fun ζ : BitString n => ζ ∈ E) = E by ext ζ; simp]
      rw [hc, hE_eq] at hadd
      have hsingle' : (1 / 5 : ℝ) ≤
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | decide (0 ≤ rademacherDot ζ (xs pq.1)) ≠
              decide (0 ≤ rademacherDot ζ (xs pq.2))}).toReal := by
        simpa only [hdot] using hsingle
      linarith
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_ofPred_eq]
    have hfeq : (univ.filter fun ζs : Fin t → BitString n =>
        partitionIndex (zeroBitString n) ζs (xs pq.1) =
          partitionIndex (zeroBitString n) ζs (xs pq.2)) =
            Fintype.piFinset fun _ : Fin t => E := by
      ext ζs
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, E, funext_iff,
        partitionIndex_apply, xorBitString_zero_right]
    rw [hfeq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hE_le t
  calc ∑ pq ∈ pairs, (Pζ.toOuterMeasure {ζs | partitionIndex (zeroBitString n) ζs (xs pq.1) =
          partitionIndex (zeroBitString n) ζs (xs pq.2)}).toReal
      ≤ ∑ _pq ∈ pairs, (4 / 5 : ℝ) ^ t := sum_le_sum hpair_sep
    _ = (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ t := by
        rw [sum_const, hpairs, nsmul_eq_mul]

private theorem prob_bad_goodEvent_le :
    ∀ᶠ n : ℕ in atTop,
      let r := radiusParam n
      let s := sampleParam n
      let t := hyperplaneParam n
      let Pxs := Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
          (hammingBall_nonempty (zeroBitString n) r)) (3 * s)
      let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
      let G0 : Set ((Fin (3 * s) → BitString n) × (Fin t → BitString n)) :=
        {p | (∀ j : Fin (3 * s), p.1 j ∈ hammingSphere (zeroBitString n) r) ∧
             Function.Injective
               (fun j : Fin (3 * s) => partitionIndex (zeroBitString n) p.2 (p.1 j))}
      ((Pxs.bind fun xs => Pζ.map fun ζs => (xs, ζs)).toOuterMeasure G0ᶜ).toReal ≤
        sampleGoodEventError n := by
  classical
  have hsmall_delta : ∀ᶠ n : ℕ in atTop, (7 : ℝ) * deltaParam n ≤ 1 / 100000 :=
    ((tendsto_deltaParam_zero.const_mul 7).eventually
      (by simpa [mul_zero] using gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000))).mono
      fun _ h => by linarith
  have hr40k : ∀ᶠ n : ℕ in atTop, 40000 ≤ radiusParam n := by
    have hdiv : Tendsto (fun x : ℝ => (Real.logb 2 x) ^ 2 / x) atTop (𝓝 0) := by
      have hhalf := tendsto_logb_two_div_rpow_zero (a := (0.5 : ℝ)) (by norm_num)
      have hsq : Tendsto (fun x : ℝ =>
          (Real.logb 2 x / x ^ (0.5 : ℝ)) * (Real.logb 2 x / x ^ (0.5 : ℝ))) atTop (𝓝 0) := by
        simpa [zero_mul] using hhalf.mul hhalf
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]; norm_num
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.logb 2 x) ^ 2 / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx; positivity
    have hinv := (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hinv.eventually_ge_atTop 80000, eventually_radiusParam_ge_half_delta_mul,
      eventually_ge_atTop 2] with n h80 hhalf _
    dsimp only [Function.comp_apply, Pi.inv_apply] at h80
    have hEq : deltaParam n * (n : ℝ) = ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ))⁻¹ := by
      rw [deltaParam_eq_inv_logb_sq]; field_simp
    have : (40000 : ℝ) ≤ (radiusParam n : ℝ) := by linarith
    exact_mod_cast this
  filter_upwards [eventually_radiusParam_bounds, eventually_radiusParam_sq_div_n_ge,
    hsmall_delta, hr40k, eventually_ge_atTop 4] with n hrb hsq h7δ hr40 hn
  intro r s t Pxs Pζ G0
  let Pjoint := Pxs.bind fun xs => Pζ.map fun ζs => (xs, ζs)
  let k₁ := (5 * r ^ 2) / n + 1
  let m := r ^ 2 / n
  let Bad1 : Set (Fin (3 * s) → BitString n) := {xs | ∃ j, xs j ∉ hammingSphere (zeroBitString n) r}
  let Bad2 : Set (Fin (3 * s) → BitString n) :=
    {xs | (∀ j, xs j ∈ hammingSphere (zeroBitString n) r) ∧
      ∃ j₁ j₂ : Fin (3 * s), j₁ < j₂ ∧ k₁ + m ≤ (bitSupport (xs j₁) ∩ bitSupport (xs j₂)).card}
  let GoodXs : Set (Fin (3 * s) → BitString n) := (Bad1 ∪ Bad2)ᶜ
  have hsub : G0ᶜ ⊆ {p | p.1 ∈ Bad1} ∪ {p | p.1 ∈ Bad2} ∪
      {p | p.1 ∈ GoodXs ∧
        ¬ Function.Injective (fun j => partitionIndex (zeroBitString n) p.2 (p.1 j))} := by
    intro ⟨xs, ζs⟩ hp
    simp only [Set.mem_compl_iff, G0, Set.mem_ofPred_eq, not_and] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq, GoodXs, Set.mem_compl_iff, not_or]
    by_cases h1 : xs ∈ Bad1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : xs ∈ Bad2
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ⟨⟨h1, h2⟩, hp ?_⟩
        intro j; by_contra hj; exact h1 ⟨j, hj⟩
  have hBad1 := prob_bad1_le n r s hrb.2
  have hBad2 := prob_bad2_le n r s hrb.2
  have hBad3 : ∀ xs ∈ GoodXs,
      (Pζ.toOuterMeasure {ζs | ¬ Function.Injective
        (fun j : Fin (3 * s) => partitionIndex (zeroBitString n) ζs (xs j))}).toReal ≤
        (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ t := by
    intro xs hxs
    have h1 : xs ∉ Bad1 := fun h => hxs (Or.inl h)
    have h2 : xs ∉ Bad2 := fun h => hxs (Or.inr h)
    have hall : ∀ j, xs j ∈ hammingSphere (zeroBitString n) r := fun j => by
      by_contra hj; exact h1 ⟨j, hj⟩
    have hover : ∀ j₁ j₂ : Fin (3 * s), j₁ < j₂ →
        (bitSupport (xs j₁) ∩ bitSupport (xs j₂)).card < k₁ + m := fun j₁ j₂ hlt => by
      by_contra hge; exact h2 ⟨hall, j₁, j₂, hlt, not_lt.1 hge⟩
    exact prob_bad3_le n r s t hn hr40 hsq h7δ (radiusParam_le_deltaParam_mul n) xs hall hover
  have hunion : (Pjoint.toOuterMeasure G0ᶜ).toReal ≤
      (Pxs.toOuterMeasure Bad1).toReal + (Pxs.toOuterMeasure Bad2).toReal +
      (Pjoint.toOuterMeasure {p | p.1 ∈ GoodXs ∧
        ¬ Function.Injective (fun j => partitionIndex (zeroBitString n) p.2 (p.1 j))}).toReal := by
    have henn := (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_union_le (μ := Pjoint.toOuterMeasure) _ _).trans
        (add_le_add (MeasureTheory.measure_union_le (μ := Pjoint.toOuterMeasure) _ _) le_rfl))
    have hne_top1 := Cslib.Probability.PMF.toOuterMeasure_ne_top Pjoint {p | p.1 ∈ Bad1}
    have hne_top2 := Cslib.Probability.PMF.toOuterMeasure_ne_top Pjoint {p | p.1 ∈ Bad2}
    have hne_top3 := Cslib.Probability.PMF.toOuterMeasure_ne_top Pjoint
      {p | p.1 ∈ GoodXs ∧
        ¬ Function.Injective (fun j => partitionIndex (zeroBitString n) p.2 (p.1 j))}
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hne_top1, hne_top2⟩, hne_top3⟩) henn
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hne_top1, hne_top2⟩) hne_top3,
      ENNReal.toReal_add hne_top1 hne_top2] at htr
    have hfst : Pjoint.map Prod.fst = Pxs := by
      simp only [Pjoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
      trans Pxs.bind PMF.pure
      · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun xs _ => PMF.map_const _ xs
      · exact PMF.bind_pure Pxs
    have hm1 : (Pjoint.toOuterMeasure {p | p.1 ∈ Bad1}).toReal =
      (Pxs.toOuterMeasure Bad1).toReal := by
      rw [← hfst, PMF.toOuterMeasure_map_apply]; rfl
    have hm2 : (Pjoint.toOuterMeasure {p | p.1 ∈ Bad2}).toReal =
      (Pxs.toOuterMeasure Bad2).toReal := by
      rw [← hfst, PMF.toOuterMeasure_map_apply]; rfl
    rwa [hm1, hm2] at htr
  have h3_bound : (Pjoint.toOuterMeasure {p | p.1 ∈ GoodXs ∧
      ¬ Function.Injective (fun j => partitionIndex (zeroBitString n) p.2 (p.1 j))}).toReal ≤
      (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ t := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    calc ∑ xs, (Pxs xs).toReal * ((Pζ.map fun ζs => (xs, ζs)).toOuterMeasure
            {p | p.1 ∈ GoodXs ∧
              ¬ Function.Injective
                (fun j => partitionIndex (zeroBitString n) p.2 (p.1 j))}).toReal
        ≤ ∑ xs, (Pxs xs).toReal * ((((3 * s).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ t) := by
          refine sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hxs : xs ∈ GoodXs
          · refine le_trans
              (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                (MeasureTheory.measure_mono fun ζs h => h.2)) (hBad3 xs hxs)
          · have : ((fun ζs : Fin t → BitString n => (xs, ζs)) ⁻¹' {p | p.1 ∈ GoodXs ∧
                ¬ Function.Injective
                  (fun j => partitionIndex (zeroBitString n) p.2 (p.1 j))}) = ∅ := by
              ext ζs; simp [hxs]
            rw [this, MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
      _ = (((3 * s).choose 2 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ t := by
          rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [sampleGoodEventError_eq]
  linarith

/-- **Claim 6 (`claim:hehe2`, part 1)**:
`dist ((wJointDist z r t s).map (some × id)) (wStarJointDist z r t s)`
is `o_n(1)` uniformly over `z ∈ {0, 1}^n` (`sections/Boolean-lower-bound.tex:519-520, 583-586`). -/
theorem claim_hehe2_dist :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hr : 1 ≤ radiusParam n) (z : BitString n),
        dist ((wJointDist z (radiusParam n) (hyperplaneParam n) (sampleParam n) hr).map
            fun p => (some p.1, p.2))
          (wStarJointDist z (radiusParam n) (hyperplaneParam n) (sampleParam n)) ≤
          sampleGoodEventError n + Real.exp (-(sampleParam n : ℝ) / 6) := by
  classical
  filter_upwards [prob_bad_goodEvent_le, eventually_sample_and_hyperplane_pos] with n hbad hs hr z
  -- Reduce to `z = 0^n` via `xorEquiv z`.
  let f : Option (Fin (sampleParam n) → BitString n) ×
      ((Fin (hyperplaneParam n) → BitString n) × (BitString (hyperplaneParam n) → Bool)) →
      Option (Fin (sampleParam n) → BitString n) ×
      ((Fin (hyperplaneParam n) → BitString n) × (BitString (hyperplaneParam n) → Bool)) :=
    fun p => (p.1.map (fun u i => xorBitString (u i) z), p.2)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [f] at h1 h2
    refine Prod.ext ?_ h2
    cases hp1 : p₁.1 with
    | none =>
      cases hp2 : p₂.1 with
      | none => rfl
      | some _ => simp [hp1, hp2] at h1
    | some u₁ =>
      cases hp2 : p₂.1 with
      | none => simp [hp1, hp2] at h1
      | some u₂ =>
        simp only [hp1, hp2, Option.map_some, Option.some.injEq] at h1
        congr 1; funext i
        have := congrArg (fun x => xorBitString x z) (congrFun h1 i)
        simpa using this
  have hmapL : ((wJointDist z (radiusParam n) (hyperplaneParam n) (sampleParam n) hr).map
      fun p => (some p.1, p.2)) =
      ((wJointDist (zeroBitString n) (radiusParam n) (hyperplaneParam n) (sampleParam n) hr).map
        fun p => (some p.1, p.2)).map f := by
    rw [wJointDist_eq_map_xor hr z, PMF.map_comp, PMF.map_comp]; rfl
  have hmapR : wStarJointDist z (radiusParam n) (hyperplaneParam n) (sampleParam n) =
      (wStarJointDist (zeroBitString n) (radiusParam n) (hyperplaneParam n)
        (sampleParam n)).map f := by
    simp only [wStarJointDist_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, f]
    -- Push `xorEquiv z` through `iid ballUniform (3*s)`.
    have hball : Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall z (radiusParam n))
          (hammingBall_nonempty z (radiusParam n))) (3 * sampleParam n) =
        (Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) (radiusParam n))
            (hammingBall_nonempty (zeroBitString n) (radiusParam n))) (3 * sampleParam n)).map
          (fun xs j => xorBitString (xs j) z) := by
      simpa [vDist_eq_iid_ball] using
        vDist_eq_map_xor (n := n) (r := radiusParam n) (s := 3 * sampleParam n) z
    rw [hball, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun xs _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ζs _ => ?_
    congr 1; funext a; apply Prod.ext
    · dsimp only
      have hfn : (fun j => noFunction z ζs a (radiusParam n) (xorBitString (xs j) z)) =
          fun j => noFunction (zeroBitString n) ζs a (radiusParam n) (xs j) := by
        funext j
        have := congrFun (noFunction_comp_xor z z ζs a (radiusParam n)) (xs j)
        simpa [xorBitString_self] using this
      rw [hfn]; exact (selectByBits_map_xor xs _ z).symm
    · rfl
  rw [hmapL, hmapR, Cslib.Probability.PMF.dist_map_of_injective _ _ hf_inj,
    dist_wJointDist_wStarJointDist_eq hr (zeroBitString n)]
  -- Bound `Pr[wStar_0 = none]` using the good event `G0`.
  set r := radiusParam n
  set s := sampleParam n
  set t := hyperplaneParam n
  let Pxs := Cslib.Probability.PMF.iid
    (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
      (hammingBall_nonempty (zeroBitString n) r)) (3 * s)
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  let Pjoint := Pxs.bind fun xs => Pζ.map fun ζs => (xs, ζs)
  let G0 : Set ((Fin (3 * s) → BitString n) × (Fin t → BitString n)) :=
    {p | (∀ j : Fin (3 * s), p.1 j ∈ hammingSphere (zeroBitString n) r) ∧
         Function.Injective
           (fun j : Fin (3 * s) => partitionIndex (zeroBitString n) p.2 (p.1 j))}
  have hwstar_eq : wStarDist (zeroBitString n) r t s =
      Pjoint.bind fun p => Pa.map fun a =>
        selectByBits p.1 (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j)) := by
    simp only [wStarDist_eq_map_fst, wStarJointDist_eq_bind, Pjoint, Pxs, Pζ, Pa, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hwstar_eq, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  have hcond_good : ∀ p ∈ G0,
      ((Pa.map fun a => selectByBits p.1
        (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))).toOuterMeasure {none}).toReal ≤
        Real.exp (-(s : ℝ) / 6) := by
    intro ⟨xs, ζs⟩ ⟨hsph, hinj⟩
    let emb : Fin (3 * s) ↪ BitString t :=
      ⟨fun j => partitionIndex (zeroBitString n) ζs (xs j), hinj⟩
    have hmap_a : Pa.map (fun a j => noFunction (zeroBitString n) ζs a r (xs j)) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool) := by
      have hfn : (fun (a : BitString t → Bool) (j : Fin (3 * s)) =>
          noFunction (zeroBitString n) ζs a r (xs j)) = fun a j => a (emb j) := by
        funext a j
        exact noFunction_of_eq (mem_hammingSphere.1 (hsph j))
      rw [hfn]
      exact Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb
    have hrew : (Pa.map fun a =>
          selectByBits xs (fun j => noFunction (zeroBitString n) ζs a r (xs j))) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool)).map (selectByBits xs) := by
      rw [← hmap_a, PMF.map_comp]; rfl
    rw [hrew, PMF.toOuterMeasure_map_apply]
    exact prob_selectByBits_none_le (by omega) xs
  calc ∑ p, (Pjoint p).toReal * ((Pa.map fun a => selectByBits p.1
          (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))).toOuterMeasure {none}).toReal
      ≤ ∑ p, (Pjoint p).toReal * (if p ∈ G0 then Real.exp (-(s : ℝ) / 6) else 1) := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hp
        · exact hcond_good p hp
        · exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    _ = (Pjoint.toOuterMeasure G0).toReal * Real.exp (-(s : ℝ) / 6) +
        (Pjoint.toOuterMeasure G0ᶜ).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ G0
        · have hnot : p ∉ G0ᶜ := fun hc => hc hp
          simp [hp, hnot]
        · have hmem : p ∈ G0ᶜ := hp
          simp [hp, hmem]
    _ ≤ 1 * Real.exp (-(s : ℝ) / 6) + sampleGoodEventError n := by
        gcongr
        exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    _ = sampleGoodEventError n + Real.exp (-(s : ℝ) / 6) := by ring

/-- **Claim 7 (`sections/Boolean-lower-bound.tex:596-598`)**: `dist v* w*` is `o_n(1)` uniformly
over all centers `z ∈ {0, 1}^n`. -/
theorem claim_vStar_wStar_dist :
    ∀ᶠ n : ℕ in atTop,
      ∀ z : BitString n,
        dist (vStarDist z (radiusParam n) (sampleParam n))
          (wStarDist z (radiusParam n) (hyperplaneParam n) (sampleParam n)) ≤
          sampleGoodEventError n := by
  classical
  filter_upwards [prob_bad_goodEvent_le] with n hbad z
  -- Reduce to `z = 0^n`.
  let f : Option (Fin (sampleParam n) → BitString n) →
      Option (Fin (sampleParam n) → BitString n) :=
    Option.map (fun u i => xorBitString (u i) z)
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some _ => simp [f] at heq
    | some u₁ =>
      cases o₂ with
      | none => simp [f] at heq
      | some u₂ =>
        simp only [f, Option.map_some, Option.some.injEq] at heq
        congr 1; funext i
        have := congrArg (fun x => xorBitString x z) (congrFun heq i)
        simpa using this
  have hv_map : vStarDist z (radiusParam n) (sampleParam n) =
      (vStarDist (zeroBitString n) (radiusParam n) (sampleParam n)).map f := by
    have hball : Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall z (radiusParam n))
          (hammingBall_nonempty z (radiusParam n))) (3 * sampleParam n) =
        (Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) (radiusParam n))
            (hammingBall_nonempty (zeroBitString n) (radiusParam n))) (3 * sampleParam n)).map
          (fun xs j => xorBitString (xs j) z) := by
      simpa [vDist_eq_iid_ball] using
        vDist_eq_map_xor (n := n) (r := radiusParam n) (s := 3 * sampleParam n) z
    simp only [vStarDist_eq_bind, hball, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun xs _ => ?_
    congr 1; funext b; exact (selectByBits_map_xor xs b z).symm
  have hw_map : wStarDist z (radiusParam n) (hyperplaneParam n) (sampleParam n) =
      (wStarDist (zeroBitString n) (radiusParam n) (hyperplaneParam n) (sampleParam n)).map f := by
    have hball : Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (hammingBall z (radiusParam n))
          (hammingBall_nonempty z (radiusParam n))) (3 * sampleParam n) =
        (Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) (radiusParam n))
            (hammingBall_nonempty (zeroBitString n) (radiusParam n))) (3 * sampleParam n)).map
          (fun xs j => xorBitString (xs j) z) := by
      simpa [vDist_eq_iid_ball] using
        vDist_eq_map_xor (n := n) (r := radiusParam n) (s := 3 * sampleParam n) z
    simp only [wStarDist_eq_map_fst, wStarJointDist_eq_bind, hball, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun xs _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ζs _ => ?_
    congr 1; funext a
    have hfn : (fun j => noFunction z ζs a (radiusParam n) (xorBitString (xs j) z)) =
        fun j => noFunction (zeroBitString n) ζs a (radiusParam n) (xs j) := by
      funext j
      have := congrFun (noFunction_comp_xor z z ζs a (radiusParam n)) (xs j)
      simpa [xorBitString_self] using this
    rw [hfn]; exact (selectByBits_map_xor xs _ z).symm
  rw [hv_map, hw_map, Cslib.Probability.PMF.dist_map_of_injective _ _ hf_inj]
  -- Compare `vStarDist 0^n` and `wStarDist 0^n` by binding over `(xs, ζs)` and applying `G0`.
  set r := radiusParam n
  set s := sampleParam n
  set t := hyperplaneParam n
  let Pxs := Cslib.Probability.PMF.iid
    (Cslib.Probability.PMF.uniformOfFinset (hammingBall (zeroBitString n) r)
      (hammingBall_nonempty (zeroBitString n) r)) (3 * s)
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  let Pb := Cslib.Probability.PMF.uniformOfFintype (Fin (3 * s) → Bool)
  let Pjoint := Pxs.bind fun xs => Pζ.map fun ζs => (xs, ζs)
  let G0 : Set ((Fin (3 * s) → BitString n) × (Fin t → BitString n)) :=
    {p | (∀ j : Fin (3 * s), p.1 j ∈ hammingSphere (zeroBitString n) r) ∧
         Function.Injective
           (fun j : Fin (3 * s) => partitionIndex (zeroBitString n) p.2 (p.1 j))}
  have hv_bind : vStarDist (zeroBitString n) r s =
      Pjoint.bind fun p => Pb.map (selectByBits p.1) := by
    simp only [vStarDist_eq_bind, Pjoint, Pxs, Pζ, Pb, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun xs _ => ?_
    rw [PMF.bind_map]
    exact (PMF.bind_const Pζ _).symm
  have hw_bind : wStarDist (zeroBitString n) r t s =
      Pjoint.bind fun p => Pa.map fun a =>
        selectByBits p.1 (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j)) := by
    simp only [wStarDist_eq_map_fst, wStarJointDist_eq_bind, Pjoint, Pxs, Pζ, Pa, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have heq_on : ∀ p ∈ G0,
      Pa.map (fun a => selectByBits p.1 (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))) =
        Pb.map (selectByBits p.1) := by
    intro ⟨xs, ζs⟩ ⟨hsph, hinj⟩
    let emb : Fin (3 * s) ↪ BitString t :=
      ⟨fun j => partitionIndex (zeroBitString n) ζs (xs j), hinj⟩
    have hfn : (fun (a : BitString t → Bool) (j : Fin (3 * s)) =>
        noFunction (zeroBitString n) ζs a r (xs j)) = fun a j => a (emb j) := by
      funext a j; exact noFunction_of_eq (mem_hammingSphere.1 (hsph j))
    have hmap : Pa.map (fun a j => noFunction (zeroBitString n) ζs a r (xs j)) = Pb := by
      rw [hfn]; exact Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb
    rw [← hmap, PMF.map_comp]; rfl
  -- Bound `dist (Pjoint.bind k₁) (Pjoint.bind k₂)` by `Pr[G0ᶜ]` via `dist_eq`.
  rw [hv_bind, hw_bind]
  have hdist_bind : dist (Pjoint.bind fun p => Pb.map (selectByBits p.1))
      (Pjoint.bind fun p => Pa.map fun a =>
        selectByBits p.1 (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))) ≤
      (Pjoint.toOuterMeasure G0ᶜ).toReal := by
    rw [Cslib.Probability.PMF.dist_eq]
    have hsum : ∑ o : Option (Fin s → BitString n),
        |((Pjoint.bind fun p => Pb.map (selectByBits p.1)) o).toReal -
          ((Pjoint.bind fun p => Pa.map fun a =>
            selectByBits p.1
              (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))) o).toReal| ≤
        ∑ p, (Pjoint p).toReal * (2 * if p ∈ G0ᶜ then (1 : ℝ) else 0) := by
      have hpt : ∀ o, |((Pjoint.bind fun p => Pb.map (selectByBits p.1)) o).toReal -
          ((Pjoint.bind fun p => Pa.map fun a =>
            selectByBits p.1
              (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))) o).toReal| ≤
          ∑ p, (Pjoint p).toReal * |(Pb.map (selectByBits p.1) o).toReal -
            (Pa.map (fun a => selectByBits p.1
              (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j))) o).toReal| := by
        intro o
        rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
          ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine (sum_le_sum fun o _ => hpt o).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hp : p ∈ G0
      · have hnot : p ∉ G0ᶜ := fun hc => hc hp
        simp [heq_on p hp, hnot]
      · have hmem : p ∈ G0ᶜ := hp
        simp only [hmem, ↓reduceIte, mul_one]
        have hd := Cslib.Probability.PMF.dist_le_one (Pb.map (selectByBits p.1))
          (Pa.map fun a => selectByBits p.1
            (fun j => noFunction (zeroBitString n) p.2 a r (p.1 j)))
        rw [Cslib.Probability.PMF.dist_eq] at hd
        linarith
    have h2 : ∑ p, (Pjoint p).toReal * (2 * if p ∈ G0ᶜ then (1 : ℝ) else 0) =
        2 * (Pjoint.toOuterMeasure G0ᶜ).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
      refine sum_congr rfl fun p _ => by split_ifs <;> ring
    linarith
  exact hdist_bind.trans hbad

/-- **Claim 6 (`claim:hehe2`, part 2)**: under `wJointDist`, every sample lies in `Sphere_r(z)`
and satisfies `|ζ_j · (w^i ⊕ z)| ≥ n^{0.49}` for all `i, j` with probability `1 - o_n(1)`,
uniformly over `z ∈ {0, 1}^n` (`sections/Boolean-lower-bound.tex:521-527, 583-594`). -/
theorem claim_hehe2_wellSeparated :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hr : 1 ≤ radiusParam n) (z : BitString n),
        ((wJointDist z (radiusParam n) (hyperplaneParam n) (sampleParam n) hr).toOuterMeasure
          {p | ¬ IsWellSeparatedSample z (radiusParam n) p.1 p.2.1}).toReal ≤
          2 * (sampleGoodEventError n + Real.exp (-(sampleParam n : ℝ) / 6)) +
          3 * (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)) +
          3 * (sampleParam n : ℝ) * (hyperplaneParam n : ℝ) *
            (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((radiusParam n : ℝ) + 1)) := by
  classical
  filter_upwards [claim_hehe2_dist, eventually_radiusParam_bounds] with n hdist hrb
  set r := radiusParam n
  set s := sampleParam n
  set t := hyperplaneParam n
  intro hr z
  let W := wJointDist z r t s hr
  let WS := wStarJointDist z r t s
  let BadW : Set ((Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool))) :=
    {p | ¬ IsWellSeparatedSample z r p.1 p.2.1}
  let BadWS :
      Set (Option (Fin s → BitString n) × ((Fin t → BitString n) × (BitString t → Bool))) :=
    {q | match q.1 with
         | none => True
         | some w => ¬ IsWellSeparatedSample z r w q.2.1}
  -- Step 1: Compare `Pr_W[BadW]` with `Pr_WS[BadWS]` via `abs_toOuterMeasure_toReal_sub_le_dist`.
  have hstep1 : (W.toOuterMeasure BadW).toReal ≤
      (WS.toOuterMeasure BadWS).toReal +
        dist (W.map fun p => (some p.1, p.2)) WS := by
    have hpre : (W.toOuterMeasure BadW).toReal =
        ((W.map fun p => (some p.1, p.2)).toOuterMeasure BadWS).toReal := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    have habs := Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
      (W.map fun p => (some p.1, p.2)) WS BadWS
    linarith [(abs_le.1 habs).2]
  -- Step 2: Bound `Pr_WS[BadWS]` via the `3s` draws `xs` and `t` hyperplanes `ζs`.
  let Pxs := Cslib.Probability.PMF.iid
    (Cslib.Probability.PMF.uniformOfFinset (hammingBall z r) (hammingBall_nonempty z r)) (3 * s)
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  -- Whenever `selectByBits xs b = some w`, every `w i` is one of the `xs j`.
  have hmem_xs : ∀ (xs : Fin (3 * s) → BitString n) (b : Fin (3 * s) → Bool) (w : Fin s →
    BitString n),
      selectByBits xs b = some w → ∀ i : Fin s, ∃ j : Fin (3 * s), w i = xs j :=
    fun _ _ _ hsel i => selectByBits_some_mem hsel i
  have hstep2 : (WS.toOuterMeasure BadWS).toReal ≤
      (WS.toOuterMeasure {q | q.1 = none}).toReal +
      3 * (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) +
      3 * (s : ℝ) * (t : ℝ) * (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) + 1)) := by
    -- Split `BadWS` into `q.1 = none`, `∃ j, xs j ∉ Sphere`, and `∀ j, xs j ∈ Sphere ∧ ∃ j k, |ζ_k
    -- · (xs j ⊕ z)| < n^{0.49}`.
    let Pjoint := Pxs.bind fun xs => Pζ.map fun ζs => (xs, ζs)
    -- Bound the `some w` part directly on `(xs, ζs, a)`.
    let BadSome : Set (Option (Fin s → BitString n) × ((Fin t → BitString n) × (BitString t →
      Bool))) :=
      {q | ∃ w, q.1 = some w ∧ ¬ IsWellSeparatedSample z r w q.2.1}
    have hcov_ws : BadWS ⊆ {q | q.1 = none} ∪ BadSome := by
      intro ⟨o, p⟩ ho
      cases o with
      | none => exact Or.inl rfl
      | some w => exact Or.inr ⟨w, rfl, ho⟩
    have hsplit_ws : (WS.toOuterMeasure BadWS).toReal ≤
        (WS.toOuterMeasure {q | q.1 = none}).toReal + (WS.toOuterMeasure BadSome).toReal := by
      have henn := (MeasureTheory.measure_mono hcov_ws).trans
        (MeasureTheory.measure_union_le (μ := WS.toOuterMeasure) _ _)
      have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top WS {q | q.1 = none}
      have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top WS BadSome
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) henn
      rwa [ENNReal.toReal_add hne1 hne2] at htr
    -- Now bound `WS.toOuterMeasure BadSome` by `Pr[∃ j, xs j ∉ Sphere] + Pr[∀ j, xs j ∈ Sphere ∧ ∃
    -- j k, |ζ_k · (xs j ⊕ z)| < n^{0.49}]`.
    let E_sph : Set (Fin (3 * s) → BitString n) := {xs | ∃ j, xs j ∉ hammingSphere z r}
    let E_dot : Set ((Fin (3 * s) → BitString n) × (Fin t → BitString n)) :=
      {p | (∀ j, p.1 j ∈ hammingSphere z r) ∧
        ∃ (j : Fin (3 * s)) (k : Fin t),
          |(rademacherDot (p.2 k) (xorBitString (p.1 j) z) : ℝ)| < (n : ℝ) ^ (0.49 : ℝ)}
    have hsome_le : (WS.toOuterMeasure BadSome).toReal ≤
        (Pxs.toOuterMeasure E_sph).toReal + (Pjoint.toOuterMeasure E_dot).toReal := by
      have hws_bind : WS = Pjoint.bind fun p => Pa.map fun a =>
          (selectByBits p.1 (fun j => noFunction z p.2 a r (p.1 j)), (p.2, a)) := by
        simp only [WS, wStarJointDist_eq_bind, Pjoint, Pxs, Pζ, Pa, PMF.bind_bind, PMF.bind_map,
          Function.comp_def]
      rw [hws_bind, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      have hpt : ∀ p, ((Pa.map fun a =>
          (selectByBits p.1 (fun j => noFunction z p.2 a r (p.1 j)), (p.2,
            a))).toOuterMeasure BadSome).toReal ≤
          (if p.1 ∈ E_sph then (1 : ℝ) else 0) + (if p ∈ E_dot then 1 else 0) := by
        intro ⟨xs, ζs⟩
        by_cases h1 : xs ∈ E_sph
        · simp only [h1, ↓reduceIte]
          linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_le_one
            (Pa.map fun a => (selectByBits xs (fun j => noFunction z ζs a r (xs j)), (ζs,
              a))) BadSome,
            (show (0 : ℝ) ≤ if (xs, ζs) ∈ E_dot then 1 else 0 by split_ifs <;> norm_num)]
        · by_cases h2 : (xs, ζs) ∈ E_dot
          · simp only [h1, h2, ↓reduceIte, zero_add]
            exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
          · -- Neither `E_sph` nor `E_dot` holds: `BadSome` has probability `0`!
            have hall_sph : ∀ j, xs j ∈ hammingSphere z r := fun j => by
              by_contra hj; exact h1 ⟨j, hj⟩
            have hall_dot : ∀ j k, (n : ℝ) ^ (0.49 : ℝ) ≤
                |(rademacherDot (ζs k) (xorBitString (xs j) z) : ℝ)| := fun j k => by
              by_contra hlt; exact h2 ⟨hall_sph, j, k, not_le.1 hlt⟩
            have hzero : ((Pa.map fun a => (selectByBits xs
                (fun j => noFunction z ζs a r (xs j)), (ζs, a))).toOuterMeasure BadSome).toReal =
                  0 := by
              rw [PMF.toOuterMeasure_map_apply]
              have hemp : ((fun a => (selectByBits xs (fun j => noFunction z ζs a r (xs j)), (ζs,
                a))) ⁻¹'
                  BadSome) = ∅ := by
                ext a
                simp only [Set.mem_preimage, BadSome, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                  iff_false, not_exists, not_and]
                intro w hsel hbad; apply hbad
                refine IsWellSeparatedSample.mk (fun i => ?_) (fun i k => ?_)
                · obtain ⟨j, hj⟩ := hmem_xs xs _ w hsel i; rw [hj]; exact hall_sph j
                · obtain ⟨j, hj⟩ := hmem_xs xs _ w hsel i; rw [hj]; exact hall_dot j k
              rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
            rw [hzero]; simp [h1, h2]
      calc ∑ p, (Pjoint p).toReal * ((Pa.map fun a =>
              (selectByBits p.1 (fun j => noFunction z p.2 a r (p.1 j)), (p.2,
                a))).toOuterMeasure BadSome).toReal
          ≤ ∑ p, (Pjoint p).toReal * ((if p.1 ∈ E_sph then (1 : ℝ) else 0) +
              (if p ∈ E_dot then 1 else 0)) :=
            sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpt p) ENNReal.toReal_nonneg
        _ = (Pxs.toOuterMeasure E_sph).toReal + (Pjoint.toOuterMeasure E_dot).toReal := by
            have hfst : Pjoint.map Prod.fst = Pxs := by
              simp only [Pjoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
              trans Pxs.bind PMF.pure
              · refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun xs _ =>
                  PMF.map_const _ xs
              · exact PMF.bind_pure Pxs
            have hm1 : (Pxs.toOuterMeasure E_sph).toReal =
                (Pjoint.toOuterMeasure {p | p.1 ∈ E_sph}).toReal := by
              rw [← hfst, PMF.toOuterMeasure_map_apply]; rfl
            rw [hm1, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
              Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← sum_add_distrib]
            refine sum_congr rfl fun p _ => by
              simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
    -- Bound `Pxs[E_sph]` and `Pjoint[E_dot]`.
    have hEsph : (Pxs.toOuterMeasure E_sph).toReal ≤
      3 * (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) := by
      have hcov : E_sph ⊆
          ⋃ j ∈ (univ : Finset (Fin (3 * s))), {xs | xs j ∉ hammingSphere z r} := by
        intro xs ⟨j, hj⟩; exact Set.mem_iUnion₂.2 ⟨j, mem_univ j, hj⟩
      refine (toOuterMeasure_toReal_le_sum_of_subset_biUnion Pxs hcov).trans ?_
      have hcoord : ∀ j : Fin (3 * s),
          (Pxs.toOuterMeasure {xs | xs j ∉ hammingSphere z r}).toReal ≤
            (r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) := by
        intro j
        let pB := Cslib.Probability.PMF.uniformOfFinset (hammingBall z r)
          (hammingBall_nonempty z r)
        have hmarg : Pxs.map (fun xs => xs j) = pB := by
          let emb : Fin 1 ↪ Fin (3 * s) := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
          have := iid_map_comp_embedding pB emb
          have h1 : Pxs.map (fun xs => xs j) =
            (Pxs.map (fun xs i => xs (emb i))).map (fun f => f 0) := by
            rw [PMF.map_comp]; rfl
          rw [h1, this]
          ext x; rw [PMF.map_apply, tsum_fintype, sum_eq_single (fun _ => x)]
          · simp [Cslib.Probability.PMF.iid_apply]
          · intro g _ hg
            have hne : x ≠ g 0 := fun h => hg (by funext i; fin_cases i; exact h.symm)
            simp [hne]
          · intro h; exact absurd (mem_univ _) h
        rw [show {xs : Fin (3 * s) → BitString n | xs j ∉ hammingSphere z r} =
              (fun xs => xs j) ⁻¹' {x | x ∉ hammingSphere z r} from rfl,
          ← PMF.toOuterMeasure_map_apply, hmarg]
        exact prob_ball_not_mem_sphere_le (by omega) z
      calc ∑ j : Fin (3 * s), (Pxs.toOuterMeasure {xs | xs j ∉ hammingSphere z r}).toReal
          ≤ ∑ _j : Fin (3 * s), (r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) :=
            sum_le_sum fun j _ => hcoord j
        _ = 3 * (s : ℝ) * ((r : ℝ) / ((n : ℝ) - (r : ℝ) + 1)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hEdot : (Pjoint.toOuterMeasure E_dot).toReal ≤
        3 * (s : ℝ) * (t : ℝ) * (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) + 1)) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      calc ∑ xs, (Pxs xs).toReal * ((Pζ.map fun ζs => (xs, ζs)).toOuterMeasure E_dot).toReal
          ≤ ∑ xs, (Pxs xs).toReal * (3 * (s : ℝ) * (t : ℝ) *
              (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) + 1))) := by
            refine sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [PMF.toOuterMeasure_map_apply]
            by_cases hall : ∀ j, xs j ∈ hammingSphere z r
            · have hcov : ((fun ζs => (xs, ζs)) ⁻¹' E_dot) ⊆
                  ⋃ jk ∈ (univ : Finset (Fin (3 * s) × Fin t)),
                    {ζs | |(rademacherDot (ζs jk.2) (xorBitString (xs jk.1) z) : ℝ)| <
                      (n : ℝ) ^ (0.49 : ℝ)} := by
                intro ζs ⟨_, j, k, hlt⟩; exact Set.mem_iUnion₂.2 ⟨(j, k), mem_univ _, hlt⟩
              refine (toOuterMeasure_toReal_le_sum_of_subset_biUnion Pζ hcov).trans ?_
              have hjk : ∀ jk : Fin (3 * s) × Fin t,
                  (Pζ.toOuterMeasure
                    {ζs | |(rademacherDot (ζs jk.2) (xorBitString (xs jk.1) z) : ℝ)| <
                    (n : ℝ) ^ (0.49 : ℝ)}).toReal ≤
                    ((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) + 1) := by
                intro ⟨j, k⟩
                have hmarg : Pζ.map (fun ζs => ζs k) =
                    Cslib.Probability.PMF.uniformOfFintype (BitString n) := by
                  let emb : Fin 1 ↪ Fin t := ⟨fun _ => k, fun a b _ => Subsingleton.elim a b⟩
                  have h1 : Pζ.map (fun ζs => ζs k) =
                      (Pζ.map (fun ζs i => ζs (emb i))).map (fun f => f 0) := by
                    rw [PMF.map_comp]; rfl
                  rw [h1, Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb]
                  ext x; rw [PMF.map_apply, tsum_fintype, sum_eq_single (fun _ => x)]
                  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
                  · intro g _ hg
                    have hne : x ≠ g 0 := fun h => hg (by funext i; fin_cases i; exact h.symm)
                    simp [hne]
                  · intro h; exact absurd (mem_univ _) h
                have hpull : (Pζ.toOuterMeasure
                      {ζs | |(rademacherDot (ζs k) (xorBitString (xs j) z) : ℝ)| <
                      (n : ℝ) ^ (0.49 : ℝ)}).toReal =
                    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
                      {ζ | |(rademacherDot ζ (xorBitString (xs j) z)
                        : ℝ)| < (n : ℝ) ^ (0.49 : ℝ)}).toReal := by
                  rw [← hmarg, PMF.toOuterMeasure_map_apply]; rfl
                rw [hpull]
                have hcard_sup : (bitSupport (xorBitString (xs j) z)).card = r := by
                  rw [card_bitSupport, ← hammingDist_eq_hammingDist_xor_zero]
                  exact mem_hammingSphere.1 (hall j)
                have hdot (ζ : BitString n) :
                    rademacherDot ζ (xorBitString (xs j) z) =
                      ∑ i ∈ bitSupport (xorBitString (xs j) z), (if ζ i then (1 : ℤ) else -1) :=
                  rademacherDot_eq_sum_bitSupport ζ (xorBitString (xs j) z)
                have hmono : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
                    {ζ | |(rademacherDot ζ (xorBitString (xs j) z)
                      : ℝ)| < (n : ℝ) ^ (0.49 : ℝ)}).toReal ≤
                    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
                      {ζ | |(∑ i ∈ bitSupport (xorBitString (xs j) z),
                        (if ζ i then (1 : ℤ) else -1) : ℝ)| ≤ (n : ℝ) ^ (0.49 : ℝ)}).toReal := by
                  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                    (MeasureTheory.measure_mono fun ζ hζ => ?_)
                  simp only [Set.mem_ofPred_eq, hdot] at hζ ⊢
                  have hcast : ((∑ i ∈ bitSupport (xorBitString (xs j) z),
                      (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) =
                      (∑ i ∈ bitSupport (xorBitString (xs j) z),
                        (if ζ i then (1 : ℤ) else -1) : ℝ) := by
                    push_cast; rfl
                  rw [← hcast]; exact hζ.le
                have hanti := rademacher_abs_le_prob_le (bitSupport (xorBitString (xs j) z))
                  (L := (n : ℝ) ^ (0.49 : ℝ)) (by positivity)
                rw [hcard_sup] at hanti
                exact hmono.trans hanti
              calc ∑ jk : Fin (3 * s) × Fin t, (Pζ.toOuterMeasure
                    {ζs | |(rademacherDot (ζs jk.2) (xorBitString (xs jk.1) z) : ℝ)| <
                      (n : ℝ) ^ (0.49 : ℝ)}).toReal
                  ≤ ∑ _jk : Fin (3 * s) × Fin t, ((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) +
                    1) :=
                    sum_le_sum fun jk _ => hjk jk
                _ = 3 * (s : ℝ) * (t : ℝ) * (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) +
                  1)) := by
                    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
                      Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
            · have hemp : ((fun ζs => (xs, ζs)) ⁻¹' E_dot) = ∅ := by
                ext ζs; simp [E_dot, hall]
              rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
        _ = 3 * (s : ℝ) * (t : ℝ) * (((n : ℝ) ^ (0.49 : ℝ) + 1) / Real.sqrt ((r : ℝ) + 1)) := by
            rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    linarith
  have hdist_z := hdist hr z
  have hnone_eq : (WS.toOuterMeasure {q | q.1 = none}).toReal =
      dist (W.map fun p => (some p.1, p.2)) WS := by
    rw [dist_wJointDist_wStarJointDist_eq hr z]
    dsimp only [WS]
    rw [wStarDist_eq_map_fst, PMF.toOuterMeasure_map_apply]; rfl
  linarith

/-- **Lemma 5 (`claim:samp-distribution-similar`)**: for all `z ∈ {0, 1}^n`, both `dist u_z v_z`
(`eq:uv-close`) and `dist v_z w_z` (`eq:vw-close`) vanish uniformly as `n → ∞`
(`sections/Boolean-lower-bound.tex:407-433`). -/
theorem lemma_samp_distribution_similar :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (hr : radiusParam n ≤ n) (z : BitString n),
      dist (uDist z (radiusParam n) (sampleParam n) hr)
           (vDist z (radiusParam n) (sampleParam n)) < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (hr : 1 ≤ radiusParam n) (z : BitString n),
      dist (vDist z (radiusParam n) (sampleParam n))
           (wDist z (radiusParam n) (hyperplaneParam n) (sampleParam n) hr) < ε) := by
  constructor
  · intro ε hε
    have hlim : Tendsto (fun n : ℕ =>
        (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h2 := (tendsto_deltaParam_mul_sampleParam_zero).const_mul (2 : ℝ)
      refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using h2)
      · filter_upwards [eventually_radiusParam_bounds] with n hrb
        have hr : (radiusParam n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show radiusParam n ≤ n by omega)
        have : (0 : ℝ) < (n : ℝ) - (radiusParam n : ℝ) + 1 := by linarith
        positivity
      · filter_upwards [eventually_radiusParam_bounds, eventually_ge_atTop 2] with n hrb _
        have hr_le := radiusParam_le_deltaParam_mul n
        have hnr : (n : ℝ) / 2 ≤ (n : ℝ) - (radiusParam n : ℝ) + 1 := by
          have : (10 : ℝ) * (radiusParam n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrb.2
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hδ_nn : 0 ≤ deltaParam n := (deltaParam_pos (by omega)).le
        calc (sampleParam n : ℝ) * ((radiusParam n : ℝ) / ((n : ℝ) - (radiusParam n : ℝ) + 1))
            ≤ (sampleParam n : ℝ) * ((deltaParam n * (n : ℝ)) / ((n : ℝ) / 2)) := by gcongr
          _ = 2 * (deltaParam n * (sampleParam n : ℝ)) := by field_simp
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hlt hr z
    exact (dist_uDist_vDist_le hr z).trans_lt hlt
  · intro ε hε
    have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-(sampleParam n : ℝ) / 6)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ => -(sampleParam n : ℝ) / 6) atTop atBot := by
        have hdiv : Tendsto (fun n : ℕ => (sampleParam n : ℝ) / 6) atTop atTop :=
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            tendsto_sampleParam_atTop).atTop_div_const (by norm_num)
        refine (tendsto_neg_atTop_atBot.comp hdiv).congr fun n => ?_
        dsimp only [Function.comp_apply]; ring
      exact Real.tendsto_exp_atBot.comp hneg
    have htotal : Tendsto (fun n : ℕ =>
        2 * sampleGoodEventError n + 2 * Real.exp (-(sampleParam n : ℝ) / 6)) atTop (𝓝 0) := by
      simpa using (tendsto_sampleGoodEventError_zero.const_mul 2).add (hexp_lim.const_mul 2)
    filter_upwards [htotal.eventually (gt_mem_nhds hε), claim_hehe2_dist, claim_vStar_wStar_dist,
      eventually_sample_and_hyperplane_pos] with n hlt h6 h7 hs
    set r := radiusParam n
    set s := sampleParam n
    set t := hyperplaneParam n
    intro hr z
    have h1 := dist_vDist_vStarDist_le (n := n) (r := r) (s := s) (by omega) z
    have h2 := h7 z
    have h3 : dist (wStarDist z r t s) ((wDist z r t s hr).map some) ≤
        sampleGoodEventError n + Real.exp (-(s : ℝ) / 6) := by
      have hmap_w : (wDist z r t s hr).map some =
          ((wJointDist z r t s hr).map fun p => (some p.1, p.2)).map Prod.fst := by
        rw [wDist_eq_map_fst, PMF.map_comp, PMF.map_comp]; rfl
      have hmap_ws : wStarDist z r t s = (wStarJointDist z r t s).map Prod.fst :=
        wStarDist_eq_map_fst z r t s
      rw [dist_comm, hmap_w, hmap_ws]
      exact (Cslib.Probability.PMF.dist_map_le _ _ Prod.fst).trans (h6 hr z)
    have htri : dist (vDist z r s) (wDist z r t s hr) ≤
        dist ((vDist z r s).map some) (vStarDist z r s) +
        dist (vStarDist z r s) (wStarDist z r t s) +
        dist (wStarDist z r t s) ((wDist z r t s hr).map some) := by
      rw [← Cslib.Probability.PMF.dist_map_of_injective _ _ (Option.some_injective _)]
      linarith [
        dist_triangle ((vDist z r s).map some) (vStarDist z r s) ((wDist z r t s hr).map some),
        dist_triangle (vStarDist z r s) (wStarDist z r t s) ((wDist z r t s hr).map some)]
    linarith

end Papers.arxiv_2511_06171
