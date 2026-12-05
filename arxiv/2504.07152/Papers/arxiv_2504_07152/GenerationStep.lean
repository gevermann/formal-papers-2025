module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Roughan, "Evolutionary Generation
   of Random Surreal Numbers for Benchmarking", arXiv:2504.07152 (v1),
   https://arxiv.org/abs/2504.07152, DOI: https://doi.org/10.1145/3712255.3726584. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07152.Synthesis

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Clade Generation Distributions, Generation-Zero Mass, and One-Step CDF Evolution

This module formalizes Sections 4.1 and 4.2 of Matthew Roughan, *"Evolutionary Generation of Random
Surreal Numbers for Benchmarking"* (`arXiv:2504.07152v1`), under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2504_07152.pmfCDF`, `Papers.arxiv_2504_07152.pmf_eq_of_pmfCDF_eq`,
  `Papers.arxiv_2504_07152.cladeListGenPMF`, `Papers.arxiv_2504_07152.cladeVecGenProp`,
  `Papers.arxiv_2504_07152.cladeVecGenCDF`, `Papers.arxiv_2504_07152.toReal_poissonParentPMF`:
  discrete CDFs on `ℕ`, empirical clade generation distributions, and real Poisson PMF values.
- `Papers.arxiv_2504_07152.map_generation_offspringPMF_zero`,
  `Papers.arxiv_2504_07152.toReal_map_generation_offspringPMF_zero`,
  `Papers.arxiv_2504_07152.map_generation_numericOffspringPMF_zero`,
  `Papers.arxiv_2504_07152.expected_cladeStepPMF_genZero`:
  generation-`0` probability `e ^ (-λ)` and expected empirical generation-`0` clade proportion.
- `Papers.arxiv_2504_07152.weightedGenPMF`,
  `Papers.arxiv_2504_07152.summable_weightedGen_toReal`,
  `Papers.arxiv_2504_07152.map_generation_parentDrawPMF_eq_weightedGenPMF`,
  `Papers.arxiv_2504_07152.populationGenStepPMF`,
  `Papers.arxiv_2504_07152.map_generation_offspringPMF_eq_populationGenStepPMF`:
  weighted parent generation PMF `z_k = g_k w_k / Z` and population generation transition operator.
- `Papers.arxiv_2504_07152.pmfCDF_map_stepGen_iidVecPMF_succ`,
  `Papers.arxiv_2504_07152.pmfCDF_populationGenStepPMF_succ`,
  `Papers.arxiv_2504_07152.pmfCDF_offspringPMF_succ`,
  `Papers.arxiv_2504_07152.expected_cladeStepPMF_genCDF_succ`:
  conditional `Z_k ^ n_p` maximum-parent law and closed-form CDF `G'_{k + 1} = e ^ (λ(Z_k - 1))`.

## Source correspondence

- Section 4 (`paper.tex`, lines 367–450): empirical `g_k` and `G_k`, Poisson parent-count law,
  Lemma 1 (generation-`0` proportion `e ^ (-λ)`), and Theorem 1 (one-step generation CDF evolution).
-/

public noncomputable section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2504_07152

open SetTheory ProbabilityTheory MeasureTheory

/-! ### 1. Discrete CDFs on `ℕ` and empirical clade generation distributions -/

private theorem hasSum_pmf_toReal {α : Type*} (p : PMF α) : HasSum (fun a ↦ (p a).toReal) 1 := by
  have htsum : ∑' a, (p a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun a ↦ p.apply_ne_top a, p.tsum_coe, ENNReal.toReal_one]
  exact htsum ▸ ENNReal.hasSum_toReal p.tsum_coe_ne_top

/-- Discrete cumulative distribution function `F(k) = ∑_{i = 0}^k p(i)` of `p : PMF ℕ`. -/
def pmfCDF (p : PMF ℕ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), (p i).toReal

theorem pmfCDF_def (p : PMF ℕ) (k : ℕ) :
    pmfCDF p k = ∑ i ∈ Finset.range (k + 1), (p i).toReal := by rfl

@[simp, grind =] theorem pmfCDF_zero (p : PMF ℕ) : pmfCDF p 0 = (p 0).toReal := by simp [pmfCDF_def]

/-- One-step recurrence `F(k + 1) = F(k) + p(k + 1)` for `pmfCDF`. -/
theorem pmfCDF_succ (p : PMF ℕ) (k : ℕ) : pmfCDF p (k + 1) = pmfCDF p k + (p (k + 1)).toReal := by
  rw [pmfCDF_def, Finset.sum_range_succ, ← pmfCDF_def]

/-- Recovering the point mass `p(k + 1)` as the CDF increment `F(k + 1) - F(k)`. -/
theorem pmfCDF_sub_pmfCDF (p : PMF ℕ) (k : ℕ) :
    pmfCDF p (k + 1) - pmfCDF p k = (p (k + 1)).toReal := by rw [pmfCDF_succ, add_sub_cancel_left]

private theorem pmfCDF_eq_toReal_toOuterMeasure (p : PMF ℕ) (k : ℕ) :
    pmfCDF p k = (p.toOuterMeasure (Finset.range (k + 1) : Set ℕ)).toReal := by
  rw [pmfCDF_def, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum fun i _ ↦ p.apply_ne_top i]

/-- `pmfCDF p k` is nonnegative for every `k : ℕ`. -/
theorem pmfCDF_nonneg (p : PMF ℕ) (k : ℕ) : 0 ≤ pmfCDF p k :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `pmfCDF p k` is bounded above by `1` for every `k : ℕ`. -/
theorem pmfCDF_le_one (p : PMF ℕ) (k : ℕ) : pmfCDF p k ≤ 1 := by
  rw [pmfCDF_def, ← (hasSum_pmf_toReal p).tsum_eq]
  exact (hasSum_pmf_toReal p).summable.sum_le_tsum (Finset.range (k + 1))
    fun _ _ ↦ ENNReal.toReal_nonneg

/-- `pmfCDF p` is monotonically nondecreasing on `ℕ`. -/
theorem monotone_pmfCDF (p : PMF ℕ) : Monotone (pmfCDF p) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [pmfCDF_succ]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- `pmfCDF p k` converges to `1` as `k → ∞`. -/
theorem tendsto_pmfCDF_atTop (p : PMF ℕ) : Filter.Tendsto (pmfCDF p) Filter.atTop (nhds 1) :=
  (hasSum_pmf_toReal p).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- Two probability mass functions on `ℕ` with identical cumulative distribution functions are
equal. -/
theorem pmf_eq_of_pmfCDF_eq {p q : PMF ℕ} (h : ∀ k, pmfCDF p k = pmfCDF q k) : p = q := by
  ext k; refine (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top k) (q.apply_ne_top k)).mp ?_
  cases k with
  | zero => simpa [pmfCDF_zero] using h 0
  | succ m => rw [← pmfCDF_sub_pmfCDF p m, ← pmfCDF_sub_pmfCDF q m, h (m + 1), h m]

/-- Characterization of equality in `PMF ℕ` by equality of cumulative distribution functions. -/
theorem pmf_eq_iff_pmfCDF_eq {p q : PMF ℕ} : p = q ↔ ∀ k, pmfCDF p k = pmfCDF q k :=
  ⟨fun h ↦ by simp [h], pmf_eq_of_pmfCDF_eq⟩

/-- Empirical generation PMF `g` of a nonempty finite clade `C : List PGame.{u}`, defined as the
pushforward under `generation` of the uniform distribution on indices `Fin C.length`. -/
def cladeListGenPMF (C : List PGame.{u}) (hC : C ≠ []) : PMF ℕ :=
  (@PMF.uniformFintype (Fin C.length) inferInstance ⟨⟨0, List.length_pos_of_ne_nil hC⟩⟩).map
    fun idx ↦ generation C[idx.val]

theorem cladeListGenPMF_def (C : List PGame.{u}) (hC : C ≠ []) :
    cladeListGenPMF C hC =
      (@PMF.uniformFintype (Fin C.length) inferInstance ⟨⟨0, List.length_pos_of_ne_nil hC⟩⟩).map
        fun idx ↦ generation C[idx.val] := by rfl

/-- `ℝ≥0∞`-valued evaluation of the empirical clade generation PMF `cladeListGenPMF`. -/
theorem cladeListGenPMF_apply (C : List PGame.{u}) (hC : C ≠ []) (k : ℕ) :
    cladeListGenPMF C hC k =
      ((Finset.univ.filter fun idx : Fin C.length ↦ generation C[idx.val] = k).card : ℝ≥0∞) *
        (C.length : ℝ≥0∞)⁻¹ := by
  have hne : Nonempty (Fin C.length) := ⟨⟨0, List.length_pos_of_ne_nil hC⟩⟩
  rw [cladeListGenPMF_def, PMF.map_apply, tsum_fintype]
  trans ∑ idx ∈ Finset.univ.filter (fun idx : Fin C.length ↦ generation C[idx.val] = k),
      (C.length : ℝ≥0∞)⁻¹
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [@PMF.uniformFintype_apply (Fin C.length) inferInstance hne idx, Fintype.card_fin]
    exact ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- Real-valued proportion formula `g_k = |{idx | g(C[idx]) = k}| / |C|` for `cladeListGenPMF`. -/
theorem toReal_cladeListGenPMF_apply (C : List PGame.{u}) (hC : C ≠ []) (k : ℕ) :
    (cladeListGenPMF C hC k).toReal =
      ((Finset.univ.filter fun idx : Fin C.length ↦ generation C[idx.val] = k).card : ℝ) /
        (C.length : ℝ) := by
  rw [cladeListGenPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Generation `k` lies in `(cladeListGenPMF C hC).support` iff some `x ∈ C` has generation `k`. -/
theorem mem_support_cladeListGenPMF_iff {C : List PGame.{u}} {hC : C ≠ []} {k : ℕ} :
    k ∈ (cladeListGenPMF C hC).support ↔ ∃ x ∈ C, generation x = k := by
  have hne : Nonempty (Fin C.length) := ⟨⟨0, List.length_pos_of_ne_nil hC⟩⟩
  rw [cladeListGenPMF_def, PMF.mem_support_map_iff]
  simp only [@PMF.support_uniformFintype (Fin C.length) inferInstance hne, Set.mem_univ, true_and]
  exact ⟨fun ⟨idx, hidx⟩ ↦ ⟨C[idx.val], List.getElem_mem idx.isLt, hidx⟩,
    fun ⟨x, hx, hkx⟩ ↦ by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact ⟨⟨i, hi⟩, hkx⟩⟩

/-- Empirical proportion of clade vector entries `C' : Fin n → PGame.{u}` having generation `k`. -/
def cladeVecGenProp {n : ℕ} (C' : Fin n → PGame.{u}) (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun j : Fin n ↦ generation (C' j) = k).card : ℝ) / (n : ℝ)

theorem cladeVecGenProp_def {n : ℕ} (C' : Fin n → PGame.{u}) (k : ℕ) :
    cladeVecGenProp C' k =
      ((Finset.univ.filter fun j : Fin n ↦ generation (C' j) = k).card : ℝ) / (n : ℝ) := by rfl

/-- Empirical cumulative generation distribution `G'_k = ∑_{i = 0}^k g'_i` of `C'`. -/
def cladeVecGenCDF {n : ℕ} (C' : Fin n → PGame.{u}) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), cladeVecGenProp C' i

theorem cladeVecGenCDF_def {n : ℕ} (C' : Fin n → PGame.{u}) (k : ℕ) :
    cladeVecGenCDF C' k = ∑ i ∈ Finset.range (k + 1), cladeVecGenProp C' i := by rfl

/-- Closed-form count expression `|{j | g(C'_j) ≤ k}| / n` for `cladeVecGenCDF`. -/
theorem cladeVecGenCDF_eq_card_div {n : ℕ} (C' : Fin n → PGame.{u}) (k : ℕ) :
    cladeVecGenCDF C' k =
      ((Finset.univ.filter fun j : Fin n ↦ generation (C' j) ≤ k).card : ℝ) / (n : ℝ) := by
  rw [cladeVecGenCDF_def]; simp only [cladeVecGenProp_def, ← Finset.sum_div]; congr 1
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · congr 2; ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hik, hij⟩ ↦ hij ▸ Nat.lt_succ_iff.mp hik,
      fun hjk ↦ ⟨generation (C' j), Nat.lt_succ_of_le hjk, rfl⟩⟩
  · exact fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ hja hjb ↦ hab (hja.symm.trans hjb)

private theorem card_div_bounds {n : ℕ} (S : Finset (Fin n)) :
    0 ≤ (S.card : ℝ) / (n : ℝ) ∧ (S.card : ℝ) / (n : ℝ) ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases hn : n = 0
  · subst hn; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))

/-- Real-valued probability mass formula `e ^ (-λ) * λ ^ k / k!` for `poissonParentPMF lam k`. -/
theorem toReal_poissonParentPMF (lam : ℝ≥0) (k : ℕ) :
    (poissonParentPMF lam k).toReal =
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [poissonParentPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg lam.coe_nonneg k))
    (Nat.cast_nonneg _)

/-! ### 2. Generation-zero probability and expected clade proportion -/

private theorem foldr_max_nat_le_iff {l : List ℕ} {k : ℕ} :
    l.foldr max 0 ≤ k ↔ ∀ m ∈ l, m ≤ k := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

private theorem generation_splitForm_sortParentVec {np : ℕ} {v : Fin np → PGame.{u}}
    (hvS : ∀ p ∈ sortParentVec v, PGame.IsShort p) (s : Fin (np + 1)) :
    generation (splitForm (sortParentVec v)
        (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))) =
      if np = 0 then 0 else 1 + (List.ofFn (generation ∘ v)).foldr max 0 := by
  by_cases hnp : np = 0
  · subst hnp; generalize_proofs hp; revert s hp
    rw [List.eq_nil_of_length_eq_zero (length_sortParentVec v)]
    intro hp s; simp [generation_splitForm_nil]
  · have hne : sortParentVec v ≠ [] := fun hnil ↦
      hnp ((length_sortParentVec v).symm.trans (congrArg List.length hnil))
    simp only [hnp, ↓reduceIte]; rw [generation_splitForm_of_ne_nil hne hvS]; congr 1
    have hmem : ∀ m, m ∈ (sortParentVec v).map generation ↔ m ∈ List.ofFn (generation ∘ v) := by
      intro m; simp only [List.mem_map, mem_sortParentVec_iff, List.mem_ofFn, Function.comp_apply]
      exact ⟨fun ⟨p, ⟨i, hip⟩, hpm⟩ ↦ ⟨i, hip ▸ hpm⟩, fun ⟨i, him⟩ ↦ ⟨v i, ⟨i, rfl⟩, him⟩⟩
    exact le_antisymm
      (foldr_max_nat_le_iff.mpr fun m hm ↦ (foldr_max_nat_le_iff.mp le_rfl) m ((hmem m).mp hm))
      (foldr_max_nat_le_iff.mpr fun m hm ↦ (foldr_max_nat_le_iff.mp le_rfl) m ((hmem m).mpr hm))

private theorem map_generation_offspringInner {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x))
    (np : ℕ) :
    ((iidVecPMF (parentDrawPMF C w hw) np).bind fun v ↦
        (Ds np).map fun s ↦ splitForm (sortParentVec v)
          (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))).map generation =
      ((iidVecPMF (parentDrawPMF C w hw) np).map fun v ↦ generation ∘ v).map
        (fun u : Fin np → ℕ ↦ if np = 0 then 0 else 1 + (List.ofFn u).foldr max 0) := by
  rw [PMF.map_bind, PMF.map_comp]; ext k; rw [PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun v ↦ ?_
  by_cases hv0 : iidVecPMF (parentDrawPMF C w hw) np v = 0
  · simp [hv0]
  · have hv := (PMF.mem_support_iff _ _).mpr hv0
    have hvS : ∀ p ∈ sortParentVec v, PGame.IsShort p := fun p hp ↦ by
      obtain ⟨i, rfl⟩ := mem_sortParentVec_iff.mp hp
      obtain ⟨idx, hidx, _⟩ := mem_support_parentDrawPMF_iff.mp (mem_support_iidVecPMF_iff.mp hv i)
      exact hCS _ (hidx ▸ List.getElem_mem _)
    have hc : (generation ∘ fun s : Fin (np + 1) ↦ splitForm (sortParentVec v)
          (s.cast ((congrArg (· + 1) (length_sortParentVec v)).symm))) =
        Function.const (Fin (np + 1))
          (if np = 0 then 0 else 1 + (List.ofFn (generation ∘ v)).foldr max 0) :=
      funext fun s ↦ generation_splitForm_sortParentVec hvS s
    rw [PMF.map_comp, hc, PMF.map_const, PMF.pure_apply, Function.comp_apply]
    split_ifs <;> simp

private theorem map_eval_iidVecPMF {α : Type*} (p : PMF α) :
    ∀ (n : ℕ) (j : Fin n), (iidVecPMF p n).map (fun v : Fin n → α ↦ v j) = p
  | 0, j => Fin.elim0 j
  | m + 1, j => by
    rw [iidVecPMF_succ, PMF.map_bind]; refine j.cases ?_ (fun i ↦ ?_)
    · have h0 : ∀ x, ((iidVecPMF p m).map (Fin.cons x)).map (fun v : Fin (m + 1) → α ↦ v 0) =
          PMF.pure x := fun x ↦ by rw [PMF.map_comp]; exact PMF.map_const (iidVecPMF p m) x
      simp_rw [h0]; exact PMF.bind_pure p
    · have hs : ∀ x, ((iidVecPMF p m).map (Fin.cons x)).map (fun v : Fin (m + 1) → α ↦ v i.succ) =
          p := fun x ↦ by rw [PMF.map_comp]; exact map_eval_iidVecPMF p m i
      simp_rw [hs]; exact PMF.bind_const p p

private theorem summable_pmf_mul_of_bdd {α : Type*} (P : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : Summable fun a ↦ (P a).toReal * f a :=
  Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a).1)
    (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hf a).2)
    (hasSum_pmf_toReal P).summable

private theorem expected_iidVecPMF_genProp {n : ℕ} (hn : n ≠ 0) (q : PMF PGame.{u}) (k : ℕ) :
    (∑' C' : Fin n → PGame.{u}, (iidVecPMF q n C').toReal * cladeVecGenProp C' k) =
      (((q.map generation) k)).toReal := by
  have hmarg : ∀ j : Fin n, (∑' C' : Fin n → PGame.{u},
        (iidVecPMF q n C').toReal * (if generation (C' j) = k then (1 : ℝ) else 0)) =
      (((q.map generation) k)).toReal := fun j ↦ by
    have hm : (iidVecPMF q n).map (generation ∘ fun C' : Fin n → PGame.{u} ↦ C' j) =
        q.map generation := by rw [← PMF.map_comp, map_eval_iidVecPMF]
    rw [← hm, PMF.map_apply, ENNReal.tsum_toReal_eq fun C' ↦ by
      split_ifs <;> [exact (iidVecPMF q n).apply_ne_top C'; exact ENNReal.zero_ne_top]]
    refine tsum_congr fun C' ↦ ?_
    by_cases h : generation (C' j) = k
    · simp [h]
    · simp [h, Ne.symm h]
  have hpt : ∀ C' : Fin n → PGame.{u}, (iidVecPMF q n C').toReal * cladeVecGenProp C' k =
      (∑ j : Fin n, (iidVecPMF q n C').toReal * (if generation (C' j) = k then (1 : ℝ) else 0)) *
        (n : ℝ)⁻¹ := fun C' ↦ by
    rw [cladeVecGenProp_def, div_eq_mul_inv, ← mul_assoc, ← Finset.mul_sum]; congr 2
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hpt, tsum_mul_right]
  rw [Summable.tsum_finsetSum fun j _ ↦ summable_pmf_mul_of_bdd (iidVecPMF q n)
    fun _ ↦ by split_ifs <;> constructor <;> norm_num]
  simp_rw [hmarg]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- Under `Poisson(λ)` parent counts, an offspring from a clade `C` of short pre-games has
generation `0` with probability `ENNReal.ofReal (Real.exp (-λ))`. -/
theorem map_generation_offspringPMF_zero (lam : ℝ≥0) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) :
    ((offspringPMF (poissonParentPMF lam) Ds C w hw).map generation) 0 =
      ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
  rw [offspringPMF_def, PMF.map_bind]; simp_rw [map_generation_offspringInner hCS]
  rw [PMF.bind_apply, tsum_eq_single 0 (fun np hnp ↦ ?_)]
  · rw [iidVecPMF_zero, PMF.pure_map, PMF.pure_map]; simp
  · refine mul_eq_zero_of_right _ ?_; rw [PMF.map_apply, tsum_eq_zero_iff]
    intro u; simp only [hnp, ↓reduceIte]; split_ifs with h <;> [omega; rfl]

/-- Real-valued generation-`0` probability `e ^ (-λ)` for `offspringPMF` under `Poisson(λ)`. -/
theorem toReal_map_generation_offspringPMF_zero (lam : ℝ≥0) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (((offspringPMF (poissonParentPMF lam) Ds C w hw).map generation) 0).toReal =
      Real.exp (-(lam : ℝ)) := by
  rw [map_generation_offspringPMF_zero _ _ hCS, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Under `Poisson(λ)`, `numericOffspringPMF` assigns mass `ENNReal.ofReal (Real.exp (-λ))` to `0`.
-/
theorem map_generation_numericOffspringPMF_zero (lam : ℝ≥0) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) :
    ((numericOffspringPMF (poissonParentPMF lam) Ds C w hw).map generation) 0 =
      ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
  rw [map_generation_numericOffspringPMF_eq _ _ hCS, map_generation_offspringPMF_zero _ _ hCS]

/-- Real-valued generation-`0` probability `e ^ (-λ)` for tie-safe `numericOffspringPMF`. -/
theorem toReal_map_generation_numericOffspringPMF_zero (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (((numericOffspringPMF (poissonParentPMF lam) Ds C w hw).map generation) 0).toReal =
      Real.exp (-(lam : ℝ)) := by
  rw [map_generation_numericOffspringPMF_zero _ _ hCS, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Summability of the empirical generation-`k` clade proportion weighted by `cladeStepPMF`. -/
theorem summable_cladeStepPMF_mul_genProp (n : ℕ) (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    Summable fun C' : Fin n → PGame.{u} ↦
      (cladeStepPMF n Dp Ds C w hw C').toReal * cladeVecGenProp C' k :=
  summable_pmf_mul_of_bdd _ fun _ ↦ card_div_bounds _

/-- For `n ≠ 0`, the expected empirical generation-`k` clade proportion equals the single-offspring
generation-`k` probability. -/
theorem expected_cladeStepPMF_genProp {n : ℕ} (hn : n ≠ 0) (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    (∑' C' : Fin n → PGame.{u}, (cladeStepPMF n Dp Ds C w hw C').toReal * cladeVecGenProp C' k) =
      (((offspringPMF Dp Ds C w hw).map generation) k).toReal := by
  rw [cladeStepPMF_def]; exact expected_iidVecPMF_genProp hn (offspringPMF Dp Ds C w hw) k

/-- For `n ≠ 0` and any clade `C` of short pre-games, the expected empirical generation-`0`
proportion under `cladeStepPMF` with `Poisson(λ)` parent counts equals `e ^ (-λ)`. -/
theorem expected_cladeStepPMF_genZero {n : ℕ} (hn : n ≠ 0) (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (∑' C' : Fin n → PGame.{u},
        (cladeStepPMF n (poissonParentPMF lam) Ds C w hw C').toReal * cladeVecGenProp C' 0) =
      Real.exp (-(lam : ℝ)) := by
  rw [expected_cladeStepPMF_genProp hn, toReal_map_generation_offspringPMF_zero _ _ hCS]

/-! ### 3. Weighted parent generation distribution and one-step CDF evolution -/

/-- Weighted parent generation PMF `z_k = g_k w_k / Z` obtained by normalizing `g_i w_i`. -/
def weightedGenPMF (g : PMF ℕ) (w : ℕ → ℝ≥0) (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) : PMF ℕ :=
  PMF.normalize (fun i ↦ g i * (w i : ℝ≥0∞)) hw0 hwt

theorem weightedGenPMF_def (g : PMF ℕ) (w : ℕ → ℝ≥0) (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    weightedGenPMF g w hw0 hwt = PMF.normalize (fun i ↦ g i * (w i : ℝ≥0∞)) hw0 hwt := by rfl

@[simp, grind =] theorem weightedGenPMF_apply (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) (k : ℕ) :
    weightedGenPMF g w hw0 hwt k = g k * (w k : ℝ≥0∞) * (∑' i : ℕ, g i * (w i : ℝ≥0∞))⁻¹ := by
  rw [weightedGenPMF_def, PMF.normalize_apply]

/-- Generation `k` lies in `(weightedGenPMF g w hw0 hwt).support` iff `k ∈ g.support ∧ 0 < w k`. -/
theorem mem_support_weightedGenPMF_iff {g : PMF ℕ} {w : ℕ → ℝ≥0}
    {hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0} {hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞} {k : ℕ} :
    k ∈ (weightedGenPMF g w hw0 hwt).support ↔ k ∈ g.support ∧ 0 < w k := by
  simp [weightedGenPMF_def, PMF.mem_support_iff, pos_iff_ne_zero]

/-- Whenever `∑' i, g i * w i ≠ ∞`, the real weighted series `(g i).toReal * w i` is summable. -/
theorem summable_weightedGen_toReal {g : PMF ℕ} {w : ℕ → ℝ≥0}
    (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) : Summable fun i : ℕ ↦ (g i).toReal * (w i : ℝ) := by
  simpa [ENNReal.toReal_mul] using ENNReal.summable_toReal hwt

/-- Real-valued formula `z_k = g_k w_k / ∑_{i = 0}^∞ g_i w_i` for `weightedGenPMF`. -/
theorem toReal_weightedGenPMF_apply (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) (k : ℕ) :
    (weightedGenPMF g w hw0 hwt k).toReal =
      (g k).toReal * (w k : ℝ) / (∑' i : ℕ, (g i).toReal * (w i : ℝ)) := by
  have heq : (∑' i : ℕ, g i * (w i : ℝ≥0∞)).toReal = ∑' i : ℕ, (g i).toReal * (w i : ℝ) := by
    rw [ENNReal.tsum_toReal_eq fun i ↦ ENNReal.mul_ne_top (g.apply_ne_top i) ENNReal.coe_ne_top]
    exact tsum_congr fun i ↦ by simp [ENNReal.toReal_mul]
  rw [weightedGenPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_inv, heq, div_eq_mul_inv]

/-- Cumulative distribution formula `Z_k = (∑_{i = 0}^k g_i w_i) / (∑_{i = 0}^∞ g_i w_i)`. -/
theorem pmfCDF_weightedGenPMF (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) (k : ℕ) :
    pmfCDF (weightedGenPMF g w hw0 hwt) k =
      (∑ i ∈ Finset.range (k + 1), (g i).toReal * (w i : ℝ)) /
        (∑' i : ℕ, (g i).toReal * (w i : ℝ)) := by
  rw [pmfCDF_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ toReal_weightedGenPMF_apply g w hw0 hwt i

private theorem tsum_cladeListGenPMF_mul_weight (C : List PGame.{u}) (hC : C ≠ [])
    (w : ℕ → ℝ≥0) :
    (∑' i : ℕ, cladeListGenPMF C hC i * (w i : ℝ≥0∞)) =
      (∑ idx : Fin C.length, (w (generation C[idx.val]) : ℝ≥0∞)) * (C.length : ℝ≥0∞)⁻¹ := by
  have hne : Nonempty (Fin C.length) := ⟨⟨0, List.length_pos_of_ne_nil hC⟩⟩
  let u := @PMF.uniformFintype (Fin C.length) inferInstance hne
  have hterm : ∀ i : ℕ, cladeListGenPMF C hC i * (w i : ℝ≥0∞) =
      ∑ idx : Fin C.length, if i = generation C[idx.val] then
        u idx * (w (generation C[idx.val]) : ℝ≥0∞) else 0 := fun i ↦ by
    rw [cladeListGenPMF_def, PMF.map_apply, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs with h <;> [subst h; simp]; rfl
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [tsum_ite_eq, @PMF.uniformFintype_apply (Fin C.length) inferInstance hne idx,
    Fintype.card_fin, mul_comm]

/-- Nonvanishing of `∑' i, cladeListGenPMF C hC i * w i` when some clade member has positive
weight. -/
theorem weightedGen_cladeList_ne_zero {C : List PGame.{u}} (hC : C ≠ []) {w : ℕ → ℝ≥0}
    (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (∑' i : ℕ, cladeListGenPMF C hC i * (w i : ℝ≥0∞)) ≠ 0 := by
  obtain ⟨x, hxC, hwx⟩ := hw
  have hk := mem_support_cladeListGenPMF_iff (hC := hC).mpr ⟨x, hxC, rfl⟩
  refine ne_of_gt (lt_of_lt_of_le ?_
    (le_tsum (fun i ↦ cladeListGenPMF C hC i * (w i : ℝ≥0∞)) (generation x)))
  exact ENNReal.mul_pos ((PMF.mem_support_iff _ _).mp hk) (ENNReal.coe_pos.mpr hwx).ne'

/-- Finiteness of `∑' i, cladeListGenPMF C hC i * w i` on every nonempty finite clade `C`. -/
theorem weightedGen_cladeList_ne_top (C : List PGame.{u}) (hC : C ≠ []) (w : ℕ → ℝ≥0) :
    (∑' i : ℕ, cladeListGenPMF C hC i * (w i : ℝ≥0∞)) ≠ ∞ := by
  rw [tsum_cladeListGenPMF_mul_weight]
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hC).ne'))

/-- Exact bridge from finite-clade parent selection to `weightedGenPMF`: pushing `parentDrawPMF`
forward by `generation` yields `weightedGenPMF (cladeListGenPMF C hC) w` (`z_k = g_k w_k / Z`). -/
theorem map_generation_parentDrawPMF_eq_weightedGenPMF (C : List PGame.{u}) (hC : C ≠ [])
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (parentDrawPMF C w hw).map generation =
      weightedGenPMF (cladeListGenPMF C hC) w
        (weightedGen_cladeList_ne_zero hC hw) (weightedGen_cladeList_ne_top C hC w) := by
  ext k
  rw [map_generation_parentDrawPMF_apply, weightedGenPMF_apply, tsum_cladeListGenPMF_mul_weight,
    cladeListGenPMF_apply]
  set S : ℝ≥0∞ := ∑ idx : Fin C.length, (w (generation C[idx.val]) : ℝ≥0∞)
  set cnt : ℝ≥0∞ :=
    ((Finset.univ.filter fun idx : Fin C.length ↦ generation C[idx.val] = k).card : ℝ≥0∞)
  have hS0 : S ≠ 0 := by have h := sum_parentWeight_ne_zero hw; rwa [tsum_fintype] at h
  have hSt : S ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top
  have hL0 : (C.length : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hC).ne'
  have hnum : (∑ idx : Fin C.length, if generation C[idx.val] = k then (w k : ℝ≥0∞) else 0) =
      cnt * (w k : ℝ≥0∞) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hnum, ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt), inv_inv]
  calc
    cnt * (w k : ℝ≥0∞) * S⁻¹ =
        cnt * (w k : ℝ≥0∞) * ((C.length : ℝ≥0∞)⁻¹ * (C.length : ℝ≥0∞)) * S⁻¹ := by
      rw [ENNReal.inv_mul_cancel hL0 (ENNReal.natCast_ne_top _), mul_one]
    _ = cnt * (C.length : ℝ≥0∞)⁻¹ * (w k : ℝ≥0∞) * (S⁻¹ * (C.length : ℝ≥0∞)) := by ring

/-- Population-level one-step generation transition PMF: draws `n_p ~ Poisson(λ)` independent
parent generations from `weightedGenPMF g w` and returns `0` when `n_p = 0` and
`1 + max_{1 ≤ i ≤ n_p} u_i` when `n_p ≥ 1`. -/
def populationGenStepPMF (lam : ℝ≥0) (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    PMF ℕ :=
  (poissonParentPMF lam).bind fun np ↦
    (iidVecPMF (weightedGenPMF g w hw0 hwt) np).map
      (fun u : Fin np → ℕ ↦ if np = 0 then 0 else 1 + (List.ofFn u).foldr max 0)

theorem populationGenStepPMF_def (lam : ℝ≥0) (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    populationGenStepPMF lam g w hw0 hwt =
      (poissonParentPMF lam).bind fun np ↦
        (iidVecPMF (weightedGenPMF g w hw0 hwt) np).map
          (fun u : Fin np → ℕ ↦ if np = 0 then 0 else 1 + (List.ofFn u).foldr max 0) := by rfl

private theorem map_comp_iidVecPMF {α β : Type*} (p : PMF α) (f : α → β) :
    ∀ np : ℕ, (iidVecPMF p np).map (fun v : Fin np → α ↦ f ∘ v) = iidVecPMF (p.map f) np
  | 0 => by
    rw [iidVecPMF_zero, iidVecPMF_zero, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | np + 1 => by
    rw [iidVecPMF_succ, iidVecPMF_succ, PMF.map_bind, PMF.bind_map]
    refine congrArg (p.bind ·) (funext fun x ↦ ?_); dsimp only [Function.comp_apply]
    rw [← map_comp_iidVecPMF p f np, PMF.map_comp, PMF.map_comp]
    congr 1; funext u i; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Pushing `offspringPMF (poissonParentPMF lam) Ds C w hw` forward by `generation` equals the
split-independent `populationGenStepPMF` applied to `cladeListGenPMF C hC`. -/
theorem map_generation_offspringPMF_eq_populationGenStepPMF (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hC : C ≠ [])
    (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (offspringPMF (poissonParentPMF lam) Ds C w hw).map generation =
      populationGenStepPMF lam (cladeListGenPMF C hC) w
        (weightedGen_cladeList_ne_zero hC hw) (weightedGen_cladeList_ne_top C hC w) := by
  rw [offspringPMF_def, populationGenStepPMF_def, PMF.map_bind]
  refine congrArg ((poissonParentPMF lam).bind ·) (funext fun np ↦ ?_)
  rw [map_generation_offspringInner hCS, map_comp_iidVecPMF,
    map_generation_parentDrawPMF_eq_weightedGenPMF C hC w hw]

/-- Pushing tie-safe `numericOffspringPMF (poissonParentPMF lam) Ds C w hw` forward by `generation`
equals `populationGenStepPMF` applied to `cladeListGenPMF C hC`. -/
theorem map_generation_numericOffspringPMF_eq_populationGenStepPMF (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hC : C ≠ [])
    (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (numericOffspringPMF (poissonParentPMF lam) Ds C w hw).map generation =
      populationGenStepPMF lam (cladeListGenPMF C hC) w
        (weightedGen_cladeList_ne_zero hC hw) (weightedGen_cladeList_ne_top C hC w) := by
  rw [map_generation_numericOffspringPMF_eq _ _ hCS,
    map_generation_offspringPMF_eq_populationGenStepPMF _ _ hC hCS]

/-- Tie-safe `numericCladeStepPMF` and literal `cladeStepPMF` induce identical joint generation
laws on `Fin n → ℕ` whenever all members of `C` are short. -/
theorem map_generation_comp_numericCladeStepPMF_eq (n : ℕ) (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hCS : ∀ x ∈ C, PGame.IsShort x)
    (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) :
    (numericCladeStepPMF n Dp Ds C w hw).map (fun C' ↦ generation ∘ C') =
      (cladeStepPMF n Dp Ds C w hw).map (fun C' ↦ generation ∘ C') := by
  rw [numericCladeStepPMF_def, cladeStepPMF_def, map_comp_iidVecPMF, map_comp_iidVecPMF,
    map_generation_numericOffspringPMF_eq _ _ hCS]

/-! ### 4. Conditional maximum-parent law and closed-form post-clade CDF -/

private theorem toOuterMeasure_map_foldr_max_iidVecPMF (z : PMF ℕ) :
    ∀ (np k : ℕ),
      ((iidVecPMF z np).map (fun u : Fin np → ℕ ↦ (List.ofFn u).foldr max 0)).toOuterMeasure
          (Finset.range (k + 1) : Set ℕ) =
        (z.toOuterMeasure (Finset.range (k + 1) : Set ℕ)) ^ np
  | 0, _ => by rw [iidVecPMF_zero, PMF.pure_map, pow_zero, PMF.toOuterMeasure_pure_apply]; simp
  | np + 1, k => by
    let S : Set ℕ := (Finset.range (k + 1) : Set ℕ)
    change ((iidVecPMF z (np + 1)).map (fun u : Fin (np + 1) → ℕ ↦
        (List.ofFn u).foldr max 0)).toOuterMeasure S = (z.toOuterMeasure S) ^ (np + 1)
    rw [iidVecPMF_succ, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    have hinner : ∀ x : ℕ, (((iidVecPMF z np).map (Fin.cons x)).map
          (fun u : Fin (np + 1) → ℕ ↦ (List.ofFn u).foldr max 0)).toOuterMeasure S =
        if x ∈ S then (z.toOuterMeasure S) ^ np else 0 := fun x ↦ by
      rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
      have hpre : ((fun u : Fin (np + 1) → ℕ ↦ (List.ofFn u).foldr max 0) ∘ Fin.cons x) ⁻¹' S =
          if x ∈ S then (fun w : Fin np → ℕ ↦ (List.ofFn w).foldr max 0) ⁻¹' S else ∅ := by
        ext w; simp only [Set.mem_preimage, Function.comp_apply, List.ofFn_succ, Fin.cons_zero,
          Fin.cons_succ, List.foldr_cons, S, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff,
          max_le_iff]
        change (x ≤ k ∧ (List.ofFn w).foldr max 0 ≤ k) ↔ _
        split_ifs with hx
        · simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
        · simp [hx]
      rw [hpre]; split_ifs with hx
      · rw [← PMF.toOuterMeasure_map_apply]; exact toOuterMeasure_map_foldr_max_iidVecPMF z np k
      · simp
    simp_rw [hinner]
    have hmul : (fun a : ℕ ↦ z a * if a ∈ S then z.toOuterMeasure S ^ np else 0) =
        fun a : ℕ ↦ S.indicator z a * z.toOuterMeasure S ^ np :=
      funext fun a ↦ by by_cases ha : a ∈ S <;> simp [ha]
    rw [hmul, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, pow_succ']

/-- The cumulative distribution function at `k` of the maximum of `np` i.i.d. draws from `z : PMF ℕ`
equals `(pmfCDF z k) ^ np`. -/
theorem pmfCDF_map_foldr_max_iidVecPMF (z : PMF ℕ) (np k : ℕ) :
    pmfCDF ((iidVecPMF z np).map (fun u : Fin np → ℕ ↦ (List.ofFn u).foldr max 0)) k =
      (pmfCDF z k) ^ np := by
  rw [pmfCDF_eq_toReal_toOuterMeasure, toOuterMeasure_map_foldr_max_iidVecPMF, ENNReal.toReal_pow,
    ← pmfCDF_eq_toReal_toOuterMeasure]

private theorem toOuterMeasure_map_stepGen_iidVecPMF_succ (z : PMF ℕ) (np k : ℕ) :
    ((iidVecPMF z np).map
        (fun u : Fin np → ℕ ↦ if np = 0 then 0 else 1 + (List.ofFn u).foldr max 0)).toOuterMeasure
          (Finset.range (k + 2) : Set ℕ) =
      (z.toOuterMeasure (Finset.range (k + 1) : Set ℕ)) ^ np := by
  cases np with
  | zero => rw [iidVecPMF_zero, PMF.pure_map, pow_zero, PMF.toOuterMeasure_pure_apply]; simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [PMF.toOuterMeasure_map_apply, ← toOuterMeasure_map_foldr_max_iidVecPMF,
      PMF.toOuterMeasure_map_apply]
    congr 1; ext u; simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]; omega

/-- Conditional offspring generation CDF given `np` independent weighted parents: for all `np, k`,
`Prob{g(x') ≤ k + 1 | |P| = np} = (pmfCDF z k) ^ np`. -/
theorem pmfCDF_map_stepGen_iidVecPMF_succ (z : PMF ℕ) (np k : ℕ) :
    pmfCDF ((iidVecPMF z np).map
        (fun u : Fin np → ℕ ↦ if np = 0 then 0 else 1 + (List.ofFn u).foldr max 0)) (k + 1) =
      (pmfCDF z k) ^ np := by
  rw [pmfCDF_eq_toReal_toOuterMeasure, toOuterMeasure_map_stepGen_iidVecPMF_succ,
    ENNReal.toReal_pow, ← pmfCDF_eq_toReal_toOuterMeasure]

private theorem hasSum_poisson_mul_pow (lam : ℝ≥0) (t : ℝ) :
    HasSum (fun np : ℕ ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ np / (np.factorial : ℝ) * t ^ np)
      (Real.exp ((lam : ℝ) * (t - 1))) := by
  have hexp : HasSum (fun np : ℕ ↦ ((lam : ℝ) * t) ^ np / (np.factorial : ℝ))
      (Real.exp ((lam : ℝ) * t)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * t)
  have hmul := hexp.mul_left (Real.exp (-(lam : ℝ)))
  have hval : Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * t) = Real.exp ((lam : ℝ) * (t - 1)) :=
    by rw [← Real.exp_add]; congr 1; ring
  rw [hval] at hmul; exact hmul.congr_fun fun np ↦ by rw [mul_pow]; ring

/-- `ℝ≥0∞`-valued evaluation of `populationGenStepPMF` at generation `0`. -/
theorem populationGenStepPMF_zero (lam : ℝ≥0) (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    populationGenStepPMF lam g w hw0 hwt 0 = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
  rw [populationGenStepPMF_def, PMF.bind_apply, tsum_eq_single 0 (fun np hnp ↦ ?_)]
  · rw [iidVecPMF_zero, PMF.pure_map]
    simp only [↓reduceIte, PMF.pure_apply_self, mul_one, poissonParentPMF_apply]; simp
  · refine mul_eq_zero_of_right _ ?_; rw [PMF.map_apply, tsum_eq_zero_iff]
    intro u; simp only [hnp, ↓reduceIte]; split_ifs with h <;> [omega; rfl]

/-- Generation `0` always belongs to `(populationGenStepPMF lam g w hw0 hwt).support`. -/
theorem zero_mem_support_populationGenStepPMF (lam : ℝ≥0) (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    0 ∈ (populationGenStepPMF lam g w hw0 hwt).support := by
  rw [PMF.mem_support_iff, populationGenStepPMF_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.exp_pos _

/-- Generation-`0` CDF value `G'_0 = e ^ (-λ)` of `populationGenStepPMF`. -/
theorem pmfCDF_populationGenStepPMF_zero (lam : ℝ≥0) (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) :
    pmfCDF (populationGenStepPMF lam g w hw0 hwt) 0 = Real.exp (-(lam : ℝ)) := by
  rw [pmfCDF_zero, populationGenStepPMF_zero, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Closed-form post-clade CDF formula `G'_{k + 1} = e ^ (λ * (Z_k - 1))` for
`populationGenStepPMF`, where `Z_k = pmfCDF (weightedGenPMF g w hw0 hwt) k`. -/
theorem pmfCDF_populationGenStepPMF_succ (lam : ℝ≥0) (g : PMF ℕ) (w : ℕ → ℝ≥0)
    (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0) (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞)
    (k : ℕ) :
    pmfCDF (populationGenStepPMF lam g w hw0 hwt) (k + 1) =
      Real.exp ((lam : ℝ) * (pmfCDF (weightedGenPMF g w hw0 hwt) k - 1)) := by
  rw [pmfCDF_eq_toReal_toOuterMeasure, populationGenStepPMF_def, PMF.toOuterMeasure_bind_apply]
  set z := weightedGenPMF g w hw0 hwt
  have hnn : ∀ np : ℕ, 0 ≤ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ np / (np.factorial : ℝ) := fun np ↦
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg lam.coe_nonneg np)) (Nat.cast_nonneg _)
  have hterm : ∀ np : ℕ, poissonParentPMF lam np * ((iidVecPMF z np).map
        (fun u : Fin np → ℕ ↦ if np = 0 then 0 else 1 + (List.ofFn u).foldr max 0)).toOuterMeasure
          (Finset.range (k + 2) : Set ℕ) =
      ENNReal.ofReal
        (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ np / (np.factorial : ℝ) * (pmfCDF z k) ^ np) := by
    intro np; rw [toOuterMeasure_map_stepGen_iidVecPMF_succ, poissonParentPMF_apply]
    have hz : z.toOuterMeasure (Finset.range (k + 1) : Set ℕ) = ENNReal.ofReal (pmfCDF z k) := by
      rw [pmfCDF_eq_toReal_toOuterMeasure, ENNReal.ofReal_toReal]
      rw [PMF.toOuterMeasure_apply_finset]; exact ENNReal.sum_ne_top.mpr fun i _ ↦ z.apply_ne_top i
    rw [hz, ← ENNReal.ofReal_pow (pmfCDF_nonneg z k), ← ENNReal.ofReal_mul (hnn np)]
  simp_rw [hterm]; rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  have hreal : (fun np : ℕ ↦ (ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ np /
          (np.factorial : ℝ) * (pmfCDF z k) ^ np)).toReal) =
      fun np : ℕ ↦
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ np / (np.factorial : ℝ) * (pmfCDF z k) ^ np :=
    funext fun np ↦ ENNReal.toReal_ofReal (mul_nonneg (hnn np) (pow_nonneg (pmfCDF_nonneg z k) np))
  rw [hreal]; exact (hasSum_poisson_mul_pow lam (pmfCDF z k)).tsum_eq

/-- For `0 < lam`, generation `k + 1` lies in `(populationGenStepPMF lam g w hw0 hwt).support` iff
`k` lies in `(weightedGenPMF g w hw0 hwt).support`. -/
theorem mem_support_populationGenStepPMF_succ_iff {lam : ℝ≥0} (hlam : 0 < lam) (g : PMF ℕ)
    (w : ℕ → ℝ≥0) (hw0 : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ 0)
    (hwt : (∑' i : ℕ, g i * (w i : ℝ≥0∞)) ≠ ∞) (k : ℕ) :
    k + 1 ∈ (populationGenStepPMF lam g w hw0 hwt).support ↔
      k ∈ (weightedGenPMF g w hw0 hwt).support := by
  set p := populationGenStepPMF lam g w hw0 hwt; set z := weightedGenPMF g w hw0 hwt
  have hpos : ∀ (q : PMF ℕ) (m : ℕ), m ∈ q.support ↔ 0 < (q m).toReal := fun q m ↦ by
    rw [PMF.mem_support_iff]
    exact ⟨fun h ↦ ENNReal.toReal_pos h (q.apply_ne_top m), fun h h0 ↦ by simp [h0] at h⟩
  have hlpos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  rw [hpos p (k + 1), hpos z k, ← pmfCDF_sub_pmfCDF p k, sub_pos, pmfCDF_populationGenStepPMF_succ]
  cases k with
  | zero =>
    rw [pmfCDF_populationGenStepPMF_zero, Real.exp_lt_exp, pmfCDF_zero]
    exact ⟨fun h ↦ pos_of_mul_pos_right (by linarith) lam.coe_nonneg, fun h ↦ by nlinarith⟩
  | succ m =>
    rw [pmfCDF_populationGenStepPMF_succ, Real.exp_lt_exp, ← pmfCDF_sub_pmfCDF]
    exact ⟨fun h ↦ pos_of_mul_pos_right (by linarith) lam.coe_nonneg, fun h ↦ by nlinarith⟩

/-- Closed-form post-clade generation CDF `G'_{k + 1} = e ^ (λ * (Z_k - 1))` for `offspringPMF`
from any nonempty clade `C` of short pre-games. -/
theorem pmfCDF_offspringPMF_succ (lam : ℝ≥0) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {C : List PGame.{u}} (hC : C ≠ []) (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    pmfCDF ((offspringPMF (poissonParentPMF lam) Ds C w hw).map generation) (k + 1) =
      Real.exp ((lam : ℝ) * (pmfCDF (weightedGenPMF (cladeListGenPMF C hC) w
        (weightedGen_cladeList_ne_zero hC hw) (weightedGen_cladeList_ne_top C hC w)) k - 1)) := by
  rw [map_generation_offspringPMF_eq_populationGenStepPMF _ _ hC hCS,
    pmfCDF_populationGenStepPMF_succ]

/-- Closed-form post-clade generation CDF `G'_{k + 1} = e ^ (λ * (Z_k - 1))` for tie-safe
`numericOffspringPMF` from any nonempty clade `C` of short pre-games. -/
theorem pmfCDF_numericOffspringPMF_succ (lam : ℝ≥0) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    {C : List PGame.{u}} (hC : C ≠ []) (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    pmfCDF ((numericOffspringPMF (poissonParentPMF lam) Ds C w hw).map generation) (k + 1) =
      Real.exp ((lam : ℝ) * (pmfCDF (weightedGenPMF (cladeListGenPMF C hC) w
        (weightedGen_cladeList_ne_zero hC hw) (weightedGen_cladeList_ne_top C hC w)) k - 1)) := by
  rw [map_generation_numericOffspringPMF_eq_populationGenStepPMF _ _ hC hCS,
    pmfCDF_populationGenStepPMF_succ]

/-- Summability of the empirical clade CDF `cladeVecGenCDF C' k` weighted by `cladeStepPMF`. -/
theorem summable_cladeStepPMF_mul_genCDF (n : ℕ) (Dp : PMF ℕ) (Ds : (np : ℕ) → PMF (Fin (np + 1)))
    (C : List PGame.{u}) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    Summable fun C' : Fin n → PGame.{u} ↦
      (cladeStepPMF n Dp Ds C w hw C').toReal * cladeVecGenCDF C' k :=
  summable_pmf_mul_of_bdd _ fun C' ↦ cladeVecGenCDF_eq_card_div C' k ▸ card_div_bounds _

/-- For `n ≠ 0`, the expected empirical clade CDF at `k` under `cladeStepPMF` equals
`pmfCDF ((offspringPMF Dp Ds C w hw).map generation) k`. -/
theorem expected_cladeStepPMF_genCDF {n : ℕ} (hn : n ≠ 0) (Dp : PMF ℕ)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) (C : List PGame.{u}) (w : ℕ → ℝ≥0)
    (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    (∑' C' : Fin n → PGame.{u}, (cladeStepPMF n Dp Ds C w hw C').toReal * cladeVecGenCDF C' k) =
      pmfCDF ((offspringPMF Dp Ds C w hw).map generation) k := by
  simp_rw [cladeVecGenCDF_def, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun i _ ↦ summable_cladeStepPMF_mul_genProp n Dp Ds C w hw i),
    pmfCDF_def]
  exact Finset.sum_congr rfl fun i _ ↦ expected_cladeStepPMF_genProp hn Dp Ds C w hw i

/-- For `n ≠ 0` and any nonempty clade `C` of short pre-games, the expected empirical post-clade CDF
at `k + 1` under `cladeStepPMF` with `Poisson(λ)` parent counts equals `e ^ (λ * (Z_k - 1))`. -/
theorem expected_cladeStepPMF_genCDF_succ {n : ℕ} (hn : n ≠ 0) (lam : ℝ≥0)
    (Ds : (np : ℕ) → PMF (Fin (np + 1))) {C : List PGame.{u}} (hC : C ≠ [])
    (hCS : ∀ x ∈ C, PGame.IsShort x) (w : ℕ → ℝ≥0) (hw : ∃ x ∈ C, 0 < w (generation x)) (k : ℕ) :
    (∑' C' : Fin n → PGame.{u},
        (cladeStepPMF n (poissonParentPMF lam) Ds C w hw C').toReal * cladeVecGenCDF C' (k + 1)) =
      Real.exp ((lam : ℝ) * (pmfCDF (weightedGenPMF (cladeListGenPMF C hC) w
        (weightedGen_cladeList_ne_zero hC hw) (weightedGen_cladeList_ne_top C hC w)) k - 1)) := by
  rw [expected_cladeStepPMF_genCDF hn, pmfCDF_offspringPMF_succ _ _ hC hCS]

end Papers.arxiv_2504_07152
