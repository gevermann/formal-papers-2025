module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2504_05819.FrechetTaylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Multi-Index Polynomial Approximation and Dimension-Truncation Bound

This module formalizes the $J$-variate multi-index set $\mathcal{K}$, the basis monomials
$\xi_{y; k}$, the directional Fréchet Taylor coefficients $G_k(x)$, the local Taylor polynomial
$\mathcal{P}_{J, K}$, the multinomial symmetry reindexing identity, the dimension-truncation
remainder $\mathcal{R}_D^{(K, J)}(x, y)$ together with Lemma 2.1, and truncated Taylor coefficient
vectors for smoothness order $\beta \le K$.

## Main declarations

* `Papers.arxiv_2504_05819.multiIndexDeg`: total degree $|k| = \sum_{l < J} k_l$.
* `Papers.arxiv_2504_05819.multiIndexSet`: index set
  $\mathcal{K} = \{k \in \mathbb{N}_0^J : |k| < K\}$.
* `Papers.arxiv_2504_05819.monomialVal`: basis monomial $\xi_{y; k}$.
* `Papers.arxiv_2504_05819.taylorCoeff`: directional Fréchet Taylor coefficient $G_k(x)$.
* `Papers.arxiv_2504_05819.basisProj`: orthogonal projection onto
  $\mathrm{span}(\varphi_0, \ldots, \varphi_{J-1})$.
* `Papers.arxiv_2504_05819.localPolyApprox`: local polynomial Taylor approximation
  $\mathcal{P}_{J, K}$.
* `Papers.arxiv_2504_05819.localPolyApprox_eq_sum_iteratedFDeriv_basisProj`: equivalence between
  $\mathcal{P}_{J, K}$ and the projected Fréchet Taylor polynomial.
* `Papers.arxiv_2504_05819.dimApproxRemainder`: finite-dimensional truncation remainder
  $\mathcal{R}_D^{(K, J)}(x, y)$.
* `Papers.arxiv_2504_05819.abs_dimApproxRemainder_le`: Lemma 2.1 upper bound on
  $|\mathcal{R}_D^{(K, J)}(x, y)|$.
* `Papers.arxiv_2504_05819.truncTaylorCoeffVec`: truncated Taylor coefficient vector for
  $\beta \le K$.

## Source correspondence

* Section 2 (`main.tex`, lines 121–139) & Section 5 (`main.tex`, lines 328–365): all declarations
  in this module.
-/

public section

noncomputable section

open Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff BigOperators Finset

namespace Papers.arxiv_2504_05819

section MultiIndexCombinatorics

/-- Total degree $|k| = \sum_{l=0}^{J-1} k_l$ of a $J$-variate multi-index `k : Fin J → ℕ`. -/
def multiIndexDeg {J : ℕ} (k : Fin J → ℕ) : ℕ :=
  ∑ l : Fin J, k l

/-- Definitional unfolding of `multiIndexDeg`. -/
theorem multiIndexDeg_def {J : ℕ} (k : Fin J → ℕ) :
    multiIndexDeg k = ∑ l : Fin J, k l := by
  rfl

/-- The zero multi-index has total degree `0`. -/
@[simp, grind =]
theorem multiIndexDeg_zero (J : ℕ) :
    multiIndexDeg (0 : Fin J → ℕ) = 0 := by
  simp [multiIndexDeg]

/-- Finite set $\mathcal{K} = \{k \in \mathbb{N}_0^J : |k| < K\}$ of $J$-variate multi-indices of
total degree strictly less than `K` (equivalently $\le K - 1$ when $K \ge 1$). -/
def multiIndexSet (J K : ℕ) : Finset (Fin J → ℕ) :=
  (Fintype.piFinset fun _ : Fin J ↦ Finset.range K).filter (fun k ↦ multiIndexDeg k < K)

/-- Definitional unfolding of `multiIndexSet`. -/
theorem multiIndexSet_def (J K : ℕ) :
    multiIndexSet J K =
      (Fintype.piFinset fun _ : Fin J ↦ Finset.range K).filter (fun k ↦ multiIndexDeg k < K) := by
  rfl

/-- Membership in `multiIndexSet J K` is equivalent to `multiIndexDeg k < K`. -/
@[simp, grind =]
theorem mem_multiIndexSet_iff {J K : ℕ} {k : Fin J → ℕ} :
    k ∈ multiIndexSet J K ↔ multiIndexDeg k < K := by
  rw [multiIndexSet, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨fun l ↦ ?_, hk⟩⟩
  rw [Finset.mem_range]
  exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)) hk

/-- For `1 ≤ K`, membership in `multiIndexSet J K` is equivalent to `multiIndexDeg k ≤ K - 1`. -/
theorem mem_multiIndexSet_iff_le_pred {J K : ℕ} {k : Fin J → ℕ} (hK : 1 ≤ K) :
    k ∈ multiIndexSet J K ↔ multiIndexDeg k ≤ K - 1 := by
  rw [mem_multiIndexSet_iff]
  omega

/-- The zero multi-index belongs to `multiIndexSet J K` whenever `1 ≤ K`. -/
theorem zero_mem_multiIndexSet {J K : ℕ} (hK : 1 ≤ K) :
    (0 : Fin J → ℕ) ∈ multiIndexSet J K := by
  simp [Nat.pos_of_ne_zero (by omega : K ≠ 0)]

/-- Disjoint union decomposition of `multiIndexSet J K` by exact total degree
`d ∈ Finset.range K`. -/
theorem multiIndexSet_eq_biUnion_piAntidiag (J K : ℕ) :
    multiIndexSet J K =
      (Finset.range K).biUnion (fun d ↦ Finset.piAntidiag Finset.univ d) := by
  ext k
  simp [multiIndexDeg]

private def repeatedBlockList : ∀ {J : ℕ}, (Fin J → ℕ) → List (Fin J)
  | 0, _ => []
  | _ + 1, k =>
    List.replicate (k 0) 0 ++ (repeatedBlockList (fun i ↦ k i.succ)).map Fin.succ

private theorem length_repeatedBlockList {J : ℕ} (k : Fin J → ℕ) :
    (repeatedBlockList k).length = multiIndexDeg k := by
  induction J with
  | zero => simp [repeatedBlockList, multiIndexDeg]
  | succ J ih =>
    simp [repeatedBlockList, multiIndexDeg, Fin.sum_univ_succ, ih]

private theorem count_repeatedBlockList {J : ℕ} (k : Fin J → ℕ) (l : Fin J) :
    (repeatedBlockList k).count l = k l := by
  induction J with
  | zero => exact Fin.elim0 l
  | succ J ih =>
    simp only [repeatedBlockList, List.count_append]
    refine Fin.cases ?_ ?_ l
    · have h0 : ((repeatedBlockList fun i ↦ k i.succ).map Fin.succ).count 0 = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
        exact Fin.succ_ne_zero a ha
      simp [h0]
    · intro i
      have hsucc : (List.replicate (k 0) (0 : Fin (J + 1))).count i.succ = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [List.mem_replicate] at hmem
        exact Fin.succ_ne_zero i hmem.2
      rw [hsucc, zero_add, List.count_map_of_injective _ _ (Fin.succ_injective _), ih]

/-- Block-repeated coordinate index mapping `Fin (multiIndexDeg k)` to `Fin J` so that each
`l : Fin J` occurs with multiplicity `k l`. -/
def repeatedBlockIdx {J : ℕ} (k : Fin J → ℕ) (i : Fin (multiIndexDeg k)) : Fin J :=
  (repeatedBlockList k)[i.val]'(by rw [length_repeatedBlockList]; exact i.isLt)

private theorem ofFn_repeatedBlockIdx {J : ℕ} (k : Fin J → ℕ) :
    List.ofFn (repeatedBlockIdx k) = repeatedBlockList k := by
  apply List.ext_getElem
  · simp [length_repeatedBlockList]
  · intro i h₁ h₂
    simp [repeatedBlockIdx]

private theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {m : ℕ}
    (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = #{i : Fin m | f i = a} := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : f 0 = a
    · simp [List.ofFn_succ, Fin.card_filter_univ_succ, ih, h, add_comm]
    · simp [List.ofFn_succ, Fin.card_filter_univ_succ, ih, h]

/-- Every index `l : Fin J` appears in `repeatedBlockIdx k` with exact cardinality `k l`. -/
theorem card_filter_repeatedBlockIdx_eq {J : ℕ} (k : Fin J → ℕ) (l : Fin J) :
    #{i : Fin (multiIndexDeg k) | repeatedBlockIdx k i = l} = k l := by
  rw [← count_ofFn_eq_card_filter, ofFn_repeatedBlockIdx, count_repeatedBlockList]

private theorem card_tuples_with_counts :
    ∀ {m : ℕ} (s : Finset ℕ) (k : ℕ → ℕ),
      ∑ a ∈ s, k a = m →
      #((Fintype.piFinset fun _ : Fin m ↦ s).filter
          (fun f ↦ ∀ a ∈ s, #{i : Fin m | f i = a} = k a)) =
        Nat.multinomial s k := by
  intro m s
  induction s using Finset.cons_induction generalizing m with
  | empty =>
    intro k hk
    simp only [Finset.sum_empty] at hk
    subst hk
    have hcard : #((Fintype.piFinset fun _ : Fin 0 ↦ (∅ : Finset ℕ)).filter
        (fun f ↦ ∀ a ∈ (∅ : Finset ℕ), #{i : Fin 0 | f i = a} = k a)) = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_self, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by subst h; trivial⟩
    rw [hcard, Nat.multinomial_empty]
  | cons a s has ih =>
    intro k hk
    rw [Finset.sum_cons] at hk
    rw [Nat.multinomial_cons has]
    let T := (Finset.univ : Finset (Fin m)).powersetCard (k a)
    let Fib (S : Finset (Fin m)) : Finset (Fin m → ℕ) :=
      (Fintype.piFinset fun _ : Fin m ↦ s.cons a has).filter
        (fun f ↦ (∀ b ∈ s.cons a has, #{i : Fin m | f i = b} = k b) ∧
          Finset.univ.filter (fun i ↦ f i = a) = S)
    have hpart :
        (Fintype.piFinset fun _ : Fin m ↦ s.cons a has).filter
          (fun f ↦ ∀ b ∈ s.cons a has, #{i : Fin m | f i = b} = k b) = T.biUnion Fib := by
      ext f
      simp only [T, Fib, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hf1, hf2⟩
        exact ⟨Finset.univ.filter (fun i ↦ f i = a), hf2 a (Finset.mem_cons_self a s),
          hf1, hf2, rfl⟩
      · rintro ⟨S, _, hf1, hf2, _⟩
        exact ⟨hf1, hf2⟩
    have hdisj : (T : Set (Finset (Fin m))).PairwiseDisjoint Fib := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Fib, Finset.mem_filter] at hf1 hf2
      exact hne (hf1.2.2.symm.trans hf2.2.2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hfib_card : ∀ S ∈ T, #(Fib S) = Nat.multinomial s k := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hSc_card : #(Sᶜ : Finset (Fin m)) = ∑ b ∈ s, k b := by
        have htot : #S + #(Sᶜ : Finset (Fin m)) = m := by
          simp
        omega
      let e : {j : Fin m // j ∉ S} ≃ Fin (∑ b ∈ s, k b) :=
        Fintype.equivOfCardEq (by simp [← Finset.mem_compl, Fintype.card_coe, hSc_card])
      let GoodSub : Finset (Fin (∑ b ∈ s, k b) → ℕ) :=
        (Fintype.piFinset fun _ : Fin (∑ b ∈ s, k b) ↦ s).filter
          (fun g ↦ ∀ b ∈ s, #{r : Fin (∑ b ∈ s, k b) | g r = b} = k b)
      have hbij : #(Fib S) = #GoodSub := by
        refine Finset.card_bij (fun f _ r ↦ f (e.symm r)) ?_ ?_ ?_
        · intro f hf
          simp only [Fib, Finset.mem_filter, Fintype.mem_piFinset] at hf
          rcases hf with ⟨hf_mem, hf_cnt, hf_S⟩
          simp only [GoodSub, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun r ↦ ?_, fun b hb ↦ ?_⟩
          · have hnotS : (e.symm r).1 ∉ S := (e.symm r).2
            have hneq : f (e.symm r).1 ≠ a := by
              intro heq
              have hmem : (e.symm r).1 ∈ Finset.univ.filter (fun i ↦ f i = a) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              rw [hf_S] at hmem
              exact hnotS hmem
            rcases Finset.mem_cons.mp (hf_mem (e.symm r).1) with rfl | hbs
            · exact absurd rfl hneq
            · exact hbs
          · have hbn : b ≠ a := fun hba ↦ has (hba ▸ hb)
            have hsub_eq : #{r : Fin (∑ c ∈ s, k c) | f (e.symm r) = b} =
                #{i : Fin m | f i = b} := by
              refine Finset.card_bij (fun r _ ↦ (e.symm r).1) ?_ ?_ ?_
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                exact hr
              · intro r₁ _ r₂ _ hval
                exact e.symm.injective (Subtype.ext hval)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hiS : i ∉ S := by
                  intro hi_in
                  have hmem : i ∈ Finset.univ.filter (fun j ↦ f j = a) := hf_S.symm ▸ hi_in
                  rw [Finset.mem_filter] at hmem
                  exact hbn (hi.symm.trans hmem.2)
                refine ⟨e ⟨i, hiS⟩, ?_, by simp⟩
                simp [hi]
            rw [hsub_eq, hf_cnt b (Finset.mem_cons_of_mem hb)]
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Fib, Finset.mem_filter] at hf₁ hf₂
          ext i
          by_cases hi : i ∈ S
          · have h1 : f₁ i = a := by
              have : i ∈ Finset.univ.filter (fun j ↦ f₁ j = a) := hf₁.2.2.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            have h2 : f₂ i = a := by
              have : i ∈ Finset.univ.filter (fun j ↦ f₂ j = a) := hf₂.2.2.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            rw [h1, h2]
          · have hr := congr_fun heq (e ⟨i, hi⟩)
            simpa using hr
        · intro g hg
          simp only [GoodSub, Finset.mem_filter, Fintype.mem_piFinset] at hg
          let f : Fin m → ℕ := fun i ↦ if hi : i ∈ S then a else g (e ⟨i, hi⟩)
          refine ⟨f, ?_, ?_⟩
          · simp only [Fib, Finset.mem_filter, Fintype.mem_piFinset]
            have hfS : Finset.univ.filter (fun i ↦ f i = a) = S := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
              split_ifs with hi
              · simp [hi]
              · simp only [hi, iff_false]
                intro hga
                exact has (hga ▸ hg.1 (e ⟨i, hi⟩))
            refine ⟨fun i ↦ ?_, fun b hb ↦ ?_, hfS⟩
            · dsimp [f]
              split_ifs with hi
              · exact Finset.mem_cons_self a s
              · exact Finset.mem_cons_of_mem (hg.1 (e ⟨i, hi⟩))
            · rcases Finset.mem_cons.mp hb with rfl | hbs
              · rw [hfS, hS.2]
              · have hba : b ≠ a := fun h ↦ has (h ▸ hbs)
                rw [← hg.2 b hbs]
                refine Finset.card_bij (fun i hi ↦ e ⟨i, by
                    intro hiS
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hiS,
                      ↓reduceDIte] at hi
                    exact hba hi.symm⟩) ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hi ⊢
                  split_ifs at hi with hiS
                  · exact absurd hi.symm hba
                  · exact hi
                · intro i₁ hi₁ i₂ hi₂ he_eq
                  have hsub := e.injective he_eq
                  exact congr_arg Subtype.val hsub
                · intro r hr
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                  refine ⟨(e.symm r).1, ?_, by simp⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, (e.symm r).2,
                    ↓reduceDIte]
                  simpa using hr
          · ext r
            simp [f, (e.symm r).2]
      rw [hbij]
      exact ih k rfl
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    simp only [T, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hk]

private theorem card_tuples_fin_eq_multinomial {J d : ℕ} (k : Fin J → ℕ)
    (hk : multiIndexDeg k = d) :
    #{l : Fin d → Fin J | (fun j : Fin J ↦ #{q : Fin d | l q = j}) = k} =
      Nat.multinomial Finset.univ k := by
  let kNat : ℕ → ℕ := fun n ↦ if h : n < J then k ⟨n, h⟩ else 0
  have hsum : ∑ n ∈ Finset.range J, kNat n = d := by
    rw [← hk, multiIndexDeg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [kNat, j.isLt]
  have hk' : ∑ i : Fin J, k i = d := hk
  have hmult : Nat.multinomial (Finset.range J) kNat = Nat.multinomial Finset.univ k := by
    rw [Nat.multinomial, Nat.multinomial, hsum, hk']
    congr 1
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [kNat, j.isLt]
  rw [← hmult, ← card_tuples_with_counts (Finset.range J) kNat hsum]
  refine Finset.card_bij (fun l _ q ↦ (l q).val) ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun q ↦ (l q).isLt, fun n hn ↦ ?_⟩
    simp only [kNat, hn, ↓reduceDIte, ← hl]
    refine Finset.card_bij (fun q _ ↦ q) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact Fin.ext hq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q, by simp [hq], rfl⟩
  · intro l₁ _ l₂ _ hval
    ext q
    exact congr_fun hval q
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hf
    let l : Fin d → Fin J := fun q ↦ ⟨f q, hf.1 q⟩
    refine ⟨l, ?_, by ext q; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext j
    have hj := hf.2 j.val j.isLt
    simp only [kNat, j.isLt, ↓reduceDIte] at hj
    rw [← hj]
    refine Finset.card_bij (fun q _ ↦ q) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, l, Fin.ext_iff] at hq ⊢
      exact hq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q, by simp [l, Fin.ext_iff, hq], rfl⟩

end MultiIndexCombinatorics

section MultiIndexApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Multi-index monomial $\xi_{y; k} = \prod_{l=0}^{J-1} \langle y - x, \varphi_l \rangle^{k_l}$
in the first `J` basis coordinates of `y - x`. -/
def monomialVal (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (y : H) (k : Fin J → ℕ) : ℝ :=
  ∏ l : Fin J, (⟪y - x, φ l.val⟫_ℝ) ^ (k l)

/-- Definitional unfolding of `monomialVal`. -/
theorem monomialVal_def (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (y : H) (k : Fin J → ℕ) :
    monomialVal x φ J y k = ∏ l : Fin J, (⟪y - x, φ l.val⟫_ℝ) ^ (k l) := by
  rfl

/-- At the zero multi-index `k = 0`, `monomialVal` evaluates to `1`. -/
@[simp, grind =]
theorem monomialVal_zero (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (y : H) :
    monomialVal x φ J y 0 = 1 := by
  simp [monomialVal]

/-- Block-repeated tuple of orthonormal basis elements
$(\varphi_0, \ldots, \varphi_0, \ldots, \varphi_{J-1}, \ldots, \varphi_{J-1})$ with multiplicity
`k l` for each `l : Fin J`. -/
def repeatedBasisTuple (φ : HilbertBasis ℕ ℝ H) {J : ℕ} (k : Fin J → ℕ) :
    Fin (multiIndexDeg k) → H :=
  fun i ↦ φ (repeatedBlockIdx k i).val

/-- Definitional unfolding of `repeatedBasisTuple`. -/
theorem repeatedBasisTuple_def (φ : HilbertBasis ℕ ℝ H) {J : ℕ} (k : Fin J → ℕ) :
    repeatedBasisTuple φ k = fun i ↦ φ (repeatedBlockIdx k i).val := by
  rfl

/-- Scaled directional Fréchet Taylor coefficient
$G_k(x) = g^{(|k|)}(x; \varphi_0^{k_0}, \ldots, \varphi_{J-1}^{k_{J-1}}) / \prod_l k_l!$. -/
def taylorCoeff (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) {J : ℕ} (k : Fin J → ℕ) : ℝ :=
  iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k) /
    ∏ l : Fin J, ((k l).factorial : ℝ)

/-- Definitional unfolding of `taylorCoeff`. -/
theorem taylorCoeff_def (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) {J : ℕ} (k : Fin J → ℕ) :
    taylorCoeff g x φ k =
      iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k) /
        ∏ l : Fin J, ((k l).factorial : ℝ) := by
  rfl

/-- At the zero multi-index `k = 0`, `taylorCoeff g x φ 0` equals `g x`. -/
@[simp, grind =]
theorem taylorCoeff_zero (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) :
    taylorCoeff g x φ (0 : Fin J → ℕ) = g x := by
  have hdeg : multiIndexDeg (0 : Fin J → ℕ) = 0 := multiIndexDeg_zero J
  have hnum : ∀ (d : ℕ) (u : Fin d → H), d = 0 → iteratedFDeriv ℝ d g x u = g x := by
    rintro _ u rfl
    simp
  rw [taylorCoeff, hnum _ _ hdeg]
  simp

/-- Finite-dimensional orthogonal projection
$\sum_{l=0}^{J-1} \langle v, \varphi_l \rangle \varphi_l$ of `v : H` onto the span of the first
`J` elements of `φ`. -/
def basisProj (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) : H :=
  ∑ l : Fin J, ⟪v, φ l.val⟫_ℝ • φ l.val

/-- Definitional unfolding of `basisProj`. -/
theorem basisProj_def (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) :
    basisProj φ J v = ∑ l : Fin J, ⟪v, φ l.val⟫_ℝ • φ l.val := by
  rfl

private theorem inner_basisProj_right (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) :
    ⟪v, basisProj φ J v⟫_ℝ = ∑ n ∈ Finset.range J, ⟪v, φ n⟫_ℝ ^ 2 := by
  rw [basisProj, inner_sum]
  simp_rw [real_inner_smul_right, ← sq]
  exact Fin.sum_univ_eq_sum_range (fun n ↦ ⟪v, φ n⟫_ℝ ^ 2) J

private theorem norm_basisProj_sq (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) :
    ‖basisProj φ J v‖ ^ 2 = ∑ n ∈ Finset.range J, ⟪v, φ n⟫_ℝ ^ 2 := by
  rw [basisProj, ← real_inner_self_eq_norm_sq, sum_inner]
  have hortho : ∀ i j : Fin J, ⟪φ i.val, φ j.val⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp [φ.orthonormal.1 i.val]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact φ.orthonormal.2 (Fin.val_injective.ne hij)
  have hrow : ∀ i : Fin J,
      ⟪⟪v, φ i.val⟫_ℝ • φ i.val, ∑ l : Fin J, ⟪v, φ l.val⟫_ℝ • φ l.val⟫_ℝ =
        ⟪v, φ i.val⟫_ℝ ^ 2 := by
    intro i
    rw [inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right, hortho i, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  simp_rw [hrow]
  exact Fin.sum_univ_eq_sum_range (fun n ↦ ⟪v, φ n⟫_ℝ ^ 2) J

/-- Summability of squared tail inner products
$\sum_{m=0}^\infty \langle v, \varphi_{J+m} \rangle^2$. -/
theorem summable_inner_basis_tail_sq (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) :
    Summable fun m : ℕ ↦ ⟪v, φ (J + m)⟫_ℝ ^ 2 := by
  have hfull : Summable fun n : ℕ ↦ ⟪v, φ n⟫_ℝ ^ 2 := by
    convert φ.summable_inner_mul_inner v v using 1
    ext n
    rw [real_inner_comm (φ n) v, sq]
  have hshift := (summable_nat_add_iff J).mpr hfull
  convert hshift using 1
  ext m
  rw [add_comm]

/-- Parseval identity for the orthogonal projection residual:
$\|v - \sum_{l < J} \langle v, \varphi_l \rangle \varphi_l\|^2 =
\sum_{m=0}^\infty \langle v, \varphi_{J+m} \rangle^2$. -/
theorem norm_sub_basisProj_sq (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) :
    ‖v - basisProj φ J v‖ ^ 2 = ∑' m : ℕ, ⟪v, φ (J + m)⟫_ℝ ^ 2 := by
  have hfull : Summable fun n : ℕ ↦ ⟪v, φ n⟫_ℝ ^ 2 := by
    convert φ.summable_inner_mul_inner v v using 1
    ext n
    rw [real_inner_comm (φ n) v, sq]
  have htsum : ∑' n : ℕ, ⟪v, φ n⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    convert φ.tsum_inner_mul_inner v v using 1
    congr 1 with n
    rw [real_inner_comm (φ n) v, sq]
  have hsplit := hfull.sum_add_tsum_nat_add J
  have hshift : (∑' i : ℕ, ⟪v, φ (i + J)⟫_ℝ ^ 2) = ∑' m : ℕ, ⟪v, φ (J + m)⟫_ℝ ^ 2 := by
    congr 1 with m
    rw [add_comm]
  rw [hshift, htsum] at hsplit
  rw [norm_sub_sq_real, inner_basisProj_right, norm_basisProj_sq, ← hsplit]
  ring

/-- Orthogonal basis projection does not increase the Hilbert norm: `‖basisProj φ J v‖ ≤ ‖v‖`. -/
theorem norm_basisProj_le (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (v : H) :
    ‖basisProj φ J v‖ ≤ ‖v‖ := by
  have hsq : ‖basisProj φ J v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖v - basisProj φ J v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, inner_basisProj_right, norm_basisProj_sq] at hnonneg
    rw [norm_basisProj_sq]
    linarith
  nlinarith [norm_nonneg (basisProj φ J v), norm_nonneg v]

/-- Local Taylor polynomial approximation
$\mathcal{P}_{J,K}(\langle y - x, \varphi_0 \rangle, \ldots, \langle y - x, \varphi_{J-1} \rangle)
= \sum_{k \in \mathcal{K}} \xi_{y; k} G_k(x)$ of degree $< K$ in the first `J` coordinates. -/
def localPolyApprox (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (y : H) : ℝ :=
  ∑ k ∈ multiIndexSet J K, monomialVal x φ J y k * taylorCoeff g x φ k

/-- Definitional unfolding of `localPolyApprox`. -/
theorem localPolyApprox_def (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (y : H) :
    localPolyApprox g x φ J K y =
      ∑ k ∈ multiIndexSet J K, monomialVal x φ J y k * taylorCoeff g x φ k := by
  rfl

private theorem iteratedFDeriv_perm_of_contDiffAt {g : H → ℝ} {x : H} {m d : ℕ}
    (hg : ContDiffAt ℝ m g x) (hd : d ≤ m) (u v : Fin d → H)
    (hperm : (List.ofFn u).Perm (List.ofFn v)) :
    iteratedFDeriv ℝ d g x u = iteratedFDeriv ℝ d g x v := by
  obtain ⟨g', hg'_cd, hg'_eq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt (hg.of_le (mod_cast hd))
  rw [← (hg'_eq.iteratedFDeriv (𝕜 := ℝ) d).eq_of_nhds,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg'_cd u x,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg'_cd v x,
    hperm.iteratedFDerivAlong_eq hg'_cd (by simp)]

/-- Multilinear expansion of `localPolyApprox` by grouping multi-indices according to total degree
and multinomial multiplicity when `g` is $(K - 1)$-times continuously Fréchet differentiable at
`x`. -/
theorem localPolyApprox_eq_sum_multilinear {g : H → ℝ} {x : H} (φ : HilbertBasis ℕ ℝ H)
    {J K : ℕ} (y : H) (hg : ContDiffAt ℝ (K - 1 : ℕ) g x) :
    localPolyApprox g x φ J K y =
      ∑ d ∈ Finset.range K, ((d.factorial : ℝ)⁻¹) *
        ∑ l : Fin d → Fin J,
          iteratedFDeriv ℝ d g x (fun q ↦ φ (l q).val) * ∏ q : Fin d, ⟪y - x, φ (l q).val⟫_ℝ := by
  rw [localPolyApprox, multiIndexSet_eq_biUnion_piAntidiag, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_lt : d < K := Finset.mem_range.mp hd
    have hd_le : d ≤ K - 1 := by omega
    let fiber (k : Fin J → ℕ) : Finset (Fin d → Fin J) :=
      Finset.univ.filter (fun l ↦ (fun j : Fin J ↦ #{q : Fin d | l q = j}) = k)
    have hpart : (Finset.univ : Finset (Fin d → Fin J)) =
        (Finset.piAntidiag Finset.univ d).biUnion fiber := by
      ext l
      simp only [fiber, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_piAntidiag,
        Finset.mem_filter, true_iff, true_and]
      refine ⟨fun j ↦ #{q : Fin d | l q = j}, ?_, rfl⟩
      have hsum : ∑ j : Fin J, #{q : Fin d | l q = j} = #(Finset.univ : Finset (Fin d)) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext q
          simp
        · intro j₁ _ j₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro q hq1 hq2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          exact hne (hq1.symm.trans hq2)
      simpa using hsum
    have hdisj :
        (Finset.piAntidiag (Finset.univ : Finset (Fin J)) d : Set (Fin J → ℕ)).PairwiseDisjoint
          fiber := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl1 hl2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
      exact hne (hl1.symm.trans hl2)
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_piAntidiag] at hk
    have hdeg : multiIndexDeg k = d := hk.1
    subst hdeg
    have hterm_eq : ∀ l ∈ fiber k,
        iteratedFDeriv ℝ (multiIndexDeg k) g x (fun q ↦ φ (l q).val) *
            ∏ q : Fin (multiIndexDeg k), ⟪y - x, φ (l q).val⟫_ℝ =
          iteratedFDeriv ℝ (multiIndexDeg k) g x (repeatedBasisTuple φ k) *
            monomialVal x φ J y k := by
      intro l hl
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hprod : ∏ q : Fin (multiIndexDeg k), ⟪y - x, φ (l q).val⟫_ℝ =
          monomialVal x φ J y k := by
        rw [← Fintype.prod_fiberwise' l (fun j : Fin J ↦ ⟪y - x, φ j.val⟫_ℝ), monomialVal]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj := congr_fun hl j
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype, hj]
      have hperm_idx : (List.ofFn l).Perm (List.ofFn (repeatedBlockIdx k)) := by
        rw [List.perm_iff_count]
        intro j
        rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter,
          card_filter_repeatedBlockIdx_eq]
        exact congr_fun hl j
      have hperm_vec :
          (List.ofFn fun q ↦ φ (l q).val).Perm (List.ofFn (repeatedBasisTuple φ k)) := by
        have hmap1 : (List.ofFn fun q ↦ φ (l q).val) =
            (List.ofFn l).map (fun j : Fin J ↦ φ j.val) := by
          rw [List.map_ofFn]
          rfl
        have hmap2 : List.ofFn (repeatedBasisTuple φ k) =
            (List.ofFn (repeatedBlockIdx k)).map (fun j : Fin J ↦ φ j.val) := by
          rw [repeatedBasisTuple_def, List.map_ofFn]
          rfl
        rw [hmap1, hmap2]
        exact hperm_idx.map _
      rw [hprod, iteratedFDeriv_perm_of_contDiffAt hg hd_le _ _ hperm_vec]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard : #(fiber k) = Nat.multinomial Finset.univ k :=
      card_tuples_fin_eq_multinomial k rfl
    rw [hcard, taylorCoeff]
    have hspec : (∏ j : Fin J, ((k j).factorial : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
        ((multiIndexDeg k).factorial : ℝ) := by
      exact_mod_cast Nat.multinomial_spec Finset.univ k
    have hprod_ne : (∏ j : Fin J, ((k j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdeg_ne : ((multiIndexDeg k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hprod_ne, hdeg_ne]
    rw [← hspec]
    ring
  · intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_piAntidiag] at hk1 hk2
    exact hne (hk1.1.symm.trans hk2.1)

/-- Equivalence between `localPolyApprox` and the Fréchet Taylor polynomial evaluated at the
finite-dimensional orthogonal projection `basisProj φ J (y - x)`. -/
theorem localPolyApprox_eq_sum_iteratedFDeriv_basisProj {g : H → ℝ} {x : H}
    (φ : HilbertBasis ℕ ℝ H) {J K : ℕ} (y : H) (hg : ContDiffAt ℝ (K - 1 : ℕ) g x) :
    localPolyApprox g x φ J K y =
      ∑ d ∈ Finset.range K,
        ((d.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ d g x (fun _ ↦ basisProj φ J (y - x)) := by
  rw [localPolyApprox_eq_sum_multilinear φ y hg]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  simp only [basisProj, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

/-- Finite-dimensional approximation remainder $\mathcal{R}_D^{(K, J)}(x, y)$ separating the
infinite-dimensional Fréchet Taylor polynomial from `localPolyApprox`. -/
def dimApproxRemainder (g : H → ℝ) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (x y : H) : ℝ :=
  (∑ k ∈ Finset.range K, ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k g x (fun _ ↦ y - x)) -
    localPolyApprox g x φ J K y

/-- Definitional unfolding of `dimApproxRemainder`. -/
theorem dimApproxRemainder_def (g : H → ℝ) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (x y : H) :
    dimApproxRemainder g φ J K x y =
      (∑ k ∈ Finset.range K, ((k.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ k g x (fun _ ↦ y - x)) -
        localPolyApprox g x φ J K y := by
  rfl

/-- Complete three-part decomposition of `g y` into `localPolyApprox`, `dimApproxRemainder`, and
`smoothRemainder`. -/
theorem apply_eq_localPolyApprox_add_remainders (g : H → ℝ) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (x y : H) :
    g y = localPolyApprox g x φ J K y + dimApproxRemainder g φ J K x y +
      smoothRemainder g K x y := by
  simp [dimApproxRemainder, smoothRemainder_def]

/-- Lemma 2.1: upper bound on the finite-dimensional truncation remainder
`dimApproxRemainder` on `localBall x δ` in terms of the tail basis norm of `y - x`. -/
theorem abs_dimApproxRemainder_le {g : H → ℝ} (φ : HilbertBasis ℕ ℝ H)
    {J K : ℕ} {x y : H} {δ : ℝ} (hg : ContDiffAt ℝ (K - 1 : ℕ) g x)
    (hy : y ∈ localBall x δ) :
    |dimApproxRemainder g φ J K x y| ≤
      (∑ k ∈ Finset.Ico 1 K, δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖) *
        Real.sqrt (∑' m : ℕ, ⟪y - x, φ (J + m)⟫_ℝ ^ 2) := by
  have hyx : ‖y - x‖ ≤ δ := mem_localBall_iff.mp hy
  have hproj_le : ‖basisProj φ J (y - x)‖ ≤ δ :=
    (norm_basisProj_le φ J (y - x)).trans hyx
  have htail : ‖(y - x) - basisProj φ J (y - x)‖ =
      Real.sqrt (∑' m : ℕ, ⟪y - x, φ (J + m)⟫_ℝ ^ 2) := by
    rw [← norm_sub_basisProj_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [dimApproxRemainder, localPolyApprox_eq_sum_iteratedFDeriv_basisProj φ y hg,
    ← Finset.sum_sub_distrib]
  rcases K with _ | K'
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : (((0 : ℕ).factorial : ℝ)⁻¹) * iteratedFDeriv ℝ 0 g x (fun _ ↦ y - x) -
        (((0 : ℕ).factorial : ℝ)⁻¹) *
          iteratedFDeriv ℝ 0 g x (fun _ ↦ basisProj φ J (y - x)) = 0 := by
      simp
    rw [h0, add_zero]
    have hIco : Finset.Ico 1 (K' + 1) = (Finset.range K').image (fun m ↦ m + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hk1, hk2⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hIco, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel_right m 1
    rw [hsub1]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((m + 1).factorial : ℝ)⁻¹))]
    let L := iteratedFDeriv ℝ (m + 1) g x
    let m₁ : Fin (m + 1) → H := fun _ ↦ y - x
    let m₂ : Fin (m + 1) → H := fun _ ↦ basisProj φ J (y - x)
    have hdiff_le : |L m₁ - L m₂| ≤
        ‖L‖ * ((m + 1 : ℕ) : ℝ) * δ ^ m * ‖(y - x) - basisProj φ J (y - x)‖ := by
      rw [← Real.norm_eq_abs]
      refine (L.norm_image_sub_le' m₁ m₂).trans ?_
      have hinner_le : ∀ i : Fin (m + 1),
          (∏ j : Fin (m + 1), if j = i then ‖m₁ i - m₂ i‖ else max ‖m₁ j‖ ‖m₂ j‖) ≤
            ‖(y - x) - basisProj φ J (y - x)‖ * δ ^ m := by
        intro i
        rw [Finset.prod_ite, Finset.filter_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, Finset.prod_singleton]
        have hcard_ne : #(Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬j = i)) = m := by
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (m + 1)))) (p := fun j ↦ j = i)
          rw [Finset.filter_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h,
            Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at htot
          omega
        have hprod_rest :
            (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬j = i), max ‖m₁ j‖ ‖m₂ j‖) ≤
              δ ^ m := by
          calc
            (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬j = i), max ‖m₁ j‖ ‖m₂ j‖) ≤
                ∏ _j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬j = i), δ := by
              gcongr with j _
              exact max_le hyx hproj_le
            _ = δ ^ m := by rw [Finset.prod_const, hcard_ne]
        have hnonneg_tail : 0 ≤ ‖(y - x) - basisProj φ J (y - x)‖ := norm_nonneg _
        dsimp [m₁, m₂]
        exact mul_le_mul_of_nonneg_left hprod_rest hnonneg_tail
      calc
        ‖L‖ * ∑ i : Fin (m + 1),
            ∏ j : Fin (m + 1), (if j = i then ‖m₁ i - m₂ i‖ else max ‖m₁ j‖ ‖m₂ j‖) ≤
          ‖L‖ * ∑ _i : Fin (m + 1), (‖(y - x) - basisProj φ J (y - x)‖ * δ ^ m) := by
          gcongr with i
          exact hinner_le i
        _ = ‖L‖ * ((m + 1 : ℕ) : ℝ) * δ ^ m * ‖(y - x) - basisProj φ J (y - x)‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    change (((m + 1).factorial : ℝ)⁻¹) * |L m₁ - L m₂| ≤
      δ ^ m / (m.factorial : ℝ) * ‖L‖ * Real.sqrt (∑' n : ℕ, ⟪y - x, φ (J + n)⟫_ℝ ^ 2)
    calc
      (((m + 1).factorial : ℝ)⁻¹) * |L m₁ - L m₂| ≤
          (((m + 1).factorial : ℝ)⁻¹) *
            (‖L‖ * ((m + 1 : ℕ) : ℝ) * δ ^ m * ‖(y - x) - basisProj φ J (y - x)‖) := by
        gcongr
      _ = δ ^ m / (m.factorial : ℝ) * ‖L‖ * Real.sqrt (∑' n : ℕ, ⟪y - x, φ (J + n)⟫_ℝ ^ 2) := by
        rw [htail, Nat.factorial_succ, Nat.cast_mul]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hm_fact_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1_ne, hm_fact_ne]

/-- Truncated Taylor coefficient vector on `multiIndexSet J K` retaining coefficients of total
degree strictly below `β` and setting higher-degree entries to `0`. -/
def truncTaylorCoeffVec (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (J K β : ℕ) :
    multiIndexSet J K → ℝ :=
  fun k ↦ if multiIndexDeg k.1 < β then taylorCoeff g x φ k.1 else 0

/-- Definitional unfolding of `truncTaylorCoeffVec`. -/
theorem truncTaylorCoeffVec_def (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) (J K β : ℕ)
    (k : multiIndexSet J K) :
    truncTaylorCoeffVec g x φ J K β k =
      if multiIndexDeg k.1 < β then taylorCoeff g x φ k.1 else 0 := by
  rfl

/-- At `k = 0` (when `1 ≤ β` and `1 ≤ K`), `truncTaylorCoeffVec` evaluates to `g x`. -/
@[simp, grind =]
theorem truncTaylorCoeffVec_zero (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) {J K β : ℕ}
    (hK : 1 ≤ K) (hβ : 1 ≤ β) :
    truncTaylorCoeffVec g x φ J K β ⟨0, zero_mem_multiIndexSet hK⟩ = g x := by
  simp [truncTaylorCoeffVec, Nat.pos_of_ne_zero (by omega : β ≠ 0)]

/-- For `β ≤ K`, pairing `monomialVal` against `truncTaylorCoeffVec` over `multiIndexSet J K`
recovers the degree-`β` local polynomial `localPolyApprox g x φ J β y`. -/
theorem sum_monomialVal_mul_truncTaylorCoeffVec {g : H → ℝ} {x : H} (φ : HilbertBasis ℕ ℝ H)
    {J K β : ℕ} (hβK : β ≤ K) (y : H) :
    (∑ k : multiIndexSet J K, monomialVal x φ J y k.1 * truncTaylorCoeffVec g x φ J K β k) =
      localPolyApprox g x φ J β y := by
  rw [localPolyApprox]
  change (∑ k ∈ (multiIndexSet J K).attach,
      monomialVal x φ J y k.1 * truncTaylorCoeffVec g x φ J K β k) =
    ∑ k ∈ multiIndexSet J β, monomialVal x φ J y k * taylorCoeff g x φ k
  simp only [truncTaylorCoeffVec, mul_ite, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hk
    exact mem_multiIndexSet_iff.mpr hk
  · intro k₁ _ k₂ _ hval
    exact Subtype.ext hval
  · intro k hk
    rw [mem_multiIndexSet_iff] at hk
    refine ⟨⟨k, mem_multiIndexSet_iff.mpr (lt_of_lt_of_le hk hβK)⟩, ?_, rfl⟩
    simp [hk]

/-- Truncated-order decomposition of `g y` for smoothness order `β ≤ K`. -/
theorem apply_eq_sum_truncTaylorCoeffVec_add_remainders {g : H → ℝ} {x : H}
    (φ : HilbertBasis ℕ ℝ H) {J K β : ℕ} (hβK : β ≤ K) (y : H) :
    g y =
      (∑ k : multiIndexSet J K, monomialVal x φ J y k.1 * truncTaylorCoeffVec g x φ J K β k) +
        dimApproxRemainder g φ J β x y + smoothRemainder g β x y := by
  rw [sum_monomialVal_mul_truncTaylorCoeffVec φ hβK y]
  exact apply_eq_localPolyApprox_add_remainders g φ J β x y

end MultiIndexApprox

end Papers.arxiv_2504_05819
