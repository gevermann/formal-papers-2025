module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.EvenWalks

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# High-Trace Lower Bound for Even-`r` Kikuchi Matrices

This module proves the matching high-trace lower bound (`Lemma 1.9`, `main.tex:423-428,
697-701, 825-871`) for even-`r` Kikuchi matrices, together with the compiling counterexample at
`q = 1` demonstrating that the lower-bound regime hypothesis `q ≥ ⌊2ℓ / r⌋` is essential.

## Main results

* `fact_multinomial_choose_lower`: elementary binomial lower bound
  `k^n ≤ (k * n).choose n` and `n * log k ≤ log ((k * n).choose n)` (`Fact`, `main.tex:851-857`).
* `card_evenTraceWalk_mul_le`: multiplicative closure of fixed-origin even-`r` trace-walk counts
  under walk concatenation.
* `lem_high_trace_lower_bound`: matching high-trace lower bound
  `E[Tr(M_ℓ(G)^{2q})] ≥ choose n ℓ · (c_r · (√(n · ℓ))^{r/2} · √ℓ)^{2q}` for ALL
  `q ≥ 2 * ℓ / r` (for both Rademacher and standard Gaussian tensors).
* `high_trace_lower_bound_q_one_counterexample`: compiling counterexample at `q = 1` proving
  that `q ≥ 2 * ℓ / r` cannot be dropped from `main.tex:423-428`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped Nat symmDiff

section HighTraceLowerBound

/-- **Multinomial / Binomial Lower Bound** (`Fact`, `main.tex:851-857`):
for all `k ≥ 1` and `n : ℕ`, `k^n ≤ (k * n).choose n`, and hence
`n * Real.log k ≤ Real.log ((k * n).choose n)`. -/
theorem fact_multinomial_choose_lower {k n : ℕ} (hk : 1 ≤ k) :
    k ^ n ≤ (k * n).choose n ∧
      (n : ℝ) * Real.log (k : ℝ) ≤ Real.log (((k * n).choose n : ℕ) : ℝ) := by
  have hnat : k ^ n ≤ (k * n).choose n := by
    have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
    refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
    rw [mul_comm ((k * n).choose n), ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range]
    have hprod_le : (∏ j ∈ Finset.range n, (k * (n - j))) ≤
        ∏ j ∈ Finset.range n, (k * n - j) := by
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hkj : j ≤ k * j := Nat.le_mul_of_pos_left j (by omega)
      rw [Nat.mul_sub]
      omega
    have hlhs : (∏ j ∈ Finset.range n, (k * (n - j))) = k ^ n * n.factorial := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      have hdesc : n.descFactorial n = n.factorial := Nat.descFactorial_self n
      rw [← hdesc, Nat.descFactorial_eq_prod_range]
    rw [← hlhs]
    exact hprod_le
  refine ⟨hnat, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk_pos n
  have hnatR : (k : ℝ) ^ n ≤ (((k * n).choose n : ℕ) : ℝ) := by exact_mod_cast hnat
  calc (n : ℝ) * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ n) := (Real.log_pow (k : ℝ) n).symm
    _ ≤ Real.log (((k * n).choose n : ℕ) : ℝ) := Real.log_le_log hpow_pos hnatR

/-- Elementary factorial lower bound: `(s / exp 1)^s ≤ s!` for all `s : ℕ`. -/
private theorem pow_div_exp_le_factorial (s : ℕ) :
    ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (s : ℝ)) (by positivity) (s + 1)
  have hterm : (s : ℝ) ^ s / (s.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (s + 1), (s : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (s : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))
  have hle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) := hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have h1 : (s : ℝ) ^ s ≤ Real.exp (s : ℝ) * (s.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp hle
  have h2 : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) s), mul_comm, ← h2]
  exact h1

/-- Ordered pairwise-disjoint `s`-tuples of `h`-subsets inside a finite set `U`. -/
private def disjointHTuples {α : Type*} [DecidableEq α] (U : Finset α) (h : ℕ) :
    (s : ℕ) → Finset (Fin s → Finset α)
  | 0 => {Fin.elim0}
  | s + 1 =>
      (disjointHTuples U h s).biUnion fun f ↦
        (U \ Finset.univ.biUnion f).powersetCard h |>.image fun A ↦ Fin.snoc f A

private theorem mem_disjointHTuples_iff {α : Type*} [DecidableEq α] {U : Finset α} {h s : ℕ}
    {f : Fin s → Finset α} :
    f ∈ disjointHTuples U h s ↔
      (∀ i, f i ⊆ U) ∧ (∀ i, (f i).card = h) ∧ Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  induction s with
  | zero =>
    simp only [disjointHTuples, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · intro _; ext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [disjointHTuples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨g, hg, A, ⟨hAsub, hAc⟩, rfl⟩
      rw [ih] at hg
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa using hAsub.trans Finset.sdiff_subset
        · simpa using hg.1 i'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa using hAc
        · simpa using hg.2.1 i'
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases (fun heq ↦ (heq rfl).elim) (fun j' _ ↦ ?_)
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [Finset.disjoint_left]
          intro x hxA hxj
          exact (Finset.mem_sdiff.mp (hAsub hxA)).2
            (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hxj⟩)
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hne' ↦ ?_)
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro x hxA hxi
            exact (Finset.mem_sdiff.mp (hAsub hxA)).2
              (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hxi⟩)
          · simp only [Fin.snoc_castSucc]
            exact hg.2.2 (fun heq ↦ hne' (by rw [heq]))
    · rintro ⟨hsub, hcard, hdisj⟩
      let g : Fin s → Finset α := fun i ↦ f i.castSucc
      let A : Finset α := f (Fin.last s)
      have hsnoc : Fin.snoc g A = f := by
        ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [g, A]
      refine ⟨g, ih.mpr ⟨fun i ↦ hsub _, fun i ↦ hcard _,
        fun i j hij ↦ hdisj (fun heq ↦ hij (Fin.castSucc_injective s heq))⟩, A, ⟨?_, hcard _⟩,
        hsnoc⟩
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hsub _ hx, ?_⟩
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hxi⟩
      exact Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last i).symm) hx hxi

private theorem card_disjointHTuples {α : Type*} [DecidableEq α] (U : Finset α) (h s : ℕ) :
    (disjointHTuples U h s).card = ∏ i ∈ Finset.range s, (U.card - i * h).choose h := by
  induction s with
  | zero => simp [disjointHTuples]
  | succ s ih =>
    rw [disjointHTuples, Finset.card_biUnion]
    · have hterm : ∀ g ∈ disjointHTuples U h s,
          (((U \ Finset.univ.biUnion g).powersetCard h).image
            fun A : Finset α ↦ Fin.snoc (α := fun _ ↦ Finset α) g A).card =
              (U.card - s * h).choose h := by
        intro g hg
        rw [Finset.card_image_of_injective _ (fun A B hAB ↦ by
          have := congrFun hAB (Fin.last s); simpa using this)]
        rw [Finset.card_powersetCard]
        rw [mem_disjointHTuples_iff] at hg
        have hbi_sub : Finset.univ.biUnion g ⊆ U :=
          Finset.biUnion_subset.mpr fun i _ ↦ hg.1 i
        have hbi_card : (Finset.univ.biUnion g).card = s * h := by
          rw [Finset.card_biUnion (fun i _ j _ hij ↦ hg.2.2 hij)]
          simp [hg.2.1]
        rw [Finset.card_sdiff_of_subset hbi_sub, hbi_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih,
        Finset.prod_range_succ, mul_comm]
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_image] at hf₁ hf₂
      rcases hf₁ with ⟨A₁, _, rfl⟩
      rcases hf₂ with ⟨A₂, _, heq⟩
      apply hne; funext i
      have := congrFun heq i.castSucc
      simpa using this.symm

/-- Helper boundary construction for a single-chunk walk of length `2 * s` starting at `S₀`. -/
private def chunkBoundary {n ℓ s : ℕ} (S₀ : SubsetIdx n ℓ)
    (A B : Fin s → Finset (Fin n)) (σ : Equiv.Perm (Fin s)) (t : Fin (2 * s)) : Finset (Fin n) :=
  if t.val < s then
    (S₀.1 \ (Finset.univ.filter fun i : Fin s ↦ i.val < t.val).biUnion A) ∪
      (Finset.univ.filter fun i : Fin s ↦ i.val < t.val).biUnion B
  else
    (S₀.1 \ (Finset.univ.filter fun i : Fin s ↦ t.val - s ≤ i.val).biUnion (fun i ↦ A (σ i))) ∪
      (Finset.univ.filter fun i : Fin s ↦ t.val - s ≤ i.val).biUnion (fun i ↦ B (σ i))

/-- Exact step symmetric difference of `chunkBoundary`. -/
private theorem chunkBoundary_symmDiff {n ℓ s : ℕ} (hs : 1 ≤ s) (S₀ : SubsetIdx n ℓ)
    {A B : Fin s → Finset (Fin n)} (σ : Equiv.Perm (Fin s))
    (hAsub : ∀ i, A i ⊆ S₀.1) (hAdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hBsub : ∀ i, B i ⊆ Finset.univ \ S₀.1) (hBdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (t : Fin (2 * s)) :
    chunkBoundary S₀ A B σ t ∆ chunkBoundary S₀ A B σ (finRotate (2 * s) t) =
      if ht : t.val < s then A ⟨t.val, ht⟩ ∪ B ⟨t.val, ht⟩
      else A (σ ⟨t.val - s, by omega⟩) ∪ B (σ ⟨t.val - s, by omega⟩) := by
  have hAB_disj : ∀ i j : Fin s, Disjoint (A i) (B j) := fun i j ↦
    Disjoint.mono (hAsub i) (hBsub j) disjoint_sdiff_self_right
  have hdiff_form : ∀ (F : Finset (Fin s)) (i₀ : Fin s) (hi₀ : i₀ ∉ F),
      ((S₀.1 \ F.biUnion A) ∪ F.biUnion B) ∆
        ((S₀.1 \ (insert i₀ F).biUnion A) ∪ (insert i₀ F).biUnion B) =
      A i₀ ∪ B i₀ := by
    intro F i₀ hi₀
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_insert]
    constructor
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · rcases hx1 with ⟨hxS, hnot⟩ | ⟨j, hj, hxB⟩
        · left; by_contra hxA
          apply hx2; left; refine ⟨hxS, ?_⟩
          rintro ⟨j, rfl | hj, hxj⟩
          · exact hxA hxj
          · exact hnot ⟨j, hj, hxj⟩
        · exfalso; exact hx2 (Or.inr ⟨j, Or.inr hj, hxB⟩)
      · rcases hx1 with ⟨hxS, hnot⟩ | ⟨j, rfl | hj, hxB⟩
        · exfalso; apply hx2; left; refine ⟨hxS, ?_⟩
          rintro ⟨j, hj, hxj⟩; exact hnot ⟨j, Or.inr hj, hxj⟩
        · exact Or.inr hxB
        · exfalso; exact hx2 (Or.inr ⟨j, hj, hxB⟩)
    · rintro (hxA | hxB)
      · left; refine ⟨Or.inl ⟨hAsub i₀ hxA, ?_⟩, ?_⟩
        · rintro ⟨j, hj, hxj⟩
          exact Finset.disjoint_left.mp (hAdisj (fun heq ↦ hi₀ (by rw [heq]; exact hj))) hxA hxj
        · rintro (⟨_, hnot⟩ | ⟨j, _, hxj⟩)
          · exact hnot ⟨i₀, Or.inl rfl, hxA⟩
          · exact Finset.disjoint_left.mp (hAB_disj i₀ j) hxA hxj
      · right; refine ⟨Or.inr ⟨i₀, Or.inl rfl, hxB⟩, ?_⟩
        rintro (⟨hxS, _⟩ | ⟨j, hj, hxj⟩)
        · exact (Finset.mem_sdiff.mp (hBsub i₀ hxB)).2 hxS
        · exact Finset.disjoint_left.mp (hBdisj (fun heq ↦ hi₀ (by rw [heq]; exact hj))) hxB hxj
  have hbi_img : ∀ (F : Finset (Fin s)) (C : Fin s → Finset (Fin n)),
      F.biUnion (fun i ↦ C (σ i)) = (F.image σ).biUnion C := fun F C ↦ by
    ext x; simp [Finset.mem_biUnion, Finset.mem_image]
  by_cases ht : t.val < s
  · rw [dite_eq_left ht]
    dsimp only [chunkBoundary]
    rw [ite_eq_left ht]
    have hrot_val : (finRotate (2 * s) t).val = t.val + 1 :=
      finRotate_val_of_lt (by omega)
    by_cases ht1 : t.val + 1 < s
    · rw [ite_eq_left (by omega : (finRotate (2 * s) t).val < s)]
      have hF : (Finset.univ.filter fun i : Fin s ↦ i.val < (finRotate (2 * s) t).val) =
          insert ⟨t.val, ht⟩ (Finset.univ.filter fun i : Fin s ↦ i.val < t.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, hrot_val]; omega
      rw [hF]
      exact hdiff_form _ ⟨t.val, ht⟩ (by simp)
    · have hts : t.val + 1 = s := by omega
      rw [ite_eq_right (by omega : ¬ (finRotate (2 * s) t).val < s)]
      have hF1 : (Finset.univ.filter fun i : Fin s ↦ (finRotate (2 * s) t).val - s ≤ i.val) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hrot_val, hts]; omega
      have hF2 : insert ⟨t.val, ht⟩ (Finset.univ.filter fun i : Fin s ↦ i.val < t.val) =
          Finset.univ := by
        ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, iff_true]; have := i.isLt; omega
      have himg : (Finset.univ : Finset (Fin s)).image σ = Finset.univ := by
        ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨σ.symm j, σ.apply_symm_apply j⟩
      have hbiA : (Finset.univ : Finset (Fin s)).biUnion (fun i ↦ A (σ i)) =
          (insert ⟨t.val, ht⟩ (Finset.univ.filter fun i : Fin s ↦ i.val < t.val)).biUnion A := by
        rw [hbi_img, himg, hF2]
      have hbiB : (Finset.univ : Finset (Fin s)).biUnion (fun i ↦ B (σ i)) =
          (insert ⟨t.val, ht⟩ (Finset.univ.filter fun i : Fin s ↦ i.val < t.val)).biUnion B := by
        rw [hbi_img, himg, hF2]
      rw [hF1, hbiA, hbiB]
      exact hdiff_form (Finset.univ.filter fun i : Fin s ↦ i.val < t.val) ⟨t.val, ht⟩
        (fun hm ↦ lt_irrefl t.val (Finset.mem_filter.mp hm).2)
  · rw [dite_eq_right ht]
    dsimp only [chunkBoundary]
    rw [ite_eq_right ht]
    by_cases hlast : t.val = 2 * s - 1
    · have hrot0 : finRotate (2 * s) t = ⟨0, by omega⟩ := by
        apply Fin.ext; exact finRotate_val_last (by omega)
      rw [hrot0, ite_eq_left (show 0 < s by omega)]
      have hF0 : (Finset.univ.filter fun i : Fin s ↦ i.val < 0) = ∅ := by ext i; simp
      have hFs : (Finset.univ.filter fun i : Fin s ↦ t.val - s ≤ i.val) =
          {⟨t.val - s, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; have := i.isLt; omega
      rw [hF0, hFs, symmDiff_comm]
      have hbi_emptyA : (∅ : Finset (Fin s)).biUnion A = ∅ := by simp
      have hbi_emptyB : (∅ : Finset (Fin s)).biUnion B = ∅ := by simp
      have hbi_sA : ({⟨t.val - s, by omega⟩} : Finset (Fin s)).biUnion (fun i ↦ A (σ i)) =
          ({σ ⟨t.val - s, by omega⟩} : Finset (Fin s)).biUnion A := by simp
      have hbi_sB : ({⟨t.val - s, by omega⟩} : Finset (Fin s)).biUnion (fun i ↦ B (σ i)) =
          ({σ ⟨t.val - s, by omega⟩} : Finset (Fin s)).biUnion B := by simp
      rw [hbi_emptyA, hbi_emptyB, hbi_sA, hbi_sB]
      simpa using hdiff_form ∅ (σ ⟨t.val - s, by omega⟩) (by simp)
    · have hrot_val : (finRotate (2 * s) t).val = t.val + 1 :=
        finRotate_val_of_lt (by have := t.isLt; omega)
      rw [ite_eq_right (by omega : ¬ (finRotate (2 * s) t).val < s), symmDiff_comm]
      have hF : (Finset.univ.filter fun i : Fin s ↦ t.val - s ≤ i.val) =
          insert ⟨t.val - s, by omega⟩
            (Finset.univ.filter fun i : Fin s ↦ (finRotate (2 * s) t).val - s ≤ i.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, hrot_val]; omega
      rw [hF, hbi_img, hbi_img, hbi_img, hbi_img, Finset.image_insert]
      refine hdiff_form _ (σ ⟨t.val - s, by omega⟩) ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      intro i hi hsi
      have : i = ⟨t.val - s, by omega⟩ := σ.injective hsi
      rw [this, hrot_val] at hi
      dsimp only at hi
      omega

/-- Single-chunk lower bound: for any even `r = 2 * h ≥ 4`, `1 ≤ s ≤ ℓ / h`, `n ≥ 4 * ℓ`,
and fixed starting boundary `S₀ : SubsetIdx n ℓ`, there are at least
`(s!)^(h + 1) * ((n / (2 * h)) ^ h) ^ s` closed even-multiplicity walks of length `2 * s`
starting at `S₀`. -/
private theorem single_chunk_walk_card_lower {n r ℓ s : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    (hs1 : 1 ≤ s) (hsm : s * (r / 2) ≤ ℓ) (hn : 4 * ℓ ≤ n) (S₀ : SubsetIdx n ℓ) :
    (s.factorial) ^ (r / 2 + 1) * ((n / (2 * (r / 2))) ^ (r / 2)) ^ s ≤
      (Finset.univ.filter fun P : EvenTraceWalk n r ℓ s ↦
        P.boundary ⟨0, by omega⟩ = S₀).card := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  have hsm' : s * h ≤ ℓ := hsm
  let Domain :=
    (disjointHTuples S₀.1 h s ×ˢ disjointHTuples (Finset.univ \ S₀.1) h s) ×ˢ
      (Finset.univ : Finset (Equiv.Perm (Fin s)))
  have hDom_card : (s.factorial) ^ (h + 1) * ((n / (2 * h)) ^ h) ^ s ≤ Domain.card := by
    simp only [Domain, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_disjointHTuples, S₀.2,
      Finset.card_sdiff_of_subset (Finset.subset_univ S₀.1), Finset.card_univ, Fintype.card_fin]
    have hA : s.factorial ^ h ≤ ∏ i ∈ Finset.range s, (ℓ - i * h).choose h := by
      have h1 : (∏ i ∈ Finset.range s, (s - i) ^ h) ≤
          ∏ i ∈ Finset.range s, (ℓ - i * h).choose h := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have his : i < s := Finset.mem_range.mp hi
        have hpos : 1 ≤ s - i := by omega
        have hle : (s - i) * h ≤ ℓ - i * h := by
          have : (s - i) * h + i * h = s * h := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt his)]
          omega
        exact (fact_multinomial_choose_lower hpos).1.trans (Nat.choose_le_choose h hle)
      have h2 : (∏ i ∈ Finset.range s, (s - i) ^ h) = s.factorial ^ h := by
        rw [Finset.prod_pow, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
      rwa [h2] at h1
    have hB : ((n / (2 * h)) ^ h) ^ s ≤ ∏ i ∈ Finset.range s, (n - ℓ - i * h).choose h := by
      calc ((n / (2 * h)) ^ h) ^ s
          = ∏ _i ∈ Finset.range s, (n / (2 * h)) ^ h := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range s, (n - ℓ - i * h).choose h := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have his : i < s := Finset.mem_range.mp hi
          have hih : i * h ≤ ℓ := le_trans (Nat.mul_le_mul_right h (le_of_lt his)) hsm'
          have hdiv : (n / (2 * h)) * h ≤ n - ℓ - i * h := by
            have h1 : (n / (2 * h)) * (2 * h) ≤ n := Nat.div_mul_le_self n (2 * h)
            have h2 : (n / (2 * h)) * (2 * h) = 2 * ((n / (2 * h)) * h) := by ring
            omega
          by_cases h0 : n / (2 * h) = 0
          · rw [h0, zero_pow (by omega)]; exact Nat.zero_le _
          · exact (fact_multinomial_choose_lower (Nat.pos_of_ne_zero h0)).1.trans
              (Nat.choose_le_choose h hdiv)
    have hAB := Nat.mul_le_mul hA hB
    calc s.factorial ^ (h + 1) * ((n / (2 * h)) ^ h) ^ s
        = (s.factorial ^ h * ((n / (2 * h)) ^ h) ^ s) * s.factorial := by rw [pow_succ]; ring
      _ ≤ ((∏ i ∈ Finset.range s, (ℓ - i * h).choose h) *
            ∏ i ∈ Finset.range s, (n - ℓ - i * h).choose h) * s.factorial :=
          Nat.mul_le_mul_right _ hAB
  refine hDom_card.trans ?_
  have hvalid : ∀ p ∈ Domain,
      (∀ t : Fin (2 * s), (chunkBoundary S₀ p.1.1 p.1.2 p.2 t).card = ℓ) ∧
      (∀ t : Fin (2 * s),
        (chunkBoundary S₀ p.1.1 p.1.2 p.2 t ∆
          chunkBoundary S₀ p.1.1 p.1.2 p.2 (finRotate (2 * s) t)).card = r) ∧
      (∀ e : SubsetIdx n r, Even (Finset.univ.filter fun t : Fin (2 * s) ↦
        chunkBoundary S₀ p.1.1 p.1.2 p.2 t ∆
          chunkBoundary S₀ p.1.1 p.1.2 p.2 (finRotate (2 * s) t) = e.1).card) ∧
      chunkBoundary S₀ p.1.1 p.1.2 p.2 ⟨0, by omega⟩ = S₀.1 := by
    intro p hp
    rcases p with ⟨⟨A, B⟩, σ⟩
    simp only [Domain, Finset.mem_product, Finset.mem_univ, and_true,
      mem_disjointHTuples_iff] at hp
    rcases hp with ⟨⟨hAsub, hAc, hAdisj⟩, ⟨hBsub, hBc, hBdisj⟩⟩
    have hAB_disj : ∀ i j : Fin s, Disjoint (A i) (B j) := fun i j ↦
      Disjoint.mono (hAsub i) (hBsub j) disjoint_sdiff_self_right
    have hcard_form : ∀ (F : Finset (Fin s)), ((S₀.1 \ F.biUnion A) ∪ F.biUnion B).card = ℓ := by
      intro F
      have hsub : F.biUnion A ⊆ S₀.1 := Finset.biUnion_subset.mpr fun i _ ↦ hAsub i
      have hdisj : Disjoint (S₀.1 \ F.biUnion A) (F.biUnion B) :=
        Disjoint.mono Finset.sdiff_subset (Finset.biUnion_subset.mpr fun i _ ↦ hBsub i)
          disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub,
        Finset.card_biUnion (fun i _ j _ hij ↦ hAdisj hij),
        Finset.card_biUnion (fun i _ j _ hij ↦ hBdisj hij), S₀.2]
      simp only [hAc, hBc, Finset.sum_const, smul_eq_mul]
      have hle : F.card * h ≤ ℓ := by
        have hF : F.card ≤ s := (Finset.card_le_univ F).trans_eq (Fintype.card_fin s)
        exact (Nat.mul_le_mul_right h hF).trans hsm
      omega
    have hstep_eq := chunkBoundary_symmDiff hs1 S₀ σ hAsub hAdisj hBsub hBdisj
    have hbi_img : ∀ (F : Finset (Fin s)) (C : Fin s → Finset (Fin n)),
        F.biUnion (fun i ↦ C (σ i)) = (F.image σ).biUnion C := fun F C ↦ by
      ext x; simp [Finset.mem_biUnion, Finset.mem_image]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun e ↦ ?_, ?_⟩
    · dsimp only [chunkBoundary]; split_ifs
      · exact hcard_form _
      · rw [hbi_img, hbi_img]; exact hcard_form _
    · rw [hstep_eq t]; split_ifs <;>
        rw [Finset.card_union_of_disjoint (hAB_disj _ _), hAc, hBc, ← two_mul, hr2]
    · have hsplit : (Finset.univ.filter fun t : Fin (2 * s) ↦
            chunkBoundary S₀ A B σ t ∆ chunkBoundary S₀ A B σ (finRotate (2 * s) t) = e.1).card =
          (Finset.univ.filter fun i : Fin s ↦ A i ∪ B i = e.1).card +
          (Finset.univ.filter fun i : Fin s ↦ A (σ i) ∪ B (σ i) = e.1).card := by
        have h1 : (Finset.univ.filter fun t : Fin (2 * s) ↦
              chunkBoundary S₀ A B σ t ∆ chunkBoundary S₀ A B σ (finRotate (2 * s) t) = e.1).card =
            (Finset.univ.filter fun t : Fin (2 * s) ↦
              ∃ ht : t.val < s, A ⟨t.val, ht⟩ ∪ B ⟨t.val, ht⟩ = e.1).card +
            (Finset.univ.filter fun t : Fin (2 * s) ↦
              ∃ ht : ¬ t.val < s,
                A (σ ⟨t.val - s, by have := t.isLt; omega⟩) ∪
                  B (σ ⟨t.val - s, by have := t.isLt; omega⟩) = e.1).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hstep_eq t]
            by_cases ht : t.val < s <;> simp [ht]
          · rw [Finset.disjoint_left]; intro t ht1 ht2
            exact (Finset.mem_filter.mp ht2).2.1 (Finset.mem_filter.mp ht1).2.1
        rw [h1]; congr 1
        · refine Finset.card_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2.1⟩)
            (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
            (fun a _ b _ heq ↦ Fin.ext (congrArg (Fin.val (n := s)) heq))
            (fun i hi ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt,
              (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        · refine Finset.card_bij
            (fun t ht ↦ ⟨t.val - s, by have := t.isLt; have :=
              (Finset.mem_filter.mp ht).2.1; omega⟩)
            (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
            (fun a ha b hb heq ↦ by
              have h1 := (Finset.mem_filter.mp ha).2.1
              have h2 := (Finset.mem_filter.mp hb).2.1
              have h3 : a.val - s = b.val - s := congrArg Fin.val heq
              exact Fin.ext (by omega))
            (fun i hi ↦ ⟨⟨s + i.val, by have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by change ¬ s + i.val < s; omega,
                by simpa [Nat.add_sub_cancel_left] using (Finset.mem_filter.mp hi).2⟩,
              by apply Fin.ext; simp⟩)
      rw [hsplit]
      have hperm_eq : (Finset.univ.filter fun i : Fin s ↦ A (σ i) ∪ B (σ i) = e.1).card =
          (Finset.univ.filter fun i : Fin s ↦ A i ∪ B i = e.1).card :=
        Finset.card_bij (fun i _ ↦ σ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ heq ↦ σ.injective heq)
          (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
      rw [hperm_eq, ← two_mul]; exact even_two_mul _
    · dsimp only [chunkBoundary]; rw [ite_eq_left (show 0 < s by omega)]
      simp
  -- Pick a dummy fallback walk from `Domain.Nonempty` (since `Domain.card ≥ 1`) to avoid
  -- dead-branch issues!
  have hDom_ne : Domain.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : 0 < (s.factorial) ^ (h + 1) * ((n / (2 * h)) ^ h) ^ s := by
      refine Nat.mul_pos (pow_pos (Nat.factorial_pos s) _) (pow_pos (pow_pos ?_ _) _)
      have h1 : h ≤ s * h := Nat.le_mul_of_pos_left h (by omega)
      have h2 : s * h ≤ ℓ := hsm
      exact Nat.div_pos (by omega) (by omega)
    exact lt_of_lt_of_le hpos hDom_card
  let p0 := hDom_ne.choose
  have hp0 : p0 ∈ Domain := hDom_ne.choose_spec
  let mkWalk (p : ((Fin s → Finset (Fin n)) × (Fin s → Finset (Fin n))) × Equiv.Perm (Fin s)) :
      EvenTraceWalk n r ℓ s :=
    if hp : p ∈ Domain then
      ⟨fun t ↦ ⟨chunkBoundary S₀ p.1.1 p.1.2 p.2 t, (hvalid p hp).1 t⟩,
       fun t ↦ (hvalid p hp).2.1 t, fun e ↦ (hvalid p hp).2.2.1 e⟩
    else
      ⟨fun t ↦ ⟨chunkBoundary S₀ p0.1.1 p0.1.2 p0.2 t, (hvalid p0 hp0).1 t⟩,
       fun t ↦ (hvalid p0 hp0).2.1 t, fun e ↦ (hvalid p0 hp0).2.2.1 e⟩
  refine Finset.card_le_card_of_injOn mkWalk
    (fun p hp ↦ by
      have hp' : p ∈ Domain := Finset.mem_coe.mp hp
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      dsimp only [mkWalk]
      rw [dite_eq_left hp']
      exact Subtype.ext (hvalid p hp').2.2.2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  have hp₁' : p₁ ∈ Domain := Finset.mem_coe.mp hp₁
  have hp₂' : p₂ ∈ Domain := Finset.mem_coe.mp hp₂
  dsimp only [mkWalk] at heq
  rw [dite_eq_left hp₁', dite_eq_left hp₂'] at heq
  have hbd : ∀ t, chunkBoundary S₀ p₁.1.1 p₁.1.2 p₁.2 t =
      chunkBoundary S₀ p₂.1.1 p₂.1.2 p₂.2 t := fun t ↦
    congrArg Subtype.val (congrFun (congrArg EvenTraceWalk.boundary heq) t)
  rcases p₁ with ⟨⟨A₁, B₁⟩, σ₁⟩; rcases p₂ with ⟨⟨A₂, B₂⟩, σ₂⟩
  simp only [Domain, Finset.mem_product, Finset.mem_univ, and_true,
    mem_disjointHTuples_iff] at hp₁' hp₂'
  have hrec : ∀ (A B : Fin s → Finset (Fin n)) (σ : Equiv.Perm (Fin s)),
      (∀ i, A i ⊆ S₀.1) → (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
      (∀ i, B i ⊆ Finset.univ \ S₀.1) → (Pairwise fun i j ↦ Disjoint (B i) (B j)) →
      ∀ t : Fin (2 * s),
        (chunkBoundary S₀ A B σ t ∆ chunkBoundary S₀ A B σ (finRotate (2 * s) t)) ∩ S₀.1 =
          (if ht : t.val < s then A ⟨t.val, ht⟩ else A (σ ⟨t.val - s, by omega⟩)) ∧
        (chunkBoundary S₀ A B σ t ∆ chunkBoundary S₀ A B σ (finRotate (2 * s) t)) \ S₀.1 =
          (if ht : t.val < s then B ⟨t.val, ht⟩ else B (σ ⟨t.val - s, by omega⟩)) := by
    intro A B σ hAs hAd hBs hBd t
    rw [chunkBoundary_symmDiff hs1 S₀ σ hAs hAd hBs hBd t]
    have hsd : ∀ i : Fin s, (A i ∪ B i) ∩ S₀.1 = A i ∧ (A i ∪ B i) \ S₀.1 = B i := by
      intro i; constructor <;> ext x <;>
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      · constructor
        · rintro ⟨hxA | hxB, hxS⟩
          · exact hxA
          · exact ((Finset.mem_sdiff.mp (hBs i hxB)).2 hxS).elim
        · intro hxA; exact ⟨Or.inl hxA, hAs i hxA⟩
      · constructor
        · rintro ⟨hxA | hxB, hxS⟩
          · exact (hxS (hAs i hxA)).elim
          · exact hxB
        · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBs i hxB)).2⟩
    split_ifs <;> exact hsd _
  have hA : A₁ = A₂ := by
    ext i x
    have h1 := (hrec A₁ B₁ σ₁ hp₁'.1.1 hp₁'.1.2.2 hp₁'.2.1 hp₁'.2.2.2 ⟨i.val, by omega⟩).1
    have h2 := (hrec A₂ B₂ σ₂ hp₂'.1.1 hp₂'.1.2.2 hp₂'.2.1 hp₂'.2.2.2 ⟨i.val, by omega⟩).1
    simp only [i.isLt, ↓reduceDIte] at h1 h2
    rw [← h1, ← h2, hbd, hbd]
  have hB : B₁ = B₂ := by
    ext i x
    have h1 := (hrec A₁ B₁ σ₁ hp₁'.1.1 hp₁'.1.2.2 hp₁'.2.1 hp₁'.2.2.2 ⟨i.val, by omega⟩).2
    have h2 := (hrec A₂ B₂ σ₂ hp₂'.1.1 hp₂'.1.2.2 hp₂'.2.1 hp₂'.2.2.2 ⟨i.val, by omega⟩).2
    simp only [i.isLt, ↓reduceDIte] at h1 h2
    rw [← h1, ← h2, hbd, hbd]
  subst hA hB
  have hσ : σ₁ = σ₂ := by
    refine Equiv.ext fun j ↦ ?_
    have h1 := (hrec A₁ B₁ σ₁ hp₁'.1.1 hp₁'.1.2.2 hp₁'.2.1 hp₁'.2.2.2
      ⟨s + j.val, by have := j.isLt; omega⟩).1
    have h2 := (hrec A₁ B₁ σ₂ hp₂'.1.1 hp₂'.1.2.2 hp₂'.2.1 hp₂'.2.2.2
      ⟨s + j.val, by have := j.isLt; omega⟩).1
    have hns : ¬ s + j.val < s := by omega
    simp only [hns, ↓reduceDIte, Nat.add_sub_cancel_left] at h1 h2
    have hAeq : A₁ (σ₁ j) = A₁ (σ₂ j) := by rw [← h1, ← h2, hbd, hbd]
    by_contra hne
    have hdisj : Disjoint (A₁ (σ₁ j)) (A₁ (σ₂ j)) := hp₁'.1.2.2 hne
    rw [hAeq] at hdisj
    have hne0 : (A₁ (σ₂ j)).Nonempty := by rw [← Finset.card_pos, hp₁'.1.2.1]; omega
    rcases hne0 with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx hx
  rw [hσ]

/-- Multiplicative closure of fixed-origin even-`r` trace-walk counts under concatenation. -/
theorem card_evenTraceWalk_mul_le {n r ℓ q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (S₀ : SubsetIdx n ℓ) :
    (Finset.univ.filter fun P : EvenTraceWalk n r ℓ q₁ ↦ P.boundary ⟨0, by omega⟩ = S₀).card *
    (Finset.univ.filter fun P : EvenTraceWalk n r ℓ q₂ ↦ P.boundary ⟨0, by omega⟩ = S₀).card ≤
      (Finset.univ.filter fun P : EvenTraceWalk n r ℓ (q₁ + q₂) ↦
        P.boundary ⟨0, by omega⟩ = S₀).card := by
  classical
  let F₁ := Finset.univ.filter fun P : EvenTraceWalk n r ℓ q₁ ↦ P.boundary ⟨0, by omega⟩ = S₀
  let F₂ := Finset.univ.filter fun P : EvenTraceWalk n r ℓ q₂ ↦ P.boundary ⟨0, by omega⟩ = S₀
  rw [← Finset.card_product]
  let concat (P₁ : EvenTraceWalk n r ℓ q₁) (P₂ : EvenTraceWalk n r ℓ q₂)
      (h1 : P₁.boundary ⟨0, by omega⟩ = S₀) (h2 : P₂.boundary ⟨0, by omega⟩ = S₀) :
      EvenTraceWalk n r ℓ (q₁ + q₂) :=
    let bd : Fin (2 * (q₁ + q₂)) → SubsetIdx n ℓ := fun t ↦
      if ht : t.val < 2 * q₁ then P₁.boundary ⟨t.val, ht⟩
      else P₂.boundary ⟨t.val - 2 * q₁, by omega⟩
    have hstep : ∀ t : Fin (2 * (q₁ + q₂)),
        (bd t).1 ∆ (bd (finRotate (2 * (q₁ + q₂)) t)).1 =
          if ht : t.val < 2 * q₁ then
            (P₁.boundary ⟨t.val, ht⟩).1 ∆ (P₁.boundary (finRotate (2 * q₁) ⟨t.val, ht⟩)).1
          else
            (P₂.boundary ⟨t.val - 2 * q₁, by omega⟩).1 ∆
              (P₂.boundary (finRotate (2 * q₂) ⟨t.val - 2 * q₁, by omega⟩)).1 := by
      intro t
      dsimp only [bd]
      by_cases ht : t.val < 2 * q₁
      · rw [dite_eq_left ht, dite_eq_left ht]
        by_cases hlast : t.val = 2 * q₁ - 1
        · have hrot1 : finRotate (2 * q₁) ⟨t.val, ht⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; exact finRotate_val_last (by change t.val + 1 = 2 * q₁; omega)
          have hrot2 : (finRotate (2 * (q₁ + q₂)) t).val = 2 * q₁ := by
            rw [finRotate_val_of_lt (by omega)]; omega
          rw [dite_eq_right (by omega : ¬ (finRotate (2 * (q₁ + q₂)) t).val < 2 * q₁), hrot1]
          have h0 : (⟨(finRotate (2 * (q₁ + q₂)) t).val - 2 * q₁, by omega⟩ : Fin (2 * q₂)) =
              ⟨0, by omega⟩ := by apply Fin.ext; dsimp only; rw [hrot2]; omega
          rw [h0, h1, h2]
        · have hrot_val : (finRotate (2 * (q₁ + q₂)) t).val = t.val + 1 :=
            finRotate_val_of_lt (by omega)
          have hrot1 : finRotate (2 * q₁) ⟨t.val, ht⟩ = ⟨t.val + 1, by omega⟩ := by
            apply Fin.ext; exact finRotate_val_of_lt (by change t.val + 1 < 2 * q₁; omega)
          rw [dite_eq_left (by omega : (finRotate (2 * (q₁ + q₂)) t).val < 2 * q₁), hrot1]
          rw [show (⟨(finRotate (2 * (q₁ + q₂)) t).val, by omega⟩ : Fin (2 * q₁)) =
              ⟨t.val + 1, by omega⟩ from Fin.ext hrot_val]
      · rw [dite_eq_right ht, dite_eq_right ht]
        by_cases hlast : t.val = 2 * (q₁ + q₂) - 1
        · have hrot0 : finRotate (2 * (q₁ + q₂)) t = ⟨0, by omega⟩ := by
            apply Fin.ext; exact finRotate_val_last (by omega)
          have hrot2 : finRotate (2 * q₂) ⟨t.val - 2 * q₁, by omega⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; exact finRotate_val_last (by change t.val - 2 * q₁ + 1 = 2 * q₂; omega)
          rw [hrot0, dite_eq_left (show 0 < 2 * q₁ by omega), hrot2, h1, h2]
        · have hrot_val : (finRotate (2 * (q₁ + q₂)) t).val = t.val + 1 :=
            finRotate_val_of_lt (by have := t.isLt; omega)
          have hrot2 : finRotate (2 * q₂) ⟨t.val - 2 * q₁, by omega⟩ =
              ⟨t.val + 1 - 2 * q₁, by omega⟩ := by
            apply Fin.ext
            rw [finRotate_val_of_lt (by change t.val - 2 * q₁ + 1 < 2 * q₂; have := t.isLt; omega)]
            change t.val - 2 * q₁ + 1 = t.val + 1 - 2 * q₁; omega
          rw [dite_eq_right (by omega : ¬ (finRotate (2 * (q₁ + q₂)) t).val < 2 * q₁), hrot2]
          rw [show (⟨(finRotate (2 * (q₁ + q₂)) t).val - 2 * q₁, by omega⟩ : Fin (2 * q₂)) =
              ⟨t.val + 1 - 2 * q₁, by omega⟩ from Fin.ext (by dsimp only; omega)]
    ⟨bd, fun t ↦ by
        rw [hstep t]; split_ifs with ht
        · exact P₁.step_card _
        · exact P₂.step_card _,
      fun e ↦ by
        have hsplit : (Finset.univ.filter fun t : Fin (2 * (q₁ + q₂)) ↦
              (bd t).1 ∆ (bd (finRotate (2 * (q₁ + q₂)) t)).1 = e.1).card =
            (Finset.univ.filter fun t : Fin (2 * q₁) ↦
              (P₁.boundary t).1 ∆ (P₁.boundary (finRotate (2 * q₁) t)).1 = e.1).card +
            (Finset.univ.filter fun t : Fin (2 * q₂) ↦
              (P₂.boundary t).1 ∆ (P₂.boundary (finRotate (2 * q₂) t)).1 = e.1).card := by
          have h1' : (Finset.univ.filter fun t : Fin (2 * (q₁ + q₂)) ↦
                (bd t).1 ∆ (bd (finRotate (2 * (q₁ + q₂)) t)).1 = e.1).card =
              (Finset.univ.filter fun t : Fin (2 * (q₁ + q₂)) ↦
                ∃ ht : t.val < 2 * q₁,
                  (P₁.boundary ⟨t.val, ht⟩).1 ∆
                    (P₁.boundary (finRotate (2 * q₁) ⟨t.val, ht⟩)).1 = e.1).card +
              (Finset.univ.filter fun t : Fin (2 * (q₁ + q₂)) ↦
                ∃ ht : ¬ t.val < 2 * q₁,
                  (P₂.boundary ⟨t.val - 2 * q₁, by have := t.isLt; omega⟩).1 ∆
                    (P₂.boundary (finRotate (2 * q₂)
                      ⟨t.val - 2 * q₁, by have := t.isLt; omega⟩)).1 = e.1).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hstep t]
              by_cases ht : t.val < 2 * q₁ <;> simp [ht]
            · rw [Finset.disjoint_left]; intro t ht1 ht2
              exact (Finset.mem_filter.mp ht2).2.1 (Finset.mem_filter.mp ht1).2.1
          rw [h1']; congr 1
          · refine Finset.card_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2.1⟩)
              (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
              (fun a _ b _ heq ↦ Fin.ext (congrArg (Fin.val (n := 2 * q₁)) heq))
              (fun i hi ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt,
                (Finset.mem_filter.mp hi).2⟩, rfl⟩)
          · refine Finset.card_bij
              (fun t ht ↦ ⟨t.val - 2 * q₁, by have := t.isLt; have :=
                (Finset.mem_filter.mp ht).2.1; omega⟩)
              (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
              (fun a ha b hb heq ↦ by
                have h1 := (Finset.mem_filter.mp ha).2.1
                have h2 := (Finset.mem_filter.mp hb).2.1
                have h3 : a.val - 2 * q₁ = b.val - 2 * q₁ := congrArg Fin.val heq
                exact Fin.ext (by omega))
              (fun i hi ↦ ⟨⟨2 * q₁ + i.val, by have := i.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by change ¬ 2 * q₁ + i.val < 2 * q₁; omega,
                  by simpa [Nat.add_sub_cancel_left] using (Finset.mem_filter.mp hi).2⟩,
                by apply Fin.ext; simp⟩)
        rw [hsplit]
        exact (P₁.even_mul e).add (P₂.even_mul e)⟩
  -- Pick a dummy fallback walk from `F₁ ×ˢ F₂` if nonempty, otherwise LHS = 0!
  by_cases hne : (F₁ ×ˢ F₂).Nonempty
  · let x0 := hne.choose
    have hx0 : x0 ∈ F₁ ×ˢ F₂ := hne.choose_spec
    have hx01 : x0.1.boundary ⟨0, by omega⟩ = S₀ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hx0).1).2
    have hx02 : x0.2.boundary ⟨0, by omega⟩ = S₀ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hx0).2).2
    refine Finset.card_le_card_of_injOn
      (fun x ↦ if hx : x ∈ F₁ ×ˢ F₂ then
        concat x.1 x.2 (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
          (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
        else concat x0.1 x0.2 hx01 hx02)
      (fun x hx ↦ by
        have hx' : x ∈ F₁ ×ˢ F₂ := Finset.mem_coe.mp hx
        refine Finset.mem_coe.mpr ?_
        dsimp only
        rw [dite_eq_left hx']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, concat]
        rw [dite_eq_left (show 0 < 2 * q₁ by omega)]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hx').1).2)
      (fun a ha b hb heq ↦ ?_)
    have ha' : a ∈ F₁ ×ˢ F₂ := Finset.mem_coe.mp ha
    have hb' : b ∈ F₁ ×ˢ F₂ := Finset.mem_coe.mp hb
    dsimp only at heq
    rw [dite_eq_left ha', dite_eq_left hb'] at heq
    have hbd : ∀ t, (concat a.1 a.2 (Finset.mem_filter.mp (Finset.mem_product.mp ha').1).2
        (Finset.mem_filter.mp (Finset.mem_product.mp ha').2).2).boundary t =
        (concat b.1 b.2 (Finset.mem_filter.mp (Finset.mem_product.mp hb').1).2
        (Finset.mem_filter.mp (Finset.mem_product.mp hb').2).2).boundary t :=
      fun t ↦ congrFun (congrArg EvenTraceWalk.boundary heq) t
    refine Prod.ext (EvenTraceWalk.ext (funext fun t ↦ ?_)) (EvenTraceWalk.ext (funext fun t ↦ ?_))
    · have h := hbd ⟨t.val, by omega⟩
      simpa [concat, t.isLt] using h
    · have h := hbd ⟨2 * q₁ + t.val, by have := t.isLt; omega⟩
      have hnt : ¬ 2 * q₁ + t.val < 2 * q₁ := by omega
      simpa [concat, hnt, Nat.add_sub_cancel_left] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Lemma 1.9 (`main.tex:423-428, 697-701, 825-871`) — High-Trace Lower Bound**:
for every even `r ≥ 4`, there exists `c_r > 0` such that for all `ℓ ≥ r`, `n ≥ 4 * ℓ`, and
**every** `q ≥ 2 * ℓ / r` (equivalently `q ≥ ℓ / (r / 2)`), both the Rademacher and standard
Gaussian level-`ℓ` Kikuchi matrices satisfy
`E[Tr(M_ℓ(G)^{2q})] ≥ choose n ℓ · (c_r · (√(n · ℓ))^{r/2} · √ℓ)^{2q}`. -/
theorem lem_high_trace_lower_bound {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n ℓ q : ℕ}, r ≤ ℓ → 4 * ℓ ≤ n → 2 * ℓ / r ≤ q →
        ((n.choose ℓ : ℝ) *
          (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)) ^ (2 * q) ≤
          ∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace
            ∂(rademacherTensorMeasure n r)) ∧
        ((n.choose ℓ : ℝ) *
          (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)) ^ (2 * q) ≤
          ∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace
            ∂(gaussianTensorMeasure n r)) := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  let c₀ : ℝ := Real.sqrt (((4 * (h : ℝ) * Real.exp 1)⁻¹) ^ (h + 1) * ((4 * (h : ℝ))⁻¹) ^ h)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, hc₀_pos, fun {n ℓ q} hℓ hn hq ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let m : ℕ := ℓ / h
  have hm2 : 2 ≤ m := by
    have : 2 * h ≤ ℓ := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hq_ge_m : m ≤ q := by
    have : 2 * ℓ / r = ℓ / h := by
      rw [← hr2, Nat.mul_div_mul_left ℓ h (by omega)]
    omega
  have hq1 : 1 ≤ q := by omega
  -- Single-chunk bound for any `s` with `m / 2 ≤ s ≤ m`:
  have hchunk : ∀ (S₀ : SubsetIdx n ℓ) (s : ℕ) (_hslo : m / 2 ≤ s) (_hshi : s ≤ m),
      (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * s) ≤
        ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ s ↦
          P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by
    intro S₀ s hslo hshi
    have hs1 : 1 ≤ s := by omega
    have hsm : s * h ≤ ℓ := (Nat.mul_le_mul_right h hshi).trans (Nat.div_mul_le_self ℓ h)
    have hcard := single_chunk_walk_card_lower hr hr4 hs1 hsm hn S₀
    have hcardR : (((s.factorial) ^ (h + 1) * ((n / (2 * h)) ^ h) ^ s : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ s ↦
          P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by exact_mod_cast hcard
    -- Lower-bound `s` by `ℓ / (4 * h)` and `n / (2 * h)` by `n / (4 * h)`.
    have hs_ge : (ℓ : ℝ) / (4 * (h : ℝ)) ≤ (s : ℝ) := by
      have h1 : ℓ ≤ 4 * h * s := by
        have hlt : ℓ < (m + 1) * h := by
          have := Nat.lt_mul_div_succ ℓ (show 0 < h by omega)
          dsimp only [m]
          linarith
        have h4s : m + 1 ≤ 4 * s := by omega
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by linarith : ℓ ≤ s * (4 * h))
    have hn_ge : (n : ℝ) / (4 * (h : ℝ)) ≤ ((n / (2 * h) : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * (2 * h) * (n / (2 * h)) := by
        have h2 : 1 * (2 * h) ≤ n := by omega
        have h3 : 1 ≤ n / (2 * h) := (Nat.le_div_iff_mul_le (by omega)).mpr h2
        have h4 := Nat.lt_mul_div_succ n (show 0 < 2 * h by omega)
        have h5 : 2 * h * (n / (2 * h) + 1) ≤ 2 * (2 * h) * (n / (2 * h)) := by nlinarith
        omega
      rw [div_le_iff₀ (by positivity)]
      have h1R : (n : ℝ) ≤ ((n / (2 * h) : ℕ) : ℝ) * (4 * (h : ℝ)) := by
        have : n ≤ (n / (2 * h)) * (4 * h) := by linarith
        exact_mod_cast this
      exact h1R
    have hfac : (((ℓ : ℝ) / (4 * (h : ℝ) * Real.exp 1)) ^ s) ≤ (s.factorial : ℝ) := by
      calc ((ℓ : ℝ) / (4 * (h : ℝ) * Real.exp 1)) ^ s
          = (((ℓ : ℝ) / (4 * (h : ℝ))) / Real.exp 1) ^ s := by congr 1; ring
        _ ≤ ((s : ℝ) / Real.exp 1) ^ s :=
            pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right hs_ge (Real.exp_pos 1).le) s
        _ ≤ (s.factorial : ℝ) := pow_div_exp_le_factorial s
    have hpow_eq : (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * s) =
        (((4 * (h : ℝ) * Real.exp 1)⁻¹) ^ (h + 1) * ((4 * (h : ℝ))⁻¹) ^ h *
          (n : ℝ) ^ h * (ℓ : ℝ) ^ (h + 1)) ^ s := by
      rw [pow_mul]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hℓ_pos.le, ← pow_mul, mul_comm h 2, pow_mul,
        Real.sq_sqrt (show 0 ≤ (n : ℝ) * (ℓ : ℝ) by positivity), mul_pow]
      dsimp only [c₀]
      rw [Real.sq_sqrt (by positivity)]
      rw [pow_succ (ℓ : ℝ) h]
      ring
    rw [hpow_eq]
    refine le_trans ?_ hcardR
    push_cast
    calc (((4 * (h : ℝ) * Real.exp 1)⁻¹) ^ (h + 1) * ((4 * (h : ℝ))⁻¹) ^ h *
            (n : ℝ) ^ h * (ℓ : ℝ) ^ (h + 1)) ^ s
        = ((((ℓ : ℝ) / (4 * (h : ℝ) * Real.exp 1)) ^ s) ^ (h + 1)) *
            ((((n : ℝ) / (4 * (h : ℝ))) ^ h) ^ s) := by
          simp only [div_eq_mul_inv, mul_pow, ← pow_mul]
          rw [mul_comm s (h + 1)]
          ring
      _ ≤ ((s.factorial : ℝ) ^ (h + 1)) * ((((n / (2 * h) : ℕ) : ℝ) ^ h) ^ s) := by
          gcongr
  have hcard_eq : ∀ (S₀ : SubsetIdx n ℓ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_hab : a = b),
      (Finset.univ.filter fun P : EvenTraceWalk n r ℓ a ↦
        P.boundary ⟨0, by omega⟩ = S₀).card =
      (Finset.univ.filter fun P : EvenTraceWalk n r ℓ b ↦
        P.boundary ⟨0, by omega⟩ = S₀).card := by
    rintro S₀ a _ ha _ rfl; rfl
  -- Strong induction on `q ≥ m`: every `q ≥ m` satisfies the fixed-origin count lower bound!
  have hall_q : ∀ (S₀ : SubsetIdx n ℓ) (k : ℕ) (_hkm : m ≤ k),
      (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * k) ≤
        ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k ↦
          P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by
    intro S₀ k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm
      by_cases hk2m : k ≤ 2 * m
      · by_cases hkeq : k = m
        · subst hkeq; exact hchunk S₀ m (Nat.div_le_self m 2) le_rfl
        · -- Split `k = k₁ + k₂` with `m / 2 ≤ k₁, k₂ ≤ m`!
          let k₁ := k / 2
          let k₂ := k - k / 2
          have hk12 : k₁ + k₂ = k := Nat.add_sub_of_le (Nat.div_le_self k 2)
          have hk1_lo : m / 2 ≤ k₁ := by omega
          have hk1_hi : k₁ ≤ m := by omega
          have hk2_lo : m / 2 ≤ k₂ := by omega
          have hk2_hi : k₂ ≤ m := by omega
          have h1 := hchunk S₀ k₁ hk1_lo hk1_hi
          have h2 := hchunk S₀ k₂ hk2_lo hk2_hi
          have hmul := card_evenTraceWalk_mul_le (n := n) (r := r) (ℓ := ℓ)
            (show 1 ≤ k₁ by omega) (show 1 ≤ k₂ by omega) S₀
          have hmulR : ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k₁ ↦
                P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) *
              ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k₂ ↦
                P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) ≤
              ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ (k₁ + k₂) ↦
                P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by exact_mod_cast hmul
          have hmulR' : ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k₁ ↦
                P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) *
              ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k₂ ↦
                P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) ≤
              ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k ↦
                P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by
            have heq_c : (Finset.univ.filter fun P : EvenTraceWalk n r ℓ (k₁ + k₂) ↦
                  P.boundary ⟨0, by omega⟩ = S₀).card =
                (Finset.univ.filter fun P : EvenTraceWalk n r ℓ k ↦
                  P.boundary ⟨0, by omega⟩ = S₀).card :=
              hcard_eq S₀ (by omega) (by omega) hk12
            exact hmulR.trans_eq (by exact_mod_cast heq_c)
          calc (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * k)
              = (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * k₁) *
                (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * k₂) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ _ := (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hmulR'
      · -- `k > 2 * m`: split `k = (k - m) + m` and apply IH!
        have hkm_ge : m ≤ k - m := by omega
        have hkm_lt : k - m < k := by omega
        have h1 := ih (k - m) hkm_lt hkm_ge
        have h2 := hchunk S₀ m (Nat.div_le_self m 2) le_rfl
        have hmul := card_evenTraceWalk_mul_le (n := n) (r := r) (ℓ := ℓ)
          (show 1 ≤ k - m by omega) (show 1 ≤ m by omega) S₀
        have hmulR : ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ (k - m) ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) *
            ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ m ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) ≤
            ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ (k - m + m) ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by exact_mod_cast hmul
        have hsub_add : k - m + m = k := Nat.sub_add_cancel (by omega)
        have hmulR' : ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ (k - m) ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) *
            ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ m ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) ≤
            ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ k ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by
          have heq_c : (Finset.univ.filter fun P : EvenTraceWalk n r ℓ (k - m + m) ↦
                P.boundary ⟨0, by omega⟩ = S₀).card =
              (Finset.univ.filter fun P : EvenTraceWalk n r ℓ k ↦
                P.boundary ⟨0, by omega⟩ = S₀).card :=
            hcard_eq S₀ (by omega) (by omega) hsub_add
          exact hmulR.trans_eq (by exact_mod_cast heq_c)
        calc (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * k)
            = (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * (k - m)) *
              (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * m) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ _ := (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hmulR'
  -- Sum over all `S₀ : SubsetIdx n ℓ` to lower-bound `Fintype.card (EvenTraceWalk n r ℓ q)`!
  have htotal_walks : (n.choose ℓ : ℝ) *
      (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * q) ≤
      (Fintype.card (EvenTraceWalk n r ℓ q) : ℝ) := by
    have hpart : (Fintype.card (EvenTraceWalk n r ℓ q) : ℝ) =
        ∑ S₀ : SubsetIdx n ℓ,
          ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ q ↦
            P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) := by
      have hnat : Fintype.card (EvenTraceWalk n r ℓ q) =
          ∑ S₀ : SubsetIdx n ℓ,
            (Finset.univ.filter fun P : EvenTraceWalk n r ℓ q ↦
              P.boundary ⟨0, by omega⟩ = S₀).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f :=
          fun P : EvenTraceWalk n r ℓ q ↦
          P.boundary ⟨0, by omega⟩) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      exact_mod_cast hnat
    rw [hpart]
    calc (n.choose ℓ : ℝ) * (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * q)
        = ∑ _S₀ : SubsetIdx n ℓ,
            (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
      _ ≤ ∑ S₀ : SubsetIdx n ℓ,
            ((Finset.univ.filter fun P : EvenTraceWalk n r ℓ q ↦
              P.boundary ⟨0, by omega⟩ = S₀).card : ℝ) :=
          Finset.sum_le_sum fun S₀ _ ↦ hall_q S₀ q hq_ge_m
  -- Finally, connect `Fintype.card (EvenTraceWalk n r ℓ q)` to both Rademacher and Gaussian traces!
  constructor
  · rw [rademacherTensorMeasure_eq_pi,
      integral_trace_pow_kikuchiEven_eq_sum_walks hq1
        (fun _ k ↦ by
          rw [TauCeti.Probability.integral_pow_rademacherMeasure,
            ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)])
        (fun _ m _ ↦ TauCeti.Probability.integrable_pow_rademacherMeasure m)]
    have hval1 : ∀ P : EvenTraceWalk n r ℓ q,
        (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂TauCeti.Probability.rademacherMeasure) =
          1 := by
      intro P; refine Finset.prod_eq_one fun e _ ↦ ?_
      rw [TauCeti.Probability.integral_pow_rademacherMeasure, ite_eq_left (P.even_edgeMul e)]
    simp_rw [hval1]
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using htotal_walks
  · rw [gaussianTensorMeasure_eq_pi,
      integral_trace_pow_kikuchiEven_eq_sum_walks hq1
        (fun _ k ↦ gaussian_moment_odd_eq_zero k)
        (fun _ m _ ↦ integrable_pow_gaussianReal_std m)]
    have hval_ge1 : ∀ P : EvenTraceWalk n r ℓ q,
        (1 : ℝ) ≤ ∏ e : SubsetIdx n r,
          ∫ y : ℝ, y ^ P.edgeMul e ∂(ProbabilityTheory.gaussianReal 0 1) := by
      intro P
      calc (1 : ℝ) = ∏ _e : SubsetIdx n r, (1 : ℝ) := by simp
        _ ≤ ∏ e : SubsetIdx n r,
              ∫ y : ℝ, y ^ P.edgeMul e ∂(ProbabilityTheory.gaussianReal 0 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun e _ ↦ ?_
          have hev : Even (P.edgeMul e) := P.even_edgeMul e
          rcases hev with ⟨k, hk⟩
          rw [hk, ← two_mul, gaussian_moment_eq_doubleFactorial]
          have h1 : 1 ≤ (2 * k - 1 : ℕ)‼ := by
            cases k with
            | zero => simp [Nat.doubleFactorial]
            | succ k' =>
              have hpos : 0 < (2 * (k' + 1) - 1 : ℕ)‼ := by
                rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]
                exact Nat.doubleFactorial_pos _
              omega
          exact_mod_cast h1
    refine htotal_walks.trans ?_
    calc (Fintype.card (EvenTraceWalk n r ℓ q) : ℝ)
        = ∑ _P : EvenTraceWalk n r ℓ q, (1 : ℝ) := by simp
      _ ≤ ∑ P : EvenTraceWalk n r ℓ q,
            ∏ e : SubsetIdx n r,
              ∫ y : ℝ, y ^ P.edgeMul e ∂(ProbabilityTheory.gaussianReal 0 1) :=
          Finset.sum_le_sum fun P _ ↦ hval_ge1 P

/-- **Counterexample for unconstrained `q` in Lemma 1.9 (`main.tex:423-428`)**:
at `q = 1`, `E[Tr(M_ℓ(G)^2)] = choose n ℓ · choose (n - ℓ) (r / 2) · choose ℓ (r / 2) ≤
choose n ℓ · n^{r/2} · ℓ^{r/2}`, so for EVERY positive constant `c > 0`, choosing `ℓ` with
`c² · ℓ > 1` yields a strict failure of the lower bound `choose n ℓ · (c · (√(nℓ))^{r/2} · √ℓ)^2`
whenever `ℓ ≥ r` and `n ≥ 4 * ℓ`. This proves that the regime hypothesis `q ≥ ⌊2ℓ / r⌋` is
genuinely necessary. -/
theorem high_trace_lower_bound_q_one_counterexample {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    {c : ℝ} (hc : 0 < c) :
    ∃ (n ℓ : ℕ), r ≤ ℓ ∧ 4 * ℓ ≤ n ∧
      (∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ 2).trace
        ∂(rademacherTensorMeasure n r)) <
      (n.choose ℓ : ℝ) *
        (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)) ^ 2 := by
  let ℓ : ℕ := max r (Nat.ceil (1 / c ^ 2) + 1)
  let n : ℕ := 4 * ℓ
  refine ⟨n, ℓ, le_max_left _ _, le_rfl, ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc2ℓ : (1 : ℝ) < c ^ 2 * (ℓ : ℝ) := by
    have h1 : 1 / c ^ 2 < (ℓ : ℝ) := by
      have hceil : 1 / c ^ 2 ≤ (Nat.ceil (1 / c ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / c ^ 2) : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast le_max_right r _
      linarith
    rw [mul_comm]
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).mp h1
  -- Compute `E[Tr(M_ℓ(G)^2)] = choose n ℓ * choose (n - ℓ) (r / 2) * choose ℓ (r / 2)`.
  have htrace_eq :
      (∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ 2).trace
        ∂(rademacherTensorMeasure n r)) =
      (n.choose ℓ : ℝ) * (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := by
    have hsq : ∀ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ 2).trace =
        ∑ I : SubsetIdx n ℓ, ∑ J : SubsetIdx n ℓ, (kikuchiMatrixEven n r ℓ G I J) ^ 2 := by
      intro G
      have hsymm := kikuchiMatrixEven_isHermitian n r ℓ G
      simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      have hJI : kikuchiMatrixEven n r ℓ G J I = kikuchiMatrixEven n r ℓ G I J := by
        have := congrFun (congrFun hsymm.eq I) J
        simpa [Matrix.conjTranspose_apply, star_trivial] using this
      rw [hJI]
    simp_rw [hsq]
    have hint_IJ : ∀ I J : SubsetIdx n ℓ,
        Integrable (fun G : SymTensor n r ↦ (kikuchiMatrixEven n r ℓ G I J) ^ 2)
          (rademacherTensorMeasure n r) := by
      intro I J
      simp only [kikuchiMatrixEven_apply]
      split_ifs with h
      · have h1 : (fun G : SymTensor n r ↦ G ⟨I.1 ∆ J.1, h⟩ ^ 2) =
            fun G ↦ ∏ _t : Fin 2, G ⟨I.1 ∆ J.1, h⟩ := by ext G; simp [sq]
        rw [h1]
        exact integrable_prod_pi
          (fun _ m _ ↦ TauCeti.Probability.integrable_pow_rademacherMeasure m) _
      · simp
    rw [MeasureTheory.integral_finsetSum _ (fun I _ ↦
      MeasureTheory.integrable_finsetSum _ (fun J _ ↦ hint_IJ I J))]
    have hinner : ∀ I : SubsetIdx n ℓ,
        (∫ G : SymTensor n r, ∑ J : SubsetIdx n ℓ, (kikuchiMatrixEven n r ℓ G I J) ^ 2
          ∂(rademacherTensorMeasure n r)) =
        (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := by
      intro I
      rw [MeasureTheory.integral_finsetSum _ (fun J _ ↦ hint_IJ I J)]
      have hterm : ∀ J : SubsetIdx n ℓ,
          (∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G I J) ^ 2
            ∂(rademacherTensorMeasure n r)) = if (I.1 ∆ J.1).card = r then 1 else 0 := by
        intro J
        simp only [kikuchiMatrixEven_apply]
        split_ifs with h
        · have h1 : (fun G : SymTensor n r ↦ G ⟨I.1 ∆ J.1, h⟩ ^ 2) =
              fun G ↦ ∏ _t : Fin 2, G ⟨I.1 ∆ J.1, h⟩ := by ext G; simp [sq]
          rw [h1, rademacherTensorMeasure_eq_pi, integral_prod_pi_eq_prod_moment
            (fun _ m _ ↦ TauCeti.Probability.integrable_pow_rademacherMeasure m)]
          refine Finset.prod_eq_one fun e _ ↦ ?_
          rw [TauCeti.Probability.integral_pow_rademacherMeasure, ite_eq_left]
          by_cases he : (⟨I.1 ∆ J.1, h⟩ : SubsetIdx n r) = e
          · simp [he]
          · simp [he]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_boole, card_kikuchiEven_neighbors hr I]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
  rw [htrace_eq]
  have hch_n : ((n - ℓ).choose (r / 2) : ℝ) ≤ (n : ℝ) ^ (r / 2) := by
    have h1 : (n - ℓ).choose (r / 2) ≤ (n - ℓ) ^ (r / 2) := Nat.choose_le_pow _ _
    have h2 : (n - ℓ) ^ (r / 2) ≤ n ^ (r / 2) := Nat.pow_le_pow_left (Nat.sub_le n ℓ) _
    exact_mod_cast h1.trans h2
  have hch_ℓ : (ℓ.choose (r / 2) : ℝ) ≤ (ℓ : ℝ) ^ (r / 2) := by
    exact_mod_cast Nat.choose_le_pow ℓ (r / 2)
  have hch_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (show ℓ ≤ n by omega)
  have hdeg_le : (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) ≤
      ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) := by
    push_cast; rw [mul_pow]; exact mul_le_mul hch_n hch_ℓ (by positivity) (by positivity)
  have hrhs : (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)) ^ 2 =
      (c ^ 2 * (ℓ : ℝ)) * ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hℓ_pos.le, ← pow_mul, mul_comm (r / 2) 2, pow_mul,
      Real.sq_sqrt (by positivity)]
    ring
  rw [hrhs]
  have hstrict : ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) <
      (c ^ 2 * (ℓ : ℝ)) * ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) := by
    have hpos : (0 : ℝ) < ((n : ℝ) * (ℓ : ℝ)) ^ (r / 2) := by positivity
    nlinarith
  exact mul_lt_mul_of_pos_left (hdeg_le.trans_lt hstrict) hch_pos

end HighTraceLowerBound

end Papers.arxiv_2510_03061
