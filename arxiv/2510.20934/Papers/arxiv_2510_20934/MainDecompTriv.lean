module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.MainDecompBuckets

/-!
# Trivial-Fiber (`P(3)`) Upper Bound for Section 3 Decomposition

This module proves the sharp upper bound on the trivial-fiber contribution
`∑ D ∈ S', ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u` for a symmetric
zero-containing finite spectrum `S' ⊆ lacunarySpec lam` (`IsLacunaryThree lam`), using exact Bessel
parity `|I(t, u)| = I(D, k, m)` (`abs_besselSexticIntegral_eq_diag_of_triv`) and the parametric
algebraic inequality at `b = 333 / 50`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.sum_triv_l6Term_le`.

## Source correspondence

Supports `SFE.tex` (`arXiv:2510.20934v1`), Section 3, bound for `S_{P(3)}` at `b = 6.66`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

open scoped ComplexConjugate

private lemma basic_ineq_param_666 (r s : ℝ) :
    r ^ 3 * s ≤ (333 / 566 : ℝ) * r ^ 4 + (25 / 283 : ℝ) * s ^ 4 +
      (183 / 566 : ℝ) * r ^ 2 * s ^ 2 := by
  have hsq : 0 ≤ (r - s) ^ 2 * ((283 / 50 : ℝ) * r ^ 2 + (r + s) ^ 2) := by positivity
  linarith

private noncomputable def fiberK (S' : Finset ℤ) (D : ℤ) (k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (tripleFiber S' D).filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {D, (k : ℤ), -(k : ℤ)})

private lemma tripleFiber_eq_biUnion_fiberK {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) {D : ℤ} (hD : D ∈ S') :
    tripleFiber S' D = (S'.image Int.natAbs).biUnion (fiberK S' D) := by
  classical
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_image, fiberK, Finset.mem_filter]
  constructor
  · intro ht
    rcases mem_tripleFiber.mp ht with ⟨h1, h2, h3, hsum⟩
    have hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D :=
      triple_mem_rep3_iff.mpr ⟨hS' h1, hS' h2, hS' h3, hsum⟩
    have htriv := (isTrivialP3Point_iff.mp
      (isTrivialP3Point_of_mem_lacunarySpec hlam (hS' hD))).2.2 _ hm
    rcases isTrivialRep3_iff.mp htriv with ⟨a, _, _, heq⟩
    have ha_mem : a ∈ ({t.1, t.2.1, t.2.2} : Multiset ℤ) := heq ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
    have haS : a ∈ S' := by rcases ha_mem with rfl | rfl | rfl <;> assumption
    refine ⟨a.natAbs, ⟨a, haS, rfl⟩, ht, heq.trans ?_⟩
    rcases Int.natAbs_eq a with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      ext z
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, neg_neg]
      omega
  · rintro ⟨_, _, ht, _⟩
    exact ht

private lemma pairwiseDisjoint_fiberK (S' : Finset ℤ) (D : ℤ) :
    ((S'.image Int.natAbs : Finset ℕ) : Set ℕ).PairwiseDisjoint (fiberK S' D) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro t ht₁ ht₂
  have h1 := (Finset.mem_filter.mp ht₁).2
  have h2 := (Finset.mem_filter.mp ht₂).2
  have heq : ({D, (k₁ : ℤ), -(k₁ : ℤ)} : Multiset ℤ) = {D, (k₂ : ℤ), -(k₂ : ℤ)} := h1.symm.trans h2
  simp only [Multiset.insert_eq_cons] at heq
  have h2' := (Multiset.cons_inj_right D).mp heq
  have hk : (k₁ : ℤ) ∈ ((k₂ : ℤ) ::ₘ -(k₂ : ℤ) ::ₘ 0 : Multiset ℤ) := h2' ▸ by simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hk
  exact hne (by omega)

private noncomputable def trivWeight (D : ℤ) (k : ℕ) : ℝ :=
  if D = 0 then (if k = 0 then 1 else 6) else (if k = 0 ∨ k = D.natAbs then 3 else 6)

private lemma card_fiberK_le_trivWeight (S' : Finset ℤ) (D : ℤ) (k : ℕ) :
    ((fiberK S' D k).card : ℝ) ≤ trivWeight D k := by
  dsimp [trivWeight]
  by_cases hD : D = 0
  · subst hD; simp only [↓reduceIte]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]
      have hsub : fiberK S' 0 0 ⊆ (tripleFiber S' 0).filter
          (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {0, 0, 0}) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨ht1, ht2⟩
        refine Finset.mem_filter.mpr ⟨ht1, ht2.trans ?_⟩
        simp
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_filter_multiset_eq_aaa_le (tripleFiber S' 0) 0)
    · simp only [hk, ↓reduceIte]
      have hsub : fiberK S' 0 k ⊆ (tripleFiber S' 0).filter
          (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {0, (k : ℤ), -(k : ℤ)}) :=
        fun t ht ↦ ht
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_filter_multiset_eq_abc_le (tripleFiber S' 0) 0 k (-k))
  · simp only [hD, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; simp only [true_or, ↓reduceIte]
      have hsub : fiberK S' D 0 ⊆ (tripleFiber S' D).filter
          (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {0, 0, D}) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨ht1, ht2⟩
        refine Finset.mem_filter.mpr ⟨ht1, ht2.trans ?_⟩
        ext z
        simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        omega
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_filter_multiset_eq_aab_le (tripleFiber S' D) 0 D)
    · by_cases hkd : k = D.natAbs
      · subst hkd; simp only [or_true, ↓reduceIte]
        have hsub : fiberK S' D D.natAbs ⊆ (tripleFiber S' D).filter
            (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {D, D, -D}) := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht1, ht2⟩
          refine Finset.mem_filter.mpr ⟨ht1, ht2.trans ?_⟩
          rcases Int.natAbs_eq D with h | h
          · rw [← h]
          · have h' : (D.natAbs : ℤ) = -D := by omega
            rw [h', neg_neg]
            ext z
            simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
            omega
        exact_mod_cast (Finset.card_le_card hsub).trans
          (card_filter_multiset_eq_aab_le (tripleFiber S' D) D (-D))
      · simp only [hk0, hkd, or_self, ↓reduceIte]
        have hsub : fiberK S' D k ⊆ (tripleFiber S' D).filter
            (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {D, (k : ℤ), -(k : ℤ)}) :=
          fun t ht ↦ ht
        exact_mod_cast (Finset.card_le_card hsub).trans
          (card_filter_multiset_eq_abc_le (tripleFiber S' D) D k (-k))

private noncomputable def pairAmp (c' : ℤ → ℂ) (k : ℕ) : ℝ :=
  ‖c' (k : ℤ)‖ * ‖c' (-(k : ℤ))‖

private lemma pairAmp_nonneg (c' : ℤ → ℂ) (k : ℕ) : 0 ≤ pairAmp c' k := by
  dsimp [pairAmp]; positivity

private lemma l6Term_le_triv_bound (c' : ℤ → ℂ) {S' : Finset ℤ} {D : ℤ} {k m : ℕ}
    {t u : ℤ × ℤ × ℤ} (ht : t ∈ fiberK S' D k) (hu : u ∈ fiberK S' D m) :
    l6Term c' t u ≤
      ‖c' D‖ ^ 2 * Real.besselSexticDiag D (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m := by
  have ht' := (Finset.mem_filter.mp ht).2
  have hu' := (Finset.mem_filter.mp hu).2
  have h1 : ‖c' t.1‖ * ‖c' t.2.1‖ * ‖c' t.2.2‖ = ‖c' D‖ * pairAmp c' k := by
    dsimp [pairAmp]
    rw [triple_prod_eq_of_multiset_eq (fun z ↦ ‖c' z‖) ht', mul_assoc]
  have h2 : ‖c' u.1‖ * ‖c' u.2.1‖ * ‖c' u.2.2‖ = ‖c' D‖ * pairAmp c' m := by
    dsimp [pairAmp]
    rw [triple_prod_eq_of_multiset_eq (fun z ↦ ‖c' z‖) hu', mul_assoc]
  rw [l6Term_apply]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_besselSexticIntegral_eq_diag_of_triv ht' hu']
  have hre :
      |(c' t.1 * c' t.2.1 * c' t.2.2 * conj (c' u.1) * conj (c' u.2.1) * conj (c' u.2.2)).re| ≤
      (‖c' D‖ * pairAmp c' k) * (‖c' D‖ * pairAmp c' m) := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    calc ‖c' t.1 * c' t.2.1 * c' t.2.2 * conj (c' u.1) * conj (c' u.2.1) * conj (c' u.2.2)‖
        = (‖c' t.1‖ * ‖c' t.2.1‖ * ‖c' t.2.2‖) * (‖c' u.1‖ * ‖c' u.2.1‖ * ‖c' u.2.2‖) := by
          simp only [norm_mul, Complex.norm_conj]; ring
      _ = (‖c' D‖ * pairAmp c' k) * (‖c' D‖ * pairAmp c' m) := by rw [h1, h2]
  exact (mul_le_mul_of_nonneg_right hre (Real.besselSexticDiag_nonneg _ _ _)).trans_eq (by ring)

private lemma sum_triv_fiber_le {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ)
    {D : ℤ} (hD : D ∈ S') :
    ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ k ∈ S'.image Int.natAbs, ∑ m ∈ S'.image Int.natAbs,
        trivWeight D k * trivWeight D m * ‖c' D‖ ^ 2 *
          Real.besselSexticDiag D (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m := by
  have hpart := tripleFiber_eq_biUnion_fiberK hlam hS' hD
  have hdisj := pairwiseDisjoint_fiberK S' D
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_biUnion hdisj, Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let B : ℝ :=
    ‖c' D‖ ^ 2 * Real.besselSexticDiag D (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.besselSexticDiag_nonneg _ _ _))
      (pairAmp_nonneg c' k)) (pairAmp_nonneg c' m)
  have hsum : ∑ t ∈ fiberK S' D k, ∑ u ∈ fiberK S' D m, l6Term c' t u ≤
      ((fiberK S' D k).card : ℝ) * ((fiberK S' D m).card : ℝ) * B := by
    calc ∑ t ∈ fiberK S' D k, ∑ u ∈ fiberK S' D m, l6Term c' t u
        ≤ ∑ t ∈ fiberK S' D k, ∑ u ∈ fiberK S' D m, B :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun u hu ↦
            l6Term_le_triv_bound c' ht hu
      _ = ((fiberK S' D k).card : ℝ) * ((fiberK S' D m).card : ℝ) * B := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hk_le := card_fiberK_le_trivWeight S' D k
  have hm_le := card_fiberK_le_trivWeight S' D m
  have hw_le : ((fiberK S' D k).card : ℝ) * ((fiberK S' D m).card : ℝ) ≤
      trivWeight D k * trivWeight D m :=
    mul_le_mul hk_le hm_le (Nat.cast_nonneg _) (by dsimp [trivWeight]; split_ifs <;> positivity)
  exact hsum.trans ((mul_le_mul_of_nonneg_right hw_le hB).trans_eq (by dsimp [B]; ring))

private lemma sum_erase_zero_filter_natAbs {S' : Finset ℤ}
    (hneg : ∀ k ∈ S', -k ∈ S') (P : ℕ → Prop) [DecidablePred P] (f : ℤ → ℝ) :
    ∑ n ∈ (S'.erase 0).filter (fun n ↦ P n.natAbs), f n =
      ∑ k ∈ ((S'.image Int.natAbs).erase 0).filter P, (f (k : ℤ) + f (-(k : ℤ))) := by
  classical
  have hf := sum_erase_zero_eq_sum_natAbs hneg (fun m ↦ if P m.natAbs then f m else 0)
  rw [← Finset.sum_filter] at hf
  rw [hf]
  have hite : ∀ k : ℕ,
      (if P (k : ℤ).natAbs then f (k : ℤ) else 0) +
        (if P (-(k : ℤ)).natAbs then f (-(k : ℤ)) else 0) =
      if P k then f (k : ℤ) + f (-(k : ℤ)) else 0 := fun k ↦ by
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    split_ifs <;> ring
  simp_rw [hite]
  rw [← Finset.sum_filter]

private lemma sum_triv_zero_slice {S' : Finset ℤ} (h0 : (0 : ℤ) ∈ S')
    (hneg : ∀ k ∈ S', -k ∈ S') (c' : ℤ → ℂ) :
    ∑ k ∈ S'.image Int.natAbs, ∑ m ∈ S'.image Int.natAbs,
        trivWeight 0 k * trivWeight 0 m * ‖c' 0‖ ^ 2 *
          Real.besselSexticDiag 0 (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m ≤
      diagTerm c' (0, 0, 0) +
      6 * (∑ n ∈ S'.erase 0, diagTerm c' (n, 0, 0)) +
      18 * (∑ n ∈ S'.erase 0,
        ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0) +
      9 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), diagTerm c' (0, n₁, n₂)) := by
  classical
  let K := S'.image Int.natAbs
  let K₀ := K.erase 0
  let S₀ := S'.erase 0
  have h0K : (0 : ℕ) ∈ K := Finset.mem_image.mpr ⟨0, h0, rfl⟩
  let h : ℕ → ℕ → ℝ := fun k m ↦
    trivWeight 0 k * trivWeight 0 m * ‖c' 0‖ ^ 2 *
      Real.besselSexticDiag 0 (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ K, f k = f 0 + ∑ k ∈ K₀, f k := fun f ↦
    (Finset.add_sum_erase K f h0K).symm
  have hdecomp : ∑ k ∈ K, ∑ m ∈ K, h k m =
      h 0 0 + (∑ m ∈ K₀, (h 0 m + h m 0)) + (∑ k ∈ K₀, h k k) +
        (∑ k ∈ K₀, ∑ m ∈ K₀.erase k, h k m) := by
    rw [hsplit (fun k ↦ ∑ m ∈ K, h k m), hsplit (h 0)]
    have hinner1 : ∑ k ∈ K₀, ∑ m ∈ K, h k m = ∑ k ∈ K₀, (h k 0 + ∑ m ∈ K₀, h k m) :=
      Finset.sum_congr rfl fun k _ ↦ hsplit (h k)
    have hinner2 : ∑ k ∈ K₀, ∑ m ∈ K₀, h k m =
        ∑ k ∈ K₀, (h k k + ∑ m ∈ K₀.erase k, h k m) :=
      Finset.sum_congr rfl fun k hk ↦ (Finset.add_sum_erase K₀ (h k) hk).symm
    rw [hinner1, Finset.sum_add_distrib, hinner2, Finset.sum_add_distrib]
    have hmix : ∑ m ∈ K₀, h 0 m + ∑ k ∈ K₀, h k 0 = ∑ m ∈ K₀, (h 0 m + h m 0) :=
      (Finset.sum_add_distrib).symm
    linarith [hmix]
  have h00 : h 0 0 = diagTerm c' (0, 0, 0) := by
    simp [h, trivWeight, pairAmp, diagTerm_apply]; ring
  have h0m : ∑ m ∈ K₀, (h 0 m + h m 0) ≤ 6 * ∑ n ∈ S₀, diagTerm c' (n, 0, 0) := by
    have hterm : ∀ m ∈ K₀, h 0 m + h m 0 ≤
        6 * ((‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
          ‖c' 0‖ ^ 4 * Real.besselSexticDiag (m : ℤ) 0 0) := by
      intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have h2xy : 2 * pairAmp c' m ≤ ‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2 := by
        dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (m : ℤ)‖ - ‖c' (-(m : ℤ))‖)]
      have hcomm : Real.besselSexticDiag 0 0 (m : ℤ) = Real.besselSexticDiag (m : ℤ) 0 0 := by
        rw [Real.besselSexticDiag_comm_left_right]
      rw [show h 0 m + h m 0 =
          (2 * pairAmp c' m) * (6 * ‖c' 0‖ ^ 4 * Real.besselSexticDiag (m : ℤ) 0 0) by
        dsimp [h, trivWeight, pairAmp]; simp only [hm0, ↓reduceIte]
        rw [Real.besselSexticDiag_comm_mid_right 0 (m : ℤ) 0, hcomm]; ring]
      exact (mul_le_mul_of_nonneg_right h2xy
        (mul_nonneg (by positivity) (Real.besselSexticDiag_nonneg _ _ _))).trans_eq (by ring)
    have hsum_eq : ∑ n ∈ S₀, diagTerm c' (n, 0, 0) =
        ∑ m ∈ K₀, (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
          ‖c' 0‖ ^ 4 * Real.besselSexticDiag (m : ℤ) 0 0 := by
      rw [sum_erase_zero_eq_sum_natAbs hneg]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [diagTerm_apply, Real.besselSexticDiag_neg_left]; ring
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hkk : ∑ k ∈ K₀, h k k =
      18 * ∑ n ∈ S₀, ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0 := by
    have hsum_eq : ∑ n ∈ S₀,
          ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0 =
        ∑ k ∈ K₀, 2 * (‖c' (k : ℤ)‖ ^ 2 * ‖c' (-(k : ℤ))‖ ^ 2 * ‖c' 0‖ ^ 2 *
          Real.besselSexticDiag (k : ℤ) (k : ℤ) 0) := by
      rw [sum_erase_zero_eq_sum_natAbs hneg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [neg_neg, Real.besselSexticDiag_neg_left, Real.besselSexticDiag_neg_mid]; ring
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hdiag : Real.besselSexticDiag 0 (k : ℤ) (k : ℤ) =
        Real.besselSexticDiag (k : ℤ) (k : ℤ) 0 := by
      rw [Real.besselSexticDiag_comm_left_mid, Real.besselSexticDiag_comm_mid_right]
    dsimp [h, trivWeight, pairAmp]
    simp only [hk0, ↓reduceIte]
    rw [hdiag]; ring
  have hkm : ∑ k ∈ K₀, ∑ m ∈ K₀.erase k, h k m ≤
      9 * ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        diagTerm c' (0, n₁, n₂) := by
    have hterm : ∀ k ∈ K₀, ∀ m ∈ K₀.erase k, h k m ≤
        9 * (‖c' 0‖ ^ 2 * (‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2) *
          (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
          Real.besselSexticDiag 0 (k : ℤ) (m : ℤ)) := by
      intro k hk m hm
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      have h2k : 2 * pairAmp c' k ≤ ‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2 := by
        dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (k : ℤ)‖ - ‖c' (-(k : ℤ))‖)]
      have h2m : 2 * pairAmp c' m ≤ ‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2 := by
        dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (m : ℤ)‖ - ‖c' (-(m : ℤ))‖)]
      have hprod : 4 * (pairAmp c' k * pairAmp c' m) ≤
          (‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2) *
            (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) := by
        have := mul_le_mul h2k h2m (mul_nonneg (by norm_num) (pairAmp_nonneg c' m)) (by positivity)
        linarith
      rw [show h k m = (9 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag 0 (k : ℤ) (m : ℤ)) *
          (4 * (pairAmp c' k * pairAmp c' m)) by
        dsimp [h, trivWeight]; simp only [hk0, hm0, ↓reduceIte]; ring]
      exact (mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (by positivity) (Real.besselSexticDiag_nonneg _ _ _))).trans_eq (by ring)
    have hsum_eq : ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          diagTerm c' (0, n₁, n₂) =
        ∑ k ∈ K₀, ∑ m ∈ K₀.erase k, ‖c' 0‖ ^ 2 *
          (‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2) *
          (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
          Real.besselSexticDiag 0 (k : ℤ) (m : ℤ) := by
      have hinner : ∀ n₁ ∈ S₀,
          ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs), diagTerm c' (0, n₁, n₂) =
          ∑ m ∈ K₀.erase n₁.natAbs, ‖c' 0‖ ^ 2 * ‖c' n₁‖ ^ 2 *
            (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
            Real.besselSexticDiag 0 n₁ (m : ℤ) := fun n₁ _ ↦ by
        rw [sum_erase_zero_filter_ne_natAbs hneg n₁.natAbs]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [diagTerm_apply, Real.besselSexticDiag_neg_right]; ring
      rw [Finset.sum_congr rfl hinner, sum_erase_zero_eq_sum_natAbs hneg]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Int.natAbs_natCast, Int.natAbs_neg, Real.besselSexticDiag_neg_mid,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ hterm k hk m hm
  rw [hdecomp, h00, hkk]
  linarith [h0m, hkm]

private lemma sum_distinct_S0_eq {S' : Finset ℤ} (hneg : ∀ k ∈ S', -k ∈ S') (c' : ℤ → ℂ) :
    ∑ D ∈ S'.erase 0, ∑ k ∈ ((S'.image Int.natAbs).erase 0).erase D.natAbs,
        ∑ m ∈ (((S'.image Int.natAbs).erase 0).erase D.natAbs).erase k,
          ‖c' D‖ ^ 2 * (‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2) *
            (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
            Real.besselSexticDiag D (k : ℤ) (m : ℤ) =
      ∑ t ∈ tripleDistinctSet (S'.erase 0), diagTerm c' t := by
  classical
  let K₀ := (S'.image Int.natAbs).erase 0
  let S₀ := S'.erase 0
  have htriple : ∑ t ∈ tripleDistinctSet S₀, diagTerm c' t =
      ∑ D ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ D.natAbs),
        ∑ n₃ ∈ S₀.filter (fun m ↦ m.natAbs ≠ D.natAbs ∧ m.natAbs ≠ n₂.natAbs),
          diagTerm c' (D, n₂, n₃) := by
    rw [tripleDistinctSet_def, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [Finset.sum_filter]
    split_ifs with h12
    · refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
      by_cases h13 : n₃.natAbs ≠ D.natAbs <;> by_cases h23 : n₃.natAbs ≠ n₂.natAbs
      · simp [h12.symm, h13, h13.symm, h23, h23.symm]
      · have h23' : ¬ n₂.natAbs ≠ n₃.natAbs := fun h ↦ h23 h.symm
        simp [h12.symm, h13, h13.symm, h23, h23']
      · have h13' : ¬ D.natAbs ≠ n₃.natAbs := fun h ↦ h13 h.symm
        simp [h12.symm, h13, h13']
      · have h13' : ¬ D.natAbs ≠ n₃.natAbs := fun h ↦ h13 h.symm
        simp [h12.symm, h13, h13']
    · refine Finset.sum_eq_zero fun n₃ _ ↦ ?_
      have h12' : ¬ D.natAbs ≠ n₂.natAbs := fun h ↦ h12 h.symm
      simp [h12']
  rw [htriple]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hinner : ∀ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ D.natAbs),
      ∑ n₃ ∈ S₀.filter (fun m ↦ m.natAbs ≠ D.natAbs ∧ m.natAbs ≠ n₂.natAbs),
        diagTerm c' (D, n₂, n₃) =
      ∑ m ∈ (K₀.erase D.natAbs).erase n₂.natAbs, ‖c' D‖ ^ 2 * ‖c' n₂‖ ^ 2 *
        (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) *
        Real.besselSexticDiag D n₂ (m : ℤ) := fun n₂ _ ↦ by
    rw [sum_erase_zero_filter_natAbs hneg (fun m ↦ m ≠ D.natAbs ∧ m ≠ n₂.natAbs)]
    have hfilt : K₀.filter (fun m ↦ m ≠ D.natAbs ∧ m ≠ n₂.natAbs) =
        (K₀.erase D.natAbs).erase n₂.natAbs := by
      ext m; simp [Finset.mem_erase]; tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [diagTerm_apply, Real.besselSexticDiag_neg_right]; ring
  rw [Finset.sum_congr rfl hinner, sum_erase_zero_filter_ne_natAbs hneg D.natAbs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Int.natAbs_natCast, Int.natAbs_neg, Real.besselSexticDiag_neg_mid,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum_triv_nonzero_slice {S' : Finset ℤ} (h0 : (0 : ℤ) ∈ S')
    (hneg : ∀ k ∈ S', -k ∈ S') (c' : ℤ → ℂ) :
    ∑ D ∈ S'.erase 0, ∑ k ∈ S'.image Int.natAbs, ∑ m ∈ S'.image Int.natAbs,
        trivWeight D k * trivWeight D m * ‖c' D‖ ^ 2 *
          Real.besselSexticDiag D (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m ≤
      9 * (∑ t ∈ tripleDistinctSet (S'.erase 0), diagTerm c' t) +
      9 * (∑ n ∈ S'.erase 0, diagTerm c' (n, 0, 0)) +
      (1647 / 283 : ℝ) *
        (∑ n ∈ S'.erase 0,
          ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0) +
      (3447 / 283 : ℝ) * (∑ n ∈ S'.erase 0, diagTerm c' (n, n, 0)) +
      9 * (∑ n ∈ S'.erase 0,
        ‖c' n‖ ^ 4 * ‖c' (-n)‖ ^ 2 * Real.besselSexticDiag n n n) +
      27 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          ‖c' n₁‖ ^ 2 * ‖c' n₂‖ ^ 2 * ‖c' (-n₂)‖ ^ 2 * Real.besselSexticDiag n₁ n₂ n₂) +
      18 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), diagTerm c' (0, n₁, n₂)) +
      9 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), diagTerm c' (n₁, n₁, n₂)) := by
  classical
  let K := S'.image Int.natAbs
  let K₀ := K.erase 0
  let S₀ := S'.erase 0
  have h0K : (0 : ℕ) ∈ K := Finset.mem_image.mpr ⟨0, h0, rfl⟩
  let h : ℤ → ℕ → ℕ → ℝ := fun D k m ↦
    trivWeight D k * trivWeight D m * ‖c' D‖ ^ 2 *
      Real.besselSexticDiag D (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m
  have hdecomp : ∀ D ∈ S₀, ∑ k ∈ K, ∑ m ∈ K, h D k m =
      h D 0 0 + (h D 0 D.natAbs + h D D.natAbs 0) +
      (∑ m ∈ K₀.erase D.natAbs, (h D 0 m + h D m 0)) +
      h D D.natAbs D.natAbs +
      (∑ m ∈ K₀.erase D.natAbs, (h D D.natAbs m + h D m D.natAbs)) +
      (∑ k ∈ K₀.erase D.natAbs, h D k k) +
      (∑ k ∈ K₀.erase D.natAbs, ∑ m ∈ (K₀.erase D.natAbs).erase k, h D k m) := by
    intro D hD
    have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
    have hDS : D ∈ S' := (Finset.mem_erase.mp hD).2
    have hdK₀ : D.natAbs ∈ K₀ :=
      Finset.mem_erase.mpr ⟨Int.natAbs_ne_zero.mpr hD0, Finset.mem_image.mpr ⟨D, hDS, rfl⟩⟩
    have hsplitK : ∀ f : ℕ → ℝ,
        ∑ k ∈ K, f k = f 0 + f D.natAbs + ∑ k ∈ K₀.erase D.natAbs, f k := fun f ↦ by
      rw [← Finset.add_sum_erase K f h0K, ← Finset.add_sum_erase K₀ f hdK₀]; ring
    let R := K₀.erase D.natAbs
    have houter : ∑ k ∈ R, ∑ m ∈ K, h D k m =
        ∑ k ∈ R, (h D k 0 + h D k D.natAbs + ∑ m ∈ R, h D k m) :=
      Finset.sum_congr rfl fun k _ ↦ hsplitK (h D k)
    have hdiag : ∑ k ∈ R, ∑ m ∈ R, h D k m =
        ∑ k ∈ R, (h D k k + ∑ m ∈ R.erase k, h D k m) :=
      Finset.sum_congr rfl fun k hk ↦ (Finset.add_sum_erase R (h D k) hk).symm
    rw [hsplitK (fun k ↦ ∑ m ∈ K, h D k m), hsplitK (h D 0), hsplitK (h D D.natAbs),
      houter, Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag, Finset.sum_add_distrib]
    have hm1 : ∑ m ∈ R, h D 0 m + ∑ k ∈ R, h D k 0 = ∑ m ∈ R, (h D 0 m + h D m 0) :=
      (Finset.sum_add_distrib).symm
    have hm2 : ∑ m ∈ R, h D D.natAbs m + ∑ k ∈ R, h D k D.natAbs =
        ∑ m ∈ R, (h D D.natAbs m + h D m D.natAbs) :=
      (Finset.sum_add_distrib).symm
    linarith [hm1, hm2]
  rw [Finset.sum_congr rfl hdecomp]
  simp only [Finset.sum_add_distrib]
  have hp1 : ∑ D ∈ S₀, h D 0 0 = 9 * ∑ n ∈ S₀, diagTerm c' (n, 0, 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
    dsimp [h, trivWeight, pairAmp]
    simp only [hD0, ↓reduceIte]
    rw [diagTerm_apply]
    ring
  have hp2 : ∑ D ∈ S₀, (h D 0 D.natAbs + h D D.natAbs 0) ≤
      (3447 / 283 : ℝ) * (∑ n ∈ S₀, diagTerm c' (n, n, 0)) +
      (1647 / 283 : ℝ) * (∑ n ∈ S₀,
        ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0) := by
    have hneg_sum : ∑ D ∈ S₀, ‖c' (-D)‖ ^ 4 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0 =
        ∑ D ∈ S₀, diagTerm c' (D, D, 0) := by
      have h1 := sum_neg_involution hneg
        (fun D ↦ ‖c' D‖ ^ 4 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0)
      refine Eq.trans (Finset.sum_congr rfl fun D _ ↦ ?_) h1 |>.trans
        (Finset.sum_congr rfl fun D _ ↦ by rw [diagTerm_apply]; ring)
      rw [Real.besselSexticDiag_neg_left, Real.besselSexticDiag_neg_mid]
    have hterm : ∀ D ∈ S₀, h D 0 D.natAbs + h D D.natAbs 0 ≤
        (2997 / 283 : ℝ) * diagTerm c' (D, D, 0) +
        (450 / 283 : ℝ) * (‖c' (-D)‖ ^ 4 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0) +
        (1647 / 283 : ℝ) *
          (‖c' D‖ ^ 2 * ‖c' (-D)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0) := by
      intro D hD
      have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
      have hpairD : pairAmp c' D.natAbs = ‖c' D‖ * ‖c' (-D)‖ := by
        dsimp [pairAmp]
        rcases Int.natAbs_eq D with h1 | h1
        · rw [← h1]
        · have h' : (D.natAbs : ℤ) = -D := by omega
          rw [h', neg_neg, mul_comm]
      have hdiag : Real.besselSexticDiag D 0 (D.natAbs : ℤ) = Real.besselSexticDiag D D 0 := by
        rw [Real.besselSexticDiag_comm_mid_right, ← Real.besselSexticDiag_neg_mid D D 0]
        rcases Int.natAbs_eq D with h1 | h1
        · rw [← h1, Real.besselSexticDiag_neg_mid]
        · have h' : (D.natAbs : ℤ) = -D := by omega
          rw [h']
      have heq : h D 0 D.natAbs + h D D.natAbs 0 =
          18 * (‖c' D‖ ^ 3 * ‖c' (-D)‖) * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0 := by
        dsimp [h, trivWeight, pairAmp]
        simp only [hD0, ↓reduceIte, or_true]
        rw [Real.besselSexticDiag_comm_mid_right D (D.natAbs : ℤ) 0, hdiag]
        have hpa : ‖c' (D.natAbs : ℤ)‖ * ‖c' (-(D.natAbs : ℤ))‖ = ‖c' D‖ * ‖c' (-D)‖ := hpairD
        calc 3 * 3 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D D 0 * (‖c' 0‖ * ‖c' 0‖) *
              (‖c' (D.natAbs : ℤ)‖ * ‖c' (-(D.natAbs : ℤ))‖) +
            3 * 3 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D D 0 *
              (‖c' (D.natAbs : ℤ)‖ * ‖c' (-(D.natAbs : ℤ))‖) * (‖c' 0‖ * ‖c' 0‖)
            = 18 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D D 0 * (‖c' 0‖ * ‖c' 0‖) *
                (‖c' D‖ * ‖c' (-D)‖) := by rw [hpa]; ring
          _ = 18 * (‖c' D‖ ^ 3 * ‖c' (-D)‖) * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0 := by ring
      rw [heq, show 18 * (‖c' D‖ ^ 3 * ‖c' (-D)‖) * ‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0 =
          (18 * (‖c' D‖ ^ 3 * ‖c' (-D)‖)) * (‖c' 0‖ ^ 2 * Real.besselSexticDiag D D 0) by ring]
      have hineq := basic_ineq_param_666 ‖c' D‖ ‖c' (-D)‖
      have hstep : 18 * (‖c' D‖ ^ 3 * ‖c' (-D)‖) ≤
          (2997 / 283 : ℝ) * ‖c' D‖ ^ 4 + (450 / 283 : ℝ) * ‖c' (-D)‖ ^ 4 +
            (1647 / 283 : ℝ) * ‖c' D‖ ^ 2 * ‖c' (-D)‖ ^ 2 := by linarith
      refine (mul_le_mul_of_nonneg_right hstep
        (mul_nonneg (sq_nonneg _) (Real.besselSexticDiag_nonneg _ _ _))).trans_eq ?_
      rw [diagTerm_apply]; ring
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hneg_sum]; ring
  have hp3 : ∑ D ∈ S₀, ∑ m ∈ K₀.erase D.natAbs, (h D 0 m + h D m 0) ≤
      18 * ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        diagTerm c' (0, n₁, n₂) := by
    have hterm : ∀ D ∈ S₀, ∑ m ∈ K₀.erase D.natAbs, (h D 0 m + h D m 0) ≤
        18 * ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ D.natAbs), diagTerm c' (0, D, n₂) := by
      intro D hD
      have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
      rw [sum_erase_zero_filter_ne_natAbs hneg D.natAbs, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      have hmd : m ≠ D.natAbs := (Finset.mem_erase.mp hm).1
      have h2xy : 2 * pairAmp c' m ≤ ‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2 := by
        dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (m : ℤ)‖ - ‖c' (-(m : ℤ))‖)]
      rw [show h D 0 m + h D m 0 = (2 * pairAmp c' m) *
          (18 * ‖c' D‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag 0 D (m : ℤ)) by
        dsimp [h, trivWeight, pairAmp]; simp only [hD0, hm0, hmd, ↓reduceIte, or_self]
        rw [Real.besselSexticDiag_comm_left_mid 0 D (m : ℤ),
          Real.besselSexticDiag_comm_mid_right D 0 (m : ℤ)]; ring]
      refine (mul_le_mul_of_nonneg_right h2xy
        (mul_nonneg (by positivity) (Real.besselSexticDiag_nonneg _ _ _))).trans_eq ?_
      simp only [diagTerm_apply, Real.besselSexticDiag_neg_right]; ring
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hp4 : ∑ D ∈ S₀, h D D.natAbs D.natAbs =
      9 * ∑ n ∈ S₀, ‖c' n‖ ^ 4 * ‖c' (-n)‖ ^ 2 * Real.besselSexticDiag n n n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
    have hpairD : pairAmp c' D.natAbs = ‖c' D‖ * ‖c' (-D)‖ := by
      dsimp [pairAmp]
      rcases Int.natAbs_eq D with h1 | h1
      · rw [← h1]
      · have h' : (D.natAbs : ℤ) = -D := by omega
        rw [h', neg_neg, mul_comm]
    have hdiag : Real.besselSexticDiag D (D.natAbs : ℤ) (D.natAbs : ℤ) =
        Real.besselSexticDiag D D D := by
      rcases Int.natAbs_eq D with h1 | h1
      · rw [← h1]
      · have h' : (D.natAbs : ℤ) = -D := by omega
        rw [h', Real.besselSexticDiag_neg_mid, Real.besselSexticDiag_neg_right]
    dsimp [h, trivWeight]
    simp only [hD0, ↓reduceIte, or_true, hpairD, hdiag]; ring
  have hp5 : ∑ D ∈ S₀, ∑ m ∈ K₀.erase D.natAbs, (h D D.natAbs m + h D m D.natAbs) ≤
      9 * (∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        ‖c' n₁‖ ^ 2 * ‖c' n₂‖ ^ 2 * ‖c' (-n₂)‖ ^ 2 * Real.besselSexticDiag n₁ n₂ n₂) +
      9 * (∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        diagTerm c' (n₁, n₁, n₂)) := by
    have hswap : ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          ‖c' n₁‖ ^ 2 * ‖c' (-n₁)‖ ^ 2 * ‖c' n₂‖ ^ 2 * Real.besselSexticDiag n₁ n₁ n₂ =
        ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          ‖c' n₁‖ ^ 2 * ‖c' n₂‖ ^ 2 * ‖c' (-n₂)‖ ^ 2 * Real.besselSexticDiag n₁ n₂ n₂ := by
      rw [sum_swap_filter_natAbs_ne]
      refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
      rw [Real.besselSexticDiag_comm_left_right n₂ n₂ n₁,
        Real.besselSexticDiag_comm_left_mid n₁ n₂ n₂]
      ring
    rw [← hswap, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD ↦ ?_
    have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
    rw [← Finset.sum_add_distrib, sum_erase_zero_filter_ne_natAbs hneg D.natAbs, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
    have hmd : m ≠ D.natAbs := (Finset.mem_erase.mp hm).1
    have hpairD : pairAmp c' D.natAbs = ‖c' D‖ * ‖c' (-D)‖ := by
      dsimp [pairAmp]
      rcases Int.natAbs_eq D with h1 | h1
      · rw [← h1]
      · have h' : (D.natAbs : ℤ) = -D := by omega
        rw [h', neg_neg, mul_comm]
    have hdiag : Real.besselSexticDiag D (D.natAbs : ℤ) (m : ℤ) =
        Real.besselSexticDiag D D (m : ℤ) := by
      rcases Int.natAbs_eq D with h1 | h1
      · rw [← h1]
      · have h' : (D.natAbs : ℤ) = -D := by omega
        rw [h', Real.besselSexticDiag_neg_mid]
    have h2D : 2 * (‖c' D‖ * ‖c' (-D)‖) ≤ ‖c' D‖ ^ 2 + ‖c' (-D)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖c' D‖ - ‖c' (-D)‖)]
    have h2m : 2 * pairAmp c' m ≤ ‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2 := by
      dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (m : ℤ)‖ - ‖c' (-(m : ℤ))‖)]
    have hprod : 4 * (‖c' D‖ * ‖c' (-D)‖ * pairAmp c' m) ≤
        (‖c' D‖ ^ 2 + ‖c' (-D)‖ ^ 2) * (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) := by
      have := mul_le_mul h2D h2m (by linarith [pairAmp_nonneg c' m]) (by positivity)
      linarith
    have hnonneg : 0 ≤ 9 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D D (m : ℤ) :=
      mul_nonneg (by positivity) (Real.besselSexticDiag_nonneg _ _ _)
    have heq : h D D.natAbs m + h D m D.natAbs =
        9 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D D (m : ℤ) *
          (4 * (‖c' D‖ * ‖c' (-D)‖ * pairAmp c' m)) := by
      dsimp [h, trivWeight]
      simp only [hD0, hm0, hmd, ↓reduceIte, or_true, or_self, hpairD]
      rw [Real.besselSexticDiag_comm_mid_right D (m : ℤ) (D.natAbs : ℤ), hdiag]
      ring
    rw [heq]
    refine (mul_le_mul_of_nonneg_left hprod hnonneg).trans_eq ?_
    simp only [diagTerm_apply, Real.besselSexticDiag_neg_right]; ring
  have hp6 : ∑ D ∈ S₀, ∑ k ∈ K₀.erase D.natAbs, h D k k =
      18 * ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        ‖c' n₁‖ ^ 2 * ‖c' n₂‖ ^ 2 * ‖c' (-n₂)‖ ^ 2 * Real.besselSexticDiag n₁ n₂ n₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
    rw [sum_erase_zero_filter_ne_natAbs hneg D.natAbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    have hkd : k ≠ D.natAbs := (Finset.mem_erase.mp hk).1
    dsimp [h, trivWeight, pairAmp]
    simp only [hD0, hk0, hkd, ↓reduceIte, or_self, neg_neg, Real.besselSexticDiag_neg_mid,
      Real.besselSexticDiag_neg_right]
    ring
  have hp7 : ∑ D ∈ S₀, ∑ k ∈ K₀.erase D.natAbs, ∑ m ∈ (K₀.erase D.natAbs).erase k, h D k m ≤
      9 * ∑ t ∈ tripleDistinctSet S₀, diagTerm c' t := by
    rw [← sum_distinct_S0_eq hneg c', Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD ↦ ?_
    have hD0 : D ≠ 0 := (Finset.mem_erase.mp hD).1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    have hkd : k ≠ D.natAbs := (Finset.mem_erase.mp hk).1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm0 : m ≠ 0 :=
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1
    have hmd : m ≠ D.natAbs := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
    have h2k : 2 * pairAmp c' k ≤ ‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2 := by
      dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (k : ℤ)‖ - ‖c' (-(k : ℤ))‖)]
    have h2m : 2 * pairAmp c' m ≤ ‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2 := by
      dsimp [pairAmp]; nlinarith [sq_nonneg (‖c' (m : ℤ)‖ - ‖c' (-(m : ℤ))‖)]
    have hprod : 4 * (pairAmp c' k * pairAmp c' m) ≤
        (‖c' (k : ℤ)‖ ^ 2 + ‖c' (-(k : ℤ))‖ ^ 2) * (‖c' (m : ℤ)‖ ^ 2 + ‖c' (-(m : ℤ))‖ ^ 2) := by
      have := mul_le_mul h2k h2m (by linarith [pairAmp_nonneg c' m]) (by positivity)
      linarith
    have hnonneg : 0 ≤ 9 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D (k : ℤ) (m : ℤ) :=
      mul_nonneg (by positivity) (Real.besselSexticDiag_nonneg _ _ _)
    have heq : h D k m =
        9 * ‖c' D‖ ^ 2 * Real.besselSexticDiag D (k : ℤ) (m : ℤ) *
          (4 * (pairAmp c' k * pairAmp c' m)) := by
      dsimp [h, trivWeight]
      simp only [hD0, hk0, hkd, hm0, hmd, ↓reduceIte, or_self]
      ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hprod hnonneg).trans_eq (by ring)
  rw [hp1, hp4, hp6]
  simp only [Finset.sum_add_distrib] at hp2 hp3 hp5 ⊢
  linarith [hp2, hp3, hp5, hp7]

/-- Sharp Section 3 upper bound on the trivial-fiber (`P(3)`) sum `S_{P(3)}` using exact Bessel
parity and the `b = 333 / 50` parametric inequality. -/
theorem sum_triv_l6Term_le {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (h0 : (0 : ℤ) ∈ S') (hneg : ∀ k ∈ S', -k ∈ S')
    (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ) :
    ∑ D ∈ S', ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      9 * (∑ t ∈ tripleDistinctSet S', diagTerm c' t) +
      diagTerm c' (0, 0, 0) +
      15 * (∑ n ∈ S'.erase 0, diagTerm c' (n, 0, 0)) +
      (6741 / 283 : ℝ) *
        (∑ n ∈ S'.erase 0,
          ‖c' n‖ ^ 2 * ‖c' (-n)‖ ^ 2 * ‖c' 0‖ ^ 2 * Real.besselSexticDiag n n 0) +
      (3447 / 283 : ℝ) * (∑ n ∈ S'.erase 0, diagTerm c' (n, n, 0)) +
      9 * (∑ n ∈ S'.erase 0,
        ‖c' n‖ ^ 4 * ‖c' (-n)‖ ^ 2 * Real.besselSexticDiag n n n) +
      27 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          ‖c' n₁‖ ^ 2 * ‖c' n₂‖ ^ 2 * ‖c' (-n₂)‖ ^ 2 *
            Real.besselSexticDiag n₁ n₂ n₂) +
      9 * (∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
          diagTerm c' (n₁, n₁, n₂)) := by
  classical
  have hsplit : ∑ D ∈ S', ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u =
      (∑ t ∈ tripleFiber S' 0, ∑ u ∈ tripleFiber S' 0, l6Term c' t u) +
        ∑ D ∈ S'.erase 0, ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u :=
    (Finset.add_sum_erase S' _ h0).symm
  have h0bd := (sum_triv_fiber_le hlam hS' c' h0).trans (sum_triv_zero_slice h0 hneg c')
  have hnbd : ∑ D ∈ S'.erase 0, ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ D ∈ S'.erase 0, ∑ k ∈ S'.image Int.natAbs, ∑ m ∈ S'.image Int.natAbs,
        trivWeight D k * trivWeight D m * ‖c' D‖ ^ 2 *
          Real.besselSexticDiag D (k : ℤ) (m : ℤ) * pairAmp c' k * pairAmp c' m :=
    Finset.sum_le_sum fun D hD ↦ sum_triv_fiber_le hlam hS' c' (Finset.mem_of_mem_erase hD)
  have hnz := hnbd.trans (sum_triv_nonzero_slice h0 hneg c')
  have hdist : 9 * ∑ t ∈ tripleDistinctSet S', diagTerm c' t =
      (9 + 18) * ∑ n₁ ∈ S'.erase 0,
        ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs), diagTerm c' (0, n₁, n₂) +
      9 * ∑ t ∈ tripleDistinctSet (S'.erase 0), diagTerm c' t := by
    have hs := sum_tripleDistinctSet_eq h0 (fun a b c ↦ diagTerm c' (a, b, c))
      (fun a b c ↦ diagTerm_eq_of_multiset_eq c' (Multiset.cons_swap a b {c}))
      (fun a b c ↦ diagTerm_eq_of_multiset_eq c' (by
        ext z
        simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega))
    rw [hs]; ring
  linarith [hsplit, h0bd, hnz, hdist]

end Papers.arxiv_2510_20934
