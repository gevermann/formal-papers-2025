module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.LiftedContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anticoncentration for Noise-Resistant Functions on Planted Clique

Formalizes `claim:anti-low` (`anti.tex:64-66, 124-146`), `lemma:planted-clique-hyp`
(`anti.tex:21-23, 68-86`), and `cref:simplified-anticoncentration` (`planted_clique.tex:90-92`)
of Ansh Nagda and Prasad Raghavendra, *On optimal distinguishers for Planted Clique*
(`arXiv:2505.01990`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `antiConst`: universal anticoncentration constant $(4 \cdot 9^{32} \cdot 8^{32})^{-1}$.

## Main results

* `claim_anti_low`: hypercontractive anticoncentration of $S_n$-symmetric functions in
  $W_{\le 4d}$ (`anti.tex:64-66`).
* `lemma_planted_clique_hyp`: main anticoncentration theorem for noise-resistant functions under
  Planted Clique (`anti.tex:21-23`).
* `simplified_anticoncentration`: specialization for $S_n$-symmetric graph functions under the
  unpermuted vertex-resampling operator (`planted_clique.tex:90-92`).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Anticoncentration of Low-Degree Symmetric Functions (`claim:anti-low`) and Main Lemma -/

section AnticoncentrationProof

/-- Universal anticoncentration constant $c = (4 \cdot 9^{32} \cdot 8^{32})^{-1}$ for
`claim:anti-low` and `lemma:planted-clique-hyp` (`anti.tex:22, 65, 144`). -/
@[expose] noncomputable def antiConst : ℝ :=
  (4 * (9 : ℝ) ^ 32 * (8 : ℝ) ^ 32)⁻¹

theorem antiConst_pos : 0 < antiConst := by
  rw [antiConst]; positivity

theorem antiConst_le_half : antiConst ≤ 1 / 2 := by
  rw [antiConst]
  norm_num

/-- Every `graphChi n A` belongs to `lowDegree ℝ (Edge n) A.card`. -/
private theorem graphChi_mem_lowDegree (n : ℕ) (A : Finset (Edge n)) :
    graphChi n A ∈ Cslib.BitString.lowDegree ℝ (Edge n) A.card := by
  have heq : graphChi n A =
      ∏ e ∈ A, (fun G : GraphBits n ↦ 2 * Cslib.BitString.bitVal ℝ (G e) - 1) := by
    funext G
    simp only [graphChi_eq_prod, Finset.prod_apply]
    refine prod_congr rfl fun e _ ↦ ?_
    cases G e <;> norm_num [signOfBool_eq_ite, Cslib.BitString.bitVal]
  rw [heq]
  have hfac : ∀ e ∈ A, (fun G : GraphBits n ↦ 2 * Cslib.BitString.bitVal ℝ (G e) - 1) ∈
      Cslib.BitString.lowDegree ℝ (Edge n) 1 := fun e _ ↦ by
    have h2 : (fun G : GraphBits n ↦ 2 * Cslib.BitString.bitVal ℝ (G e)) =
        (2 : ℝ) • fun G ↦ Cslib.BitString.bitVal ℝ (G e) := funext fun _ ↦ rfl
    have hsub : (fun G : GraphBits n ↦ 2 * Cslib.BitString.bitVal ℝ (G e) - 1) =
        ((2 : ℝ) • fun G ↦ Cslib.BitString.bitVal ℝ (G e)) - 1 := funext fun _ ↦ rfl
    rw [hsub]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ 2 (Cslib.BitString.bitVal_mem_lowDegree e))
      (Cslib.BitString.one_mem_lowDegree 1)
  simpa using Cslib.BitString.prod_mem_lowDegree A hfac

/-- Every `pBiasedChar q S` belongs to `lowDegree ℝ (Fin n) S.card`. -/
private theorem pBiasedChar_mem_lowDegree {n : ℕ} (q : ℝ) (S : Finset (Fin n)) :
    pBiasedChar q S ∈ Cslib.BitString.lowDegree ℝ (Fin n) S.card := by
  have heq : pBiasedChar q S = ∏ i ∈ S, (fun x : Fin n → Bool ↦ pBiasedBitChar q (x i)) := by
    funext x; simp [pBiasedChar_eq_prod]
  rw [heq]
  have hfac : ∀ i ∈ S, (fun x : Fin n → Bool ↦ pBiasedBitChar q (x i)) ∈
      Cslib.BitString.lowDegree ℝ (Fin n) 1 := fun i _ ↦ by
    have hlin : (fun x : Fin n → Bool ↦ pBiasedBitChar q (x i)) =
        (Real.sqrt (q * (1 - q)))⁻¹ •
          ((fun x ↦ Cslib.BitString.bitVal ℝ (x i)) - fun _ ↦ q) := by
      funext x
      cases hxi : x i <;> simp [hxi, pBiasedBitChar_eq_div, Cslib.BitString.bitVal, div_eq_inv_mul]
    rw [hlin]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Cslib.BitString.bitVal_mem_lowDegree i) (Cslib.BitString.const_mem_lowDegree 1 q))
  simpa using Cslib.BitString.prod_mem_lowDegree S hfac

/-- **Anticoncentration of low-degree $S_n$-symmetric lifted functions** (`claim:anti-low`,
`anti.tex:64-66, 124-146`): every $S_n$-symmetric $h \in \mathrm{Span}\{W_{A, B} :
|V(A)| + |B| \le 4d\}$ (with $8d \le n \min(q, 1 - q)$) is
$((2 c)^{d^2}, 1/2)$-anticoncentrated under $\Psi$, where $c = \mathrm{antiConst}$. -/
theorem claim_anti_low {n d : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd : ((8 * d : ℕ) : ℝ) ≤ (n : ℝ) * min q (1 - q))
    {h : (Fin n → Bool) × GraphBits n → ℝ}
    (hsym : IsLiftedSymmetric h) (hh : h ∈ WLeq n q (4 * d)) :
    IsAnticoncentrated (liftedPsi n q hq0.le hq1.le) h ((2 * antiConst) ^ (d ^ 2)) (1 / 2) := by
  classical
  -- Handle `d = 0` separately: `WLeq n q 0` consists of constant functions, which have prob 1.
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [zero_pow two_ne_zero, pow_zero]
    have hconst : ∃ c : ℝ, h = fun _ ↦ c := by
      refine ⟨liftedCoeff n q hq0.le hq1.le h ∅ ∅, funext fun p ↦ ?_⟩
      rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 h p]
      rw [Finset.sum_eq_single ∅]
      · rw [Finset.sum_eq_single ∅]
        · simp [liftedChar_eq_mul, pBiasedChar_eq_prod]
        · intro S _ hS
          have hdeg : 4 * 0 < liftedDeg n ∅ S := by
            simp only [liftedDeg_eq_add, edgeVertices_eq_biUnion, Finset.biUnion_empty, card_empty,
              sdiff_empty,
              zero_add, mul_zero]
            exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
          rw [(mem_WLeq_iff hq0 hq1 0 h).mp hh ∅ S hdeg, zero_mul]
        · intro h'; exact False.elim (h' (mem_univ ∅))
      · intro A _ hA
        refine sum_eq_zero fun S _ ↦ ?_
        have hVpos : 0 < (edgeVertices n A).card := by
          obtain ⟨e, heA⟩ := Finset.nonempty_iff_ne_empty.mpr hA
          exact Finset.card_pos.mpr ⟨e.1.1, (endpoints_mem_edgeVertices heA).1⟩
        have hdeg : 4 * 0 < liftedDeg n A S := by rw [liftedDeg_eq_add]; omega
        rw [(mem_WLeq_iff hq0 hq1 0 h).mp hh A S hdeg, zero_mul]
      · intro h'; exact False.elim (h' (mem_univ ∅))
    obtain ⟨c, rfl⟩ := hconst
    rw [isAnticoncentrated_iff, ← expectPMF_indicator_one]
    have hl2 : l2NormPMF (liftedPsi n q hq0.le hq1.le) (fun _ ↦ c) = |c| := by
      rw [l2NormPMF_eq_sqrt, expectPMF_const, Real.sqrt_sq_eq_abs]
    rw [hl2]
    have hall : ∀ p : (Fin n → Bool) × GraphBits n,
        (1 / 2 : ℝ) * |c| ≤ |c| := fun _ ↦ by linarith [abs_nonneg c]
    have h1 : (fun p : (Fin n → Bool) × GraphBits n ↦
          if p ∈ {p | (1 / 2 : ℝ) * |c| ≤ |c|} then (1 : ℝ) else 0) = fun _ ↦ 1 :=
      funext fun p ↦ by simp only [Set.mem_ofPred_eq, hall p, ↓reduceIte]
    rw [h1, expectPMF_const]
  -- Case `d ≥ 1`: follow `anti.tex:125-145`.
  have hzero := (mem_WLeq_iff hq0 hq1 (4 * d) h).mp hh
  -- Step 1: For every fixed `x`, `G ↦ h(x, G)` has Boolean degree `≤ 8 d^2`.
  have hG_deg (x : Fin n → Bool) :
      (fun G ↦ h (x, G)) ∈ Cslib.BitString.lowDegree ℝ (Edge n) (8 * d ^ 2) := by
    have hexp : (fun G ↦ h (x, G)) =
        ∑ A ∈ univ.filter (fun A : Finset (Edge n) ↦ (edgeVertices n A).card ≤ 4 * d),
          (∑ S : Finset (Fin n), liftedCoeff n q hq0.le hq1.le h A S * pBiasedChar q S x) •
            graphChi n A := by
      funext G
      rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 h (x, G)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_filter, sum_mul]
      refine sum_congr rfl fun A _ ↦ ?_
      by_cases hA : (edgeVertices n A).card ≤ 4 * d
      · simp only [hA, ↓reduceIte]
        exact sum_congr rfl fun S _ ↦ by simp only [liftedChar_eq_mul]; ring
      · simp only [hA, ↓reduceIte]
        refine sum_eq_zero fun S _ ↦ ?_
        have hdeg : 4 * d < liftedDeg n A S := by rw [liftedDeg_eq_add]; omega
        rw [hzero A S hdeg, zero_mul]
    rw [hexp]
    refine Submodule.sum_mem _ fun A hA ↦ Submodule.smul_mem _ _ ?_
    have hAcard : A.card ≤ 8 * d ^ 2 := by
      have h1 := card_le_choose_two_edgeVertices n A
      have h2 : (edgeVertices n A).card.choose 2 ≤ (4 * d).choose 2 :=
        Nat.choose_le_choose 2 (mem_filter.mp hA).2
      have h3 : (4 * d).choose 2 ≤ 8 * d ^ 2 := by
        rw [Nat.choose_two_right]
        have : 4 * d * (4 * d - 1) ≤ 16 * d ^ 2 := by
          have hsub : 4 * d - 1 ≤ 4 * d := Nat.sub_le _ _
          calc 4 * d * (4 * d - 1) ≤ 4 * d * (4 * d) := Nat.mul_le_mul_left _ hsub
            _ = 16 * d ^ 2 := by ring
        omega
      omega
    exact Cslib.BitString.lowDegree_mono hAcard (graphChi_mem_lowDegree n A)
  -- Step 2: Apply Bonami twice on `G ∼ G(n, 1/2)` to get `E_G[h(x, G)^8] ≤ 9^(32 d^2) * s(x)^4`.
  let s : (Fin n → Bool) → ℝ := fun x ↦ expectPMF (erdosRenyi n) (fun G ↦ h (x, G) ^ 2)
  have hG_bonami (x : Fin n → Bool) :
      expectPMF (erdosRenyi n) (fun G ↦ h (x, G) ^ 8) ≤ (9 : ℝ) ^ (32 * d ^ 2) * s x ^ 4 := by
    have h84 := bonami_lemma_l8_l4 (ι := Edge n) (d := 8 * d ^ 2) (hG_deg x)
    have h42 := bonami_lemma_l4 (ι := Edge n) (d := 8 * d ^ 2) (hG_deg x)
    have hcomb : l8NormPMF (erdosRenyi n) (fun G ↦ h (x, G)) ≤
        (3 : ℝ) ^ (8 * d ^ 2) * l2NormPMF (erdosRenyi n) (fun G ↦ h (x, G)) := by
      have hmul := h84.trans (mul_le_mul_of_nonneg_left h42 (by positivity))
      rw [← mul_assoc, ← mul_pow, Real.mul_self_sqrt (by norm_num)] at hmul
      exact hmul
    have hpow8 := pow_le_pow_left₀ (l8NormPMF_nonneg _ _) hcomb 8
    rw [l8NormPMF_pow_eight, mul_pow] at hpow8
    refine hpow8.trans_eq ?_
    have h38 : ((3 : ℝ) ^ (8 * d ^ 2)) ^ 8 = (9 : ℝ) ^ (32 * d ^ 2) := by
      rw [← pow_mul, show 8 * d ^ 2 * 8 = 2 * (32 * d ^ 2) by ring, pow_mul]; norm_num
    have hl28 : l2NormPMF (erdosRenyi n) (fun G ↦ h (x, G)) ^ 8 = s x ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, l2NormPMF_sq]
    rw [h38, hl28]
  -- Step 3: `s` is `S_n`-symmetric and has degree `≤ 8 d`.
  have hs_sym : IsCoordSymmetric s := by
    intro π x
    simp only [s, expectPMF_eq_sum, erdosRenyi_eq_uniform, PMF.uniformOfFintype_apply]
    rw [← Equiv.sum_comp (permuteGraphEquiv π⁻¹)]
    refine sum_congr rfl fun G _ ↦ ?_
    congr 2
    have hact := hsym π (fun i ↦ x (π i), permuteGraph π⁻¹ G)
    have hrew : permuteLifted π (fun i ↦ x (π i), permuteGraph π⁻¹ G) = (x, G) := by
      apply Prod.ext
      · funext i; simp [permuteLifted_eq_prod]
      · exact (permuteGraphEquiv π).right_inv G
    rw [hrew] at hact
    exact hact.symm
  have hs_deg : s ∈ Cslib.BitString.lowDegree ℝ (Fin n) (8 * d) := by
    let cA : Finset (Edge n) → (Fin n → Bool) → ℝ := fun A x ↦
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ liftedDeg n A S ≤ 4 * d),
        liftedCoeff n q hq0.le hq1.le h A S * pBiasedChar q S x
    have hcA_deg (A : Finset (Edge n)) : cA A ∈ Cslib.BitString.lowDegree ℝ (Fin n) (4 * d) := by
      have hfun : cA A = ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ liftedDeg n A S ≤ 4 * d),
          liftedCoeff n q hq0.le hq1.le h A S • pBiasedChar q S := by
        funext x; simp [cA]
      rw [hfun]
      refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
      have hScard : S.card ≤ 4 * d := by
        have h1 : S ⊆ edgeVertices n A ∪ (S \ edgeVertices n A) := by
          intro v hv; by_cases hV : v ∈ edgeVertices n A <;> simp [hv, hV]
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        have h3 : liftedDeg n A S ≤ 4 * d := (mem_filter.mp hS).2
        rw [liftedDeg_eq_add] at h3
        omega
      exact Cslib.BitString.lowDegree_mono hScard (pBiasedChar_mem_lowDegree q S)
    have hs_eq : s = ∑ A : Finset (Edge n), cA A * cA A := by
      funext x
      simp only [s, Finset.sum_apply, Pi.mul_apply]
      have hhx (G : GraphBits n) : h (x, G) = ∑ A : Finset (Edge n), cA A x * graphChi n A G := by
        rw [← sum_liftedCoeff_mul_liftedChar hq0 hq1 h (x, G)]
        refine sum_congr rfl fun A _ ↦ ?_
        simp only [cA, sum_mul, sum_filter]
        refine sum_congr rfl fun S _ ↦ ?_
        by_cases hS : liftedDeg n A S ≤ 4 * d
        · simp only [hS, ↓reduceIte, liftedChar_eq_mul]; ring
        · simp only [hS, ↓reduceIte, zero_mul, hzero A S (not_le.mp hS)]
      have hsq : expectPMF (erdosRenyi n) (fun G ↦ h (x, G) ^ 2) =
          ∑ A₁ : Finset (Edge n), ∑ A₂ : Finset (Edge n),
            (cA A₁ x * cA A₂ x) * innerPMF (erdosRenyi n) (graphChi n A₁) (graphChi n A₂) := by
        have hpt (G : GraphBits n) : h (x, G) ^ 2 =
            ∑ A₁ : Finset (Edge n), ∑ A₂ : Finset (Edge n),
              (cA A₁ x * cA A₂ x) * (graphChi n A₁ G * graphChi n A₂ G) := by
          rw [sq, hhx G, sum_mul]
          refine sum_congr rfl fun A₁ _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun A₂ _ ↦ by ring
        simp_rw [hpt, expectPMF_sum, expectPMF_const_mul]
        rfl
      rw [hsq]
      refine sum_congr rfl fun A₁ _ ↦ ?_
      rw [Finset.sum_eq_single A₁]
      · rw [innerPMF_erdosRenyi_graphChi]; simp
      · intro A₂ _ hne; rw [innerPMF_erdosRenyi_graphChi]; simp [hne.symm]
      · intro hm; exact False.elim (hm (mem_univ A₁))
    rw [hs_eq]
    refine Submodule.sum_mem _ fun A _ ↦ ?_
    have hmul := Cslib.BitString.mul_mem_lowDegree (hcA_deg A) (hcA_deg A)
    rwa [show 4 * d + 4 * d = 8 * d by omega] at hmul
  -- Step 4: Apply `pBiased_symmetric_hypercontractivity` to `s` and combine with Jensen.
  have hs_hyp : expectPMF (bernoulliPi n q hq0.le hq1.le) (fun x ↦ s x ^ 4) ≤
      (8 : ℝ) ^ (32 * d) * expectPMF (bernoulliPi n q hq0.le hq1.le) (fun x ↦ s x ^ 2) ^ 2 := by
    have h4 := pBiased_symmetric_hypercontractivity hq0 hq1 hd hs_sym hs_deg
    have hpow := pow_le_pow_left₀ (l4NormPMF_nonneg _ _) h4 4
    rw [l4NormPMF_pow_four, mul_pow,
      show ((8 : ℝ) ^ (8 * d)) ^ 4 = (8 : ℝ) ^ (32 * d) by rw [← pow_mul]; ring_nf,
      show l2NormPMF (bernoulliPi n q hq0.le hq1.le) s ^ 4 =
        (l2NormPMF (bernoulliPi n q hq0.le hq1.le) s ^ 2) ^ 2 by ring,
      l2NormPMF_sq] at hpow
    exact hpow
  have hE8_le : expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ h p ^ 8) ≤
      (9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d) *
        expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ h p ^ 4) ^ 2 := by
    have hjen (x : Fin n → Bool) :
        s x ^ 2 ≤ expectPMF (erdosRenyi n) (fun G ↦ h (x, G) ^ 4) := by
      have h1 := sq_expectPMF_le_expectPMF_sq (erdosRenyi n) (fun G ↦ h (x, G) ^ 2)
      refine h1.trans_eq ?_
      congr 1; funext G; ring
    have hE2_le : expectPMF (bernoulliPi n q hq0.le hq1.le) (fun x ↦ s x ^ 2) ≤
        expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ h p ^ 4) := by
      rw [expectPMF_liftedPsi]
      exact expectPMF_mono _ hjen
    have hs2_nn : 0 ≤ expectPMF (bernoulliPi n q hq0.le hq1.le) (fun x ↦ s x ^ 2) :=
      expectPMF_nonneg _ fun _ ↦ sq_nonneg _
    calc expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ h p ^ 8)
        = expectPMF (bernoulliPi n q hq0.le hq1.le)
            (fun x ↦ expectPMF (erdosRenyi n) (fun G ↦ h (x, G) ^ 8)) := expectPMF_liftedPsi _ _ _
      _ ≤ expectPMF (bernoulliPi n q hq0.le hq1.le)
            (fun x ↦ (9 : ℝ) ^ (32 * d ^ 2) * s x ^ 4) := expectPMF_mono _ hG_bonami
      _ = (9 : ℝ) ^ (32 * d ^ 2) *
            expectPMF (bernoulliPi n q hq0.le hq1.le) (fun x ↦ s x ^ 4) :=
          expectPMF_const_mul _ _ _
      _ ≤ (9 : ℝ) ^ (32 * d ^ 2) * ((8 : ℝ) ^ (32 * d) *
            expectPMF (bernoulliPi n q hq0.le hq1.le) (fun x ↦ s x ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hs_hyp (by positivity)
      _ ≤ (9 : ℝ) ^ (32 * d ^ 2) * ((8 : ℝ) ^ (32 * d) *
            expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ h p ^ 4) ^ 2) := by
          gcongr
      _ = (9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d) *
            expectPMF (liftedPsi n q hq0.le hq1.le) (fun p ↦ h p ^ 4) ^ 2 := by ring
  -- Step 5: Paley–Zygmund on `h^4` with threshold `(1/16) E[h^4]`.
  rw [isAnticoncentrated_iff]
  set μ := liftedPsi n q hq0.le hq1.le
  by_cases hE4_zero : expectPMF μ (fun p ↦ h p ^ 4) = 0
  · have hl2_zero : l2NormPMF μ h = 0 := by
      have hle := l2NormPMF_le_l4NormPMF μ h
      have hl4_zero : l4NormPMF μ h = 0 := by rw [l4NormPMF_eq_rpow, hE4_zero]; simp
      exact le_antisymm (hle.trans_eq hl4_zero) (l2NormPMF_nonneg μ h)
    rw [hl2_zero, mul_zero, ← expectPMF_indicator_one]
    have h1 : (fun p : (Fin n → Bool) × GraphBits n ↦
        if p ∈ {p | (0 : ℝ) ≤ |h p|} then (1 : ℝ) else 0) = fun _ ↦ 1 :=
      funext fun p ↦ by simp [abs_nonneg]
    rw [h1, expectPMF_const]
    have h2c : 2 * antiConst ≤ 1 := by linarith [antiConst_le_half]
    exact pow_le_one₀ (by positivity [antiConst_pos]) h2c
  · have hE4_pos : 0 < expectPMF μ (fun p ↦ h p ^ 4) :=
      lt_of_le_of_ne (expectPMF_nonneg μ fun _ ↦ by positivity) (Ne.symm hE4_zero)
    have hE8_pos : 0 < expectPMF μ (fun p ↦ h p ^ 8) := by
      have hjen := sq_expectPMF_le_expectPMF_sq μ (fun p ↦ h p ^ 4)
      have heq : expectPMF μ (fun p ↦ (h p ^ 4) ^ 2) = expectPMF μ (fun p ↦ h p ^ 8) := by
        congr 1; funext p; ring
      rw [heq] at hjen
      nlinarith
    let E : Set ((Fin n → Bool) × GraphBits n) :=
      {p | (1 / 16 : ℝ) * expectPMF μ (fun x ↦ h x ^ 4) ≤ h p ^ 4}
    have hE_sub : E ⊆ {p | (1 / 2 : ℝ) * l2NormPMF μ h ≤ |h p|} := by
      intro p hp
      change (1 / 2 : ℝ) * l2NormPMF μ h ≤ |h p|
      change (1 / 16 : ℝ) * expectPMF μ (fun x ↦ h x ^ 4) ≤ h p ^ 4 at hp
      have hle4 : (1 / 2 : ℝ) * l4NormPMF μ h ≤ |h p| := by
        refine le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (abs_nonneg _) ?_
        rw [mul_pow, l4NormPMF_pow_four, (by decide : Even 4).pow_abs]
        have : ((1 : ℝ) / 2) ^ 4 = 1 / 16 := by norm_num
        rw [this]; exact hp
      have h24 := l2NormPMF_le_l4NormPMF μ h
      linarith
    -- Paley–Zygmund lower bound on `Pr_μ[E]`.
    have hPZ : (1 / 2 : ℝ) * (expectPMF μ (fun p ↦ h p ^ 4) ^ 2 /
          expectPMF μ (fun p ↦ h p ^ 8)) ≤ (μ.toOuterMeasure E).toReal := by
      have hsplit : expectPMF μ (fun p ↦ h p ^ 4) ≤
          (1 / 16 : ℝ) * expectPMF μ (fun p ↦ h p ^ 4) +
            expectPMF μ (fun p ↦ h p ^ 4 * if p ∈ E then (1 : ℝ) else 0) := by
        have hpt (p : (Fin n → Bool) × GraphBits n) :
            h p ^ 4 ≤ (1 / 16 : ℝ) * expectPMF μ (fun x ↦ h x ^ 4) +
              h p ^ 4 * if p ∈ E then (1 : ℝ) else 0 := by
          by_cases hp : p ∈ E
          · simp only [hp, ↓reduceIte, mul_one]; linarith
          · simp only [hp, ↓reduceIte, mul_zero, add_zero]
            exact le_of_not_ge hp
        calc expectPMF μ (fun p ↦ h p ^ 4)
            ≤ expectPMF μ (fun p ↦ (1 / 16 : ℝ) * expectPMF μ (fun x ↦ h x ^ 4) +
                h p ^ 4 * if p ∈ E then (1 : ℝ) else 0) := expectPMF_mono μ hpt
          _ = (1 / 16 : ℝ) * expectPMF μ (fun p ↦ h p ^ 4) +
                expectPMF μ (fun p ↦ h p ^ 4 * if p ∈ E then (1 : ℝ) else 0) := by
              rw [expectPMF_add, expectPMF_const]
      have hcs : expectPMF μ (fun p ↦ h p ^ 4 * if p ∈ E then (1 : ℝ) else 0) ^ 2 ≤
          expectPMF μ (fun p ↦ h p ^ 8) * (μ.toOuterMeasure E).toReal := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (abs_innerPMF_le μ (fun p ↦ h p ^ 4) (fun p ↦ if p ∈ E then (1 : ℝ) else 0)) 2
        rw [sq_abs, mul_pow] at h1
        have hL : innerPMF μ (fun p ↦ h p ^ 4) (fun p ↦ if p ∈ E then (1 : ℝ) else 0) =
            expectPMF μ (fun p ↦ h p ^ 4 * if p ∈ E then (1 : ℝ) else 0) := rfl
        have hR1 : expectPMF μ (fun p ↦ (h p ^ 4) ^ 2) = expectPMF μ (fun p ↦ h p ^ 8) := by
          congr 1; funext p; ring
        have hR2 : expectPMF μ (fun p ↦ (if p ∈ E then (1 : ℝ) else 0) ^ 2) =
            (μ.toOuterMeasure E).toReal := by
          rw [← expectPMF_indicator_one]
          congr 1; funext p; split_ifs <;> norm_num
        rw [hL, l2NormPMF_sq, l2NormPMF_sq, hR1, hR2] at h1
        exact h1
      have h15 : (15 / 16 : ℝ) * expectPMF μ (fun p ↦ h p ^ 4) ≤
          expectPMF μ (fun p ↦ h p ^ 4 * if p ∈ E then (1 : ℝ) else 0) := by linarith
      have hsq : ((15 / 16 : ℝ) * expectPMF μ (fun p ↦ h p ^ 4)) ^ 2 ≤
          expectPMF μ (fun p ↦ h p ^ 8) * (μ.toOuterMeasure E).toReal :=
        (pow_le_pow_left₀ (by positivity) h15 2).trans hcs
      rw [← mul_div_assoc, div_le_iff₀ hE8_pos]
      nlinarith [sq_nonneg (expectPMF μ (fun p ↦ h p ^ 4))]
    have hK_le : (2 : ℝ) * ((9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d)) ≤
        ((2 * antiConst) ^ (d ^ 2))⁻¹ := by
      have hd_le : d ≤ d ^ 2 := by nlinarith
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith : 1 ≤ d ^ 2)
      have h8_le : (8 : ℝ) ^ (32 * d) ≤ (8 : ℝ) ^ (32 * d ^ 2) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega)
      have hinv : ((2 * antiConst) ^ (d ^ 2))⁻¹ =
          (2 : ℝ) ^ (d ^ 2) * (9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d ^ 2) := by
        have h2a : (2 * antiConst)⁻¹ = 2 * (9 : ℝ) ^ 32 * (8 : ℝ) ^ 32 := by
          rw [antiConst]; ring_nf
        rw [← inv_pow, h2a, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [hinv]
      calc (2 : ℝ) * ((9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d))
          ≤ (2 : ℝ) ^ (d ^ 2) * ((9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d ^ 2)) := by gcongr
        _ = (2 : ℝ) ^ (d ^ 2) * (9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d ^ 2) := by ring
    have hbound : (2 * antiConst) ^ (d ^ 2) ≤
        (1 / 2 : ℝ) * (expectPMF μ (fun p ↦ h p ^ 4) ^ 2 / expectPMF μ (fun p ↦ h p ^ 8)) := by
      have hpos_lhs : 0 < (2 * antiConst) ^ (d ^ 2) := by positivity [antiConst_pos]
      rw [show (1 / 2 : ℝ) * (expectPMF μ (fun p ↦ h p ^ 4) ^ 2 / expectPMF μ (fun p ↦ h p ^ 8)) =
          expectPMF μ (fun p ↦ h p ^ 4) ^ 2 / (2 * expectPMF μ (fun p ↦ h p ^ 8)) by ring]
      rw [le_div_iff₀ (by positivity)]
      calc (2 * antiConst) ^ (d ^ 2) * (2 * expectPMF μ (fun p ↦ h p ^ 8))
          ≤ (2 * antiConst) ^ (d ^ 2) *
              (2 * ((9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d) *
                expectPMF μ (fun p ↦ h p ^ 4) ^ 2)) := by gcongr
        _ = ((2 * antiConst) ^ (d ^ 2) *
              (2 * ((9 : ℝ) ^ (32 * d ^ 2) * (8 : ℝ) ^ (32 * d)))) *
              expectPMF μ (fun p ↦ h p ^ 4) ^ 2 := by ring
        _ ≤ ((2 * antiConst) ^ (d ^ 2) * ((2 * antiConst) ^ (d ^ 2))⁻¹) *
              expectPMF μ (fun p ↦ h p ^ 4) ^ 2 := by gcongr
        _ = expectPMF μ (fun p ↦ h p ^ 4) ^ 2 := by
            rw [mul_inv_cancel₀ hpos_lhs.ne', one_mul]
    exact hbound.trans (hPZ.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hE_sub))

/-- **Main anticoncentration lemma for Planted Clique** (`lemma:planted-clique-hyp`,
`anti.tex:21-23, 68-86`): let $0 < p < 1$, $0 < q < 1$, and $d \in \mathbb{N}$ satisfy
$8d \le n \min(q, 1 - q)$ and $100 p^{2d} \le c^{d^2}$ (where $c = \mathrm{antiConst}$). If
$f : \mathrm{GraphBits}\ n \to \mathbb{R}$ satisfies
$\|T f\|_{2, G(n, 1/2, q)} \ge p^d \|f\|_{2, G(n, 1/2, pq)}$ for the permuted vertex-resampling
operator $T$, then $T f$ is $(c^{d^2}, 1/10)$-anticoncentrated under $G(n, 1/2, q)$. -/
theorem lemma_planted_clique_hyp {n d : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hd_q : ((8 * d : ℕ) : ℝ) ≤ (n : ℝ) * min q (1 - q))
    (hd_p : 100 * p ^ (2 * d) ≤ antiConst ^ (d ^ 2))
    (f : GraphBits n → ℝ)
    (hsurv : p ^ d * l2NormPMF (plantedClique n (p * q) (mul_pos hp0 hq0).le
        ((mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)).le) f ≤
      l2NormPMF (plantedClique n q hq0.le hq1.le)
        (noiseOp (permutedVertexResample n p hp0.le hp1.le) f)) :
    IsAnticoncentrated (plantedClique n q hq0.le hq1.le)
      (noiseOp (permutedVertexResample n p hp0.le hp1.le) f) (antiConst ^ (d ^ 2)) (1 / 10) := by
  classical
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := (mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [mul_zero, pow_zero, zero_pow two_ne_zero] at hd_p
    linarith
  -- Transfer to the lifted space via `obs:equiv`.
  rw [← isAnticoncentrated_liftedPsi_liftFn_iff, ← noiseOp_liftedChain_liftFn]
  let g := liftFn f
  set Tstar := noiseOp (liftedChain n p hp0.le hp1.le)
  set Ψ := liftedPsi n q hq0.le hq1.le
  set Ψ' := liftedPsi n (p * q) hpq0.le hpq1.le
  have hsurv_lift : p ^ d * l2NormPMF Ψ' g ≤ l2NormPMF Ψ (Tstar g) := by
    simpa only [g, Tstar, Ψ, Ψ', noiseOp_liftedChain_liftFn, l2NormPMF_liftedPsi_liftFn] using hsurv
  -- Handle `‖T* g‖_{2, Ψ} = 0` trivially.
  by_cases hnorm0 : l2NormPMF Ψ (Tstar g) = 0
  · rw [isAnticoncentrated_iff, hnorm0, mul_zero, ← expectPMF_indicator_one]
    have h1 : (fun x : (Fin n → Bool) × GraphBits n ↦
        if x ∈ {x | (0 : ℝ) ≤ |Tstar g x|} then (1 : ℝ) else 0) = fun _ ↦ 1 :=
      funext fun x ↦ by simp [abs_nonneg]
    rw [h1, expectPMF_const]
    exact pow_le_one₀ antiConst_pos.le (by linarith [antiConst_le_half])
  have hnorm_pos : 0 < l2NormPMF Ψ (Tstar g) :=
    lt_of_le_of_ne (l2NormPMF_nonneg Ψ _) (Ne.symm hnorm0)
  -- Orthogonal decomposition `g = gPlus + gMinus` in `L²(Ψ')` (`anti.tex:69-70`).
  let gPlus := projWLeq hpq0.le hpq1.le (4 * d) g
  let gMinus := projWGt hpq0.le hpq1.le (4 * d) g
  have hg_split : gPlus + gMinus = g := projWLeq_add_projWGt hpq0 hpq1 (4 * d) g
  have hgPlus_mem : gPlus ∈ WLeq n (p * q) (4 * d) := projWLeq_mem hpq0 hpq1 (4 * d) g
  have hgMinus_mem : gMinus ∈ WGt n (p * q) (4 * d) := projWGt_mem hpq0 hpq1 (4 * d) g
  have hTg_split : Tstar gPlus + Tstar gMinus = Tstar g := by
    rw [← map_add, hg_split]
  have hTgPlus_mem : Tstar gPlus ∈ WLeq n q (4 * d) :=
    claim_contr_WLeq hp0 hp1 hq0 hq1 (4 * d) hgPlus_mem
  have hTgMinus_contr := claim_contr_WGt hp0 hp1 hq0 hq1 (4 * d) hgMinus_mem
  have hTgMinus_mem : Tstar gMinus ∈ WGt n q (4 * d) := hTgMinus_contr.1
  -- `‖gMinus‖_{2, Ψ'} ≤ ‖g‖_{2, Ψ'}` by orthogonality in `L²(Ψ')`.
  have hgMinus_le_g : l2NormPMF Ψ' gMinus ^ 2 ≤ l2NormPMF Ψ' g ^ 2 := by
    have horth' := innerPMF_eq_zero_of_mem_WLeq_WGt hpq0 hpq1 (4 * d) hgPlus_mem hgMinus_mem
    have hpyth : l2NormPMF Ψ' g ^ 2 = l2NormPMF Ψ' gPlus ^ 2 + l2NormPMF Ψ' gMinus ^ 2 := by
      rw [← hg_split, l2NormPMF_sq, l2NormPMF_sq, l2NormPMF_sq]
      have hpt (x : (Fin n → Bool) × GraphBits n) :
          (gPlus + gMinus) x ^ 2 = gPlus x ^ 2 + 2 * (gPlus x * gMinus x) + gMinus x ^ 2 := by
        simp only [Pi.add_apply]; ring
      simp_rw [hpt, expectPMF_add, expectPMF_const_mul]
      rw [show expectPMF Ψ' (fun x ↦ gPlus x * gMinus x) = innerPMF Ψ' gPlus gMinus from rfl,
        horth']; ring
    linarith [sq_nonneg (l2NormPMF Ψ' gPlus)]
  -- `eqn:killed-g`: `‖T* gMinus‖_{2, Ψ}^2 ≤ p^(2*d) * ‖T* g‖_{2, Ψ}^2`.
  have hkilled : l2NormPMF Ψ (Tstar gMinus) ^ 2 ≤ p ^ (2 * d) * l2NormPMF Ψ (Tstar g) ^ 2 := by
    have h1 : p ^ (4 * d + 1) ≤ p ^ (4 * d) := pow_le_pow_of_le_one hp0.le hp1.le (by omega)
    have hsurv_sq : (p ^ d) ^ 2 * l2NormPMF Ψ' g ^ 2 ≤ l2NormPMF Ψ (Tstar g) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity [l2NormPMF_nonneg Ψ' g]) hsurv_lift 2
    calc l2NormPMF Ψ (Tstar gMinus) ^ 2
        ≤ p ^ (4 * d + 1) * l2NormPMF Ψ' gMinus ^ 2 := hTgMinus_contr.2
      _ ≤ p ^ (4 * d) * l2NormPMF Ψ' g ^ 2 :=
          mul_le_mul h1 hgMinus_le_g (sq_nonneg _) (pow_nonneg hp0.le _)
      _ = p ^ (2 * d) * ((p ^ d) ^ 2 * l2NormPMF Ψ' g ^ 2) := by
          rw [← pow_mul, show d * 2 = 2 * d by ring, ← mul_assoc, ← pow_add,
            show 2 * d + 2 * d = 4 * d by ring]
      _ ≤ p ^ (2 * d) * l2NormPMF Ψ (Tstar g) ^ 2 :=
          mul_le_mul_of_nonneg_left hsurv_sq (pow_nonneg hp0.le _)
  -- Step (a): `‖T* gPlus‖_{2, Ψ}^2 ≥ ‖T* g‖_{2, Ψ}^2 / 2` and anticoncentration of `T* gPlus`.
  have hp2d_le_half : p ^ (2 * d) ≤ 1 / 2 := by
    have hc1 : antiConst ^ (d ^ 2) ≤ 1 :=
      pow_le_one₀ antiConst_pos.le (by linarith [antiConst_le_half])
    linarith
  have hTgPlus_norm : l2NormPMF Ψ (Tstar g) / 4 ≤ l2NormPMF Ψ (Tstar gPlus) / 2 := by
    have horth := innerPMF_eq_zero_of_mem_WLeq_WGt hq0 hq1 (4 * d) hTgPlus_mem hTgMinus_mem
    have hpyth : l2NormPMF Ψ (Tstar g) ^ 2 =
        l2NormPMF Ψ (Tstar gPlus) ^ 2 + l2NormPMF Ψ (Tstar gMinus) ^ 2 := by
      rw [← hTg_split, l2NormPMF_sq, l2NormPMF_sq, l2NormPMF_sq]
      have hpt (x : (Fin n → Bool) × GraphBits n) :
          (Tstar gPlus + Tstar gMinus) x ^ 2 =
            Tstar gPlus x ^ 2 + 2 * (Tstar gPlus x * Tstar gMinus x) + Tstar gMinus x ^ 2 := by
        simp only [Pi.add_apply]; ring
      simp_rw [hpt, expectPMF_add, expectPMF_const_mul]
      rw [show expectPMF Ψ (fun x ↦ Tstar gPlus x * Tstar gMinus x) =
          innerPMF Ψ (Tstar gPlus) (Tstar gMinus) from rfl, horth]; ring
    have hge_half : (1 / 2 : ℝ) * l2NormPMF Ψ (Tstar g) ^ 2 ≤ l2NormPMF Ψ (Tstar gPlus) ^ 2 := by
      nlinarith
    refine le_of_sq_le_sq ?_ (by positivity [l2NormPMF_nonneg Ψ (Tstar gPlus)])
    nlinarith
  have hanti_plus := claim_anti_low hq0 hq1 hd_q
    (isLiftedSymmetric_noiseOp_liftedChain n hp0.le hp1.le gPlus) hTgPlus_mem
  rw [isAnticoncentrated_iff] at hanti_plus
  let Eplus : Set ((Fin n → Bool) × GraphBits n) :=
    {x | l2NormPMF Ψ (Tstar g) / 4 ≤ |Tstar gPlus x|}
  have hEplus_prob : (2 * antiConst) ^ (d ^ 2) ≤ (Ψ.toOuterMeasure Eplus).toReal := by
    refine hanti_plus.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono Ψ fun x hx ↦ ?_)
    change l2NormPMF Ψ (Tstar g) / 4 ≤ |Tstar gPlus x|
    change (1 / 2 : ℝ) * l2NormPMF Ψ (Tstar gPlus) ≤ |Tstar gPlus x| at hx
    linarith
  -- Step (b): Markov bound on `Ebad = {x | |T* gMinus x| ≥ ‖T* g‖ / 10}`.
  let Ebad : Set ((Fin n → Bool) × GraphBits n) :=
    {x | l2NormPMF Ψ (Tstar g) / 10 ≤ |Tstar gMinus x|}
  have hEbad_prob : (Ψ.toOuterMeasure Ebad).toReal ≤ 100 * p ^ (2 * d) := by
    have hEbad_sq : Ebad = {x | (l2NormPMF Ψ (Tstar g) / 10) ^ 2 ≤ Tstar gMinus x ^ 2} := by
      ext x
      simp only [Ebad, Set.mem_ofPred_eq]
      rw [← sq_abs (Tstar gMinus x)]
      exact ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2,
        fun h ↦ le_of_sq_le_sq h (abs_nonneg _)⟩
    rw [hEbad_sq]
    have hm := markov_pmf Ψ (f := fun x ↦ Tstar gMinus x ^ 2) (fun _ ↦ sq_nonneg _)
      (by positivity : 0 < (l2NormPMF Ψ (Tstar g) / 10) ^ 2)
    rw [← l2NormPMF_sq] at hm
    refine hm.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Step (c): Union bound `Eplus \ Ebad ⊆ {x | (1/10) ‖T* g‖ ≤ |T* g x|}`.
  rw [isAnticoncentrated_iff, ← expectPMF_indicator_one]
  rw [← expectPMF_indicator_one] at hEplus_prob hEbad_prob
  have hpt (x : (Fin n → Bool) × GraphBits n) :
      (if x ∈ Eplus then (1 : ℝ) else 0) - (if x ∈ Ebad then (1 : ℝ) else 0) ≤
        if x ∈ {x | (1 / 10 : ℝ) * l2NormPMF Ψ (Tstar g) ≤ |Tstar g x|} then (1 : ℝ) else 0 := by
    by_cases hp : x ∈ Eplus
    · by_cases hb : x ∈ Ebad
      · simp only [hp, hb, ↓reduceIte, sub_self]; split_ifs <;> norm_num
      · have hgood : (1 / 10 : ℝ) * l2NormPMF Ψ (Tstar g) ≤ |Tstar g x| := by
          have hp' : l2NormPMF Ψ (Tstar g) / 4 ≤ |Tstar gPlus x| := hp
          have hb' : |Tstar gMinus x| < l2NormPMF Ψ (Tstar g) / 10 := lt_of_not_ge hb
          have htri : |Tstar gPlus x| - |Tstar gMinus x| ≤ |Tstar g x| := by
            have h1 := abs_add_le (Tstar g x) (-Tstar gMinus x)
            have h2 : Tstar g x + -Tstar gMinus x = Tstar gPlus x := by
              have hval := congrFun hTg_split x
              simp only [Pi.add_apply] at hval
              linarith
            rw [h2, abs_neg] at h1
            linarith
          linarith
        simp only [hp, hb, ↓reduceIte, sub_zero, Set.mem_ofPred_eq, hgood, le_refl]
    · by_cases hb : x ∈ Ebad <;> simp only [hp, hb, ↓reduceIte] <;> split_ifs <;> norm_num
  have hmono := expectPMF_mono Ψ hpt
  rw [expectPMF_sub] at hmono
  have h2pow : (2 : ℝ) * antiConst ^ (d ^ 2) ≤ (2 * antiConst) ^ (d ^ 2) := by
    rw [mul_pow]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith : 1 ≤ d ^ 2)
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg antiConst_pos.le _)
  linarith

/-- **Simplified anticoncentration lemma** (`cref:simplified-anticoncentration`,
`planted_clique.tex:90-92`): for an $S_n$-symmetric function $f$ on graphs, the unpermuted
vertex-resampling operator $T_p$ agrees with $T^{\mathrm{sym}}_p$, so `lemma_planted_clique_hyp`
gives $(c^{D^2}, 1/10)$-anticoncentration directly for $T_p f$. -/
theorem simplified_anticoncentration {n D : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hD_q : ((8 * D : ℕ) : ℝ) ≤ (n : ℝ) * min q (1 - q))
    (hD_p : 100 * p ^ (2 * D) ≤ antiConst ^ (D ^ 2))
    (f : GraphBits n → ℝ)
    (hsym : ∀ (π : Equiv.Perm (Fin n)) (G : GraphBits n), f (permuteGraph π G) = f G)
    (hsurv : p ^ D * l2NormPMF (plantedClique n (p * q) (mul_pos hp0 hq0).le
        ((mul_lt_mul_of_pos_right hp1 hq0).trans (by linarith)).le) f ≤
      l2NormPMF (plantedClique n q hq0.le hq1.le)
        (noiseOp (vertexResample n p hp0.le hp1.le) f)) :
    IsAnticoncentrated (plantedClique n q hq0.le hq1.le)
      (noiseOp (vertexResample n p hp0.le hp1.le) f) (antiConst ^ (D ^ 2)) (1 / 10) := by
  have hP : noiseOp (permuteChain n) f = f := by
    funext G
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
    change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteGraph π G))
      f = f G
    rw [expectPMF_map]
    simp_rw [hsym _ G, expectPMF_const]
  have hT : noiseOp (permutedVertexResample n p hp0.le hp1.le) f =
      noiseOp (vertexResample n p hp0.le hp1.le) f := by
    rw [permutedVertexResample_eq_mul, noiseOp_mul, noiseOp_permuteChain_comm_vertexResample, hP]
  rw [← hT] at hsurv ⊢
  exact lemma_planted_clique_hyp hp0 hp1 hq0 hq1 hD_q hD_p f hsurv

end AnticoncentrationProof

end Papers.arxiv_2505_01990
