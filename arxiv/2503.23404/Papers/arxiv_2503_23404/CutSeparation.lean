module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.MatchingConcentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Max-Cut Separation of YES and NO Graph Streams (Lemma A.1)

This module formalizes the repaired **Lemma A.1** (`lem:separatingYesNo`) from Appendix A of
*Multi-Pass Streaming Lower Bounds for Approximating Max-Cut* (`arXiv:2503.23404`,
`main.tex:85-91`): retaining edges labeled `EdgeLabel.neg` (`y_{uv} = -1`, crossing edges in the YES
distribution) yields a `(2 - ε)`-factor separation in `maxCut` between `distYes` and `distNo`, each
holding with probability at least `1 - 1 / √n`.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

section SeparatingYesNo


private theorem separating_yes_no_no {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 512 / (α * ε ^ 2) ≤ (K : ℝ))
    {n m : ℕ} (hn_no : max 16 (Nat.ceil (128 / ε) + 4) ≤ n)
    (hm_lb : (α / 2) * (n : ℝ) ≤ (m : ℝ)) (hm_ub : (m : ℝ) ≤ α * (n : ℝ))
    [Nonempty (LabeledMatching (Fin n) m)] :
    let k₀ : ℝ := (1 - ε / 16) * ((K : ℝ) * (m : ℝ) / 2)
    1 - (Real.sqrt (n : ℝ))⁻¹ ≤
      ((distNo n m K).toOuterMeasure
        {y | (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε)}).toReal := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK
  let N_no : ℕ := max 16 (Nat.ceil (128 / ε) + 4)
  intro k₀
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn_no
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn4 : 4 * m ≤ n := by
    have hR : 4 * (m : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hR
  have hmn : 2 * m ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  -- (1) NO case: union bound over `2^n` cuts `z` using `expect_exp_count_matching_le`
  suffices hfail : ((distNo n m K).toOuterMeasure
      {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)}).toReal ≤
      (Real.sqrt (n : ℝ))⁻¹ by
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (distNo n m K)
      {y | (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε)}
    have hceq : ({y : Fin K → LabeledMatching (Fin n) m |
          (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε)}ᶜ) =
        {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)} := by
      ext y; simp [not_le]
    rw [hceq] at hcomp; linarith
  exact show ((distNo n m K).toOuterMeasure
      {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)}).toReal ≤
      (Real.sqrt (n : ℝ))⁻¹ by
    -- For each fixed cut `z`, bound `Pr_{distNo}[cutValue (dihpStream .neg y) z > k₀ / (2 - ε)]`
    let lam : ℝ := ε / 16
    have hlam0 : 0 < lam := by positivity
    have hlam_half : lam ≤ 1 / 2 := by simp only [lam]; linarith
    let μ_lam : ℝ := Real.log ((1 + Real.exp lam) / 2)
    have hμ_nonneg : 0 ≤ μ_lam :=
      Real.log_nonneg (by linarith [Real.one_le_exp hlam0.le])
    have hexp_μ : Real.exp μ_lam = (1 + Real.exp lam) / 2 :=
      Real.exp_log (by linarith [Real.exp_pos lam])
    let q₀ : ℝ := 1 / 2 + ε / 64
    have hq₀_pos : 0 ≤ q₀ := by positivity
    have hcut_fail (z : Fin n → Bool) :
        ((distNo n m K).toOuterMeasure
          {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)}).toReal ≤
          Real.exp (-(n : ℝ)) := by
      -- Single-player MGF bound under uniform `LabeledMatching (Fin n) m`
      have hsingle_mgf :
          ((Fintype.card (LabeledMatching (Fin n) m) : ℝ))⁻¹ *
            ∑ y : LabeledMatching (Fin n) m,
              Real.exp (lam * (cutValue (matchingStream .neg y) z : ℝ)) ≤
            (1 + q₀ * ((Real.exp lam - 1) / 2)) ^ m := by
        -- Fiber over support matching `M ∈ matchings (Fin n) m`
        have hfib : ∑ y : LabeledMatching (Fin n) m,
              Real.exp (lam * (cutValue (matchingStream .neg y) z : ℝ)) =
            ∑ M ∈ matchings (Fin n) m,
              (2 : ℝ) ^ m *
                Real.exp (μ_lam * ((M.filter fun e => edgeCrosses z e = true).card : ℝ)) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun y : LabeledMatching (Fin n) m => supp y.toFun)
            (t := matchings (Fin n) m)
            (fun y _ => mem_matchings.mpr ⟨y.isMatching_supp, y.card_supp⟩)]
          refine sum_congr rfl fun M hM => ?_
          rcases mem_matchings.mp hM with ⟨hMm, hMc⟩
          -- Reindex fiber `{y | supp y = M}` by sign assignment `σ : M → Bool` (`true` = `.neg`)
          have hbij : ∑ y ∈ univ.filter (fun y : LabeledMatching (Fin n) m => supp y.toFun = M),
                Real.exp (lam * (cutValue (matchingStream .neg y) z : ℝ)) =
              ∑ σ : M → Bool,
                ∏ e : M, if edgeCrosses z e.1 = true ∧ σ e = true then Real.exp lam else 1 := by
            refine Finset.sum_bij (fun y _ e => y.toFun e.1 == .neg)
              (fun _ _ => mem_univ _) ?_ ?_ ?_
            · intro y₁ h1 y₂ h2 hEq
              have hs1 := (mem_filter.mp h1).2; have hs2 := (mem_filter.mp h2).2
              ext e
              by_cases he : e ∈ M
              · have heq := congrFun hEq ⟨e, he⟩
                have hne1 : y₁.toFun e ≠ .zero := mem_supp.mp (hs1.symm ▸ he)
                have hne2 : y₂.toFun e ≠ .zero := mem_supp.mp (hs2.symm ▸ he)
                cases h1' : y₁.toFun e <;> cases h2' : y₂.toFun e <;> simp_all
              · have hz1 : y₁.toFun e = .zero := by
                  by_contra h; exact he (hs1 ▸ mem_supp.mpr h)
                have hz2 : y₂.toFun e = .zero := by
                  by_contra h; exact he (hs2 ▸ mem_supp.mpr h)
                rw [hz1, hz2]
            · intro σ _
              let y : LabeledMatching (Fin n) m :=
                { toFun := fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e, h⟩) else .zero
                  isMatching_supp := by
                    have hsp : supp (fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e,
                      h⟩) else .zero) = M := by
                      ext e; simp only [mem_supp]; split_ifs with h <;> simp [h]
                    rwa [hsp]
                  card_supp := by
                    have hsp : supp (fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e,
                      h⟩) else .zero) = M := by
                      ext e; simp only [mem_supp]; split_ifs with h <;> simp [h]
                    rwa [hsp] }
              refine ⟨y, mem_filter.mpr ⟨mem_univ _, by
                ext e; simp only [mem_supp, y]; split_ifs with h <;> simp [h]⟩, ?_⟩
              funext e; simp only [y, dite_eq_left e.2]; cases σ e <;> decide
            · intro y hy
              have hsy : supp y.toFun = M := (mem_filter.mp hy).2
              rw [cutValue_matchingStream]
              have hcnt : (univ.filter fun e : Edge (Fin n) =>
                    y.toFun e = .neg ∧ edgeCrosses z e = true).card =
                  (univ.filter fun e : M => edgeCrosses z e.1 = true ∧
                    (y.toFun e.1 == .neg) = true).card := by
                refine (Finset.card_bij (fun (e : M) _ => e.1) ?_ ?_ ?_).symm
                · intro e he
                  rcases (mem_filter.mp he).2 with ⟨hcr, hneg⟩
                  exact mem_filter.mpr ⟨mem_univ _, beq_iff_eq.mp hneg, hcr⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro e he
                  rcases (mem_filter.mp he).2 with ⟨hneg, hcr⟩
                  have heM : e ∈ M := hsy ▸ mem_supp.mpr (by rw [hneg]; decide)
                  exact ⟨⟨e, heM⟩, mem_filter.mpr ⟨mem_univ _, hcr, beq_iff_eq.mpr hneg⟩, rfl⟩
              rw [hcnt]
              have hprod : ∏ e : M, (if edgeCrosses z e.1 = true ∧ (y.toFun e.1 == .neg) = true
                    then Real.exp lam else 1) =
                  Real.exp (∑ e : M, if edgeCrosses z e.1 = true ∧ (y.toFun e.1 == .neg) = true
                    then lam else 0) := by
                rw [Real.exp_sum]
                refine prod_congr rfl fun e _ => by split_ifs <;> simp
              rw [hprod]
              congr 1
              rw [Finset.sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
          rw [hbij, ← Fintype.prod_sum (fun (e : M) (b : Bool) =>
            if edgeCrosses z e.1 = true ∧ b = true then Real.exp lam else 1)]
          have hfac (e : M) :
              (∑ b : Bool, if edgeCrosses z e.1 = true ∧ b = true then Real.exp lam else 1) =
                2 * Real.exp (if edgeCrosses z e.1 = true then μ_lam else 0) := by
            rw [Fintype.sum_bool]
            by_cases hcr : edgeCrosses z e.1 = true
            · simp only [hcr, true_and, Bool.false_eq_true, ↓reduceIte, hexp_μ]; ring
            · simp [hcr]; norm_num
          simp_rw [hfac, Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, hMc,
            ← Real.exp_sum]
          congr 2
          rw [Finset.sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
          congr 2
          refine Finset.card_bij (fun (e : M) _ => e.1)
            (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _,
              (mem_filter.mp he).2⟩, rfl⟩)
        rw [hfib, ← Finset.mul_sum, card_labeledMatching]
        push_cast
        rw [mul_inv, mul_comm ((2 : ℝ) ^ m)⁻¹, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
        have hmgf := expect_exp_count_matching_le hmn (edgeCrosses z) hμ_nonneg hq₀_pos
          (fun W hWc => by
          have hW2 : 2 ≤ W.card := by omega
          have h1 := card_crossing_edgesWithin_le z W hW2
          have hWge : (n : ℝ) / 2 ≤ (W.card : ℝ) - 1 := by
            have h1' : n - 2 * m + 1 ≤ W.card - 1 := by omega
            have h2' : n ≤ 2 * (n - 2 * m) := by omega
            have hW1 : ((W.card - 1 : ℕ) : ℝ) = (W.card : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ W.card), Nat.cast_one]
            have hR : (n : ℝ) / 2 ≤ ((W.card - 1 : ℕ) : ℝ) := by
              have : n ≤ 2 * (W.card - 1) := by omega
              have : (n : ℝ) ≤ 2 * ((W.card - 1 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            linarith
          have hinv_le : 1 / (2 * ((W.card : ℝ) - 1)) ≤ ε / 64 := by
            have hn_ge : 128 / ε ≤ (n : ℝ) := by
              have hceil : Nat.ceil (128 / ε) ≤ n :=
                le_trans (by omega : Nat.ceil (128 / ε) ≤ N_no) hn_no
              exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
            have hden : 128 / ε ≤ 2 * ((W.card : ℝ) - 1) := by linarith only [hWge, hn_ge]
            have hWsub_pos : (0 : ℝ) < (W.card : ℝ) - 1 := by linarith only [hWge, hn_pos]
            rw [div_le_iff₀ (by linarith only [hWsub_pos])]
            have h64 : (128 / ε) * (ε / 64) = 2 := by field_simp; ring
            nlinarith only [hden, h64, hε0]
          exact h1.trans (mul_le_mul_of_nonneg_right (by simp only [q₀]; linarith) (by positivity)))
        refine hmgf.trans (le_of_eq ?_)
        congr 2; rw [hexp_μ]; ring
      -- Product over `K` independent players
      have hK_mgf :
          ((Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ))⁻¹ *
            ∑ y : Fin K → LabeledMatching (Fin n) m,
              Real.exp (lam * (cutValue (dihpStream .neg y) z : ℝ)) ≤
            Real.exp ((K : ℝ) * (m : ℝ) * (q₀ * ((Real.exp lam - 1) / 2))) := by
        have hprod : ∑ y : Fin K → LabeledMatching (Fin n) m,
              Real.exp (lam * (cutValue (dihpStream .neg y) z : ℝ)) =
            (∑ y : LabeledMatching (Fin n) m,
              Real.exp (lam * (cutValue (matchingStream .neg y) z : ℝ))) ^ K := by
          have hterm (y : Fin K → LabeledMatching (Fin n) m) :
              Real.exp (lam * (cutValue (dihpStream .neg y) z : ℝ)) =
                ∏ i : Fin K, Real.exp (lam * (cutValue (matchingStream .neg (y i)) z : ℝ)) := by
            rw [cutValue_dihpStream, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
          simp_rw [hterm]
          rw [← Fintype.prod_sum (fun (_ : Fin K) (y : LabeledMatching (Fin n) m) =>
            Real.exp (lam * (cutValue (matchingStream .neg y) z : ℝ)))]
          simp [prod_const]
        rw [hprod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow, ← mul_pow]
        calc (((Fintype.card (LabeledMatching (Fin n) m) : ℝ))⁻¹ *
                ∑ y : LabeledMatching (Fin n) m,
                  Real.exp (lam * (cutValue (matchingStream .neg y) z : ℝ))) ^ K
            ≤ ((1 + q₀ * ((Real.exp lam - 1) / 2)) ^ m) ^ K :=
              pow_le_pow_left₀ (by positivity) hsingle_mgf K
          _ = (1 + q₀ * ((Real.exp lam - 1) / 2)) ^ (K * m) := by rw [← pow_mul, mul_comm m K]
          _ ≤ (Real.exp (q₀ * ((Real.exp lam - 1) / 2))) ^ (K * m) :=
              pow_le_pow_left₀ (by have := Real.one_le_exp hlam0.le; nlinarith)
                (by linarith [Real.add_one_le_exp (q₀ * ((Real.exp lam - 1) / 2))]) _
          _ = Real.exp ((K : ℝ) * (m : ℝ) * (q₀ * ((Real.exp lam - 1) / 2))) := by
              rw [← Real.exp_nat_mul]; push_cast; ring
      -- Markov's inequality at threshold `k₀ / (2 - ε)`
      let bad_z : Finset (Fin K → LabeledMatching (Fin n) m) :=
        univ.filter fun y => k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)
      have hset : {y : Fin K → LabeledMatching (Fin n) m |
            k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)} = (bad_z : Set _) := by
        ext y; simp [bad_z]
      rw [hset, distNo_eq, PMF.toOuterMeasure_apply_finset]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
      have hmarkov : (bad_z.card : ℝ) * (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
            Real.exp (lam * (k₀ / (2 - ε))) ≤
          Real.exp ((K : ℝ) * (m : ℝ) * (q₀ * ((Real.exp lam - 1) / 2))) := by
        calc (bad_z.card : ℝ) * (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
              Real.exp (lam * (k₀ / (2 - ε)))
            = (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
                ∑ _y ∈ bad_z, Real.exp (lam * (k₀ / (2 - ε))) := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
                ∑ y ∈ bad_z, Real.exp (lam * (cutValue (dihpStream .neg y) z : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (by positivity)
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hy).2.le hlam0.le)
          _ ≤ (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
                ∑ y : Fin K → LabeledMatching (Fin n) m,
                  Real.exp (lam * (cutValue (dihpStream .neg y) z : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad_z)
                  fun _ _ _ => (Real.exp_pos _).le) (by positivity)
          _ ≤ _ := hK_mgf
      -- Exponent arithmetic: `K m * q₀ (e^lam - 1)/2 - lam * k₀ / (2 - ε) ≤ -n`
      have hexp_diff :
          (K : ℝ) * (m : ℝ) * (q₀ * ((Real.exp lam - 1) / 2)) - lam * (k₀ / (2 - ε)) ≤
            -(n : ℝ) := by
        have helam : Real.exp lam - 1 ≤ lam + 2 * lam ^ 2 :=
          exp_sub_one_le_add_two_sq hlam_half
        have hq_lam : q₀ * ((Real.exp lam - 1) / 2) ≤ lam * (1 / 4 + 3 * ε / 64) := by
          have h1 : q₀ * ((Real.exp lam - 1) / 2) ≤ q₀ * ((lam + 2 * lam ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right helam (by norm_num)) hq₀_pos
          have h2 : q₀ * ((lam + 2 * lam ^ 2) / 2) = lam * (q₀ * (1 + 2 * lam) / 2) := by ring
          have h3 : q₀ * (1 + 2 * lam) / 2 ≤ 1 / 4 + 3 * ε / 64 := by
            simp only [q₀, lam]; nlinarith only [hε0, hε1]
          have h4 := mul_le_mul_of_nonneg_left h3 hlam0.le
          linarith only [h1, h2, h4]
        have hk0_lb : (1 / 4 + 7 * ε / 64) * ((K : ℝ) * (m : ℝ)) ≤ k₀ / (2 - ε) := by
          rw [le_div_iff₀ (by linarith only [hε1] : (0 : ℝ) < 2 - ε)]
          simp only [k₀]
          have hKm_pos : (0 : ℝ) < (K : ℝ) * (m : ℝ) := mul_pos hKpos hm_pos
          have hcoef : (1 / 4 + 7 * ε / 64) * (2 - ε) ≤ (1 - ε / 16) / 2 := by
            nlinarith only [hε0, hε1]
          have hmul := mul_le_mul_of_nonneg_right hcoef hKm_pos.le
          linarith only [hmul, show (1 - ε / 16) / 2 * ((K : ℝ) * (m : ℝ)) =
            (1 - ε / 16) * ((K : ℝ) * (m : ℝ) / 2) by ring,
            show (1 / 4 + 7 * ε / 64) * (2 - ε) * ((K : ℝ) * (m : ℝ)) =
            (1 / 4 + 7 * ε / 64) * ((K : ℝ) * (m : ℝ)) * (2 - ε) by ring]
        have hKm_lb : 256 * (n : ℝ) / ε ^ 2 ≤ (K : ℝ) * (m : ℝ) := by
          have h1 : (512 / (α * ε ^ 2)) * ((α / 2) * (n : ℝ)) ≤ (K : ℝ) * (m : ℝ) :=
            mul_le_mul hK hm_lb (by positivity) (by positivity)
          have h2 : (512 / (α * ε ^ 2)) * ((α / 2) * (n : ℝ)) = 256 * (n : ℝ) / ε ^ 2 := by
            field_simp; ring
          linarith only [h1, h2]
        have hgap : (K : ℝ) * (m : ℝ) * (lam * (ε / 16)) ≥ (n : ℝ) := by
          have h1 : (256 * (n : ℝ) / ε ^ 2) * (lam * (ε / 16)) = (n : ℝ) := by
            simp only [lam]; field_simp; ring
          have h2 := mul_le_mul_of_nonneg_right hKm_lb (by positivity : 0 ≤ lam * (ε / 16))
          linarith only [h1, h2]
        have hcomb1 : (K : ℝ) * (m : ℝ) * (q₀ * ((Real.exp lam - 1) / 2)) ≤
            (K : ℝ) * (m : ℝ) * (lam * (1 / 4 + 3 * ε / 64)) :=
          mul_le_mul_of_nonneg_left hq_lam (by positivity)
        have hcomb2 : lam * ((1 / 4 + 7 * ε / 64) * ((K : ℝ) * (m : ℝ))) ≤ lam * (k₀ / (2 - ε)) :=
          mul_le_mul_of_nonneg_left hk0_lb hlam0.le
        have hgap' : (K : ℝ) * (m : ℝ) * (lam * (1 / 4 + 3 * ε / 64)) -
            lam * ((1 / 4 + 7 * ε / 64) * ((K : ℝ) * (m : ℝ))) =
            -((K : ℝ) * (m : ℝ) * (lam * (ε / 16))) := by ring
        linarith only [hcomb1, hcomb2, hgap, hgap']
      have hdiv_exp : Real.exp ((K : ℝ) * (m : ℝ) * (q₀ * ((Real.exp lam - 1) / 2))) /
            Real.exp (lam * (k₀ / (2 - ε))) ≤ Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr hexp_diff
      exact ((le_div_iff₀ (Real.exp_pos _)).mpr hmarkov).trans hdiv_exp
    -- Union bound over all `2^n` cuts `z : Fin n → Bool`
    have hsub : {y : Fin K → LabeledMatching (Fin n) m |
          k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)} ⊆
        ⋃ z : Fin n → Bool,
          {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hy ⊢
      by_contra hall
      push Not at hall
      have hle : (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε) := by
        have hex : ∃ z : Fin n →
          Bool, cutValue (dihpStream .neg y) z = maxCut (dihpStream .neg y) := by
          rw [maxCut_eq]
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
            (fun z : Fin n → Bool => cutValue (dihpStream .neg y) z)
          exact ⟨z, hz.symm⟩
        obtain ⟨z, hz⟩ := hex
        rw [← hz]; exact hall z
      linarith
    have hunion_enn : (distNo n m K).toOuterMeasure
          {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)} ≤
        ∑ z : Fin n → Bool, (distNo n m K).toOuterMeasure
          {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)} := by
      calc (distNo n m K).toOuterMeasure {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)}
          ≤ (distNo n m K).toOuterMeasure
              (⋃ z : Fin n → Bool, {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)}) :=
            (distNo n m K).toOuterMeasure.mono hsub
        _ ≤ ∑' z : Fin n → Bool, (distNo n m K).toOuterMeasure
              {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)} :=
            MeasureTheory.measure_iUnion_le _
        _ = _ := tsum_fintype _
    have hunion_real : ((distNo n m K).toOuterMeasure
          {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)}).toReal ≤
        ∑ z : Fin n → Bool, ((distNo n m K).toOuterMeasure
          {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)}).toReal := by
      rw [← ENNReal.toReal_sum (fun z _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun z _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        hunion_enn
    calc ((distNo n m K).toOuterMeasure
            {y | k₀ / (2 - ε) < (maxCut (dihpStream .neg y) : ℝ)}).toReal
        ≤ ∑ z : Fin n → Bool, ((distNo n m K).toOuterMeasure
            {y | k₀ / (2 - ε) < (cutValue (dihpStream .neg y) z : ℝ)}).toReal := hunion_real
      _ ≤ ∑ _z : Fin n → Bool, Real.exp (-(n : ℝ)) := sum_le_sum fun z _ => hcut_fail z
      _ = (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
          simp [sum_const, Fintype.card_bool, Fintype.card_fin]
      _ = (2 / Real.exp 1) ^ n := by
          rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ := two_div_exp_pow_le_inv_sqrt hn16

private theorem sum_iid_var_le {ℳ : Type*} [Fintype ℳ] [Nonempty ℳ] {K : ℕ} (hK1 : 1 ≤ K)
    (c : ℳ → ℝ) (μ B : ℝ) (hzero_mean : ∑ M : ℳ, (c M - μ) = 0)
    (hvar_one : (Fintype.card ℳ : ℝ)⁻¹ * ∑ M : ℳ, (c M - μ) ^ 2 ≤ B) :
    ((Fintype.card (Fin K → ℳ) : ℝ))⁻¹ *
      ∑ M : Fin K → ℳ, (∑ i : Fin K, (c (M i) - μ)) ^ 2 ≤ (K : ℝ) * B := by
  classical
  have hM_pos : (0 : ℝ) < (Fintype.card ℳ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hexpand : ∑ M : Fin K → ℳ, (∑ i : Fin K, (c (M i) - μ)) ^ 2 =
      ∑ i : Fin K, ∑ j : Fin K, ∑ M : Fin K → ℳ, (c (M i) - μ) * (c (M j) - μ) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => Finset.sum_comm
  rw [hexpand]
  have hpair (i j : Fin K) :
      ∑ M : Fin K → ℳ, (c (M i) - μ) * (c (M j) - μ) =
        if j = i then (Fintype.card ℳ : ℝ) ^ (K - 1) * ∑ M : ℳ, (c M - μ) ^ 2 else 0 := by
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hprod : ∑ M : Fin K → ℳ, (c (M j) - μ) * (c (M j) - μ) =
          ∏ k : Fin K, ∑ M : ℳ, (if k = j then (c M - μ) ^ 2 else 1) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun M _ => ?_
        rw [Finset.prod_ite_eq' univ j (fun k => (c (M k) - μ) ^ 2)]
        simp [sq]
      rw [hprod, ← Finset.mul_prod_erase univ _ (mem_univ j)]
      simp only [↓reduceIte]
      have herase : ∏ k ∈ univ.erase j, ∑ _M : ℳ, (if k = j then (c _M - μ) ^ 2 else 1) =
          (Fintype.card ℳ : ℝ) ^ (K - 1) := by
        have h1 (k : Fin K) (hk : k ∈ univ.erase j) :
            (∑ _M : ℳ, if k = j then (c _M - μ) ^ 2 else (1 : ℝ)) = (Fintype.card ℳ : ℝ) := by
          simp [ne_of_mem_erase hk]
        rw [prod_congr rfl h1, prod_const, card_erase_of_mem (mem_univ j), card_univ,
          Fintype.card_fin]
      rw [herase, mul_comm]
    · simp only [hji, ↓reduceIte]
      have hprod : ∑ M : Fin K → ℳ, (c (M i) - μ) * (c (M j) - μ) =
          ∏ k : Fin K, ∑ M : ℳ,
            (if k = i then c M - μ else if k = j then c M - μ else 1) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun M _ => ?_
        rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
        simp only [↓reduceIte]
        have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
        rw [← Finset.mul_prod_erase (univ.erase i) _ hj_mem]
        simp only [hji, ↓reduceIte]
        have hrest : ∏ k ∈ (univ.erase i).erase j,
            (if k = i then c (M k) - μ else if k = j then c (M k) - μ else 1) = 1 :=
          Finset.prod_eq_one fun k hk => by
            have h1 : k ≠ j := ne_of_mem_erase hk
            have h2 : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
            simp [h1, h2]
        rw [hrest, mul_one]
      rw [hprod]
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hzero_mean])
  simp only [hpair, Finset.sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hpow_split : (Fintype.card ℳ : ℝ) ^ K =
      (Fintype.card ℳ : ℝ) * (Fintype.card ℳ : ℝ) ^ (K - 1) := by
    conv_lhs => rw [show K = 1 + (K - 1) by omega]
    rw [pow_add, pow_one]
  rw [hpow_split, mul_inv]
  have h1 : (Fintype.card ℳ : ℝ) ^ (K - 1) ≠ 0 := by positivity
  calc (Fintype.card ℳ : ℝ)⁻¹ * ((Fintype.card ℳ : ℝ) ^ (K - 1))⁻¹ *
        ((K : ℝ) * ((Fintype.card ℳ : ℝ) ^ (K - 1) * ∑ M : ℳ, (c M - μ) ^ 2))
      = (K : ℝ) * ((((Fintype.card ℳ : ℝ) ^ (K - 1))⁻¹ * (Fintype.card ℳ : ℝ) ^ (K - 1)) *
          ((Fintype.card ℳ : ℝ)⁻¹ * ∑ M : ℳ, (c M - μ) ^ 2)) := by ring
    _ = (K : ℝ) * ((Fintype.card ℳ : ℝ)⁻¹ * ∑ M : ℳ, (c M - μ) ^ 2) := by
        rw [inv_mul_cancel₀ h1, one_mul]
    _ ≤ (K : ℝ) * B := mul_le_mul_of_nonneg_left hvar_one (by positivity)

private theorem separating_yes_no_yes_bal {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 512 / (α * ε ^ 2) ≤ (K : ℝ))
    {n m : ℕ}
    (hn_yes : max 8 (max (Nat.ceil ((128 / ε) ^ 2) + 4)
      (Nat.ceil ((65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2) + Nat.ceil (4 / α) + 4)) ≤ n)
    (hm_lb : (α / 2) * (n : ℝ) ≤ (m : ℝ)) (hm_ub : (m : ℝ) ≤ α * (n : ℝ))
    [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}]
    (x : Fin n → Bool)
    (hx : |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
      ((univ.filter fun u : Fin n => x u = false).card : ℝ)| ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ)) :
    let k₀ : ℝ := (1 - ε / 16) * ((K : ℝ) * (m : ℝ) / 2)
    ((Cslib.Probability.PMF.uniformOfFintype
        (Fin K → {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m})).toOuterMeasure
      ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
        (mem_matchings.mp (M i).2).2) ⁻¹'
        {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤
      (2 * Real.sqrt (n : ℝ))⁻¹ := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK
  let N_yes : ℕ := max 8 (max (Nat.ceil ((128 / ε) ^ 2) + 4)
    (Nat.ceil ((65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2) + Nat.ceil (4 / α) + 4))
  intro k₀
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn_yes
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmn4 : 4 * m ≤ n := by
    have hR : 4 * (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hm_ub, hα1, hn_pos]
    exact_mod_cast hR
  have hmn : 2 * m ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  set ℳ := {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}
  have hM_card : Fintype.card ℳ = (matchings (Fin n) m).card := Fintype.card_coe _
  have hM_pos : (0 : ℝ) < (Fintype.card ℳ : ℝ) := by
    rw [hM_card]; exact Nat.cast_pos.mpr (card_matchings_pos hmn)
  exact show ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
      ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
        (mem_matchings.mp (M i).2).2) ⁻¹'
        {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤
      (2 * Real.sqrt (n : ℝ))⁻¹ by
      -- For `y i = labelByBipartition x (M i)`, every `.neg` edge crosses `x` and vice versa
      have hcut_eq (M : Fin K → ℳ) :
          (cutValue (dihpStream .neg (fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) x : ℝ) =
            ∑ i : Fin K, (((M i).1.filter fun e => edgeCrosses x e = true).card : ℝ) := by
        rw [cutValue_dihpStream, Nat.cast_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [cutValue_matchingStream]
        congr 2; ext e
        simp only [mem_filter, mem_univ, true_and]
        let y := labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
          (mem_matchings.mp (M i).2).2
        have hsy : supp y.toFun = (M i).1 := supp_labelByBipartition x _ _ _
        have haff : x ∈ affineSubspace y.toFun := mem_affineSubspace_labelByBipartition x _ _ _
        constructor
        · rintro ⟨hneg, hcr⟩
          exact ⟨hsy ▸ mem_supp.mpr (by rw [hneg]; decide), hcr⟩
        · rintro ⟨heM, hcr⟩
          refine ⟨?_, hcr⟩
          have hne0 : y.toFun e ≠ .zero := mem_supp.mp (hsy.symm ▸ heM)
          rcases e with ⟨s', hs'⟩
          induction s' using Sym2.ind with
          | _ u v =>
            rw [edgeCrosses_mk] at hcr
            have hc := (mem_affineSubspace.mp haff) ⟨s(u, v), hs'⟩ u v rfl
            cases hlbl : y.toFun ⟨s(u, v), hs'⟩
            · rfl
            · exact absurd hlbl hne0
            · have heq := hc.1 hlbl
              simp [heq] at hcr
      -- Apply `matching_crossing_mean_var` for `x`
      obtain ⟨hμ_eq, hvar_le⟩ := matching_crossing_mean_var hn8 hmn4 x
      let c (M : ℳ) : ℝ := ((M.1.filter fun e => edgeCrosses x e = true).card : ℝ)
      let μ : ℝ := ((matchings (Fin n) m).card : ℝ)⁻¹ *
        ∑ M ∈ matchings (Fin n) m, ((M.filter fun e => edgeCrosses x e = true).card : ℝ)
      have hμ_ge : (1 - ε / 32) * ((m : ℝ) / 2) ≤ μ := by
        dsimp only [μ]
        rw [hμ_eq]
        let a : ℕ := (univ.filter fun u : Fin n => x u = false).card
        let b : ℕ := (univ.filter fun u : Fin n => x u = true).card
        have hab_sum : (a : ℝ) + (b : ℝ) = (n : ℝ) := by
          have hu : (univ.filter fun u : Fin n => x u = false) ∪
              (univ.filter fun u : Fin n => x u = true) = univ := by
            ext u; simp only [mem_union, mem_filter]; cases x u <;> simp
          have hd : Disjoint (univ.filter fun u : Fin n => x u = false)
              (univ.filter fun u : Fin n => x u = true) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            have a' := (mem_filter.mp h1).2; have b' := (mem_filter.mp h2).2
            rw [a'] at b'; cases b'
          have h1 := card_union_of_disjoint hd
          rw [hu, card_univ, Fintype.card_fin] at h1
          exact_mod_cast h1.symm
        have hdiff_sq : ((a : ℝ) - (b : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
          have h1 : |(a : ℝ) - (b : ℝ)| ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
            rw [abs_sub_comm]; exact hx
          have h2 : |(a : ℝ) - (b : ℝ)| ^ 2 ≤ (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2,
            ← Real.rpow_mul hn_pos.le] at h2
          norm_num at h2; exact h2
        have hab_lb : (n : ℝ) ^ 2 / 4 - (n : ℝ) ^ (3 / 2 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
          nlinarith [show 4 * ((a : ℝ) * (b : ℝ)) =
            ((a : ℝ) + (b : ℝ)) ^ 2 - ((a : ℝ) - (b : ℝ)) ^ 2 by ring]
        have hpsi1 : psi n m 1 = (m : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by simp [psi_succ, psi_zero]
        have hch_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          have h2c : 2 * n.choose 2 = n * (n - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
          have hr : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            have h1 : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast h2c
            rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
          nlinarith
        have hc_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hn_sqrt : 128 / ε ≤ Real.sqrt (n : ℝ) := by
          have hceil : Nat.ceil ((128 / ε) ^ 2) ≤ n :=
            le_trans (le_trans (by omega) (le_max_left _ _)) (le_trans (le_max_right _ _) hn_yes)
          have h1 : (128 / ε) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
        have hratio : (1 - ε / 32) / 2 ≤
          ((n : ℝ) ^ 2 / 4 - (n : ℝ) ^ (3 / 2 : ℝ)) / ((n : ℝ) ^ 2 / 2) := by
          rw [le_div_iff₀ (by positivity)]
          rw [h32]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have h4 : 4 * Real.sqrt (n : ℝ) ≤ (ε / 32) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hn_sqrt (Real.sqrt_nonneg (n : ℝ))
            have h5 : (128 / ε) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by linarith
            have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ε / 32)
            have h6 : (ε / 32) * ((128 / ε) * Real.sqrt (n : ℝ)) = 4 * Real.sqrt (n : ℝ) := by
              field_simp; ring
            linarith
          nlinarith
        rw [hpsi1]
        have hmul_div : (a : ℝ) * (b : ℝ) * ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ)) =
            (m : ℝ) * (((a : ℝ) * (b : ℝ)) / ((n.choose 2 : ℕ) : ℝ)) := by ring
        rw [hmul_div]
        have hstep1 : ((n : ℝ) ^ 2 / 4 - (n : ℝ) ^ (3 / 2 : ℝ)) / ((n : ℝ) ^ 2 / 2) ≤
            ((a : ℝ) * (b : ℝ)) / ((n.choose 2 : ℕ) : ℝ) := by
          have hnum0 : 0 ≤ (n : ℝ) ^ 2 / 4 - (n : ℝ) ^ (3 / 2 : ℝ) := by
            rw [h32]
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            have h4 : (4 : ℝ) ≤ 128 / ε := by rw [le_div_iff₀ hε0]; linarith only [hε1]
            have : 4 ≤ Real.sqrt (n : ℝ) := by linarith [h4]
            nlinarith only [hsq, this]
          exact div_le_div₀ (by positivity) hab_lb hc_pos hch_le
        have hstep2 := hratio.trans hstep1
        have hstep3 := mul_le_mul_of_nonneg_left hstep2 hm_pos.le
        linarith only [hstep3, show (1 - ε / 32) * ((m : ℝ) / 2) =
          (m : ℝ) * ((1 - ε / 32) / 2) by ring]
      -- Variance of independent sum `∑ i : Fin K, (c (M i) - μ)` equals `K * Var(c)`
      have hvar_sum :
          ((Fintype.card (Fin K → ℳ) : ℝ))⁻¹ *
            ∑ M : Fin K → ℳ, (∑ i : Fin K, (c (M i) - μ)) ^ 2 ≤ (K : ℝ) * ((m : ℝ) + 1) := by
        have hzero_mean : ∑ M : ℳ, (c M - μ) = 0 := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hM_card]
          have hsum_c : ∑ M : ℳ, c M = ∑ M ∈ matchings (Fin n) m,
              ((M.filter fun e => edgeCrosses x e = true).card : ℝ) :=
            Finset.sum_coe_sort (matchings (Fin n) m)
              (fun M => ((M.filter fun e => edgeCrosses x e = true).card : ℝ))
          rw [hsum_c]
          simp only [μ]
          rw [mul_inv_cancel_left₀ (by rw [← hM_card]; exact hM_pos.ne'), sub_self]
        have hvar_one : (Fintype.card ℳ : ℝ)⁻¹ * ∑ M : ℳ, (c M - μ) ^ 2 ≤ (m : ℝ) + 1 := by
          rw [hM_card]
          have hsum_sq : ∑ M : ℳ, (c M - μ) ^ 2 =
              ∑ M ∈ matchings (Fin n) m,
                (((M.filter fun e => edgeCrosses x e = true).card : ℝ) - μ) ^ 2 :=
            Finset.sum_coe_sort (matchings (Fin n) m)
              (fun M => (((M.filter fun e => edgeCrosses x e = true).card : ℝ) - μ) ^ 2)
          rw [hsum_sq]; exact hvar_le
        have hK1 : 1 ≤ K := by
          have : (1 : ℝ) ≤ (K : ℝ) := by
            have : (1 : ℝ) ≤ 512 / (α * ε ^ 2) := by
              rw [one_le_div (by positivity)]; nlinarith only [hα0, hα1, hε0, hε1]
            linarith only [this, hK]
          exact_mod_cast this
        exact sum_iid_var_le hK1 c μ ((m : ℝ) + 1) hzero_mean hvar_one
      -- Apply Chebyshev at deviation `Δ = (ε / 64) * K * m`
      let bad_M : Finset (Fin K → ℳ) := univ.filter fun M =>
        (maxCut (dihpStream .neg (fun i => labelByBipartition x (M i).1
          (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) : ℝ) < k₀
      have hset : ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
            (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
            {y | (maxCut (dihpStream .neg y) : ℝ) < k₀}) = (bad_M : Set _) := by
        ext M; simp [bad_M]
      rw [hset, PMF.toOuterMeasure_apply_finset]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
      let Δ : ℝ := (ε / 64) * ((K : ℝ) * (m : ℝ))
      have hΔ_pos : 0 < Δ := by positivity
      have hdev (M : Fin K → ℳ) (hM : M ∈ bad_M) : Δ ^ 2 ≤ (∑ i : Fin K, (c (M i) - μ)) ^ 2 := by
        have hlt : (maxCut (dihpStream .neg (fun i => labelByBipartition x (M i).1
            (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) : ℝ) < k₀ :=
          (mem_filter.mp hM).2
        have hcut_le : (cutValue (dihpStream .neg (fun i => labelByBipartition x (M i).1
            (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) x : ℝ) ≤
            (maxCut (dihpStream .neg (fun i => labelByBipartition x (M i).1
            (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) : ℝ) :=
          Nat.cast_le.mpr (cutValue_le_maxCut _ x)
        have hsum_lt : ∑ i : Fin K, c (M i) < k₀ := by
          have := hcut_eq M; linarith
        have hKμ : k₀ + Δ ≤ (K : ℝ) * μ := by
          have h1 := mul_le_mul_of_nonneg_left hμ_ge hKpos.le
          simp only [k₀, Δ]; linarith
        have hsub : ∑ i : Fin K, (c (M i) - μ) = (∑ i : Fin K, c (M i)) - (K : ℝ) * μ := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith only [hsub, hsum_lt, hKμ, hΔ_pos]
      have hcheb : Δ ^ 2 * ((bad_M.card : ℝ) * (Fintype.card (Fin K → ℳ) : ℝ)⁻¹) ≤
          (K : ℝ) * ((m : ℝ) + 1) := by
        calc Δ ^ 2 * ((bad_M.card : ℝ) * (Fintype.card (Fin K → ℳ) : ℝ)⁻¹)
            = (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ * ∑ _M ∈ bad_M, Δ ^ 2 := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
                ∑ M ∈ bad_M, (∑ i : Fin K, (c (M i) - μ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum hdev) (by positivity)
          _ ≤ (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
                ∑ M : Fin K → ℳ, (∑ i : Fin K, (c (M i) - μ)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad_M) fun _ _ _ => sq_nonneg _)
                (by positivity)
          _ ≤ (K : ℝ) * ((m : ℝ) + 1) := hvar_sum
      -- Bound `(K * (m + 1)) / Δ^2 ≤ (2 √n)⁻¹`
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have hceil : Nat.ceil (4 / α) ≤ n := by
          have : Nat.ceil (4 / α) ≤ N_yes := by
            refine le_trans ?_ (le_max_right 8 _)
            exact le_trans (by omega) (le_max_right _ _)
          exact this.trans hn_yes
        have h1 : 4 / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have h2 : (α / 2) * (4 / α) = 2 := by field_simp; ring
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / 2)
        linarith only [h2, h3, hm_lb]
      have hsqrt_lb : 65536 / (α * ε ^ 2 * (K : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        have hceil : Nat.ceil ((65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2) ≤ n := by
          have : Nat.ceil ((65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2) ≤ N_yes := by
            refine le_trans ?_ (le_max_right 8 _)
            exact le_trans (by omega) (le_max_right _ _)
          exact this.trans hn_yes
        have h1 : (65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hratio : (K : ℝ) * ((m : ℝ) + 1) / Δ ^ 2 ≤ (2 * Real.sqrt (n : ℝ))⁻¹ := by
        have h1 : (K : ℝ) * ((m : ℝ) + 1) ≤ 2 * (K : ℝ) * (m : ℝ) := by
          nlinarith only [hm1, hKpos]
        have h2 : 2 * (K : ℝ) * (m : ℝ) / Δ ^ 2 = 8192 / (ε ^ 2 * (K : ℝ) * (m : ℝ)) := by
          simp only [Δ]; field_simp; ring
        have h3 : 8192 / (ε ^ 2 * (K : ℝ) * (m : ℝ)) ≤ 16384 / (α * ε ^ 2 * (K : ℝ) * (n : ℝ)) := by
          have hden : α * ε ^ 2 * (K : ℝ) * (n : ℝ) / 2 ≤ ε ^ 2 * (K : ℝ) * (m : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hm_lb (by positivity : 0 ≤ ε ^ 2 * (K : ℝ))
            linarith only [hmul, show ε ^ 2 * (K : ℝ) * (α / 2 * (n : ℝ)) =
              α * ε ^ 2 * (K : ℝ) * (n : ℝ) / 2 by ring]
          calc 8192 / (ε ^ 2 * (K : ℝ) * (m : ℝ))
              ≤ 8192 / (α * ε ^ 2 * (K : ℝ) * (n : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
            _ = 16384 / (α * ε ^ 2 * (K : ℝ) * (n : ℝ)) := by ring
        have h4 : 16384 / (α * ε ^ 2 * (K : ℝ) * (n : ℝ)) ≤ (2 * Real.sqrt (n : ℝ))⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have hmul := mul_le_mul_of_nonneg_right hsqrt_lb (Real.sqrt_nonneg (n : ℝ))
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ α * ε ^ 2 * (K : ℝ))
          have hsimp : α * ε ^ 2 * (K : ℝ) * (65536 / (α * ε ^ 2 * (K : ℝ)) * Real.sqrt (n : ℝ)) =
              65536 * Real.sqrt (n : ℝ) := by field_simp
          have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have h65 : 65536 * Real.sqrt (n : ℝ) ≤ α * ε ^ 2 * (K : ℝ) * (n : ℝ) := by
            rw [← hsimp]; exact hmul2.trans_eq (by rw [hsq])
          nlinarith only [h65, hs_pos]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (by rw [h2]; exact h3.trans h4)
      exact ((le_div_iff₀' (pow_pos hΔ_pos 2)).mpr hcheb).trans hratio

private theorem separating_yes_no_yes {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 512 / (α * ε ^ 2) ≤ (K : ℝ))
    {n m : ℕ}
    (hn_yes : max 8 (max (Nat.ceil ((128 / ε) ^ 2) + 4)
      (Nat.ceil ((65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2) + Nat.ceil (4 / α) + 4)) ≤ n)
    (hm_lb : (α / 2) * (n : ℝ) ≤ (m : ℝ)) (hm_ub : (m : ℝ) ≤ α * (n : ℝ))
    [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}] :
    let k₀ : ℝ := (1 - ε / 16) * ((K : ℝ) * (m : ℝ) / 2)
    1 - (Real.sqrt (n : ℝ))⁻¹ ≤
      ((distYes n m K).toOuterMeasure
        {y | k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)}).toReal := by
  classical
  intro k₀
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn_yes
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact show 1 - (Real.sqrt (n : ℝ))⁻¹ ≤
      ((distYes n m K).toOuterMeasure
        {y | k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)}).toReal by
    suffices hfail : ((distYes n m K).toOuterMeasure
        {y | (maxCut (dihpStream .neg y) : ℝ) < k₀}).toReal ≤ (Real.sqrt (n : ℝ))⁻¹ by
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (distYes n m K)
        {y | k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)}
      have hceq : ({y : Fin K → LabeledMatching (Fin n) m |
            k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)}ᶜ) =
          {y | (maxCut (dihpStream .neg y) : ℝ) < k₀} := by ext y; simp [not_le]
      rw [hceq] at hcomp; linarith
    set ℳ := {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}
    rw [distYes_eq, PMF.toOuterMeasure_bind_apply]
    simp only [tsum_fintype, PMF.toOuterMeasure_map_apply]
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    let isBal (x : Fin n → Bool) : Prop :=
      |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
        ((univ.filter fun u : Fin n => x u = false).card : ℝ)| ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ)
    have hbal_fail (x : Fin n → Bool) (hx : isBal x) :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
          ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
            (mem_matchings.mp (M i).2).2) ⁻¹'
            {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤
          (2 * Real.sqrt (n : ℝ))⁻¹ :=
      separating_yes_no_yes_bal hα0 hα1 hε0 hε1 hK hn_yes hm_lb hm_ub x hx
    -- Combine balanced and unbalanced `x`
    have hsplit_x :
        ∑ x : Fin n → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x *
            (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
            {x | ¬isBal x}).toReal + (2 * Real.sqrt (n : ℝ))⁻¹ := by
      have hterm (x : Fin n → Bool) :
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x *
            (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤
            (if ¬isBal x then ((Cslib.Probability.PMF.uniformOfFintype (Fin n →
              Bool)) x).toReal else 0) +
            ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
              (2 * Real.sqrt (n : ℝ))⁻¹ := by
        rw [ENNReal.toReal_mul]
        by_cases hx : isBal x
        · simp only [hx, not_true_eq_false, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hbal_fail x hx) ENNReal.toReal_nonneg
        · simp only [hx, not_false_eq_true, ↓reduceIte]
          have hle1 : ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
          have h1 : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
              ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
                ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                  (mem_matchings.mp (M i).2).2) ⁻¹'
                  {y | (maxCut (dihpStream .neg y) : ℝ) < k₀})).toReal ≤
              ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
          linarith [show 0 ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
            (2 * Real.sqrt (n : ℝ))⁻¹ by positivity]
      calc ∑ x : Fin n → Bool, _
          ≤ ∑ x : Fin n → Bool,
              ((if ¬isBal x then ((Cslib.Probability.PMF.uniformOfFintype (Fin n →
                Bool)) x).toReal else 0) +
                ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
                  (2 * Real.sqrt (n : ℝ))⁻¹) := sum_le_sum fun x _ => hterm x
        _ = ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
              {x | ¬isBal x}).toReal + (2 * Real.sqrt (n : ℝ))⁻¹ := by
            have hunbal_eq : (∑ x : Fin n → Bool, if ¬isBal x then
                  ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal else 0) =
                ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
                  {x | ¬isBal x}).toReal := by
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              refine sum_congr rfl fun a _ => by simp
            rw [sum_add_distrib, ← Finset.sum_mul, hunbal_eq]
            have hsum1 : ∑ x : Fin n → Bool,
                ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal = 1 := by
              have h := Cslib.Probability.PMF.toOuterMeasure_apply_toReal
                (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) Set.univ
              have h1 : (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
                  Set.univ = 1 := by
                rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
              rw [h1, ENNReal.toReal_one] at h
              simp only [Set.mem_univ, ↓reduceIte] at h
              exact h.symm
            rw [hsum1, one_mul]
    have hunbal : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
        {x | ¬isBal x}).toReal ≤ (4 * Real.sqrt (n : ℝ))⁻¹ := by
      have hset : {x : Fin n → Bool | ¬isBal x} =
          {x | 2 * (n : ℝ) ^ (3 / 4 : ℝ) <
            |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
              ((univ.filter fun u : Fin n => x u = false).card : ℝ)|} := by
        ext x; simp [isBal]
      rw [hset]; exact prob_unbalanced_bipartition_le (by omega)
    have hsum_inv : (4 * Real.sqrt (n : ℝ))⁻¹ + (2 * Real.sqrt (n : ℝ))⁻¹ ≤
      (Real.sqrt (n : ℝ))⁻¹ := by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      field_simp; linarith
    linarith

/-- **Lemma A.1 (Repaired, `y_{uv} = -1`)** (`main.tex:86,89-91`, `lem:separatingYesNo`):
for `α ∈ (0, 1/4)`, `ε ∈ (0, 1)`, and `K ≥ 512 / (α ε²)`, there exists `N₀` such that for all
`n ≥ N₀` and `m` with `(α/2) n ≤ m ≤ α n`, taking `k₀ = (1 - ε / 16) * (K * m / 2)`:
1. `Pr_{y ~ distNo}[maxCut (dihpStream .neg y) ≤ k₀ / (2 - ε)] ≥ 1 - 1 / √n`, and
2. `Pr_{y ~ distYes}[k₀ ≤ maxCut (dihpStream .neg y)] ≥ 1 - 1 / √n`. -/
theorem separating_yes_no {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℕ} (hK : 512 / (α * ε ^ 2) ≤ (K : ℝ)) :
    ∃ N₀ : ℕ, ∀ (n m : ℕ), N₀ ≤ n →
      (α / 2) * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ α * (n : ℝ) →
      ∀ [Nonempty (LabeledMatching (Fin n) m)]
        [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}],
        let k₀ : ℝ := (1 - ε / 16) * ((K : ℝ) * (m : ℝ) / 2)
        1 - (Real.sqrt (n : ℝ))⁻¹ ≤
          ((distNo n m K).toOuterMeasure
            {y | (maxCut (dihpStream .neg y) : ℝ) ≤ k₀ / (2 - ε)}).toReal ∧
        1 - (Real.sqrt (n : ℝ))⁻¹ ≤
          ((distYes n m K).toOuterMeasure
            {y | k₀ ≤ (maxCut (dihpStream .neg y) : ℝ)}).toReal := by
  let N_no : ℕ := max 16 (Nat.ceil (128 / ε) + 4)
  let N_yes : ℕ := max 8 (max (Nat.ceil ((128 / ε) ^ 2) + 4)
    (Nat.ceil ((65536 / (α * ε ^ 2 * (K : ℝ))) ^ 2) + Nat.ceil (4 / α) + 4))
  exact ⟨max N_no N_yes, fun n m hn hm_lb hm_ub _ _ =>
    ⟨separating_yes_no_no hα0 hα1 hε0 hε1 hK (le_trans (le_max_left _ _) hn) hm_lb hm_ub,
     separating_yes_no_yes hα0 hα1 hε0 hε1 hK (le_trans (le_max_right _ _) hn) hm_lb hm_ub⟩⟩


end SeparatingYesNo

end Papers.arxiv_2503_23404
