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
# Counterexample for Edge-Label Convention (`main.tex:86`)

Under the paper's label convention `y_{uv} = (-1)^{x_u + x_v}` (`introduction.tex:127-129,144`),
keeping edges with `y_{uv} = +1` (as written at `main.tex:86`) retains only monochromatic edges in
the YES case. This module proves `separating_yes_no_pos_label_counterexample`, showing that no
threshold `k₀` achieves a `(2 - ε)`-factor separation between `distNo` and `distYes` for
`dihpStream .pos` when `n` is sufficiently large.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

section SeparatingYesNoCounterexample

private theorem pos_label_no_lower_bound {n m : ℕ} (hn : 10 ^ 16 ≤ n)
    (hm_lb : ((10 : ℝ) ^ (-(7 : ℤ)) / 2) * (n : ℝ) ≤ (m : ℝ))
    (hm_ub : (m : ℝ) ≤ (10 : ℝ) ^ (-(7 : ℤ)) * (n : ℝ))
    [Nonempty (LabeledMatching (Fin n) m)] :
    let α : ℝ := 10 ^ (-(7 : ℤ))
    let ε : ℝ := 1 / 4
    let K : ℕ := Nat.ceil (512 / (α * ε ^ 2))
    (1 / 2 : ℝ) < ((distNo n m K).toOuterMeasure
      {y | (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ (maxCut (dihpStream .pos y) : ℝ)}).toReal := by
  classical
  intro α ε K
  have hα0 : 0 < α := by positivity
  have hε0 : 0 < ε := by positivity
  have hK_ge : 512 / (α * ε ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_R : (10 ^ 16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmn : 2 * m ≤ n := by
    have : (m : ℝ) ≤ 10 ^ (-(7 : ℤ)) * (n : ℝ) := hm_ub
    have : 2 * (m : ℝ) ≤ (n : ℝ) := by norm_num at this; linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  exact show (1 / 2 : ℝ) < ((distNo n m K).toOuterMeasure
      {y | (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ (maxCut (dihpStream .pos y) : ℝ)}).toReal by
    -- By `length_le_two_mul_maxCut`, `0.48 K m ≤ length` implies `0.24 K m ≤ maxCut`
    suffices hfail : ((distNo n m K).toOuterMeasure
        {y | ((dihpStream .pos y).length : ℝ) < (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))}).toReal <
        1 / 2 by
      have hsub : {y : Fin K → LabeledMatching (Fin n) m |
            (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ ((dihpStream .pos y).length : ℝ)} ⊆
          {y | (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ (maxCut (dihpStream .pos y) : ℝ)} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        have h2 : ((dihpStream .pos y).length : ℝ) ≤ 2 * (maxCut (dihpStream .pos y) : ℝ) := by
          exact_mod_cast length_le_two_mul_maxCut (dihpStream .pos y)
        linarith
      have hmono : ((distNo n m K).toOuterMeasure
            {y : Fin K → LabeledMatching (Fin n) m |
              (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ ((dihpStream .pos y).length : ℝ)}).toReal ≤
          ((distNo n m K).toOuterMeasure
            {y | (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ (maxCut (dihpStream .pos y) : ℝ)}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((distNo n m K).toOuterMeasure.mono hsub)
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (distNo n m K)
        {y | (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ ((dihpStream .pos y).length : ℝ)}
      have hceq : ({y : Fin K → LabeledMatching (Fin n) m |
            (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ ((dihpStream .pos y).length : ℝ)}ᶜ) =
          {y | ((dihpStream .pos y).length : ℝ) < (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))} := by
        ext y; simp [not_le]
      rw [hceq] at hcomp; linarith
    -- Under `distNo`, `(dihpStream .pos y).length` is `Binomial(K * m, 1/2)`: Chebyshev gives `<
    -- 1/2`
    have hvar :
        ((Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ))⁻¹ *
          ∑ y : Fin K → LabeledMatching (Fin n) m,
            (((dihpStream .pos y).length : ℝ) - (K : ℝ) * (m : ℝ) / 2) ^ 2 =
          (K : ℝ) * (m : ℝ) / 4 := by
      -- For a single `y : LabeledMatching (Fin n) m`, `L(y) = (matchingStream .pos y).length`
      -- has mean `m / 2` and variance `m / 4` (independent uniform signs on the `m` support edges)
      let L (y : LabeledMatching (Fin n) m) : ℝ := ((matchingStream .pos y).length : ℝ)
      have h1_mean_var :
          (∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) = 0) ∧
          ((Fintype.card (LabeledMatching (Fin n) m) : ℝ))⁻¹ *
            ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2 = (m : ℝ) / 4 := by
        have hfib (g : ℝ → ℝ) :
            ∑ y : LabeledMatching (Fin n) m, g (L y - (m : ℝ) / 2) =
              ∑ M ∈ matchings (Fin n) m,
                ∑ σ : M → Bool, g (((univ.filter fun e : M => σ e =
                  false).card : ℝ) - (m : ℝ) / 2) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun y : LabeledMatching (Fin n) m => supp y.toFun)
            (t := matchings (Fin n) m)
            (fun y _ => mem_matchings.mpr ⟨y.isMatching_supp, y.card_supp⟩)]
          refine sum_congr rfl fun M hM => ?_
          rcases mem_matchings.mp hM with ⟨hMm, hMc⟩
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
            · have hz1 : y₁.toFun e = .zero := by by_contra h; exact he (hs1 ▸ mem_supp.mpr h)
              have hz2 : y₂.toFun e = .zero := by by_contra h; exact he (hs2 ▸ mem_supp.mpr h)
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
            congr 2; simp only [L, length_matchingStream_eq]; congr 1
            refine (Finset.card_bij (fun (e : M) _ => e.1) ?_ ?_ ?_).symm
            · intro e he
              have hnot : y.toFun e.1 ≠ .neg := by
                have := (mem_filter.mp he).2; simpa using this
              have hne0 : y.toFun e.1 ≠ .zero := mem_supp.mp (hsy.symm ▸ e.2)
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              cases hlbl : y.toFun e.1 <;> simp_all
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              have hpos := (mem_filter.mp he).2
              have heM : e ∈ M := hsy ▸ mem_supp.mpr (by rw [hpos]; decide)
              exact ⟨⟨e, heM⟩, mem_filter.mpr ⟨mem_univ _, by simp [hpos]⟩, rfl⟩
        have hbool_moments (M : Finset (Edge (Fin n))) (hMc : M.card = m) :
            (∑ σ : M → Bool, (((univ.filter fun e : M => σ e = false).card : ℝ) - (m : ℝ) / 2) =
              0) ∧
            (∑ σ : M → Bool, (((univ.filter fun e : M => σ e = false).card : ℝ) - (m : ℝ) / 2) ^ 2 =
              (2 : ℝ) ^ m * ((m : ℝ) / 4)) := by
          let sgn (b : Bool) : ℝ := if b = false then 1 / 2 else -(1 / 2)
          have hrew (σ : M → Bool) :
              ((univ.filter fun e : M => σ e = false).card : ℝ) - (m : ℝ) / 2 =
                ∑ e : M, sgn (σ e) := by
            have h1 (e : M) : sgn (σ e) = (if σ e = false then (1 : ℝ) else 0) - 1 / 2 := by
              cases σ e <;> norm_num [sgn]
            simp_rw [h1, sum_sub_distrib, Finset.sum_boole, sum_const, card_univ, Fintype.card_coe,
              hMc, nsmul_eq_mul]; ring
          simp_rw [hrew]
          constructor
          · rw [Finset.sum_comm]
            refine sum_eq_zero fun e _ => ?_
            let flip : (M → Bool) → (M → Bool) := fun σ => Function.update σ e !(σ e)
            have hinv (σ : M → Bool) : flip (flip σ) = σ := by
              funext f; by_cases hf : f = e
              · subst hf; simp [flip]
              · simp [flip, Function.update_of_ne hf]
            have heq : ∑ σ : M → Bool, sgn (flip σ e) = ∑ σ : M → Bool, sgn (σ e) :=
              Fintype.sum_equiv (Equiv.ofBijective flip
                ⟨fun a b h => by have := congrArg flip h; rwa [hinv, hinv] at this,
                  fun b => ⟨flip b, hinv b⟩⟩) _ _ fun _ => rfl
            have hneg (σ : M → Bool) : sgn (flip σ e) = -sgn (σ e) := by
              simp only [flip, Function.update_self]; cases σ e <;> norm_num [sgn]
            simp_rw [hneg, Finset.sum_neg_distrib] at heq; linarith
          · simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hinner (e : M) :
                ∑ σ : M → Bool, ∑ f : M, sgn (σ e) * sgn (σ f) = (2 : ℝ) ^ m / 4 := by
              rw [Finset.sum_comm]
              have hpair (f : M) : ∑ σ : M → Bool, sgn (σ e) * sgn (σ f) =
                  if f = e then (2 : ℝ) ^ m / 4 else 0 := by
                by_cases hfe : f = e
                · subst hfe; simp only [↓reduceIte]
                  have hsq (σ : M → Bool) : sgn (σ f) * sgn (σ f) = 1 / 4 := by
                    cases σ f <;> norm_num [sgn]
                  simp [hsq, sum_const, Fintype.card_bool, hMc]
                  ring
                · simp only [hfe, ↓reduceIte]
                  let flip : (M → Bool) → (M → Bool) := fun σ => Function.update σ f !(σ f)
                  have hinv (σ : M → Bool) : flip (flip σ) = σ := by
                    funext g; by_cases hg : g = f
                    · subst hg; simp [flip]
                    · simp [flip, Function.update_of_ne hg]
                  have hneg (σ : M →
                    Bool) : sgn (flip σ e) * sgn (flip σ f) = -(sgn (σ e) * sgn (σ f)) := by
                    simp only [flip, Function.update_self, Function.update_of_ne (Ne.symm hfe)]
                    cases σ e <;> cases σ f <;> norm_num [sgn]
                  have heq : ∑ σ : M → Bool, sgn (flip σ e) * sgn (flip σ f) =
                      ∑ σ : M → Bool, sgn (σ e) * sgn (σ f) :=
                    Fintype.sum_equiv (Equiv.ofBijective flip
                      ⟨fun a b h => by have := congrArg flip h; rwa [hinv, hinv] at this,
                        fun b => ⟨flip b, hinv b⟩⟩) _ _ fun _ => rfl
                  simp_rw [hneg, Finset.sum_neg_distrib] at heq; linarith
              simp only [hpair, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
            simp_rw [hinner, sum_const, card_univ, Fintype.card_coe, hMc, nsmul_eq_mul]; ring
        constructor
        · have h1 := hfib id
          dsimp only [id] at h1
          rw [h1]
          exact sum_eq_zero fun M hM => (hbool_moments M (mem_matchings.mp hM).2).1
        · rw [hfib (fun t => t ^ 2)]
          have hsum : ∑ M ∈ matchings (Fin n) m,
                ∑ σ : M → Bool, (((univ.filter fun e : M => σ e =
                  false).card : ℝ) - (m : ℝ) / 2) ^ 2 =
              ((matchings (Fin n) m).card : ℝ) * ((2 : ℝ) ^ m * ((m : ℝ) / 4)) := by
            rw [sum_congr rfl fun M hM => (hbool_moments M (mem_matchings.mp hM).2).2,
              sum_const, nsmul_eq_mul]
          rw [hsum, card_labeledMatching]; push_cast
          have hne : ((matchings (Fin n) m).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (card_matchings_pos hmn).ne'
          field_simp
      -- Combine across `K` independent players
      have hlen_sum (y : Fin K → LabeledMatching (Fin n) m) :
          ((dihpStream .pos y).length : ℝ) - (K : ℝ) * (m : ℝ) / 2 =
            ∑ i : Fin K, (L (y i) - (m : ℝ) / 2) := by
        rw [length_dihpStream_eq, Nat.cast_sum, sum_sub_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      have hK1 : 1 ≤ K := by
        have : (1 : ℝ) ≤ (K : ℝ) := by
          have : (1 : ℝ) ≤ 512 / (α * ε ^ 2) := by rw [one_le_div (by positivity)]; norm_num [α, ε]
          linarith
        exact_mod_cast this
      have hinner (i : Fin K) :
          ∑ y : Fin K → LabeledMatching (Fin n) m,
            ∑ j : Fin K, (L (y i) - (m : ℝ) / 2) * (L (y j) - (m : ℝ) / 2) =
            (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) *
              ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2 := by
        rw [Finset.sum_comm]
        have hpair (j : Fin K) :
            ∑ y : Fin K → LabeledMatching (Fin n) m,
              (L (y i) - (m : ℝ) / 2) * (L (y j) - (m : ℝ) / 2) =
            if j = i then (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) *
              ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2 else 0 := by
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            have hprod : ∑ y : Fin K → LabeledMatching (Fin n) m,
                  (L (y j) - (m : ℝ) / 2) * (L (y j) - (m : ℝ) / 2) =
                ∏ k : Fin K, ∑ y : LabeledMatching (Fin n) m,
                  if k = j then (L y - (m : ℝ) / 2) ^ 2 else 1 := by
              rw [Fintype.prod_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [Finset.prod_ite_eq' univ j (fun k => (L (y k) - (m : ℝ) / 2) ^ 2)]; simp [sq]
            rw [hprod, ← Finset.mul_prod_erase univ _ (mem_univ j)]
            simp only [↓reduceIte]
            have herase : ∏ k ∈ univ.erase j, ∑ _y : LabeledMatching (Fin n) m,
                (if k = j then (L _y - (m : ℝ) / 2) ^ 2 else (1 : ℝ)) =
                (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) := by
              have h1 (k : Fin K) (hk : k ∈ univ.erase j) :
                  (∑ _y : LabeledMatching (Fin n) m, if k =
                    j then (L _y - (m : ℝ) / 2) ^ 2 else (1 : ℝ)) =
                    (Fintype.card (LabeledMatching (Fin n) m) : ℝ) := by simp [ne_of_mem_erase hk]
              rw [prod_congr rfl h1, prod_const, card_erase_of_mem (mem_univ j), card_univ,
                Fintype.card_fin]
            rw [herase, mul_comm]
          · simp only [hji, ↓reduceIte]
            have hprod : ∑ y : Fin K → LabeledMatching (Fin n) m,
                  (L (y i) - (m : ℝ) / 2) * (L (y j) - (m : ℝ) / 2) =
                ∏ k : Fin K, ∑ y : LabeledMatching (Fin n) m,
                  if k = i then L y - (m : ℝ) / 2 else if k = j then L y - (m : ℝ) / 2 else 1 := by
              rw [Fintype.prod_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
              simp only [↓reduceIte]
              have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
              rw [← Finset.mul_prod_erase (univ.erase i) _ hj_mem]
              simp only [hji, ↓reduceIte]
              have hrest : ∏ k ∈ (univ.erase i).erase j,
                  (if k = i then L (y k) - (m : ℝ) / 2 else if k =
                    j then L (y k) - (m : ℝ) / 2 else 1) = 1 :=
                Finset.prod_eq_one fun k hk => by
                  have h1 : k ≠ j := ne_of_mem_erase hk
                  have h2 : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
                  simp [h1, h2]
              rw [hrest, mul_one]
            rw [hprod]
            exact Finset.prod_eq_zero (mem_univ i) (by simp [h1_mean_var.1])
        simp only [hpair, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      have hsum_sq : ∑ y : Fin K → LabeledMatching (Fin n) m,
            (((dihpStream .pos y).length : ℝ) - (K : ℝ) * (m : ℝ) / 2) ^ 2 =
          (K : ℝ) * ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) *
            ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2) := by
        calc ∑ y : Fin K → LabeledMatching (Fin n) m,
              (((dihpStream .pos y).length : ℝ) - (K : ℝ) * (m : ℝ) / 2) ^ 2
            = ∑ y : Fin K → LabeledMatching (Fin n) m,
                ∑ i : Fin K, ∑ j : Fin K, (L (y i) - (m : ℝ) / 2) * (L (y j) - (m : ℝ) / 2) := by
              refine sum_congr rfl fun y _ => ?_
              rw [hlen_sum, sq, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
          _ = ∑ i : Fin K, ∑ y : Fin K → LabeledMatching (Fin n) m,
                ∑ j : Fin K, (L (y i) - (m : ℝ) / 2) * (L (y j) - (m : ℝ) / 2) := Finset.sum_comm
          _ = _ := by simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_sq]
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hOm_pos : (0 : ℝ) < (Fintype.card (LabeledMatching (Fin n) m) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hpow_split : (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ K =
          (Fintype.card (LabeledMatching (Fin n) m) : ℝ) *
            (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = 1 + (K - 1) by omega]
        rw [pow_add, pow_one]
      rw [hpow_split, mul_inv]
      have hrew : (Fintype.card (LabeledMatching (Fin n) m) : ℝ)⁻¹ *
            ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1))⁻¹ *
            ((K : ℝ) * ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) *
              ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2)) =
          (K : ℝ) * ((Fintype.card (LabeledMatching (Fin n) m) : ℝ)⁻¹ *
            ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2) := by
        have h1 : (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) ≠ 0 := by positivity
        calc (Fintype.card (LabeledMatching (Fin n) m) : ℝ)⁻¹ *
              ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1))⁻¹ *
              ((K : ℝ) * ((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1) *
                ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2))
            = (K : ℝ) * ((((Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1))⁻¹ *
                (Fintype.card (LabeledMatching (Fin n) m) : ℝ) ^ (K - 1)) *
                ((Fintype.card (LabeledMatching (Fin n) m) : ℝ)⁻¹ *
                  ∑ y : LabeledMatching (Fin n) m, (L y - (m : ℝ) / 2) ^ 2)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ h1, one_mul]
      rw [hrew, h1_mean_var.2]; ring
    -- Apply Chebyshev on `(length - Km/2)^2`
    let bad_len : Finset (Fin K → LabeledMatching (Fin n) m) :=
      univ.filter fun y => ((dihpStream .pos y).length : ℝ) < (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))
    have hset : {y : Fin K → LabeledMatching (Fin n) m |
          ((dihpStream .pos y).length : ℝ) < (48 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))} =
            (bad_len : Set _) := by
      ext y; simp [bad_len]
    rw [hset, distNo_eq, PMF.toOuterMeasure_apply_finset]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
    have hcheb : ((2 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) ^ 2 *
          ((bad_len.card : ℝ) * (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹) ≤
        (K : ℝ) * (m : ℝ) / 4 := by
      calc _ = (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
              ∑ _y ∈ bad_len, ((2 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
              ∑ y ∈ bad_len, (((dihpStream .pos y).length : ℝ) - (K : ℝ) * (m : ℝ) / 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) (by positivity)
            have hlt := (mem_filter.mp hy).2
            nlinarith
        _ ≤ (Fintype.card (Fin K → LabeledMatching (Fin n) m) : ℝ)⁻¹ *
              ∑ y : Fin K → LabeledMatching (Fin n) m,
                (((dihpStream .pos y).length : ℝ) - (K : ℝ) * (m : ℝ) / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad_len) fun _ _ _ => sq_nonneg _)
              (by positivity)
        _ = (K : ℝ) * (m : ℝ) / 4 := hvar
    have hKm_big : 10000 ≤ (K : ℝ) * (m : ℝ) := by
      have h1 : (512 / (α * ε ^ 2)) * ((α / 2) * (n : ℝ)) ≤ (K : ℝ) * (m : ℝ) :=
        mul_le_mul hK_ge hm_lb (by positivity) (by positivity)
      have h2 : (512 / (α * ε ^ 2)) * ((α / 2) * (n : ℝ)) = 4096 * (n : ℝ) := by
        simp only [α, ε]; norm_num; ring
      linarith
    have hlt_half : (K : ℝ) * (m : ℝ) / 4 / ((2 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_of_le_of_lt ((le_div_iff₀' (by positivity)).mpr hcheb) hlt_half

private theorem pos_label_yes_upper_bound {n m : ℕ} (hn : 10 ^ 16 ≤ n)
    (hm_lb : ((10 : ℝ) ^ (-(7 : ℤ)) / 2) * (n : ℝ) ≤ (m : ℝ))
    (hm_ub : (m : ℝ) ≤ (10 : ℝ) ^ (-(7 : ℤ)) * (n : ℝ))
    [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}] :
    let α : ℝ := 10 ^ (-(7 : ℤ))
    let ε : ℝ := 1 / 4
    let K : ℕ := Nat.ceil (512 / (α * ε ^ 2))
    (1 / 2 : ℝ) < ((distYes n m K).toOuterMeasure
      {y | (maxCut (dihpStream .pos y) : ℝ) ≤ (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))}).toReal := by
  classical
  intro α ε K
  have hα0 : 0 < α := by positivity
  have hε0 : 0 < ε := by positivity
  have hK_ge : 512 / (α * ε ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  have hn16 : 16 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_R : (10 ^ 16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmn : 2 * m ≤ n := by
    have : (m : ℝ) ≤ 10 ^ (-(7 : ℤ)) * (n : ℝ) := hm_ub
    have : 2 * (m : ℝ) ≤ (n : ℝ) := by norm_num at this; linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hsqrt_ge : (10 ^ 8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : ((10 ^ 8 : ℝ)) ^ 2 ≤ (n : ℝ) := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hinv_sqrt : (Real.sqrt (n : ℝ))⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  exact show (1 / 2 : ℝ) < ((distYes n m K).toOuterMeasure
      {y | (maxCut (dihpStream .pos y) : ℝ) ≤ (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))}).toReal by
    suffices hfail : ((distYes n m K).toOuterMeasure
        {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) < (maxCut (dihpStream .pos y) : ℝ)}).toReal <
        1 / 2 by
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (distYes n m K)
        {y | (maxCut (dihpStream .pos y) : ℝ) ≤ (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))}
      have hceq : ({y : Fin K → LabeledMatching (Fin n) m |
            (maxCut (dihpStream .pos y) : ℝ) ≤ (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))}ᶜ) =
          {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) < (maxCut (dihpStream .pos y) : ℝ)} := by
        ext y; simp [not_le]
      rw [hceq] at hcomp; linarith
    set ℳ := {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}
    have hM_card : Fintype.card ℳ = (matchings (Fin n) m).card := Fintype.card_coe _
    rw [distYes_eq, PMF.toOuterMeasure_bind_apply]
    simp only [tsum_fintype, PMF.toOuterMeasure_map_apply]
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    let isBal (x : Fin n → Bool) : Prop :=
      |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
        ((univ.filter fun u : Fin n => x u = false).card : ℝ)| ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ)
    -- For any balanced `x`, MGF bound with `q₁ = 26 / 100`, `λ = 1/2` gives failure `≤ 1 / √n <
    -- 1/4`
    have hbal_fail (x : Fin n → Bool) (hx : isBal x) :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
          ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
            (mem_matchings.mp (M i).2).2) ⁻¹'
            {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) < (maxCut (dihpStream .pos y) : ℝ)})).toReal ≤
          (Real.sqrt (n : ℝ))⁻¹ := by
      -- For fixed `z : Fin n → Bool`, predicate `P e := !edgeCrosses x e && edgeCrosses z e`
      have hcut_fail (z : Fin n → Bool) :
          ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
            ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
              (mem_matchings.mp (M i).2).2) ⁻¹'
              {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                (cutValue (dihpStream .pos y) z : ℝ)})).toReal ≤
            Real.exp (-(n : ℝ)) := by
        let P (e : Edge (Fin n)) : Bool := !edgeCrosses x e && edgeCrosses z e
        have hcut_eq (M : Fin K → ℳ) :
            (cutValue (dihpStream .pos (fun i => labelByBipartition x (M i).1
                (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) z : ℝ) =
              ∑ i : Fin K, (((M i).1.filter fun e => P e = true).card : ℝ) := by
          rw [cutValue_dihpStream, Nat.cast_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [cutValue_matchingStream]
          congr 2; ext e
          simp only [mem_filter, mem_univ, true_and, P, Bool.and_eq_true, Bool.not_eq_true']
          let y := labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
            (mem_matchings.mp (M i).2).2
          have hsy : supp y.toFun = (M i).1 := supp_labelByBipartition x _ _ _
          have haff : x ∈ affineSubspace y.toFun := mem_affineSubspace_labelByBipartition x _ _ _
          constructor
          · rintro ⟨hpos, hcr⟩
            refine ⟨hsy ▸ mem_supp.mpr (by rw [hpos]; decide), ?_, hcr⟩
            rcases e with ⟨s', hs'⟩
            induction s' using Sym2.ind with
            | _ u v =>
              rw [edgeCrosses_mk]
              have hc := ((mem_affineSubspace.mp haff) ⟨s(u, v), hs'⟩ u v rfl).1 hpos
              simp [hc]
          · rintro ⟨heM, hmono, hcr⟩
            refine ⟨?_, hcr⟩
            have hne0 : y.toFun e ≠ .zero := mem_supp.mp (hsy.symm ▸ heM)
            rcases e with ⟨s', hs'⟩
            induction s' using Sym2.ind with
            | _ u v =>
              rw [edgeCrosses_mk] at hmono
              have hc := (mem_affineSubspace.mp haff) ⟨s(u, v), hs'⟩ u v rfl
              cases hlbl : y.toFun ⟨s(u, v), hs'⟩
              · have hne := hc.2 hlbl
                cases hxu : x u <;> cases hxv : x v <;> simp_all
              · exact absurd hlbl hne0
              · rfl
        -- Density bound `q₁ = 26 / 100` for `P` on every `W` with `|W| ≥ n - 2 m + 2`
        have hqW (W : Finset (Fin n)) (hWc : n - 2 * m + 2 ≤ W.card) :
            (((edgesWithin W).filter fun e => P e = true).card : ℝ) ≤
              (26 / 100 : ℝ) * ((edgesWithin W).card : ℝ) := by
          let W0 := W.filter fun u => x u = false
          let W1 := W.filter fun u => x u = true
          have hW01 : W0.card + W1.card = W.card := by
            have hu : W0 ∪ W1 = W := by
              ext u; simp only [W0, W1, mem_union, mem_filter]; cases x u <;> simp
            have hd : Disjoint W0 W1 := by
              rw [Finset.disjoint_left]; intro u h1 h2
              have a' := (mem_filter.mp h1).2; have b' := (mem_filter.mp h2).2
              rw [a'] at b'; cases b'
            rw [← card_union_of_disjoint hd, hu]
          -- Edges in `W` with `x_u = x_v ∧ z_u ≠ z_v` split into crossing edges inside `W0` and
          -- inside `W1`
          have hsub : (edgesWithin W).filter (fun e => P e = true) ⊆
              ((edgesWithin W0).filter fun e => edgeCrosses z e = true) ∪
              ((edgesWithin W1).filter fun e => edgeCrosses z e = true) := by
            intro e he
            rcases mem_filter.mp he with ⟨heW, hPe⟩
            simp only [P, Bool.and_eq_true, Bool.not_eq_true'] at hPe
            rcases e with ⟨s', hs'⟩
            induction s' using Sym2.ind with
            | _ u v =>
              rw [edgeCrosses_mk] at hPe
              have huW := (mem_edgesWithin.mp heW) u (Sym2.mem_mk_left u v)
              have hvW := (mem_edgesWithin.mp heW) v (Sym2.mem_mk_right u v)
              cases hxu : x u <;> cases hxv : x v
              · refine mem_union_left _ (mem_filter.mpr ⟨mem_edgesWithin.mpr fun w hw => ?_, hPe.2⟩)
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact mem_filter.mpr ⟨huW, hxu⟩
                · exact mem_filter.mpr ⟨hvW, hxv⟩
              · simp [hxu, hxv] at hPe
              · simp [hxu, hxv] at hPe
              · refine mem_union_right _ (mem_filter.mpr ⟨mem_edgesWithin.mpr fun w hw => ?_,
                hPe.2⟩)
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact mem_filter.mpr ⟨huW, hxu⟩
                · exact mem_filter.mpr ⟨hvW, hxv⟩
          have hcross_le (S : Finset (Fin n)) :
              (((edgesWithin S).filter fun e => edgeCrosses z e =
                true).card : ℝ) ≤ (S.card : ℝ) ^ 2 / 4 := by
            by_cases hS2 : 2 ≤ S.card
            · have h1 := card_crossing_edgesWithin_le z S hS2
              have h2c : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
                rw [Nat.choose_two_right]
                exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd
              have hch : ((edgesWithin S).card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
                rw [card_edgesWithin]
                have h1' : (2 : ℝ) * ((S.card.choose 2 : ℕ) : ℝ) =
                  (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) := by
                  exact_mod_cast h2c
                rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at h1'
                linarith
              rw [hch] at h1
              have hne : (S.card : ℝ) - 1 ≠ 0 := by
                have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
                linarith
              have heq : (1 / 2 + 1 / (2 * ((S.card : ℝ) - 1))) *
                  ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) = (S.card : ℝ) ^ 2 / 4 := by
                field_simp; ring
              rwa [heq] at h1
            · have he0 : edgesWithin S = ∅ := by
                rw [← card_eq_zero, card_edgesWithin]; exact Nat.choose_eq_zero_of_lt (by omega)
              simp only [he0, filter_empty, card_empty, Nat.cast_zero]; positivity
          have htot : (((edgesWithin W).filter fun e => P e = true).card : ℝ) ≤
              ((W0.card : ℝ) ^ 2 + (W1.card : ℝ) ^ 2) / 4 := by
            have h1 : (((edgesWithin W).filter fun e => P e = true).card : ℝ) ≤
                (((edgesWithin W0).filter fun e => edgeCrosses z e = true).card : ℝ) +
                  (((edgesWithin W1).filter fun e => edgeCrosses z e = true).card : ℝ) := by
              exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
            linarith [hcross_le W0, hcross_le W1]
          -- Since `x` is balanced and `|univ \ W| ≤ 2 m`, `|W0.card - W1.card| ≤ 2 n^{3/4} + 2 m ≤
          -- 0.01 |W|`
          have hdiff_W : |(W0.card : ℝ) - (W1.card : ℝ)| ≤ (1 / 100 : ℝ) * (W.card : ℝ) := by
            let U0 := univ.filter fun u : Fin n => x u = false
            let U1 := univ.filter fun u : Fin n => x u = true
            have hW0_le : W0 ⊆ U0 := fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
            have hW1_le : W1 ⊆ U1 := fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
            have hdrop : (U0.card - W0.card) + (U1.card - W1.card) = n - W.card := by
              have hu : U0.card + U1.card = n := by
                have h1 : U0 ∪ U1 = univ := by
                  ext u; simp only [U0, U1, mem_union, mem_filter]; cases x u <;> simp
                have hd : Disjoint U0 U1 := by
                  rw [Finset.disjoint_left]; intro u h1 h2
                  have a' := (mem_filter.mp h1).2; have b' := (mem_filter.mp h2).2
                  rw [a'] at b'; cases b'
                have h2 := card_union_of_disjoint hd
                rw [h1, card_univ, Fintype.card_fin] at h2; exact h2.symm
              have hle0 := card_le_card hW0_le; have hle1 := card_le_card hW1_le
              omega
            have h1 : |(W0.card : ℝ) - (W1.card : ℝ)| ≤
                |(U1.card : ℝ) - (U0.card : ℝ)| + ((n - W.card : ℕ) : ℝ) := by
              have hle0 : (W0.card : ℝ) ≤ (U0.card : ℝ) := Nat.cast_le.mpr (card_le_card hW0_le)
              have hle1 : (W1.card : ℝ) ≤ (U1.card : ℝ) := Nat.cast_le.mpr (card_le_card hW1_le)
              have hdropR : ((U0.card : ℝ) - (W0.card : ℝ)) + ((U1.card : ℝ) - (W1.card : ℝ)) =
                  ((n - W.card : ℕ) : ℝ) := by
                have hle0' := card_le_card hW0_le; have hle1' := card_le_card hW1_le
                have hR : ((U0.card - W0.card : ℕ) : ℝ) + ((U1.card - W1.card : ℕ) : ℝ) =
                    ((n - W.card : ℕ) : ℝ) := by exact_mod_cast hdrop
                rwa [Nat.cast_sub hle0', Nat.cast_sub hle1'] at hR
              rw [abs_le]
              constructor
              · linarith only [le_abs_self ((U1.card : ℝ) - (U0.card : ℝ)), hle0, hle1, hdropR]
              · linarith only [neg_abs_le ((U1.card : ℝ) - (U0.card : ℝ)), hle0, hle1, hdropR]
            have h2m_le : ((n - W.card : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
              have : n - W.card ≤ 2 * m := by omega
              exact_mod_cast this
            have hW_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ (W.card : ℝ) := by
              have : n - 2 * m ≤ W.card := by omega
              have hR : (n : ℝ) - 2 * (m : ℝ) ≤ (W.card : ℝ) := by
                have h' : ((n - 2 * m : ℕ) : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast this
                rwa [Nat.cast_sub hmn, Nat.cast_mul, Nat.cast_ofNat] at h'
              have h2m10 : 2 * (m : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
                have h := hm_ub; norm_num [α] at h; linarith only [h, hn_pos]
              linarith only [hR, h2m10]
            have hn34 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) / 10 ^ 4 := by
              have h4 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ ((n : ℝ) / 10 ^ 4) ^ 4 := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]
                norm_num
                rw [div_pow, le_div_iff₀ (by positivity)]
                have h10 : (10 ^ 4 : ℝ) ^ 4 ≤ (n : ℝ) := by
                  linarith only [hn_R, show ((10 ^ 4 : ℝ) ^ 4) = (10 ^ 16 : ℝ) by norm_num]
                have h3 : (n : ℝ) ^ 3 * (10 ^ 4 : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 * (n : ℝ) :=
                  mul_le_mul_of_nonneg_left h10 (by positivity)
                linarith only [h3, show (n : ℝ) ^ 3 * (n : ℝ) = (n : ℝ) ^ 4 by ring]
              exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
            have h2m_sm : 2 * (m : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
              have h := hm_ub; norm_num [α] at h; linarith only [h, hn_pos]
            linarith only [h1, hx, h2m_le, hW_ge, hn34, h2m_sm]
          have hW01R : (W0.card : ℝ) + (W1.card : ℝ) = (W.card : ℝ) := by exact_mod_cast hW01
          have hsq_sum : (W0.card : ℝ) ^ 2 + (W1.card : ℝ) ^ 2 ≤
            (51 / 100 : ℝ) * (W.card : ℝ) ^ 2 := by
            have hdsq : ((W0.card : ℝ) - (W1.card : ℝ)) ^ 2 ≤
              ((1 / 100 : ℝ) * (W.card : ℝ)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_W 2
            nlinarith only [hdsq, hW01R, show 2 * ((W0.card : ℝ) ^ 2 + (W1.card : ℝ) ^ 2) =
              ((W0.card : ℝ) + (W1.card : ℝ)) ^ 2 + ((W0.card : ℝ) - (W1.card : ℝ)) ^ 2 by ring]
          have hW_big : (100 : ℝ) ≤ (W.card : ℝ) := by
            have hW_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ (W.card : ℝ) := by
              have : n - 2 * m ≤ W.card := by omega
              have hR : (n : ℝ) - 2 * (m : ℝ) ≤ (W.card : ℝ) := by
                have h' : ((n - 2 * m : ℕ) : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast this
                rwa [Nat.cast_sub hmn, Nat.cast_mul, Nat.cast_ofNat] at h'
              have h2m10 : 2 * (m : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
                have h := hm_ub; norm_num [α] at h; linarith only [h, hn_pos]
              linarith only [hR, h2m10]
            linarith only [hW_ge, hn_R]
          have hch_ge : (495 / 1000 : ℝ) * (W.card : ℝ) ^ 2 ≤ ((edgesWithin W).card : ℝ) := by
            rw [card_edgesWithin]
            have h2c : 2 * W.card.choose 2 = W.card * (W.card - 1) := by
              rw [Nat.choose_two_right]
              exact Nat.mul_div_cancel' (Nat.even_mul_pred_self W.card).two_dvd
            have hr : (2 : ℝ) * ((W.card.choose 2 : ℕ) : ℝ) =
              (W.card : ℝ) * ((W.card : ℝ) - 1) := by
              have h1 : (2 : ℝ) * ((W.card.choose 2 : ℕ) : ℝ) =
                (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) := by
                exact_mod_cast h2c
              rwa [Nat.cast_sub (by omega : 1 ≤ W.card), Nat.cast_one] at h1
            nlinarith only [hr, hW_big]
          nlinarith only [htot, hsq_sum, hch_ge]
        -- Apply `expect_exp_count_matching_le` with `lam = 1 / 2` and `q = 26 / 100`
        have hsingle := expect_exp_count_matching_le hmn P (lam := 1 / 2) (q := 26 / 100)
          (by norm_num) (by norm_num) hqW
        have hexp_half : Real.exp (1 / 2 : ℝ) - 1 ≤ 65 / 100 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (165 / 100 : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
            linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
        have hbase_le : 1 + (26 / 100 : ℝ) * (Real.exp (1 / 2 : ℝ) - 1) ≤
          Real.exp (18 / 100 : ℝ) := by
          have h1 : 1 + (26 / 100 : ℝ) * (Real.exp (1 / 2 : ℝ) - 1) ≤ 1 + 18 / 100 := by
            linarith only [hexp_half]
          linarith only [h1, Real.add_one_le_exp (18 / 100 : ℝ)]
        have hK_mgf :
            (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
              ∑ M : Fin K → ℳ, Real.exp ((1 / 2 : ℝ) * ∑ i : Fin K, (((M i).1.filter fun e => P e =
                true).card : ℝ)) ≤
              Real.exp ((18 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) := by
          have hprod : ∑ M : Fin K → ℳ,
                Real.exp ((1 / 2 : ℝ) * ∑ i : Fin K, (((M i).1.filter fun e => P e =
                  true).card : ℝ)) =
              (∑ M ∈ matchings (Fin n) m,
                Real.exp ((1 / 2 : ℝ) * ((M.filter fun e => P e = true).card : ℝ))) ^ K := by
            have hterm (M : Fin K → ℳ) :
                Real.exp ((1 / 2 : ℝ) * ∑ i : Fin K, (((M i).1.filter fun e => P e =
                  true).card : ℝ)) =
                  ∏ i : Fin K, Real.exp ((1 / 2 : ℝ) * (((M i).1.filter fun e => P e =
                    true).card : ℝ)) := by
              rw [Finset.mul_sum, Real.exp_sum]
            simp_rw [hterm]
            rw [← Fintype.prod_sum (fun (_ : Fin K) (M : ℳ) =>
              Real.exp ((1 / 2 : ℝ) * ((M.1.filter fun e => P e = true).card : ℝ)))]
            simp only [prod_const, card_univ, Fintype.card_fin]
            congr 1
            exact Finset.sum_coe_sort (matchings (Fin n) m)
              (fun M => Real.exp ((1 / 2 : ℝ) * ((M.filter fun e => P e = true).card : ℝ)))
          rw [hprod, Fintype.card_fun, Fintype.card_fin, hM_card, Nat.cast_pow, ← inv_pow,
            ← mul_pow]
          have hbase_nn : 0 ≤ 1 + (26 / 100 : ℝ) * (Real.exp (1 / 2 : ℝ) - 1) := by
            have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2); nlinarith
          calc _ ≤ ((1 + (26 / 100 : ℝ) * (Real.exp (1 / 2 : ℝ) - 1)) ^ m) ^ K :=
                pow_le_pow_left₀ (by positivity) hsingle K
            _ ≤ ((Real.exp (18 / 100 : ℝ)) ^ m) ^ K :=
                pow_le_pow_left₀ (pow_nonneg hbase_nn m) (pow_le_pow_left₀ hbase_nn hbase_le m) K
            _ = Real.exp ((18 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) := by
                rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        -- Markov at `0.40 * K * m`: `(1/2) * 0.40 - 0.18 = 0.02`, and `0.02 K m ≥ n`
        let bad_z : Finset (Fin K → ℳ) := univ.filter fun M =>
          (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
            (cutValue (dihpStream .pos (fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2)) z : ℝ)
        have hset : ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
              {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                (cutValue (dihpStream .pos y) z : ℝ)}) = (bad_z : Set _) := by
          ext M; simp [bad_z]
        rw [hset, PMF.toOuterMeasure_apply_finset]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, sum_const, nsmul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
        have hmarkov : (bad_z.card : ℝ) * (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
              Real.exp ((1 / 2 : ℝ) * ((40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)))) ≤
            Real.exp ((18 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) := by
          calc _ = (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
                ∑ _M ∈ bad_z, Real.exp ((1 / 2 : ℝ) * ((40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)))) := by
                rw [sum_const, nsmul_eq_mul]; ring
            _ ≤ (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
                ∑ M ∈ bad_z, Real.exp ((1 / 2 : ℝ) * ∑ i : Fin K, (((M i).1.filter fun e => P e =
                  true).card : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (sum_le_sum fun M hM => ?_) (by positivity)
                have hlt := (mem_filter.mp hM).2
                rw [hcut_eq M] at hlt
                exact Real.exp_le_exp.mpr (by linarith)
            _ ≤ (Fintype.card (Fin K → ℳ) : ℝ)⁻¹ *
                ∑ M : Fin K → ℳ, Real.exp ((1 / 2 : ℝ) * ∑ i : Fin K,
                  (((M i).1.filter fun e => P e = true).card : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad_z)
                    fun _ _ _ => (Real.exp_pos _).le) (by positivity)
            _ ≤ _ := hK_mgf
        have hexp_diff : (18 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) -
            (1 / 2 : ℝ) * ((40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))) ≤ -(n : ℝ) := by
          have hKm : 4096 * (n : ℝ) ≤ (K : ℝ) * (m : ℝ) := by
            have h1 := mul_le_mul hK_ge hm_lb (by positivity) (by positivity)
            have h2 : (512 / (α * ε ^ 2)) * ((α / 2) * (n : ℝ)) = 4096 * (n : ℝ) := by
              simp only [α, ε]; norm_num; ring
            linarith
          linarith
        exact ((le_div_iff₀ (Real.exp_pos _)).mpr hmarkov).trans
          (by rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr hexp_diff)
      -- Union bound over all `2^n` cuts `z`
      have hsub : ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
            (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
            {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) < (maxCut (dihpStream .pos y) : ℝ)}) ⊆
          ⋃ z : Fin n → Bool,
            ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
              {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) < (cutValue (dihpStream .pos y) z : ℝ)})
                := by
        intro M hM
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion] at hM ⊢
        by_contra hall; push Not at hall
        have hle : (maxCut (dihpStream .pos fun i => labelByBipartition x (M i).1
            (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) : ℝ) ≤
            (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) := by
          rw [maxCut_eq]
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
            (fun z : Fin n → Bool => cutValue (dihpStream .pos fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) z)
          rw [hz]; exact hall z
        linarith
      have hunion_enn : (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
            ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
              {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) < (maxCut (dihpStream .pos y) : ℝ)}) ≤
          ∑ z : Fin n → Bool, (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
            ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
              {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                (cutValue (dihpStream .pos y) z : ℝ)}) := by
        calc (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure _
            ≤ (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure (⋃ z : Fin n →
              Bool,
                ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
                  (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
                  {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                    (cutValue (dihpStream .pos y) z : ℝ)})) :=
              (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure.mono hsub
          _ ≤ ∑' z : Fin n → Bool,
                (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
                  ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
                    (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
                    {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                      (cutValue (dihpStream .pos y) z : ℝ)}) :=
              MeasureTheory.measure_iUnion_le _
          _ = _ := tsum_fintype _
      have hunion_real : ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
            ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
              (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
              {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                (maxCut (dihpStream .pos y) : ℝ)})).toReal ≤
          ∑ z : Fin n → Bool,
            ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M : Fin K → ℳ => fun i => labelByBipartition x (M i).1
                (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                  (cutValue (dihpStream .pos y) z : ℝ)})).toReal := by
        rw [← ENNReal.toReal_sum (fun z _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        exact ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun z _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          hunion_enn
      calc _ ≤ ∑ z : Fin n → Bool, _ := hunion_real
        _ ≤ ∑ _z : Fin n → Bool, Real.exp (-(n : ℝ)) := sum_le_sum fun z _ => hcut_fail z
        _ = (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
            simp [sum_const, Fintype.card_bool, Fintype.card_fin]
        _ = (2 / Real.exp 1) ^ n := by
            rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ := two_div_exp_pow_le_inv_sqrt hn16
    -- Combine balanced and unbalanced `x`: total failure `≤ 1/(4√n) + 1/√n < 1/2`
    have hsplit_x :
        ∑ x : Fin n → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x *
            (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                  (maxCut (dihpStream .pos y) : ℝ)})).toReal ≤
        (4 * Real.sqrt (n : ℝ))⁻¹ + (Real.sqrt (n : ℝ))⁻¹ := by
      have hterm (x : Fin n → Bool) :
          ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x *
            (Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                  (maxCut (dihpStream .pos y) : ℝ)})).toReal ≤
            (if ¬isBal x then ((Cslib.Probability.PMF.uniformOfFintype (Fin n →
              Bool)) x).toReal else 0) +
            ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
              (Real.sqrt (n : ℝ))⁻¹ := by
        rw [ENNReal.toReal_mul]
        by_cases hx : isBal x
        · simp only [hx, not_true_eq_false, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hbal_fail x hx) ENNReal.toReal_nonneg
        · simp only [hx, not_false_eq_true, ↓reduceIte]
          have hle1 : ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
              ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                (mem_matchings.mp (M i).2).2) ⁻¹'
                {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                  (maxCut (dihpStream .pos y) : ℝ)})).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
          have h1 : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
              ((Cslib.Probability.PMF.uniformOfFintype (Fin K → ℳ)).toOuterMeasure
                ((fun M i => labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
                  (mem_matchings.mp (M i).2).2) ⁻¹'
                  {y | (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) <
                    (maxCut (dihpStream .pos y) : ℝ)})).toReal ≤
              ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
          linarith [show 0 ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) x).toReal *
            (Real.sqrt (n : ℝ))⁻¹ by positivity]
      calc ∑ x : Fin n → Bool, _
          ≤ ∑ x : Fin n → Bool, _ := sum_le_sum fun x _ => hterm x
        _ = ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
              {x | ¬isBal x}).toReal + (Real.sqrt (n : ℝ))⁻¹ := by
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
        _ ≤ (4 * Real.sqrt (n : ℝ))⁻¹ + (Real.sqrt (n : ℝ))⁻¹ := by
            refine add_le_add ?_ le_rfl
            have hset : {x : Fin n → Bool | ¬isBal x} =
                {x | 2 * (n : ℝ) ^ (3 / 4 : ℝ) <
                  |((univ.filter fun u : Fin n => x u = true).card : ℝ) -
                    ((univ.filter fun u : Fin n => x u = false).card : ℝ)|} := by
              ext x; simp [isBal]
            rw [hset]; exact prob_unbalanced_bipartition_le (by omega)
    have hlt : (4 * Real.sqrt (n : ℝ))⁻¹ + (Real.sqrt (n : ℝ))⁻¹ < 1 / 2 := by
      have h1 : (4 * Real.sqrt (n : ℝ))⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
      linarith
    linarith only [hsplit_x, hlt]

/-- **Counterexample (`main.tex:86`, `lem:separatingYesNo`)**:
under the paper's label convention `y_{uv} = (-1)^{x_u + x_v}` (`introduction.tex:127-129,144`),
keeping edges with `y_{uv} = +1` (as written at `main.tex:86`) retains only monochromatic edges in
the YES case. Consequently, for `α = 10⁻⁷`, `ε = 1/4`, and `K = ⌈512 / (α ε²)⌉`, for all
sufficiently large `n` and `m` with `(α/2) n ≤ m ≤ α n`, there is NO threshold `k₀ : ℝ` separating
`distNo` and `distYes` by a factor of `2 - ε` with probability `≥ 1 - 1 / √n`. -/
theorem separating_yes_no_pos_label_counterexample :
    let α : ℝ := 10 ^ (-(7 : ℤ))
    let ε : ℝ := 1 / 4
    let K : ℕ := Nat.ceil (512 / (α * ε ^ 2))
    ∃ N₀ : ℕ, ∀ (n m : ℕ), N₀ ≤ n →
      (α / 2) * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ α * (n : ℝ) →
      ∀ [Nonempty (LabeledMatching (Fin n) m)]
        [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}],
        ¬∃ k₀ : ℝ,
          1 - (Real.sqrt (n : ℝ))⁻¹ ≤
            ((distNo n m K).toOuterMeasure
              {y | (maxCut (dihpStream .pos y) : ℝ) ≤ k₀ / (2 - ε)}).toReal ∧
          1 - (Real.sqrt (n : ℝ))⁻¹ ≤
            ((distYes n m K).toOuterMeasure
              {y | k₀ ≤ (maxCut (dihpStream .pos y) : ℝ)}).toReal := by
  intro α ε K
  have hα0 : 0 < α := by positivity
  have hε0 : 0 < ε := by positivity
  have hK_ge : 512 / (α * ε ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  refine ⟨10 ^ 16, fun n m hn hm_lb hm_ub _ _ ⟨k₀, hno, hyes⟩ => ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_R : (10 ^ 16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hsqrt_ge : (10 ^ 8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : ((10 ^ 8 : ℝ)) ^ 2 ≤ (n : ℝ) := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hinv_sqrt : (Real.sqrt (n : ℝ))⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  have hno_lb : (1 / 2 : ℝ) < ((distNo n m K).toOuterMeasure
      {y | (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ (maxCut (dihpStream .pos y) : ℝ)}).toReal :=
    pos_label_no_lower_bound hn hm_lb hm_ub
  have hyes_ub : (1 / 2 : ℝ) < ((distYes n m K).toOuterMeasure
      {y | (maxCut (dihpStream .pos y) : ℝ) ≤ (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ))}).toReal :=
    pos_label_yes_upper_bound hn hm_lb hm_ub
  -- (C) Contradiction: two events of probability `> 1/2` intersect under both `distNo` and
  -- `distYes`
  have hinter_exists (D : PMF (Fin K → LabeledMatching (Fin n) m))
      (A B : Set (Fin K → LabeledMatching (Fin n) m))
      (hA : (1 / 2 : ℝ) < (D.toOuterMeasure A).toReal)
      (hB : (1 / 2 : ℝ) < (D.toOuterMeasure B).toReal) : ∃ y, y ∈ A ∧ y ∈ B := by
    by_contra hnone; push Not at hnone
    have hsub : A ⊆ Bᶜ := fun y hy => hnone y hy
    have hmono : (D.toOuterMeasure A).toReal ≤ (D.toOuterMeasure Bᶜ).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top D Bᶜ)
        (D.toOuterMeasure.mono hsub)
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl D B
    linarith only [hA, hB, hmono, hcomp]
  have hno_gt : (1 / 2 : ℝ) < ((distNo n m K).toOuterMeasure
      {y | (maxCut (dihpStream .pos y) : ℝ) ≤ k₀ / (2 - ε)}).toReal := by
    linarith only [hno, hinv_sqrt]
  have hyes_gt : (1 / 2 : ℝ) < ((distYes n m K).toOuterMeasure
      {y | k₀ ≤ (maxCut (dihpStream .pos y) : ℝ)}).toReal := by
    linarith only [hyes, hinv_sqrt]
  obtain ⟨y₁, hy₁_no, hy₁_lb⟩ := hinter_exists (distNo n m K) _ _ hno_gt hno_lb
  obtain ⟨y₂, hy₂_yes, hy₂_ub⟩ := hinter_exists (distYes n m K) _ _ hyes_gt hyes_ub
  simp only [Set.mem_ofPred_eq] at hy₁_no hy₁_lb hy₂_yes hy₂_ub
  have h1 : (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) ≤ k₀ / (2 - ε) := hy₁_lb.trans hy₁_no
  have h2 : k₀ ≤ (40 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) := hy₂_yes.trans hy₂_ub
  have h3 : (24 / 100 : ℝ) * ((K : ℝ) * (m : ℝ)) * (2 - ε) ≤ k₀ :=
    (le_div_iff₀ (by norm_num [ε] : (0 : ℝ) < 2 - ε)).mp h1
  have hKm_pos : (0 : ℝ) < (K : ℝ) * (m : ℝ) := mul_pos hKpos hm_pos
  norm_num [ε] at h3
  nlinarith

end SeparatingYesNoCounterexample

end Papers.arxiv_2503_23404
