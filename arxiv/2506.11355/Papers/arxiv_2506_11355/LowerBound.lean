module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11355.AdaptiveBasis
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_11355.Certify

/-!
# Adaptive Lower Bound: Lemma 5 and Theorem 3 (`arXiv:2506.11355`)

Formalizes Sections 3.2–3.3 and Theorem 3 (`prop:lower bound`) of `arXiv:2506.11355`:
the uniform cross-term concentration bound (**Lemma 5**, `lem:lower bound from concentration`),
multi-copy `ℓ`-adaptive algorithms with adaptive TV coupling, and the exponential copy-complexity
lower bound (**Theorem 3**, `prop:lower bound`), together with joint non-vacuity witnesses.

## Main definitions

* `LAdaptiveAlgorithm`: a `T`-copy `ℓ`-adaptive algorithm (adaptive across copies) with output
  distribution `run` and balanced distinguishing success probability `distinguishProb`.

## Main results

* `lower_bound_from_concentration_strong`, `lower_bound_from_concentration` (Lemma 5,
  `lem:lower bound from concentration`): for `n ≥ 10¹¹`, a uniform random code `C` of size
  `N = ⌊2^{10⁻¹⁰ n}⌋` satisfies the uniform cross-term sum bound `≤ 5` over all
  `⌊10⁻⁸ n⌋`-adaptive bases with probability at least `0.9`.
* `adaptive_certification_lower_bound` (Theorem 3, `prop:lower bound`): there exist universal
  constants `c₁, c₂, c₃, c₄ > 0` such that for all `n ≥ 1`, there exist a pure state `|hyp⟩` and
  mixed state `ρ` with `⟨hyp|ρ|hyp⟩ ≤ 2^{-c₁ n}` such that any `⌊c₂ n⌋`-adaptive algorithm
  distinguishing `|hyp⟩⟨hyp|` from `ρ` with probability at least `1/2 + 2^{-c₃ n}` requires at
  least `2^{c₄ n}` copies.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder Cslib.Probability.PMF

/-! ### Lemma 5 (`lem:lower bound from concentration`) -/

/-- For a fixed non-triangle triple `e₁, e₂, e₃` (`e_j.1 < e_j.2`, `|V| ≥ 4`) and a good vertex
coloring `f₀ : V → Fin 4`, the number of coordinates `i : Fin n` on which `C` matches `f₀` is at
most `n / 8192` with probability at most `exp(-n / 32768)`. -/
private theorem nonTriangle_triple_tail_le {n N : ℕ}
    {V : Finset (Fin N)} (hV : V.card ≤ 6) (f₀ : V → Fin 4) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).toOuterMeasure
      {C | ((Finset.univ.filter fun i : Fin n ↦
          (fun u : V ↦ C u.1 i) = f₀).card : ℝ) ≤ (n : ℝ) / 8192}).toReal ≤
      Real.exp (-(n : ℝ) / 32768) := by
  let score : Fin n → (V → Fin 4) → ℝ := fun _ g ↦ if g = f₀ then 1 else 0
  have hmean_coord : ∀ i : Fin n,
      (4096 : ℝ)⁻¹ ≤
        ∑ g : V → Fin 4, ((Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)) g).toReal *
          score i g := by
    intro i
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [← Finset.mul_sum]
    have hsum1 : ∑ g : V → Fin 4, score i g = 1 := by
      dsimp [score]
      rw [Finset.sum_ite_eq' Finset.univ f₀]
      simp
    rw [hsum1, mul_one]
    have hcard : Fintype.card (V → Fin 4) ≤ 4096 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      calc 4 ^ V.card ≤ 4 ^ 6 := Nat.pow_le_pow_right (by norm_num) hV
        _ = 4096 := by norm_num
    have hpos : (0 : ℝ) < (Fintype.card (V → Fin 4) : ℝ) := by positivity
    exact (inv_le_inv₀ (by norm_num) hpos).mpr (by exact_mod_cast hcard)
  have hmean : (n : ℝ) / 4096 ≤
      ∑ i : Fin n, ∑ g : V → Fin 4,
        ((Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)) g).toReal * score i g := by
    calc (n : ℝ) / 4096
        = ∑ _i : Fin n, (4096 : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hmean_coord i
  have hchern := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (fun _ : Fin n ↦ Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)) score
    (fun _ g _ ↦ by dsimp [score]; split_ifs <;> norm_num) hmean (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [show (1 - (2⁻¹ : ℝ)) * ((n : ℝ) / 4096) = (n : ℝ) / 8192 by ring,
    show -((2⁻¹ : ℝ) ^ 2 * ((n : ℝ) / 4096) / 2) = -(n : ℝ) / 32768 by ring] at hchern
  have heq : ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).toOuterMeasure
        {C | ((Finset.univ.filter fun i : Fin n ↦
            (fun u : V ↦ C u.1 i) = f₀).card : ℝ) ≤ (n : ℝ) / 8192}).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin n ↦
          Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)).toOuterMeasure
        {ω | ∑ i : Fin n, score i (ω i) ≤ (n : ℝ) / 8192}).toReal := by
    rw [← uniform_code_marginal V,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hscore_eq : ∀ C : Fin N → Fin n → Fin 4,
        (∑ i : Fin n, score i (fun u : V ↦ C u.1 i)) =
          ((Finset.univ.filter fun i : Fin n ↦ (fun u : V ↦ C u.1 i) = f₀).card : ℝ) := by
      intro C
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [score]; split_ifs <;> simp
    have hrhs_term : ∀ ω : Fin n → V → Fin 4,
        (if ω ∈ {ω | ∑ i : Fin n, score i (ω i) ≤ (n : ℝ) / 8192} then
          (((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).map
            fun C i (u : V) ↦ C u.1 i) ω).toReal else 0) =
        ∑ C : Fin N → Fin n → Fin 4,
          if ω ∈ {ω | ∑ i : Fin n, score i (ω i) ≤ (n : ℝ) / 8192} ∧ ω = (fun i u ↦ C u.1 i) then
            ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)) C).toReal else 0 := by
      intro ω
      split_ifs with hω
      · rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        split_ifs with h1 h2 h3
        · rfl
        · exact (h2 ⟨hω, h1⟩).elim
        · exact (h1 h3.2).elim
        · simp
      · symm
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        split_ifs with h1
        · exact (hω h1.1).elim
        · rfl
    simp_rw [hrhs_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Finset.sum_eq_single (fun i (u : V) ↦ C u.1 i)]
    · split_ifs with h1 h2 h3
      · rfl
      · exact (h2 ⟨by simpa [hscore_eq C] using h1, rfl⟩).elim
      · exact (h1 (by simpa [hscore_eq C] using h3.1)).elim
      · rfl
    · intro ω _ hne
      split_ifs with h1
      · exact (hne h1.2).elim
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heq]
  exact hchern

/-- Elementary exponential bound `exp (-x) ≤ 2 ^ (-x)` for `x ≥ 0`. -/
private theorem exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpos : (2 : ℝ) ^ x ≤ Real.exp x := by
    calc (2 : ℝ) ^ x ≤ (Real.exp 1) ^ x := Real.rpow_le_rpow (by norm_num) h2e hx
      _ = Real.exp x := by rw [← Real.exp_mul, one_mul]
  rw [Real.exp_neg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hpos

/-- Strengthened **Lemma 5 (`lem:lower bound from concentration`)** combining `GoodPairwiseDist`,
the Lemma 3 normalization condition, and the uniform `≤ 5` cross-term bound across all
`⌊10⁻⁸ n⌋`-adaptive bases simultaneously with probability at least `0.9` for all `n ≥ 10¹¹`. -/
theorem lower_bound_from_concentration_strong {n : ℕ} (hn : 10 ^ 11 ≤ n) :
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (codeSize n) → Fin n → Fin 4)).toOuterMeasure
        {C | GoodPairwiseDist C ∧
          1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2 ∧
          ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10) ∧
          ∀ B : LAdaptiveBasis n (Nat.floor ((n : ℝ) / (10 : ℝ) ^ 8)),
            ∑ x : Fin n → Bool,
              ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
                inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                  inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤ 5}).toReal := by
  classical
  let N := codeSize n
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)
  have hNpos : 0 < N := codeSize_pos n
  have hn_real : (10 : ℝ) ^ 11 ≤ (n : ℝ) := by exact_mod_cast hn
  -- Index set of valid non-triangle triples of strictly ordered edges.
  let Triples : Finset ((Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N)) :=
    Finset.univ.filter fun q ↦
      q.1.1 < q.1.2 ∧ q.2.1.1 < q.2.1.2 ∧ q.2.2.1 < q.2.2.2 ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
      4 ≤ (tripleVerts q.1 q.2.1 q.2.2).card
  -- For each valid non-triangle triple `q`, choose a good vertex coloring `f_q`.
  let goodColor (q : (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N))
      (hq : q ∈ Triples) : tripleVerts q.1 q.2.1 q.2.2 → Fin 4 :=
    let h := (Finset.mem_filter.mp hq).2
    Classical.choose (exists_good_labeling_of_nonTriangle
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2)
  have hgoodColor : ∀ (q) (hq : q ∈ Triples) (B : SingleQubitBasis),
      singleQubitCrossTerm B
        (goodColor q hq ⟨q.1.1, mem_tripleVerts_fst₁ q.1 q.2.1 q.2.2⟩)
        (goodColor q hq ⟨q.1.2, mem_tripleVerts_snd₁ q.1 q.2.1 q.2.2⟩) ≤ 99 / 100 ∨
      singleQubitCrossTerm B
        (goodColor q hq ⟨q.2.1.1, mem_tripleVerts_fst₂ q.1 q.2.1 q.2.2⟩)
        (goodColor q hq ⟨q.2.1.2, mem_tripleVerts_snd₂ q.1 q.2.1 q.2.2⟩) ≤ 99 / 100 ∨
      singleQubitCrossTerm B
        (goodColor q hq ⟨q.2.2.1, mem_tripleVerts_fst₃ q.1 q.2.1 q.2.2⟩)
        (goodColor q hq ⟨q.2.2.2, mem_tripleVerts_snd₃ q.1 q.2.1 q.2.2⟩) ≤ 99 / 100 := by
    intro q hq
    exact Classical.choose_spec (exists_good_labeling_of_nonTriangle
      (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2.1
      (Finset.mem_filter.mp hq).2.2.2.1 (Finset.mem_filter.mp hq).2.2.2.2.1
      (Finset.mem_filter.mp hq).2.2.2.2.2.1 (Finset.mem_filter.mp hq).2.2.2.2.2.2.1
      (Finset.mem_filter.mp hq).2.2.2.2.2.2.2)
  -- The good event `G`: `GoodPairwiseDist C` AND every `q ∈ Triples` has `> n / 8192` hits.
  let GoodTriples (C : Fin N → Fin n → Fin 4) : Prop :=
    ∀ (q) (hq : q ∈ Triples),
      (n : ℝ) / 8192 < ((Finset.univ.filter fun i : Fin n ↦
        (fun u : tripleVerts q.1 q.2.1 q.2.2 ↦ C u.1 i) = goodColor q hq).card : ℝ)
  -- Step 1: Deterministic implication `GoodPairwiseDist C ∧ GoodTriples C → cross-term sum ≤ 5`.
  have hdet : ∀ C : Fin N → Fin n → Fin 4, GoodPairwiseDist C → GoodTriples C →
      ∀ B : LAdaptiveBasis n (Nat.floor ((n : ℝ) / (10 : ℝ) ^ 8)),
        ∑ x : Fin n → Bool,
          ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
              inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤ 5 := by
    intro C hDist hTrip B
    -- Define "bad" pairs for `B`: those with ≥ n / 10^6 non-adaptive coordinates having ≤ 99/100.
    let isBadEdge (e : Fin N × Fin N) : Prop :=
      (n : ℝ) / (10 : ℝ) ^ 6 ≤
        ((Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
          singleQubitCrossTerm (B.nonAdaptBasis i) (C e.1 i.1) (C e.2 i.1) ≤ 99 / 100).card : ℝ)
    -- Non-bad strictly ordered edges `E`.
    let E : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ ¬ isBadEdge e
    -- Every valid non-triangle triple has at least one bad edge!
    have hno_nontri : ∀ q ∈ Triples, ¬ (q.1 ∈ E ∧ q.2.1 ∈ E ∧ q.2.2 ∈ E) := by
      intro q hq ⟨h1E, h2E, h3E⟩
      have hhits := hTrip q hq
      let H := Finset.univ.filter fun i : Fin n ↦
        (fun u : tripleVerts q.1 q.2.1 q.2.2 ↦ C u.1 i) = goodColor q hq
      let Hout := Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
        (fun u : tripleVerts q.1 q.2.1 q.2.2 ↦ C u.1 i.1) = goodColor q hq
      have hHout_ge : (H.card : ℝ) - (B.adaptSet.card : ℝ) ≤ (Hout.card : ℝ) := by
        have hsub : H ⊆ B.adaptSet ∪ Hout.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro i hi
          by_cases hS : i ∈ B.adaptSet
          · exact Finset.mem_union_left _ hS
          · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨i, hS⟩, ?_, rfl⟩)
            simpa [H, Hout] using hi
        have hc := Finset.card_le_card hsub
        have hu := Finset.card_union_le B.adaptSet (Hout.map ⟨Subtype.val, Subtype.val_injective⟩)
        rw [Finset.card_map] at hu
        have : H.card ≤ B.adaptSet.card + Hout.card := hc.trans hu
        have : (H.card : ℝ) ≤ (B.adaptSet.card : ℝ) + (Hout.card : ℝ) := by exact_mod_cast this
        linarith
      have hBcard : (B.adaptSet.card : ℝ) ≤ (n : ℝ) / (10 : ℝ) ^ 8 :=
        (Nat.cast_le.mpr B.card_le).trans (Nat.floor_le (by positivity))
      let G1 := Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
        singleQubitCrossTerm (B.nonAdaptBasis i) (C q.1.1 i.1) (C q.1.2 i.1) ≤ 99 / 100
      let G2 := Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
        singleQubitCrossTerm (B.nonAdaptBasis i) (C q.2.1.1 i.1) (C q.2.1.2 i.1) ≤ 99 / 100
      let G3 := Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
        singleQubitCrossTerm (B.nonAdaptBasis i) (C q.2.2.1 i.1) (C q.2.2.2 i.1) ≤ 99 / 100
      have hcov : Hout ⊆ G1 ∪ (G2 ∪ G3) := by
        intro i hi
        have hgi : (fun u : tripleVerts q.1 q.2.1 q.2.2 ↦ C u.1 i.1) = goodColor q hq :=
          (Finset.mem_filter.mp hi).2
        have hcol := hgoodColor q hq (B.nonAdaptBasis i)
        rw [← hgi] at hcol
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, G1, G2, G3]
        exact hcol
      have hsumG : Hout.card ≤ G1.card + G2.card + G3.card := by
        have h1 := Finset.card_le_card hcov
        have h2 := Finset.card_union_le G1 (G2 ∪ G3)
        have h3 := Finset.card_union_le G2 G3
        omega
      have hsumG_r : (Hout.card : ℝ) ≤ (G1.card : ℝ) + (G2.card : ℝ) + (G3.card : ℝ) := by
        exact_mod_cast hsumG
      have h1lt : (G1.card : ℝ) < (n : ℝ) / (10 : ℝ) ^ 6 :=
        not_le.mp (Finset.mem_filter.mp h1E).2.2
      have h2lt : (G2.card : ℝ) < (n : ℝ) / (10 : ℝ) ^ 6 :=
        not_le.mp (Finset.mem_filter.mp h2E).2.2
      have h3lt : (G3.card : ℝ) < (n : ℝ) / (10 : ℝ) ^ 6 :=
        not_le.mp (Finset.mem_filter.mp h3E).2.2
      linarith
    -- Hence `E.card ≤ 3`!
    have hE_le3 : E.card ≤ 3 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23, hV4⟩ :=
        exists_nonTriangle_triple_of_four_le_card (fun e he ↦ (Finset.mem_filter.mp he).2.1) hgt
      have hqmem : (e₁, e₂, e₃) ∈ Triples := by
        simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_filter.mp he₁).2.1, (Finset.mem_filter.mp he₂).2.1,
          (Finset.mem_filter.mp he₃).2.1, h12, h13, h23, hV4⟩
      exact hno_nontri (e₁, e₂, e₃) hqmem ⟨he₁, he₂, he₃⟩
    -- Single bad ordered pair bound `≤ (99/100)^{n/10^6} ≤ 2^{-n / 10^8}`:
    have hbad_pair : ∀ s t : Fin N, s ≠ t →
        (min s t, max s t) ∉ E →
        ∑ x : Fin n → Bool,
          ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
            inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤
          (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 8) := by
      intro s t hst hnotE
      have hlt : min s t < max s t := by
        rcases lt_or_gt_of_ne hst with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hbad : isBadEdge (min s t, max s t) := by
        by_contra hnb
        exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnb⟩)
      have hbad_st : (n : ℝ) / (10 : ℝ) ^ 6 ≤
          ((Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
            singleQubitCrossTerm (B.nonAdaptBasis i) (C s i.1) (C t i.1) ≤ 99 / 100).card : ℝ) := by
        have hsymm : ∀ i : {i : Fin n // i ∉ B.adaptSet},
            singleQubitCrossTerm (B.nonAdaptBasis i) (C (min s t) i.1) (C (max s t) i.1) =
            singleQubitCrossTerm (B.nonAdaptBasis i) (C s i.1) (C t i.1) := by
          intro i
          rcases le_total s t with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h, singleQubitCrossTerm_symm]
        simpa [isBadEdge, hsymm] using hbad
      let Sbad := Finset.univ.filter fun i : {i : Fin n // i ∉ B.adaptSet} ↦
        singleQubitCrossTerm (B.nonAdaptBasis i) (C s i.1) (C t i.1) ≤ 99 / 100
      calc ∑ x : Fin n → Bool,
            ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
              inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖
          ≤ ∏ i : {i : Fin n // i ∉ B.adaptSet},
              singleQubitCrossTerm (B.nonAdaptBasis i) (C s i.1) (C t i.1) :=
            B.sum_crossTerm_le_prod_singleQubitCrossTerm (C s) (C t)
        _ ≤ ∏ i ∈ Sbad,
              singleQubitCrossTerm (B.nonAdaptBasis i) (C s i.1) (C t i.1) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ Sbad)]
            have hfilt : Finset.univ.filter (fun i ↦ i ∈ Sbad) = Sbad := by ext i; simp
            rw [hfilt]
            refine mul_le_of_le_one_right
              (Finset.prod_nonneg fun _ _ ↦ singleQubitCrossTerm_nonneg _ _ _) ?_
            simpa only [Finset.prod_const_one] using
              Finset.prod_le_prod₀ (fun _ _ ↦ singleQubitCrossTerm_nonneg _ _ _)
                (fun i _ ↦ LAdaptiveBasis.singleQubitCrossTerm_le_one _ _ _)
        _ ≤ ∏ _i ∈ Sbad, (99 / 100 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ singleQubitCrossTerm_nonneg _ _ _)
              (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        _ = (99 / 100 : ℝ) ^ Sbad.card := by rw [Finset.prod_const]
        _ = (99 / 100 : ℝ) ^ (Sbad.card : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (99 / 100 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 6) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hbad_st
        _ ≤ (Real.exp (-(1 / 100 : ℝ))) ^ ((n : ℝ) / (10 : ℝ) ^ 6) :=
            Real.rpow_le_rpow (by norm_num)
              (by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]) (by positivity)
        _ = Real.exp (-(n : ℝ) / (10 : ℝ) ^ 8) := by
            rw [← Real.exp_mul]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 8) := by
            simpa [neg_div] using
              exp_neg_le_two_rpow_neg (x := (n : ℝ) / (10 : ℝ) ^ 8) (by positivity)
    -- Total bad-pair contribution `≤ N^2 * 2^{-n / 10^8} ≤ 1 / 2`:
    have hbad_total :
        (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
          if (min s t, max s t) ∉ E then
            ∑ x : Fin n → Bool,
              ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖
          else 0) ≤ (1 / 2 : ℝ) := by
      calc _ ≤ ∑ _s : Fin N, ∑ _t : Fin N, (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 8) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_)
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
            by_cases hnotE : (min s t, max s t) ∉ E
            · rw [ite_eq_left_iff.mpr fun nh ↦ (nh hnotE).elim]
              exact hbad_pair s t (Finset.ne_of_mem_erase ht).symm hnotE
            · rw [ite_eq_right_iff.mpr fun h ↦ (hnotE h).elim]
              positivity
        _ = (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 8) := by
            simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
        _ ≤ ((2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10)) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 8) := by
            gcongr; exact codeSize_le_rpow n
        _ = (2 : ℝ) ^ ((2 / (10 : ℝ) ^ 10 - 1 / (10 : ℝ) ^ 8) * (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
            linarith
        _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    -- Split the cross-term sum into `E`-pairs + bad-pairs!
    have hsplit_sum :
        ∑ x : Fin n → Bool,
          ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
              inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤
        (∑ x : Fin n → Bool,
          ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if (min s t, max s t) ∈ E then
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
            else 0‖) +
        (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
          if (min s t, max s t) ∉ E then
            ∑ x : Fin n → Bool,
              ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖
          else 0) := by
      have hpt : ∀ x : Fin n → Bool,
          ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
              inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤
          ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if (min s t, max s t) ∈ E then
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
            else 0‖ +
          ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if (min s t, max s t) ∉ E then
              ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖
            else 0 := by
        intro x
        have heq_add : (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)) =
            (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              if (min s t, max s t) ∈ E then
                inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                  inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
              else 0) +
            (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              if (min s t, max s t) ∉ E then
                inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                  inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs <;> simp_all
        rw [heq_add]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        split_ifs <;> simp
      refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    -- Bound the `E`-pairs contribution by `9 / 2`!
    have hE_bound :
        (∑ x : Fin n → Bool,
          ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if (min s t, max s t) ∈ E then
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
            else 0‖) ≤ (9 / 2 : ℝ) := by
      by_cases hE2 : E.card ≤ 2
      · -- At most 2 unordered edges → at most 4 ordered pairs, each ≤ 1!
        have htr : ∑ x : Fin n → Bool,
            ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              if (min s t, max s t) ∈ E then
                inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                  inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
              else 0‖ ≤
            ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              if (min s t, max s t) ∈ E then (1 : ℝ) else 0 := by
          calc _ ≤ ∑ x : Fin n → Bool, ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
                if (min s t, max s t) ∈ E then
                  ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                    inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖
                else 0 := by
                refine Finset.sum_le_sum fun x _ ↦
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ by split_ifs <;> simp))
            _ = ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
                if (min s t, max s t) ∈ E then
                  ∑ x : Fin n → Bool,
                    ‖inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                      inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖
                else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
            _ ≤ _ := by
                refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
                split_ifs
                · refine (B.sum_crossTerm_le_prod_singleQubitCrossTerm (C s) (C t)).trans ?_
                  simpa only [Finset.prod_const_one] using
                    Finset.prod_le_prod₀ (fun _ _ ↦ singleQubitCrossTerm_nonneg _ _ _)
                      (fun _ _ ↦ LAdaptiveBasis.singleQubitCrossTerm_le_one _ _ _)
                · exact le_rfl
        have hcnt : (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if (min s t, max s t) ∈ E then (1 : ℝ) else 0) = 2 * (E.card : ℝ) := by
          have h1 : (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              if (min s t, max s t) ∈ E then (1 : ℝ) else 0) =
              ∑ e ∈ E, ((1 : ℝ) + 1) := by
            rw [Finset.sum_sigma' Finset.univ (fun s : Fin N ↦ Finset.univ.erase s)
              (fun s t ↦ if (min s t, max s t) ∈ E then (1 : ℝ) else 0)]
            have hbij : ∑ p ∈ (Finset.univ.sigma fun s : Fin N ↦ Finset.univ.erase s).filter
                  (fun p ↦ (min p.1 p.2, max p.1 p.2) ∈ E), (1 : ℝ) =
                ∑ _e ∈ E, ((1 : ℝ) + 1) := by
              have hcard_eq : ((Finset.univ.sigma fun s : Fin N ↦ Finset.univ.erase s).filter
                  (fun p ↦ (min p.1 p.2, max p.1 p.2) ∈ E)).card = 2 * E.card := by
                rw [← Fintype.card_bool, ← Finset.card_univ (α := Bool), ← Finset.card_product]
                refine Finset.card_bij
                  (fun p _ ↦ (p.1 < p.2, (min p.1 p.2, max p.1 p.2))) ?_ ?_ ?_
                · intro p hp
                  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
                    at hp ⊢
                  exact hp.2
                · intro p₁ hp₁ p₂ hp₂ heq
                  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
                    Finset.mem_erase] at hp₁ hp₂
                  have hdir := congr_arg Prod.fst heq
                  have hpair := congr_arg Prod.snd heq
                  have hmin := congr_arg Prod.fst hpair
                  have hmax := congr_arg Prod.snd hpair
                  rcases lt_or_gt_of_ne hp₁.1.1.symm with h1 | h1
                  · have h2 : p₂.1 < p₂.2 := by simpa [h1] using hdir.symm
                    rw [min_eq_left h1.le, min_eq_left h2.le] at hmin
                    rw [max_eq_right h1.le, max_eq_right h2.le] at hmax
                    exact Sigma.ext hmin (heq_of_eq hmax)
                  · have h2 : p₂.2 < p₂.1 := by
                      have : ¬(p₂.1 < p₂.2) := by simpa [not_lt.mpr h1.le] using hdir.symm
                      exact lt_of_le_of_ne (not_lt.mp this) hp₂.1.1
                    rw [min_eq_right h1.le, min_eq_right h2.le] at hmin
                    rw [max_eq_left h1.le, max_eq_left h2.le] at hmax
                    exact Sigma.ext hmax (heq_of_eq hmin)
                · intro ⟨b, e⟩ hbe
                  simp only [Finset.mem_product, Finset.mem_univ, true_and] at hbe
                  have hlt := (Finset.mem_filter.mp hbe).2.1
                  cases b
                  · refine ⟨⟨e.2, e.1⟩, ?_, ?_⟩
                    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
                        Finset.mem_erase, and_true]
                      refine ⟨ne_of_lt hlt, ?_⟩
                      rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hbe
                    · simp [not_lt.mpr hlt.le, min_eq_right hlt.le, max_eq_left hlt.le]
                  · refine ⟨⟨e.1, e.2⟩, ?_, ?_⟩
                    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
                        Finset.mem_erase, and_true]
                      refine ⟨ne_of_gt hlt, ?_⟩
                      rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hbe
                    · simp [hlt, min_eq_left hlt.le, max_eq_right hlt.le]
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_eq, Nat.cast_mul,
                Nat.cast_ofNat]
              ring
            rw [← Finset.sum_filter]
            exact hbij
          rw [h1, Finset.sum_const, nsmul_eq_mul]; ring
        have hE2_r : (E.card : ℝ) ≤ 2 := by exact_mod_cast hE2
        linarith
      · -- `E.card = 3`, and `E` cannot be a non-triangle triple, so `E` IS a triangle `K₃`!
        have hE3 : E.card = 3 := by omega
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
        obtain ⟨e₂, he₂'⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem he₁]; omega : 0 < (E.erase e₁).card)
        have he₂ := Finset.mem_of_mem_erase he₂'
        have h12 : e₁ ≠ e₂ := (Finset.ne_of_mem_erase he₂').symm
        obtain ⟨e₃, he₃'⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem he₂', Finset.card_erase_of_mem he₁]
          omega : 0 < ((E.erase e₁).erase e₂).card)
        have he₃ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₃')
        have h23 : e₂ ≠ e₃ := (Finset.ne_of_mem_erase he₃').symm
        have h13 : e₁ ≠ e₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he₃')).symm
        have hE_eq : E = {e₁, e₂, e₃} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton, hE3]
        let T := tripleVerts e₁ e₂ e₃
        have hT_le3 : T.card ≤ 3 := by
          by_contra hgt
          push Not at hgt
          have hqmem : (e₁, e₂, e₃) ∈ Triples := by
            simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(Finset.mem_filter.mp he₁).2.1, (Finset.mem_filter.mp he₂).2.1,
              (Finset.mem_filter.mp he₃).2.1, h12, h13, h23, hgt⟩
          exact hno_nontri (e₁, e₂, e₃) hqmem ⟨he₁, he₂, he₃⟩
        have hsub : E ⊆ (T ×ˢ T).filter fun p : Fin N × Fin N ↦ p.1 < p.2 := by
          intro e he
          rw [hE_eq] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          simp only [Finset.mem_filter, Finset.mem_product, T]
          rcases he with rfl | rfl | rfl
          · exact ⟨⟨mem_tripleVerts_fst₁ _ _ _, mem_tripleVerts_snd₁ _ _ _⟩,
              (Finset.mem_filter.mp he₁).2.1⟩
          · exact ⟨⟨mem_tripleVerts_fst₂ _ _ _, mem_tripleVerts_snd₂ _ _ _⟩,
              (Finset.mem_filter.mp he₂).2.1⟩
          · exact ⟨⟨mem_tripleVerts_fst₃ _ _ _, mem_tripleVerts_snd₃ _ _ _⟩,
              (Finset.mem_filter.mp he₃).2.1⟩
        have hT_ge3 : 3 ≤ T.card := by
          by_contra hlt
          push Not at hlt
          have hpair_le : ((T ×ˢ T).filter fun p : Fin N × Fin N ↦ p.1 < p.2).card ≤ 1 := by
            have hTle2 : T.card ≤ 2 := by omega
            interval_cases hTcard : T.card
            · have hTe : T = ∅ := Finset.card_eq_zero.mp hTcard
              simp [hTe]
            · obtain ⟨a, hTa⟩ := Finset.card_eq_one.mp hTcard
              rw [hTa]
              exact (Finset.card_filter_le _ _).trans (by simp)
            · obtain ⟨a, b, _, hTab⟩ := Finset.card_eq_two.mp hTcard
              rw [hTab]
              have hsub1 : (({a, b} ×ˢ {a, b} : Finset (Fin N × Fin N)).filter
                  fun p ↦ p.1 < p.2) ⊆ {(min a b, max a b)} := by
                intro p hp
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                  Finset.mem_singleton] at hp ⊢
                rcases hp.1.1 with h1' | h1' <;> rcases hp.1.2 with h2' | h2'
                · exact (ne_of_lt hp.2 (h1'.trans h2'.symm)).elim
                · have hlt' : a < b := h1' ▸ h2' ▸ hp.2
                  exact Prod.ext (by rw [h1', min_eq_left hlt'.le])
                    (by rw [h2', max_eq_right hlt'.le])
                · have hlt' : b < a := h1' ▸ h2' ▸ hp.2
                  exact Prod.ext (by rw [h1', min_eq_right hlt'.le])
                    (by rw [h2', max_eq_left hlt'.le])
                · exact (ne_of_lt hp.2 (h1'.trans h2'.symm)).elim
              exact (Finset.card_le_card hsub1).trans (by simp)
          have := Finset.card_le_card hsub
          omega
        have hT3 : T.card = 3 := by omega
        -- Since `E ⊆ strictPairs(T)` and `E.card = 3 ≥ strictPairs(T).card`, `E = strictPairs(T)`!
        have hE_eq_T : E = (T ×ˢ T).filter fun p : Fin N × Fin N ↦ p.1 < p.2 :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [hE3]; exact card_strictPairs_of_card_le_three hT_le3)
        -- Hence `(min s t, max s t) ∈ E ↔ s ∈ T ∧ t ∈ T` for `s ≠ t`!
        have hsum_eq_T : ∀ x : Fin n → Bool,
            (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              if (min s t, max s t) ∈ E then
                inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                  inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)
              else 0) =
            ∑ s ∈ T, ∑ t ∈ T.erase s,
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x) := by
          intro x
          have hmem_iff : ∀ s t : Fin N, t ≠ s →
              ((min s t, max s t) ∈ E ↔ s ∈ T ∧ t ∈ T) := by
            intro s t hts
            rw [hE_eq_T, Finset.mem_filter, Finset.mem_product]
            have hlt : min s t < max s t := by
              rcases lt_or_gt_of_ne hts.symm with h | h
              · rw [min_eq_left h.le, max_eq_right h.le]; exact h
              · rw [min_eq_right h.le, max_eq_left h.le]; exact h
            constructor
            · rintro ⟨⟨hm, hM⟩, _⟩
              rcases le_total s t with h | h
              · rw [min_eq_left h] at hm; rw [max_eq_right h] at hM; exact ⟨hm, hM⟩
              · rw [min_eq_right h] at hm; rw [max_eq_left h] at hM; exact ⟨hM, hm⟩
            · rintro ⟨hs, ht⟩
              refine ⟨?_, hlt⟩
              rcases le_total s t with h | h
              · rw [min_eq_left h, max_eq_right h]; exact ⟨hs, ht⟩
              · rw [min_eq_right h, max_eq_left h]; exact ⟨ht, hs⟩
          rw [← Finset.sum_subset (Finset.subset_univ T) (fun s _ hs ↦ by
            exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h ↦
              (hs ((hmem_iff s t (Finset.ne_of_mem_erase ht)).mp h).1).elim)]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Finset.sum_subset (Finset.erase_subset_erase s (Finset.subset_univ T))
            (fun t ht hnot ↦ by
              have hts := Finset.ne_of_mem_erase ht
              have htT : t ∉ T := fun h ↦ hnot (Finset.mem_erase.mpr ⟨hts, h⟩)
              exact ite_eq_right_iff.mpr fun h ↦ (htT ((hmem_iff s t hts).mp h).2).elim)]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hts := Finset.ne_of_mem_erase ht
          have htT := Finset.mem_of_mem_erase ht
          exact ite_eq_left_iff.mpr fun nh ↦ (nh ((hmem_iff s t hts).mpr ⟨hs, htT⟩)).elim
        simp_rw [hsum_eq_T]
        have htri := triangle_cross_term_le B.toOrthonormalBasis
          (fun s ↦ codewordState (C s)) (fun s ↦ norm_codewordState (C s)) T hT3
        -- Under `GoodPairwiseDist C`, each off-diagonal overlap in `T` is `≤ 2^{-n/3} ≤ 1/4`.
        have hov : ∑ s ∈ T, ∑ t ∈ T.erase s,
            ‖inner ℂ (codewordState (C t)) (codewordState (C s))‖ ≤ 3 / 2 := by
          have hpair : ∀ s ∈ T, ∀ t ∈ T.erase s,
              ‖inner ℂ (codewordState (C t)) (codewordState (C s))‖ ≤ (1 / 4 : ℝ) := by
            intro s _ t ht
            have hts := Finset.ne_of_mem_erase ht
            have hd := goodPairwiseDist_iff.mp hDist t s hts
            rw [norm_inner_codewordState, ← Real.rpow_natCast]
            calc ((Real.sqrt 3)⁻¹ : ℝ) ^ (codeHammingDist (C t) (C s) : ℝ)
                ≤ ((Real.sqrt 3)⁻¹ : ℝ) ^ ((n : ℝ) / 2) := by
                  have hlt1 : (Real.sqrt 3)⁻¹ ≤ (1 : ℝ) := by
                    rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
                    have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
                      rw [Real.sq_sqrt (by norm_num)]; norm_num
                    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 hd
              _ = (3 : ℝ) ^ (-(n : ℝ) / 4) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
                  congr 1; ring
              _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) := rpow_three_neg_quarter_le_two_neg_third n
              _ ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
              _ = 1 / 4 := by
                  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          calc ∑ s ∈ T, ∑ t ∈ T.erase s,
                ‖inner ℂ (codewordState (C t)) (codewordState (C s))‖
              ≤ ∑ s ∈ T, ∑ _t ∈ T.erase s, (1 / 4 : ℝ) :=
                Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ hpair s hs t ht
            _ = 3 / 2 := by
                have hterm : ∀ s ∈ T, ∑ _t ∈ T.erase s, (1 / 4 : ℝ) = 1 / 2 := by
                  intro s hs
                  rw [Finset.sum_const, Finset.card_erase_of_mem hs, hT3, nsmul_eq_mul]
                  norm_num
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT3, nsmul_eq_mul]
                norm_num
        linarith
    linarith
  -- Step 2: Good event `{C | GoodPairwiseDist C ∧ GoodTriples C}` has probability `≥ 9/10`.
  have hmono : (μ.toOuterMeasure {C | GoodPairwiseDist C ∧ GoodTriples C}).toReal ≤
      (μ.toOuterMeasure {C | GoodPairwiseDist C ∧
        1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2 ∧
        ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10) ∧
        ∀ B : LAdaptiveBasis n (Nat.floor ((n : ℝ) / (10 : ℝ) ^ 8)),
          ∑ x : Fin n → Bool,
            ‖∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤ 5}).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun C ⟨hD, hT⟩ ↦ ?_)
    have habs := abs_le.mp (abs_norm_sq_codeVector_sub_one_le hD)
    exact ⟨hD, by linarith, by linarith, hdet C hD hT⟩
  refine le_trans ?_ hmono
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {C | GoodPairwiseDist C ∧ GoodTriples C}
  suffices hfail : (μ.toOuterMeasure {C | GoodPairwiseDist C ∧ GoodTriples C}ᶜ).toReal ≤ 1 / 10 by
    linarith
  let badPair (s t : Fin N) : Set (Fin N → Fin n → Fin 4) :=
    {C | (codeHammingDist (C s) (C t) : ℝ) ≤ (n : ℝ) / 2}
  let badTriple (q : (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N))
      (hq : q ∈ Triples) : Set (Fin N → Fin n → Fin 4) :=
    {C | ((Finset.univ.filter fun i : Fin n ↦
        (fun u : tripleVerts q.1 q.2.1 q.2.2 ↦ C u.1 i) = goodColor q hq).card : ℝ) ≤
      (n : ℝ) / 8192}
  have hunion : (μ.toOuterMeasure {C | GoodPairwiseDist C ∧ GoodTriples C}ᶜ).toReal ≤
      (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s, (μ.toOuterMeasure (badPair s t)).toReal) +
      ∑ q ∈ Triples.attach, (μ.toOuterMeasure (badTriple q.1 q.2)).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hswap1 : ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
          ∑ C : Fin N → Fin n → Fin 4, (if C ∈ badPair s t then (μ C).toReal else 0) =
        ∑ C : Fin N → Fin n → Fin 4, ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
          if C ∈ badPair s t then (μ C).toReal else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    have hswap2 : ∑ q ∈ Triples.attach,
          ∑ C : Fin N → Fin n → Fin 4, (if C ∈ badTriple q.1 q.2 then (μ C).toReal else 0) =
        ∑ C : Fin N → Fin n → Fin 4, ∑ q ∈ Triples.attach,
          if C ∈ badTriple q.1 q.2 then (μ C).toReal else 0 := Finset.sum_comm
    rw [hswap1, hswap2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    split_ifs with hC
    · have hnot : ¬(GoodPairwiseDist C ∧ GoodTriples C) := hC
      rw [not_and_or] at hnot
      rcases hnot with hnotD | hnotT
      · rw [goodPairwiseDist_iff] at hnotD
        push Not at hnotD
        obtain ⟨s₀, t₀, hne, hlt⟩ := hnotD
        have hmem_t : t₀ ∈ Finset.univ.erase s₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have h1 : (μ C).toReal ≤ ∑ t ∈ Finset.univ.erase s₀,
            if C ∈ badPair s₀ t then (μ C).toReal else 0 := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun t ↦ if C ∈ badPair s₀ t then (μ C).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hmem_t)
          split_ifs with hm
          · exact le_rfl
          · exact (hm hlt.le).elim
        have h2 : (μ C).toReal ≤ ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if C ∈ badPair s t then (μ C).toReal else 0 :=
          h1.trans (Finset.single_le_sum
            (f := fun s ↦ ∑ t ∈ Finset.univ.erase s, if C ∈ badPair s t then (μ C).toReal else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
            (Finset.mem_univ s₀))
        have h3 : 0 ≤ ∑ q ∈ Triples.attach, if C ∈ badTriple q.1 q.2 then (μ C).toReal else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        linarith
      · dsimp only [GoodTriples] at hnotT
        push Not at hnotT
        obtain ⟨q₀, hq₀, hle⟩ := hnotT
        have h1 : (μ C).toReal ≤ ∑ q ∈ Triples.attach,
            if C ∈ badTriple q.1 q.2 then (μ C).toReal else 0 := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun q : {q // q ∈ Triples} ↦ if C ∈ badTriple q.1 q.2 then (μ C).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_attach Triples ⟨q₀, hq₀⟩))
          split_ifs with hm
          · exact le_rfl
          · exact (hm hle).elim
        have h2 : 0 ≤ ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
            if C ∈ badPair s t then (μ C).toReal else 0 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        linarith
    · exact add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hterm1 : (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s, (μ.toOuterMeasure (badPair s t)).toReal) ≤
      (1 / 20 : ℝ) := by
    calc _ ≤ ∑ _s : Fin N, ∑ _t : Fin N, Real.exp (-(n : ℝ) / 8) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact (Finset.sum_le_sum fun t ht ↦
            uniform_pair_hamming_tail_le (Finset.ne_of_mem_erase ht).symm).trans
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _)
      _ = (N : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 8) := by
          simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
      _ ≤ ((2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10)) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 8) := by
          gcongr
          · exact codeSize_le_rpow n
          · simpa [neg_div] using exp_neg_le_two_rpow_neg (x := (n : ℝ) / 8) (by positivity)
      _ = (2 : ℝ) ^ ((2 / (10 : ℝ) ^ 10 - 1 / 8) * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      _ ≤ 1 / 20 := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hterm2 : (∑ q ∈ Triples.attach, (μ.toOuterMeasure (badTriple q.1 q.2)).toReal) ≤
      (1 / 20 : ℝ) := by
    have hcardT : (Triples.attach.card : ℝ) ≤ (N : ℝ) ^ 6 := by
      have hc : Triples.attach.card ≤ N ^ 6 := by
        rw [Finset.card_attach]
        calc Triples.card
            ≤ Fintype.card ((Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N)) :=
              Finset.card_le_univ _
          _ = N ^ 6 := by simp [Fintype.card_prod]; ring
      exact_mod_cast hc
    calc _ ≤ ∑ _q ∈ Triples.attach, Real.exp (-(n : ℝ) / 32768) :=
          Finset.sum_le_sum fun q _ ↦ nonTriangle_triple_tail_le (card_tripleVerts_le_six _ _ _) _
      _ = (Triples.attach.card : ℝ) * Real.exp (-(n : ℝ) / 32768) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 6 * (2 : ℝ) ^ (-(n : ℝ) / 32768) := by
          gcongr
          simpa [neg_div] using exp_neg_le_two_rpow_neg (x := (n : ℝ) / 32768) (by positivity)
      _ ≤ ((2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10)) ^ 6 * (2 : ℝ) ^ (-(n : ℝ) / 32768) := by
          gcongr; exact codeSize_le_rpow n
      _ = (2 : ℝ) ^ ((6 / (10 : ℝ) ^ 10 - 1 / 32768) * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      _ ≤ 1 / 20 := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

/-- **Lemma 5 (`lem:lower bound from concentration`, Section 3.2)**: For every `n ≥ 10¹¹` and
`N = ⌊2^{10⁻¹⁰ n}⌋`, a uniformly random code `C ∈ ({0, 1, 2, 3}^n)^N` satisfies the uniform
cross-term bound `∑_x |∑_{s ≠ t} ⟨φ_x | ψ_{c^s}⟩ ⟨ψ_{c^t} | φ_x⟩| ≤ 5` over all
`⌊10⁻⁸ n⌋`-adaptive bases with probability at least `0.9`. -/
theorem lower_bound_from_concentration {n : ℕ} (hn : 10 ^ 11 ≤ n) :
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (codeSize n) → Fin n → Fin 4)).toOuterMeasure
        {C | ∀ B : LAdaptiveBasis n (Nat.floor ((n : ℝ) / (10 : ℝ) ^ 8)),
          ∑ x : Fin n → Bool,
            ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤ 5}).toReal := by
  refine (lower_bound_from_concentration_strong hn).trans ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  exact MeasureTheory.measure_mono fun _ h ↦ h.2.2.2

/-! ### Multi-copy `ℓ`-adaptive algorithms and TV coupling -/

/-- A `T`-copy `ℓ`-adaptive certification algorithm (Section 1 & Section 3.3):
on each copy `t ∈ Fin T`, it adaptively selects an `ℓ`-adaptive orthonormal basis
`chooseBasis t hist` based on all prior measurement outcomes `hist : Fin t → (Fin n → Bool)`,
measures copy `t` in that basis, and after all `T` copies applies a randomized decision kernel
`decide : (Fin T → (Fin n → Bool)) → PMF Bool`. -/
structure LAdaptiveAlgorithm (n ℓ T : ℕ) where
  /-- Adaptive choice of `ℓ`-adaptive basis on copy `t` given prior measurement transcript. -/
  chooseBasis : (t : Fin T) → (Fin t → (Fin n → Bool)) → LAdaptiveBasis n ℓ
  /-- Randomized final decision (`true` = Accept, `false` = Reject) given the full transcript. -/
  decide : (Fin T → (Fin n → Bool)) → PMF Bool

namespace LAdaptiveAlgorithm

/-- Measurement transcript distribution after the first `k ≤ T` copies of density matrix `ρ`. -/
noncomputable def transcript {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) :
    (k : ℕ) → k ≤ T → PMF (Fin k → (Fin n → Bool))
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk =>
    (A.transcript ρ hρ k (Nat.le_of_succ_le hk)).bind fun hist ↦
      ((A.chooseBasis ⟨k, hk⟩ hist).toPOVM.measureDensity ρ hρ).map (Fin.snoc hist)

/-- Final output distribution (`true` = Accept, `false` = Reject) of `A` on `T` copies of `ρ`. -/
noncomputable def run {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) : PMF Bool :=
  (A.transcript ρ hρ T le_rfl).bind A.decide

/-- Balanced distinguishing success probability of `A` between `ρ₁` (`true`) and `ρ₂` (`false`):
`(Pr[A(ρ₁) = true] + Pr[A(ρ₂) = false]) / 2`. -/
noncomputable def distinguishProb {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    (ρ₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (h₁ : IsDensityMatrix ρ₁)
    (ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (h₂ : IsDensityMatrix ρ₂) : ℝ :=
  (((A.run ρ₁ h₁) true).toReal + ((A.run ρ₂ h₂) false).toReal) / 2

private theorem pmf_bool_sum_toReal (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  have h' := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'

/-- Any distinguishing probability is at most `1`. -/
theorem distinguishProb_le_one {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    {ρ₁ ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    A.distinguishProb ρ₁ h₁ ρ₂ h₂ ≤ 1 := by
  unfold distinguishProb
  have h1 := pmf_bool_sum_toReal (A.run ρ₁ h₁)
  have h2 := pmf_bool_sum_toReal (A.run ρ₂ h₂)
  linarith [ENNReal.toReal_nonneg (a := (A.run ρ₁ h₁) false),
    ENNReal.toReal_nonneg (a := (A.run ρ₂ h₂) true)]

/-- Distinguishing probability is bounded by `1/2 + d_TV(A(ρ₁), A(ρ₂)) / 2`. -/
theorem distinguishProb_le_half_add_dist {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    {ρ₁ ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    A.distinguishProb ρ₁ h₁ ρ₂ h₂ ≤ 1 / 2 + dist (A.run ρ₁ h₁) (A.run ρ₂ h₂) / 2 := by
  unfold distinguishProb
  have h2 := pmf_bool_sum_toReal (A.run ρ₂ h₂)
  have hdist : dist (A.run ρ₁ h₁) (A.run ρ₂ h₂) =
      (|((A.run ρ₁ h₁) false).toReal - ((A.run ρ₂ h₂) false).toReal| +
        |((A.run ρ₁ h₁) true).toReal - ((A.run ρ₂ h₂) true).toReal|) / 2 := by
    rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, add_comm]
  have h1 := pmf_bool_sum_toReal (A.run ρ₁ h₁)
  have habs_eq : |((A.run ρ₁ h₁) false).toReal - ((A.run ρ₂ h₂) false).toReal| =
      |((A.run ρ₁ h₁) true).toReal - ((A.run ρ₂ h₂) true).toReal| := by
    rw [show ((A.run ρ₁ h₁) false).toReal - ((A.run ρ₂ h₂) false).toReal =
      -(((A.run ρ₁ h₁) true).toReal - ((A.run ρ₂ h₂) true).toReal) by linarith, abs_neg]
  have hle : ((A.run ρ₁ h₁) true).toReal - ((A.run ρ₂ h₂) true).toReal ≤
      |((A.run ρ₁ h₁) true).toReal - ((A.run ρ₂ h₂) true).toReal| := le_abs_self _
  linarith

/-- Adaptive multi-copy TV coupling: if every single-copy `ℓ`-adaptive basis has TV distance at
most `ε` between `ρ₁` and `ρ₂`, then after `k` adaptive copies `d_TV ≤ k * ε`. -/
theorem dist_transcript_le_mul {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    {ρ₁ ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) {ε : ℝ}
    (hstep : ∀ B : LAdaptiveBasis n ℓ,
      dist (B.toPOVM.measureDensity ρ₁ h₁) (B.toPOVM.measureDensity ρ₂ h₂) ≤ ε) :
    ∀ (k : ℕ) (hk : k ≤ T),
      dist (A.transcript ρ₁ h₁ k hk) (A.transcript ρ₂ h₂ k hk) ≤ (k : ℝ) * ε := by
  intro k
  induction k with
  | zero =>
    intro _; simp [transcript]
  | succ k ih =>
    intro hk
    let p := A.transcript ρ₁ h₁ k (Nat.le_of_succ_le hk)
    let q := A.transcript ρ₂ h₂ k (Nat.le_of_succ_le hk)
    let f : (Fin k → (Fin n → Bool)) → PMF (Fin n → Bool) :=
      fun hist ↦ (A.chooseBasis ⟨k, hk⟩ hist).toPOVM.measureDensity ρ₁ h₁
    let g : (Fin k → (Fin n → Bool)) → PMF (Fin n → Bool) :=
      fun hist ↦ (A.chooseBasis ⟨k, hk⟩ hist).toPOVM.measureDensity ρ₂ h₂
    let snocPair : (Fin k → (Fin n → Bool)) × (Fin n → Bool) → (Fin (k + 1) → (Fin n → Bool)) :=
      fun r ↦ Fin.snoc r.1 r.2
    have hmap_p : (p.bind fun hist ↦ (f hist).map (hist, ·)).map snocPair =
        A.transcript ρ₁ h₁ (k + 1) hk := by
      rw [PMF.map_bind]
      refine congrArg (p.bind ·) (funext fun hist ↦ ?_)
      rw [PMF.map_comp]; rfl
    have hmap_q : (q.bind fun hist ↦ (g hist).map (hist, ·)).map snocPair =
        A.transcript ρ₂ h₂ (k + 1) hk := by
      rw [PMF.map_bind]
      refine congrArg (q.bind ·) (funext fun hist ↦ ?_)
      rw [PMF.map_comp]; rfl
    have hsum_q : ∑ hist : Fin k → (Fin n → Bool), (q hist).toReal = 1 := by
      have h := q.tsum_coe
      rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), ENNReal.toReal_one] at h'
    calc dist (A.transcript ρ₁ h₁ (k + 1) hk) (A.transcript ρ₂ h₂ (k + 1) hk)
        = dist ((p.bind fun hist ↦ (f hist).map (hist, ·)).map snocPair)
            ((q.bind fun hist ↦ (g hist).map (hist, ·)).map snocPair) := by
          rw [hmap_p, hmap_q]
      _ ≤ dist (p.bind fun hist ↦ (f hist).map (hist, ·))
            (q.bind fun hist ↦ (g hist).map (hist, ·)) :=
          Cslib.Probability.PMF.dist_map_le _ _ snocPair
      _ ≤ dist (p.bind fun hist ↦ (f hist).map (hist, ·))
            (q.bind fun hist ↦ (f hist).map (hist, ·)) +
          dist (q.bind fun hist ↦ (f hist).map (hist, ·))
            (q.bind fun hist ↦ (g hist).map (hist, ·)) := dist_triangle _ _ _
      _ ≤ dist p q + ∑ hist, (q hist).toReal * dist (f hist) (g hist) := by
          rw [Cslib.Probability.PMF.dist_bind_pair]
          exact add_le_add
            (Cslib.Probability.PMF.dist_bind_le p q fun hist ↦ (f hist).map (hist, ·)) le_rfl
      _ ≤ (k : ℝ) * ε + ∑ hist, (q hist).toReal * ε := by
          refine add_le_add (ih (Nat.le_of_succ_le hk)) (Finset.sum_le_sum fun hist _ ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hstep (A.chooseBasis ⟨k, hk⟩ hist)) ENNReal.toReal_nonneg
      _ = ((k + 1 : ℕ) : ℝ) * ε := by
          rw [← Finset.sum_mul, hsum_q, one_mul]; push_cast; ring

/-- Output TV distance of a `T`-copy `ℓ`-adaptive algorithm is at most `T * ε`. -/
theorem dist_run_le_mul {n ℓ T : ℕ} (A : LAdaptiveAlgorithm n ℓ T)
    {ρ₁ ρ₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) {ε : ℝ}
    (hstep : ∀ B : LAdaptiveBasis n ℓ,
      dist (B.toPOVM.measureDensity ρ₁ h₁) (B.toPOVM.measureDensity ρ₂ h₂) ≤ ε) :
    dist (A.run ρ₁ h₁) (A.run ρ₂ h₂) ≤ (T : ℝ) * ε :=
  (Cslib.Probability.PMF.dist_bind_le _ _ A.decide).trans
    (A.dist_transcript_le_mul h₁ h₂ hstep T le_rfl)

end LAdaptiveAlgorithm

/-! ### Theorem 3 (`prop:lower bound`): Exponential copy-complexity lower bound -/

/-- A set with positive `toOuterMeasure.toReal` under a PMF is nonempty. -/
private theorem exists_of_toOuterMeasure_toReal_pos {α : Type*}
    (p : PMF α) {S : Set α} (hpos : 0 < (p.toOuterMeasure S).toReal) : ∃ a, a ∈ S := by
  by_contra hnone
  push Not at hnone
  have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr hnone
  rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

/-- Explicit universal constants for **Theorem 3 (`prop:lower bound`)**, proved for every
`n ≥ 10¹¹` using the hard SIC-POVM code pair `(|ψ_C⟩, ρ_C)`. -/
theorem adaptive_certification_lower_bound_of_ge {n : ℕ} (hn : 10 ^ 11 ≤ n) :
    ∃ (hyp : Qubits n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      ∃ (hhyp : ‖hyp‖ = 1) (hρ : IsDensityMatrix ρ),
        pureStateFidelity hyp ρ ≤ (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (n : ℝ)) ∧
        ∀ (T : ℕ) (A : LAdaptiveAlgorithm n (Nat.floor (((1 / (10 : ℝ) ^ 8) : ℝ) * (n : ℝ))) T),
          1 / 2 + (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) ≤
            A.distinguishProb (pureState hyp) (isDensityMatrix_pureState hhyp) ρ hρ →
          (2 : ℝ) ^ ((1 / (10 : ℝ) ^ 11) * (n : ℝ)) ≤ (T : ℝ) := by
  have hprob := lower_bound_from_concentration_strong hn
  obtain ⟨C, hDist, hnorm_lo, hnorm_hi, hcross⟩ := exists_of_toOuterMeasure_toReal_pos _
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 10) hprob)
  have hNpos := codeSize_pos n
  have hNreal : (0 : ℝ) < (codeSize n : ℝ) := Nat.cast_pos.mpr hNpos
  have hn_real : (10 : ℝ) ^ 11 ≤ (n : ℝ) := by exact_mod_cast hn
  have hhalf := half_rpow_le_codeSize n
  have hinvN : (codeSize n : ℝ)⁻¹ ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10) := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ hNreal]
    have : (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) > 0 := by positivity
    rw [div_mul_eq_mul_div, one_le_div this]
    linarith
  refine ⟨codePureState C, codeMixedState C, norm_codePureState C,
    isDensityMatrix_codeMixedState hNpos C, ?_, ?_⟩
  · -- Fidelity `≤ 8 / N ≤ 16 * 2^{-n / 10^10} ≤ 2^{-n / 10^11}`
    have hfid := pureStateFidelity_codePureState_codeMixedState_le (by omega) hDist
    calc pureStateFidelity (codePureState C) (codeMixedState C)
        ≤ 8 / (codeSize n : ℝ) := hfid
      _ = 8 * (codeSize n : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 8 * (2 * (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10)) := by gcongr
      _ = (2 : ℝ) ^ ((4 : ℝ) + (-(n : ℝ) / (10 : ℝ) ^ 10)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
      _ ≤ (2 : ℝ) ^ (-(1 / (10 : ℝ) ^ 11) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  · intro T A hsucc
    have hfloor_eq : Nat.floor (((1 / (10 : ℝ) ^ 8) : ℝ) * (n : ℝ)) =
        Nat.floor ((n : ℝ) / (10 : ℝ) ^ 8) := by congr 1; ring
    have hsingle : ∀ B : LAdaptiveBasis n (Nat.floor (((1 / (10 : ℝ) ^ 8) : ℝ) * (n : ℝ))),
        dist (B.toPOVM.measureDensity (pureState (codePureState C))
            (isDensityMatrix_pureState (norm_codePureState C)))
          (B.toPOVM.measureDensity (codeMixedState C)
            (isDensityMatrix_codeMixedState hNpos C)) ≤
        (2 : ℝ) ^ (-(5 / (10 : ℝ) ^ 11) * (n : ℝ)) := by
      intro B
      let B' : LAdaptiveBasis n (Nat.floor ((n : ℝ) / (10 : ℝ) ^ 8)) :=
        ⟨B.adaptSet, hfloor_eq ▸ B.card_le, B.nonAdaptBasis, B.adaptBasis⟩
      have htv := distinguishing_tv_le_cross_terms (by omega) B.toOrthonormalBasis C
        hnorm_lo hnorm_hi
      have hBeq : ∀ x : Fin n → Bool, B.toOrthonormalBasis x = B'.toOrthonormalBasis x := by
        intro x
        rw [LAdaptiveBasis.toOrthonormalBasis_apply, LAdaptiveBasis.toOrthonormalBasis_apply]
        ext y
        simp [LAdaptiveBasis.basisVec_ofLp, B']
      have h5 : ∑ x : Fin n → Bool,
            ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
              inner ℂ (B.toOrthonormalBasis x) (codewordState (C s)) *
                inner ℂ (codewordState (C t)) (B.toOrthonormalBasis x)‖ ≤ 5 := by
        simpa only [hBeq] using hcross B'
      have h2_10000 : (2 : ℝ) ^ (-(n : ℝ) / 10000) ≤ (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      rw [B.toPOVM_eq]
      calc dist ((povmOfOrthonormalBasis B.toOrthonormalBasis).measureDensity
              (pureState (codePureState C))
              (isDensityMatrix_pureState (norm_codePureState C)))
            ((povmOfOrthonormalBasis B.toOrthonormalBasis).measureDensity (codeMixedState C)
              (isDensityMatrix_codeMixedState hNpos C))
          ≤ (codeSize n : ℝ)⁻¹ * 5 + (2 : ℝ) ^ (-(n : ℝ) / 10000) := by
            refine htv.trans (add_le_add ?_ le_rfl)
            exact mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hNreal.le)
        _ ≤ (2 * (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10)) * 5 +
              (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10) := by gcongr
        _ ≤ 16 * (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10) := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / (10 : ℝ) ^ 10) := by positivity
            linarith
        _ = (2 : ℝ) ^ ((4 : ℝ) + (-(n : ℝ) / (10 : ℝ) ^ 10)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ (2 : ℝ) ^ (-(5 / (10 : ℝ) ^ 11) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have hrun := A.dist_run_le_mul (isDensityMatrix_pureState (norm_codePureState C))
      (isDensityMatrix_codeMixedState hNpos C) hsingle
    have hdist_bnd := A.distinguishProb_le_half_add_dist
      (isDensityMatrix_pureState (norm_codePureState C))
      (isDensityMatrix_codeMixedState hNpos C)
    have hT_mul : (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) ≤
        (T : ℝ) * (2 : ℝ) ^ (-(5 / (10 : ℝ) ^ 11) * (n : ℝ)) := by
      have hnn : 0 ≤ (T : ℝ) * (2 : ℝ) ^ (-(5 / (10 : ℝ) ^ 11) * (n : ℝ)) := by positivity
      linarith
    have hpos_rhs : 0 < (2 : ℝ) ^ (-(5 / (10 : ℝ) ^ 11) * (n : ℝ)) := by positivity
    calc (2 : ℝ) ^ ((1 / (10 : ℝ) ^ 11) * (n : ℝ))
        ≤ (2 : ℝ) ^ ((9 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      _ = (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) /
            (2 : ℝ) ^ (-(5 / (10 : ℝ) ^ 11) * (n : ℝ)) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
      _ ≤ (T : ℝ) := (div_le_iff₀ hpos_rhs).mpr hT_mul

/-- **Theorem 3 (`prop:lower bound`, Section 1 & Section 3.3)**: There exist universal constants
`c₁, c₂, c₃, c₄ > 0` such that for every `n ≥ 1`, there exist a pure `n`-qubit state `|hyp⟩` and
an `n`-qubit mixed state `ρ` with `⟨hyp|ρ|hyp⟩ ≤ 2^{-c₁ n}`, such that any `⌊c₂ n⌋`-adaptive
algorithm distinguishing `|hyp⟩⟨hyp|` from `ρ` with probability at least `1/2 + 2^{-c₃ n}` must
use at least `2^{c₄ n}` copies. -/
theorem adaptive_certification_lower_bound :
    ∃ c₁ c₂ c₃ c₄ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (hyp : Qubits n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
          ∃ (hhyp : ‖hyp‖ = 1) (hρ : IsDensityMatrix ρ),
            pureStateFidelity hyp ρ ≤ (2 : ℝ) ^ (-c₁ * (n : ℝ)) ∧
            ∀ (T : ℕ) (A : LAdaptiveAlgorithm n (Nat.floor (c₂ * (n : ℝ))) T),
              1 / 2 + (2 : ℝ) ^ (-c₃ * (n : ℝ)) ≤
                A.distinguishProb (pureState hyp) (isDensityMatrix_pureState hhyp) ρ hρ →
              (2 : ℝ) ^ (c₄ * (n : ℝ)) ≤ (T : ℝ) := by
  refine ⟨1 / (10 : ℝ) ^ 11, 1 / (10 : ℝ) ^ 8, 1 / (2 * (10 : ℝ) ^ 11), 1 / (10 : ℝ) ^ 11,
    by positivity, by positivity, by positivity, by positivity, fun n hn ↦ ?_⟩
  by_cases hlarge : 10 ^ 11 ≤ n
  · obtain ⟨hyp, ρ, hhyp, hρ, hfid, hlb⟩ := adaptive_certification_lower_bound_of_ge hlarge
    exact ⟨hyp, ρ, hhyp, hρ, hfid, hlb⟩
  · push Not at hlarge
    let hyp : Qubits n := ket (fun _ ↦ false)
    let ketAll1 : Qubits n := ket (fun _ ↦ true)
    refine ⟨hyp, pureState ketAll1, norm_ket _, isDensityMatrix_pureState (norm_ket _), ?_, ?_⟩
    · rw [pureStateFidelity_pureState]
      have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦ by
        have := congr_fun h ⟨0, by omega⟩; exact Bool.false_ne_true this
      have h0 : inner ℂ hyp ketAll1 = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : x = fun _ ↦ false
        · subst hx; simp [hyp, ketAll1, ket_apply, hne]
        · simp [hyp, ket_apply, hx]
      rw [h0, norm_zero, zero_pow two_ne_zero]
      positivity
    · intro T A hsucc
      have hle1 := A.distinguishProb_le_one
        (isDensityMatrix_pureState (norm_ket (fun _ : Fin n ↦ false)))
        (isDensityMatrix_pureState (norm_ket (fun _ : Fin n ↦ true)))
      have hn_lt : (n : ℝ) < (10 : ℝ) ^ 11 := by exact_mod_cast hlarge
      have hexp_gt : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) := by
        have hgt_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) <
            (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
        have hsq : ((1 / 2 : ℝ)) ^ 2 < ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have hhalf_lt : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
        exact hhalf_lt.trans hgt_half
      linarith

/-- Non-vacuity companion for **Theorem 3 (`prop:lower bound`)**: for every `n ≥ 4 · 10¹¹`, the
distinguishing threshold `1/2 + 2^{-c₃ n}` is strictly below `1` (at most `3/4`), confirming that
the lower-bound hypothesis is non-vacuous in the asymptotic regime. -/
theorem adaptive_certification_lower_bound_nonvacuous_regime {n : ℕ} (hn : 4 * 10 ^ 11 ≤ n) :
    (1 / 2 : ℝ) + (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) ≤ 3 / 4 := by
  have hn_real : 4 * (10 : ℝ) ^ 11 ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (2 : ℝ) ^ (-(1 / (2 * (10 : ℝ) ^ 11)) * (n : ℝ)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

/-! ### Joint non-vacuity witnesses for main theorems (Theorems 1, 2, 3, and 4) -/

/-- Non-degenerate 2-qubit joint non-vacuity witness for **Theorem 1** (`certify_with_repetitions`),
**Theorem 2** (`certify_single_copy`), and **Theorem 4** (`subtest_accept_ge` /
`subtest_reject_ge`). -/
private example :
    ∃ (hyp : Qubits 2) (ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ),
      ‖hyp‖ = 1 ∧ IsDensityMatrix ρ ∧
      pureStateFidelity hyp ρ < 1 ∧ 0 < pureStateFidelity hyp ρ ∧
      (certifyCopies 2 (1 / 4) (1 / 4) : ℝ) ≤
        35 * (2 : ℝ) * ((1 / 4 : ℝ)⁻¹) * Real.log (1 / (1 / 4 : ℝ)) ∧
      pureStateFidelity hyp ρ ≤ (certifySingleCopyPOVM 2 (stateOracle hyp)).densityProb ρ true ∧
      (1 - pureStateFidelity hyp ρ) / 2 ≤
        (certifySingleCopyPOVM 2 (stateOracle hyp)).densityProb ρ false := by
  let hyp : Qubits 2 := ket (fun _ ↦ false)
  let lab : Qubits 2 := tensorHead ketPlus (ket (fun _ : Fin 1 ↦ false))
  have hhyp : ‖hyp‖ = 1 := norm_ket _
  have hlab : ‖lab‖ = 1 := by
    rw [norm_tensorHead, norm_ketPlus, norm_ket, mul_one]
  have hfid : pureStateFidelity hyp (pureState lab) = 1 / 2 := by
    rw [pureStateFidelity_pureState]
    have hinner : inner ℂ hyp lab = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [PiLp.inner_apply]
      have h00 : (fun _ : Fin 2 ↦ false) ∈ (Finset.univ : Finset (Fin 2 → Bool)) :=
        Finset.mem_univ _
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ false)]
      · have htail : Fin.tail (fun _ : Fin 2 ↦ false) = (fun _ : Fin 1 ↦ false) :=
          funext fun _ ↦ rfl
        simp [hyp, lab, ket_apply, tensorHead_ofLp, ketPlus_ofLp, htail, RCLike.inner_apply]
      · intro x _ hx; simp [hyp, ket_apply, hx]
      · intro h; exact (h h00).elim
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hmain := certify_single_copy 2 hhyp (isDensityMatrix_pureState hlab)
  have hrep := certify_with_repetitions 2 (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hhyp (isDensityMatrix_pureState hlab)
  exact ⟨hyp, pureState lab, hhyp, isDensityMatrix_pureState hlab,
    by linarith, by linarith, hrep.1, hmain.2.2.2.1, by simpa using hmain.2.2.2.2⟩

end Papers.arxiv_2506_11355
