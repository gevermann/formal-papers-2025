module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.BilinearRankBound
public import Papers.arxiv_2509_11322.PlanarBilinearize
public import Papers.arxiv_2509_11322.PlanarABPToCircuit
public import Papers.arxiv_2509_11322.TuranSeparator
public import Papers.arxiv_2509_11322.Superconcentrator

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headline Single-Output Planar Circuit and Planar ABP Lower Bounds

This module combines the bilinear separator rank bound (`BilinearRankBound`), planar
bilinearization (`PlanarBilinearize`), planar ABP-to-circuit simulation (`PlanarABPToCircuit`),
Turán's and Lipton–Tarjan's separator theorems (`TuranSeparator`, `LiptonTarjan`), and finite-field
approximate totally regular matrices (`Superconcentrator`) to prove all four headline single-output
lower bounds of the paper.

## Main results

* `planar_circuit_lower_bound` (`Theorem thm:planar-ckt` / `thm:planar-ckt1`,
  `planar-circuit.tex:94-169`, `intro.tex:59-64`): `L(yᵀ M x) ≥ C_p(yᵀ M x) = Ω(n log n)` for
  every totally regular matrix `M`.
* `ro_planar_circuit_lower_bound` (`Theorem thm:ro-planar-ckt` / `thm:planar-ckt2`,
  `ro-planar-circuits.tex:5-34`, `intro.tex:72-76`): `C_p^r(yᵀ M x) = Ω(n²)` for every totally
  regular matrix `M`.
* `ro_planar_lower_bound_smallfields` (`Theorem thm:ro-lb-smallfields`,
  `ro-planar-circuits.tex:57-59`): `Ω(n²)` read-once planar lower bound over finite fields `F`
  of cardinality `q = p²` (`p ≥ 17` prime).
* `planar_abp_lower_bound` (`Theorem abplowerbound` / `thm:planar-abp`,
  `planar-abps.tex:26-32`, `intro.tex:112-116`): `A_p(yᵀ M x) = Ω(n log n)` for every totally
  regular matrix `M`.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

section MainLowerBounds

variable {F : Type*} [Field F]

private lemma cube_le_nine_pow (k : ℕ) : k ^ 3 ≤ 9 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have h1 : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by
        have h2 : k + 1 ≤ 2 * k := by omega
        calc (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left h2 3
          _ = 8 * k ^ 3 := by ring
      calc (k + 1) ^ 3 ≤ 8 * k ^ 3 := h1
        _ ≤ 9 * k ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 9 * 9 ^ k := Nat.mul_le_mul_left 9 ih
        _ = 9 ^ (k + 1) := by rw [pow_succ']

private lemma circuit_size_pos_of_computes {ι : Type*} {f : MvPolynomial ι F}
    (Φ : ArithCircuit F ι) (hcomp : Φ.Computes f) : 1 ≤ Φ.size := by
  obtain ⟨o, _⟩ := (Φ.computes_iff f).mp hcomp
  exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ o))

private lemma rank_eq_of_isTotallyRegular {n t : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hTR : IsTotallyRegular M) (r c : Fin t → Fin n)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    (M.submatrix r c).rank = t := by
  have hdet : (M.submatrix r c).det ≠ 0 := hTR t r c hr hc
  have hunit : IsUnit (M.submatrix r c).det := isUnit_iff_ne_zero.mpr hdet
  have hbi : Function.Bijective (M.submatrix r c).mulVecLin := by
    let invM := (M.submatrix r c)⁻¹
    have hL : invM * M.submatrix r c = 1 := Matrix.nonsing_inv_mul _ hunit
    have hR : M.submatrix r c * invM = 1 := Matrix.mul_nonsing_inv _ hunit
    refine ⟨fun x y hxy => ?_, fun y => ⟨invM.mulVec y, ?_⟩⟩
    · have := congrArg invM.mulVec hxy
      simpa [Matrix.mulVec_mulVec, hL] using this
    · simp [Matrix.mulVec_mulVec, hR]
  have hrange : LinearMap.range (M.submatrix r c).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hbi.2
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]

/-- Explicit single-circuit form of **`Theorem thm:planar-ckt` / `thm:planar-ckt1`**
(`planar-circuit.tex:94-169`, `intro.tex:59-64`): any fan-in-2 planar circuit computing `yᵀ M x`
for a totally regular `n × n` matrix `M` has size at least `c * n * log n` with universal
constant `c = 1 / (54 * 9^18)`. -/
theorem planar_circuit_size_ge_of_totallyRegular {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hTR : IsTotallyRegular M) (Φ : ArithCircuit F (Fin n ⊕ Fin n))
    (hfi : Φ.IsFanInTwo) (hP : Φ.IsPlanar) (hcomp : Φ.Computes (bilinearForm M)) :
    (1 / (54 * (9 : ℝ) ^ 18)) * (n : ℝ) * Real.log (n : ℝ) ≤ (Φ.size : ℝ) := by
  classical
  by_cases hn0 : n ≤ 1
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp
    · simp
  · have hn2 : 2 ≤ n := by omega
    have hΦpos : (1 : ℝ) ≤ (Φ.size : ℝ) := by
      exact_mod_cast circuit_size_pos_of_computes Φ hcomp
    by_cases hlarge : 9 ^ 18 ≤ n
    · -- Asymptotic regime `n ≥ 9^18`: apply `planarBilinearCircuit_of_planar` + `turan_separator`
      -- + `bilinear_circuit_separator_rank_le` with `k = Nat.log (9^6) n ≥ 3`!
      obtain ⟨Ψ, hΨsz, _, hΨP, hΨbil, _, hΨcomp⟩ :=
        planarBilinearCircuit_of_planar Φ hfi hP hcomp
      let k := Nat.log (9 ^ 6) n
      have hk3 : 3 ≤ k := by
        refine Nat.le_log_of_pow_le (by decide) ?_
        calc (9 ^ 6) ^ 3 = 9 ^ 18 := by norm_num
          _ ≤ n := hlarge
      have hpow_le : 9 ^ (6 * k) ≤ n := by
        rw [pow_mul]
        exact Nat.pow_log_le_self (9 ^ 6) (by omega)
      have hS_ge : (n / 2) * (k + 1) ≤ Ψ.size := by
        by_contra hlt
        push Not at hlt
        let occ (z : Fin n ⊕ Fin n) : ℕ :=
          (Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v = .var z).card
        let Xlow : Finset (Fin n) := Finset.univ.filter fun j => occ (.inl j) ≤ k
        let Ylow : Finset (Fin n) := Finset.univ.filter fun i => occ (.inr i) ≤ k
        have hXlow : n / 2 ≤ Xlow.card := by
          by_contra hXlt
          push Not at hXlt
          let Xhi : Finset (Fin n) := Finset.univ \ Xlow
          have hXhi_card : n / 2 ≤ Xhi.card := by
            have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Xlow
            simp [Xhi] at this ⊢; omega
          have hdisj : (Xhi : Set (Fin n)).PairwiseDisjoint
              fun j => Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v = .var (.inl j) := by
            intro j₁ _ j₂ _ hne
            refine Finset.disjoint_filter.mpr fun v _ h1 h2 => hne ?_
            have := h1.symm.trans h2; cases this; rfl
          have hbi_le : (Xhi.biUnion fun j =>
              Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v = .var (.inl j)).card ≤ Ψ.size :=
            (Finset.card_le_univ _).trans (by simp)
          rw [Finset.card_biUnion hdisj] at hbi_le
          have hsum_ge : Xhi.card * (k + 1) ≤
              ∑ j ∈ Xhi, (Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v =
                .var (.inl j)).card := by
            calc Xhi.card * (k + 1) = ∑ _j ∈ Xhi, (k + 1) := by simp
              _ ≤ _ := Finset.sum_le_sum fun j hj => by
                  have hnot := (Finset.mem_sdiff.mp hj).2
                  simp only [Xlow, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                  exact hnot
          have := Nat.mul_le_mul_right (k + 1) hXhi_card
          omega
        have hYlow : n / 2 ≤ Ylow.card := by
          by_contra hYlt
          push Not at hYlt
          let Yhi : Finset (Fin n) := Finset.univ \ Ylow
          have hYhi_card : n / 2 ≤ Yhi.card := by
            have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Ylow
            simp [Yhi] at this ⊢; omega
          have hdisj : (Yhi : Set (Fin n)).PairwiseDisjoint
              fun i => Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v = .var (.inr i) := by
            intro i₁ _ i₂ _ hne
            refine Finset.disjoint_filter.mpr fun v _ h1 h2 => hne ?_
            have := h1.symm.trans h2; cases this; rfl
          have hbi_le : (Yhi.biUnion fun i =>
              Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v = .var (.inr i)).card ≤ Ψ.size :=
            (Finset.card_le_univ _).trans (by simp)
          rw [Finset.card_biUnion hdisj] at hbi_le
          have hsum_ge : Yhi.card * (k + 1) ≤
              ∑ i ∈ Yhi, (Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v =
                .var (.inr i)).card := by
            calc Yhi.card * (k + 1) = ∑ _i ∈ Yhi, (k + 1) := by simp
              _ ≤ _ := Finset.sum_le_sum fun i hi => by
                  have hnot := (Finset.mem_sdiff.mp hi).2
                  simp only [Ylow, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                  exact hnot
          have := Nat.mul_le_mul_right (k + 1) hYhi_card
          omega
        obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hXlow
        obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hYlow
        let Z : Finset (Fin n ⊕ Fin n) := X'.image Sum.inl
        let Z' : Finset (Fin n ⊕ Fin n) := Y'.image Sum.inr
        have hZZ' : Disjoint Z Z' := Finset.disjoint_left.mpr fun z h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
        have hZcard : Z.card = n / 2 := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective, hX'card]
        have hZ'card : Z'.card = n / 2 := by
          rw [Finset.card_image_of_injective _ Sum.inr_injective, hY'card]
        let label : Fin Ψ.size → Option (Fin n ⊕ Fin n) := fun v =>
          match Ψ.gate v with | .var z => some z | _ => none
        have hocc_le : ∀ z ∈ Z ∪ Z',
            (Finset.univ.filter fun v : Fin Ψ.size => label v = some z).card ≤ k := by
          intro z hz
          have hfilt : (Finset.univ.filter fun v : Fin Ψ.size => label v = some z) =
              Finset.univ.filter fun v : Fin Ψ.size => Ψ.gate v = .var z := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, label]
            cases Ψ.gate v <;> simp
          rw [hfilt]
          rcases Finset.mem_union.mp hz with h1 | h2
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
            exact (Finset.mem_filter.mp (hX'sub hj)).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
            exact (Finset.mem_filter.mp (hY'sub hi)).2
        obtain ⟨Z₀, Z'₀, Vstar, hZ₀sub, hZ'₀sub, hZ₀eq, hZ₀lb, hVcard, hVsep⟩ :=
          turan_separator Ψ.underlyingGraph (Ψ.isPlanar_iff.mp hΨP) Z Z' hZZ'
            (hZcard.trans hZ'card.symm) label k hocc_le
        let X₁ : Finset (Fin n) := Finset.univ.filter fun j => Sum.inl j ∈ Z₀
        let Y₁ : Finset (Fin n) := Finset.univ.filter fun i => Sum.inr i ∈ Z'₀
        have hX₁_card : X₁.card = Z₀.card := by
          refine Finset.card_bij (fun j _ => Sum.inl j) ?_ (fun _ _ _ _ h => Sum.inl_injective h) ?_
          · intro j hj; exact (Finset.mem_filter.mp hj).2
          · intro z hz
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hZ₀sub hz)
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
        have hY₁_card : Y₁.card = Z'₀.card := by
          refine Finset.card_bij (fun i _ => Sum.inr i) ?_ (fun _ _ _ _ h => Sum.inr_injective h) ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro z hz
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hZ'₀sub hz)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
        let t := Z₀.card
        let eX : Fin t ≃ X₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX₁_card])).symm
        let eY : Fin t ≃ Y₁ :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY₁_card, ← hZ₀eq])).symm
        have hrank_le := bilinear_circuit_separator_rank_le Ψ hΨbil hΨcomp Vstar X₁ Y₁
          (fun u v hu hv hr j hj i hi ⟨hgu, hgv⟩ =>
            hVsep u v hu hv hr (.inl j) (Finset.mem_filter.mp hj).2
              (.inr i) (Finset.mem_filter.mp hi).2 ⟨by simp [label, hgu], by simp [label, hgv]⟩)
          (fun a => (eY a).val) (fun b => (eX b).val)
          (fun a => (eY a).property) (fun b => (eX b).property)
        have hrank_eq := rank_eq_of_isTotallyRegular hTR
          (fun a => (eY a).val) (fun b => (eX b).val)
          (fun a b h => eY.injective (Subtype.ext h))
          (fun a b h => eX.injective (Subtype.ext h))
        rw [hrank_eq] at hrank_le
        have hchain : ((n / 2 : ℕ) : ℝ) / (9 : ℝ) ^ k ≤ 1350 * (k : ℝ) * Real.sqrt Ψ.size := by
          calc ((n / 2 : ℕ) : ℝ) / (9 : ℝ) ^ k
              = (Z.card : ℝ) / (9 : ℝ) ^ k := by rw [hZcard]
            _ ≤ (t : ℝ) := hZ₀lb
            _ ≤ 3 * (Vstar.card : ℝ) := by exact_mod_cast hrank_le
            _ ≤ 3 * (450 * (k : ℝ) * Real.sqrt Ψ.size) := by linarith
            _ = 1350 * (k : ℝ) * Real.sqrt Ψ.size := by ring
        have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
        have hmul : ((n / 2 : ℕ) : ℝ) ≤ 1350 * (k : ℝ) * (9 : ℝ) ^ k * Real.sqrt Ψ.size := by
          rw [div_le_iff₀ h9pos] at hchain; linarith
        have hsq : (((n / 2 : ℕ) : ℝ)) ^ 2 ≤
            (1350 * (k : ℝ) * (9 : ℝ) ^ k) ^ 2 * (Ψ.size : ℝ) := by
          have h1 : (((n / 2 : ℕ) : ℝ)) ^ 2 ≤
              (1350 * (k : ℝ) * (9 : ℝ) ^ k * Real.sqrt Ψ.size) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1; exact h1
        have hS_le_nk : Ψ.size ≤ n * k := by
          have h1 : (n / 2) * (k + 1) ≤ n * k := by
            have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
            nlinarith
          omega
        have hsq_nat : (n / 2) ^ 2 ≤ 1350 ^ 2 * k ^ 2 * 9 ^ (2 * k) * (n * k) := by
          have hR : ((n / 2 : ℕ) : ℝ) ^ 2 ≤
              (1350 ^ 2 * k ^ 2 * 9 ^ (2 * k) * (n * k) : ℕ) := by
            push_cast
            have hS_R : (Ψ.size : ℝ) ≤ (n : ℝ) * (k : ℝ) := by exact_mod_cast hS_le_nk
            have hpow2 : ((9 : ℝ) ^ k) ^ 2 = (9 : ℝ) ^ (2 * k) := by
              rw [← pow_mul, Nat.mul_comm]
            calc ((n / 2 : ℕ) : ℝ) ^ 2
                ≤ (1350 * (k : ℝ) * (9 : ℝ) ^ k) ^ 2 * (Ψ.size : ℝ) := hsq
              _ ≤ (1350 * (k : ℝ) * (9 : ℝ) ^ k) ^ 2 * ((n : ℝ) * (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hS_R (by positivity)
              _ = 1350 ^ 2 * (k : ℝ) ^ 2 * (9 : ℝ) ^ (2 * k) * ((n : ℝ) * (k : ℝ)) := by
                  rw [mul_pow, mul_pow, hpow2]
              _ = 1822500 * (k : ℝ) ^ 2 * (9 : ℝ) ^ (2 * k) * ((n : ℝ) * (k : ℝ)) := by ring
          exact_mod_cast hR
        have hn_le_3 : n ≤ 3 * (n / 2) := by omega
        have hn2_le : n ^ 2 ≤ 9 * (n / 2) ^ 2 := by nlinarith
        have hfinal_nat : n * n ≤ (9 * 1350 ^ 2 * k ^ 3 * 9 ^ (2 * k)) * n := by
          calc n * n = n ^ 2 := (sq n).symm
            _ ≤ 9 * (n / 2) ^ 2 := hn2_le
            _ ≤ 9 * (1350 ^ 2 * k ^ 2 * 9 ^ (2 * k) * (n * k)) := Nat.mul_le_mul_left 9 hsq_nat
            _ = (9 * 1350 ^ 2 * k ^ 3 * 9 ^ (2 * k)) * n := by ring
        have hn_le : n ≤ 9 * 1350 ^ 2 * k ^ 3 * 9 ^ (2 * k) :=
          Nat.le_of_mul_le_mul_right hfinal_nat (by omega)
        have hcontra : 9 * 1350 ^ 2 * k ^ 3 * 9 ^ (2 * k) < n := by
          calc 9 * 1350 ^ 2 * k ^ 3 * 9 ^ (2 * k)
              < 9 ^ 8 * k ^ 3 * 9 ^ (2 * k) := by
                have hkpos : 0 < k ^ 3 * 9 ^ (2 * k) := by positivity
                have hconst : 9 * 1350 ^ 2 < 9 ^ 8 := by norm_num
                calc 9 * 1350 ^ 2 * k ^ 3 * 9 ^ (2 * k)
                    = (9 * 1350 ^ 2) * (k ^ 3 * 9 ^ (2 * k)) := by ring
                  _ < 9 ^ 8 * (k ^ 3 * 9 ^ (2 * k)) := Nat.mul_lt_mul_of_pos_right hconst hkpos
                  _ = 9 ^ 8 * k ^ 3 * 9 ^ (2 * k) := by ring
            _ ≤ 9 ^ 8 * 9 ^ k * 9 ^ (2 * k) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cube_le_nine_pow k))
            _ = 9 ^ (3 * k + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 9 ^ (6 * k) := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ n := hpow_le
        omega
      -- Convert `3000 * Φ.size ≥ Ψ.size ≥ (n / 2) * (k + 1)` into `c * n * Real.log n ≤ Φ.size`!
      have hlt_pow : (n : ℝ) < ((9 ^ 6 : ℝ)) ^ (k + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 9 ^ 6) n
      have hlog_le : Real.log (n : ℝ) ≤ 20 * ((k + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ Real.log (((9 ^ 6 : ℝ)) ^ (k + 1)) :=
          Real.log_le_log (by positivity) hlt_pow.le
        rw [Real.log_pow] at h1
        have h96 : (9 ^ 6 : ℝ) ≤ Real.exp 20 := by
          have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (9 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
            _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) hexp 20
            _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
        have hlog96 : Real.log (9 ^ 6 : ℝ) ≤ 20 := by
          calc Real.log (9 ^ 6 : ℝ) ≤ Real.log (Real.exp 20) := Real.log_le_log (by positivity) h96
            _ = 20 := Real.log_exp 20
        have hk1nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
        calc Real.log (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log (9 ^ 6 : ℝ) := h1
          _ ≤ ((k + 1 : ℕ) : ℝ) * 20 := mul_le_mul_of_nonneg_left hlog96 hk1nn
          _ = 20 * ((k + 1 : ℕ) : ℝ) := by ring
      have hn_le_3 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      have hS_R : ((n / 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 3000 * (Φ.size : ℝ) := by
        exact_mod_cast hS_ge.trans hΨsz
      have h180 : (n : ℝ) * Real.log (n : ℝ) ≤ 180000 * (Φ.size : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc (n : ℝ) * Real.log (n : ℝ)
            ≤ (3 * ((n / 2 : ℕ) : ℝ)) * (20 * ((k + 1 : ℕ) : ℝ)) :=
              mul_le_mul hn_le_3 hlog_le hlog_nn (by positivity)
          _ = 60 * (((n / 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
          _ ≤ 60 * (3000 * (Φ.size : ℝ)) := mul_le_mul_of_nonneg_left hS_R (by norm_num)
          _ = 180000 * (Φ.size : ℝ) := by ring
      have hc_le : (1 / (54 * (9 : ℝ) ^ 18)) ≤ 1 / 180000 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]; norm_num
      have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      calc (1 / (54 * (9 : ℝ) ^ 18)) * (n : ℝ) * Real.log (n : ℝ)
          = (1 / (54 * (9 : ℝ) ^ 18)) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ (1 / 180000) * ((n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le hnn
        _ ≤ (Φ.size : ℝ) := by linarith
    · -- Small regime `2 ≤ n < 9^18`: `Φ.size ≥ 1` while `n * log n ≤ 54 * 9^18`!
      have hn_lt : (n : ℝ) ≤ (9 : ℝ) ^ 18 := by exact_mod_cast (by omega : n ≤ 9 ^ 18)
      have hlog_le : Real.log (n : ℝ) ≤ 54 := by
        have h9 : (9 : ℝ) ≤ Real.exp 3 := by
          have h3 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          calc (9 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        have h918 : (9 : ℝ) ^ 18 ≤ Real.exp 54 := by
          calc (9 : ℝ) ^ 18 ≤ (Real.exp 3) ^ 18 := pow_le_pow_left₀ (by norm_num) h9 18
            _ = Real.exp 54 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log (n : ℝ) ≤ Real.log (Real.exp 54) :=
              Real.log_le_log (by positivity) (hn_lt.trans h918)
          _ = 54 := Real.log_exp 54
      have hprod : (n : ℝ) * Real.log (n : ℝ) ≤ 54 * (9 : ℝ) ^ 18 := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc (n : ℝ) * Real.log (n : ℝ) ≤ (9 : ℝ) ^ 18 * 54 :=
              mul_le_mul hn_lt hlog_le hlog_nn (by positivity)
          _ = 54 * (9 : ℝ) ^ 18 := by ring
      have h1 : (1 / (54 * (9 : ℝ) ^ 18)) * ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hprod
      linarith

/-- **`Theorem thm:planar-ckt` / `thm:planar-ckt1`** (`planar-circuit.tex:94-169`,
`intro.tex:59-64`): for every field `F`, there exists a universal constant `c > 0` such that for
every `n` and every totally regular `n × n` matrix `M` over `F`,
`c * n * log n ≤ C_p(yᵀ M x) ≤ L(yᵀ M x)`. -/
theorem planar_circuit_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsTotallyRegular M →
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (planarCircuitSize (bilinearForm M) : ℝ) ∧
      (planarCircuitSize (bilinearForm M) : ℝ) ≤ (formulaSize (bilinearForm M) : ℝ) := by
  refine ⟨1 / (54 * (9 : ℝ) ^ 18), by positivity, fun n M hTR => ?_⟩
  let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.Computes (bilinearForm M)}
  have hne : S.Nonempty := by
    obtain ⟨Φ, hfi, hP, _, hcomp⟩ := exists_readOncePlanarCircuit_bilinearForm M
    exact ⟨Φ.size, Φ, rfl, hfi, hP, hcomp⟩
  obtain ⟨Φ, hsz, hfi, hP, hcomp⟩ := Nat.sInf_mem hne
  refine ⟨?_, ?_⟩
  · have hlb := planar_circuit_size_ge_of_totallyRegular hTR Φ hfi hP hcomp
    have hEq : planarCircuitSize (bilinearForm M) = Φ.size := hsz.symm
    rwa [hEq]
  · exact_mod_cast planarCircuitSize_le_formulaSize (exists_formula_bilinearForm M)

/-- General read-once planar lower bound from uniform high rank of `⌊n / 13⌋ × ⌊n / 13⌋`
submatrices (unifying `Theorem thm:ro-planar-ckt` and `Theorem thm:ro-lb-smallfields`). -/
theorem ro_planar_circuit_size_ge_of_submatrix_rank {n r : ℕ} (hn : 26 ≤ n) (hr : 1 ≤ r)
    {M : Matrix (Fin n) (Fin n) F}
    (hRk : ∀ (row col : Fin (n / 13) → Fin n), Function.Injective row → Function.Injective col →
      r ≤ (M.submatrix row col).rank)
    (Φ : ArithCircuit F (Fin n ⊕ Fin n)) (hfi : Φ.IsFanInTwo) (hroP : Φ.IsReadOncePlanar)
    (hcomp : Φ.Computes (bilinearForm M)) :
    ((r : ℝ) ^ 2) / (3000 * 72) ≤ (Φ.size : ℝ) := by
  classical
  obtain ⟨hP, hro⟩ := Φ.isReadOncePlanar_iff.mp hroP
  obtain ⟨Ψ, hΨsz, _, hΨP, hΨbil, hΨro_imp, hΨcomp⟩ :=
    planarBilinearCircuit_of_planar Φ hfi hP hcomp
  have hΨro : Ψ.IsReadOnce := hΨro_imp hro
  let k := n / 13
  have hk_pos : 2 ≤ k := by dsimp [k]; omega
  -- Define Lipton–Tarjan weights `w v = 1 / (2 * n)` on `.var` gates of `Ψ` (total weight `≤ 1` by
  -- `IsReadOnce`).
  let isVar (v : Fin Ψ.size) : Prop := ∃ z : Fin n ⊕ Fin n, Ψ.gate v = .var z
  let w : Fin Ψ.size → ℝ := fun v => if isVar v then 1 / (2 * (n : ℝ)) else 0
  have hw_nn : ∀ v, 0 ≤ w v := fun v => by dsimp [w]; split_ifs <;> positivity
  have hvar_card_le : (Finset.univ.filter fun v : Fin Ψ.size => isVar v).card ≤ 2 * n := by
    let getZ : Fin Ψ.size → Fin n ⊕ Fin n := fun v =>
      match Ψ.gate v with | .var z => z | _ => Sum.inl ⟨0, by omega⟩
    have hinj : Set.InjOn getZ ↑(Finset.univ.filter fun v : Fin Ψ.size => isVar v) := by
      intro u hu v hv heq
      obtain ⟨z1, hz1⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨z2, hz2⟩ := (Finset.mem_filter.mp hv).2
      have hz : z1 = z2 := by simpa [getZ, hz1, hz2] using heq
      subst hz; exact (Ψ.isReadOnce_iff.mp hΨro) z1 u v hz1 hz2
    calc (Finset.univ.filter fun v : Fin Ψ.size => isVar v).card
        = ((Finset.univ.filter fun v : Fin Ψ.size => isVar v).image getZ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n ⊕ Fin n)).card := Finset.card_le_univ _
      _ = 2 * n := by simp; omega
  have hW_le : ∑ v : Fin Ψ.size, w v ≤ 1 := by
    have hsum : ∑ v : Fin Ψ.size, w v =
        ((Finset.univ.filter fun v : Fin Ψ.size => isVar v).card : ℝ) * (1 / (2 * (n : ℝ))) := by
      simp [w, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hvar_card_le
  obtain ⟨A, B, C, hAB, hAC, hBC, hcov, hwA, hwB, hCbd, hnoAB⟩ :=
    liptonTarjan_separator Ψ.underlyingGraph (Ψ.isPlanar_iff.mp hΨP) w hw_nn hW_le
  -- Partition `Fin n` (for `x` and for `y`) by where their unique `.var` leaf lies (`A`, `B`, `C`,
  -- or absent `0`).
  let xIn (S : Finset (Fin Ψ.size)) : Finset (Fin n) :=
    Finset.univ.filter fun j => ∃ v ∈ S, Ψ.gate v = .var (.inl j)
  let yIn (S : Finset (Fin Ψ.size)) : Finset (Fin n) :=
    Finset.univ.filter fun i => ∃ v ∈ S, Ψ.gate v = .var (.inr i)
  let xAbs : Finset (Fin n) :=
    Finset.univ.filter fun j => ∀ v : Fin Ψ.size, Ψ.gate v ≠ .var (.inl j)
  let yAbs : Finset (Fin n) :=
    Finset.univ.filter fun i => ∀ v : Fin Ψ.size, Ψ.gate v ≠ .var (.inr i)
  have hxy_card_le : ∀ S : Finset (Fin Ψ.size),
      (xIn S).card + (yIn S).card ≤ (S.filter fun v => isVar v).card := by
    intro S
    let SX := S.filter fun v => ∃ j, Ψ.gate v = .var (.inl j)
    let SY := S.filter fun v => ∃ i, Ψ.gate v = .var (.inr i)
    have hdisj : Disjoint SX SY := Finset.disjoint_filter.mpr fun v _ ⟨j, hj⟩ ⟨i, hi⟩ => by
      have := hj.symm.trans hi; cases this
    have hsub : SX ∪ SY ⊆ S.filter fun v => isVar v := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨hS, j, hj⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨hS, .inl j, hj⟩
      · obtain ⟨hS, i, hi⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr ⟨hS, .inr i, hi⟩
    have hx_eq : (xIn S).card ≤ SX.card := by
      have hsubX : xIn S ⊆ SX.image (fun v => match Ψ.gate v with | .var (.inl j) => j | _ => ⟨0,
        by omega⟩) := by
        intro j hj
        obtain ⟨v, hvS, hgv⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, j, hgv⟩, by simp [hgv]⟩
      exact (Finset.card_le_card hsubX).trans Finset.card_image_le
    have hy_eq : (yIn S).card ≤ SY.card := by
      have hsubY : yIn S ⊆ SY.image (fun v => match Ψ.gate v with | .var (.inr i) => i | _ => ⟨0,
        by omega⟩) := by
        intro i hi
        obtain ⟨v, hvS, hgv⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, i, hgv⟩, by simp [hgv]⟩
      exact (Finset.card_le_card hsubY).trans Finset.card_image_le
    calc (xIn S).card + (yIn S).card ≤ SX.card + SY.card := Nat.add_le_add hx_eq hy_eq
      _ = (SX ∪ SY).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (S.filter fun v => isVar v).card := Finset.card_le_card hsub
  have hS_weight : ∀ S : Finset (Fin Ψ.size),
      ∑ v ∈ S, w v = ((S.filter fun v => isVar v).card : ℝ) / (2 * (n : ℝ)) := fun S => by
    simp [w, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
  have hA_sum : ((xIn A).card + (yIn A).card : ℝ) ≤ (4 / 3) * (n : ℝ) := by
    have h1 : ((S_cnt : ℕ) → (S_cnt : ℝ) / (2 * (n : ℝ)) ≤ 2 / 3 →
      (S_cnt : ℝ) ≤ (4 / 3) * (n : ℝ)) := by
      intro m hm; rw [div_le_iff₀ (by positivity)] at hm; linarith
    have h2 : ((xIn A).card + (yIn A).card : ℝ) ≤ ((A.filter fun v => isVar v).card : ℝ) := by
      exact_mod_cast hxy_card_le A
    exact h2.trans (h1 _ (by rw [← hS_weight A]; exact hwA))
  have hB_sum : ((xIn B).card + (yIn B).card : ℝ) ≤ (4 / 3) * (n : ℝ) := by
    have h1 : ((S_cnt : ℕ) → (S_cnt : ℝ) / (2 * (n : ℝ)) ≤ 2 / 3 →
      (S_cnt : ℝ) ≤ (4 / 3) * (n : ℝ)) := by
      intro m hm; rw [div_le_iff₀ (by positivity)] at hm; linarith
    have h2 : ((xIn B).card + (yIn B).card : ℝ) ≤ ((B.filter fun v => isVar v).card : ℝ) := by
      exact_mod_cast hxy_card_le B
    exact h2.trans (h1 _ (by rw [← hS_weight B]; exact hwB))
  -- Also prove `r ≤ k` (since any `k × k` matrix has rank `≤ k`).
  have hr_le_k : r ≤ k := by
    let idx : Fin k → Fin n := fun i => ⟨i.val, by dsimp [k]; omega⟩
    have hinj : Function.Injective idx := fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    calc r ≤ (M.submatrix idx idx).rank := hRk idx idx hinj hinj
      _ ≤ k := by simpa using Matrix.rank_le_height (M.submatrix idx idx)
  -- Helper: absent variables `< k` (otherwise a `k × k` submatrix is `0`, contradicting `rank ≥ r ≥
  -- 1`!).
  have hxAbs_lt : xAbs.card < k := by
    by_contra hge; push Not at hge
    obtain ⟨X0, hX0sub, hX0card⟩ := Finset.exists_subset_card_eq hge
    let eX : Fin k ≃ X0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX0card])).symm
    let row : Fin k → Fin n := fun i => ⟨i.val, by dsimp [k]; omega⟩
    have hrk := hRk row (fun j => (eX j).val)
      (fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun a b h => eX.injective (Subtype.ext h))
    -- Zeroing out variables outside `X0` kills all leaves of `Ψ` in `X0` too -> `0`!
    -- Apply `bilinear_circuit_separator_rank_le` with `Vstar = ∅`, `X₁ = X0`, `Y₁ = univ`!
    have hrk0 := bilinear_circuit_separator_rank_le Ψ hΨbil hΨcomp ∅ X0 Finset.univ
      (fun u _ _ _ _ j hj _ _ ⟨hgu, _⟩ => (Finset.mem_filter.mp (hX0sub hj)).2 u hgu)
      row (fun j => (eX j).val) (fun _ => Finset.mem_univ _) (fun j => (eX j).property)
    rw [Finset.card_empty, mul_zero] at hrk0
    have hle0 : r ≤ 0 := hrk.trans hrk0
    omega
  have hyAbs_lt : yAbs.card < k := by
    by_contra hge; push Not at hge
    obtain ⟨Y0, hY0sub, hY0card⟩ := Finset.exists_subset_card_eq hge
    let eY : Fin k ≃ Y0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY0card])).symm
    let col : Fin k → Fin n := fun j => ⟨j.val, by dsimp [k]; omega⟩
    have hrk := hRk (fun i => (eY i).val) col
      (fun a b h => eY.injective (Subtype.ext h))
      (fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    have hrk0 := bilinear_circuit_separator_rank_le Ψ hΨbil hΨcomp ∅ Finset.univ Y0
      (fun _ v _ _ _ _ _ i hi ⟨_, hgv⟩ => (Finset.mem_filter.mp (hY0sub hi)).2 v hgv)
      (fun i => (eY i).val) col (fun i => (eY i).property) (fun _ => Finset.mem_univ _)
    rw [Finset.card_empty, mul_zero] at hrk0
    have hle0 : r ≤ 0 := hrk.trans hrk0
    omega
  have hΨS_bound : ((r : ℝ) ^ 2) / 72 ≤ (Ψ.size : ℝ) := by
    by_cases hCbig : (n : ℝ) / 12 ≤ (C.card : ℝ)
    · have h1 : (n : ℝ) / 12 ≤ 2 * Real.sqrt 2 * Real.sqrt Ψ.size := hCbig.trans hCbd
      have hsq : ((n : ℝ) / 12) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt Ψ.size) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hsq2 : (2 * Real.sqrt 2 * Real.sqrt Ψ.size) ^ 2 = 8 * (Ψ.size : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [hsq2] at hsq
      have hr_le_n : (r : ℝ) ≤ (n : ℝ) / 13 := by
        have : 13 * r ≤ n := by have : 13 * k ≤ n := Nat.mul_div_le n 13; omega
        have : (13 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · push Not at hCbig
      -- Show `((xIn A).card ≥ k ∧ (yIn B).card ≥ k) ∨ ((xIn B).card ≥ k ∧ (yIn A).card ≥ k)`!
      have hx_cov : n ≤ (xIn A).card + (xIn B).card + (xIn C).card + xAbs.card := by
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ xIn A ∪ xIn B ∪ xIn C ∪ xAbs := by
          intro j _
          by_cases hex : ∃ v : Fin Ψ.size, Ψ.gate v = .var (.inl j)
          · obtain ⟨v, hv⟩ := hex
            have hm : v ∈ A ∪ B ∪ C := by rw [hcov]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hm with h1 | hC
            · rcases Finset.mem_union.mp h1 with hA | hB
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hA, hv⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hB, hv⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hC, hv⟩))
          · push Not at hex
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ ≤ (xIn A ∪ xIn B ∪ xIn C ∪ xAbs).card := Finset.card_le_card hsub
          _ ≤ (xIn A ∪ xIn B ∪ xIn C).card + xAbs.card := Finset.card_union_le _ _
          _ ≤ (xIn A ∪ xIn B).card + (xIn C).card + xAbs.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (xIn A).card + (xIn B).card + (xIn C).card + xAbs.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      have hy_cov : n ≤ (yIn A).card + (yIn B).card + (yIn C).card + yAbs.card := by
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ yIn A ∪ yIn B ∪ yIn C ∪ yAbs := by
          intro i _
          by_cases hex : ∃ v : Fin Ψ.size, Ψ.gate v = .var (.inr i)
          · obtain ⟨v, hv⟩ := hex
            have hm : v ∈ A ∪ B ∪ C := by rw [hcov]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hm with h1 | hC
            · rcases Finset.mem_union.mp h1 with hA | hB
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hA, hv⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hB, hv⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hC, hv⟩))
          · push Not at hex
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ ≤ (yIn A ∪ yIn B ∪ yIn C ∪ yAbs).card := Finset.card_le_card hsub
          _ ≤ (yIn A ∪ yIn B ∪ yIn C).card + yAbs.card := Finset.card_union_le _ _
          _ ≤ (yIn A ∪ yIn B).card + (yIn C).card + yAbs.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (yIn A).card + (yIn B).card + (yIn C).card + yAbs.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      have hC_xy : ((xIn C).card + (yIn C).card : ℝ) < (n : ℝ) / 12 := by
        have h1 : (xIn C).card + (yIn C).card ≤ C.card :=
          (hxy_card_le C).trans (Finset.card_filter_le _ _)
        exact lt_of_le_of_lt (by exact_mod_cast h1) hCbig
      have hbal : (k ≤ (xIn A).card ∧ k ≤ (yIn B).card) ∨
          (k ≤ (xIn B).card ∧ k ≤ (yIn A).card) := by
        by_contra hnot
        have hkR : (k : ℝ) ≤ (n : ℝ) / 13 := by
          have : 13 * k ≤ n := Nat.mul_div_le n 13
          have : (13 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hxaR : (xAbs.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hxAbs_lt.le
        have hyaR : (yAbs.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hyAbs_lt.le
        have hxR : (n : ℝ) ≤ (xIn A).card + (xIn B).card + (xIn C).card + xAbs.card := by
          exact_mod_cast hx_cov
        have hyR : (n : ℝ) ≤ (yIn A).card + (yIn B).card + (yIn C).card + yAbs.card := by
          exact_mod_cast hy_cov
        by_cases h1 : (xIn A).card < k
        · have h1R : ((xIn A).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1.le
          by_cases h2 : (xIn B).card < k
          · have h2R : ((xIn B).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2.le
            have hCnn : (0 : ℝ) ≤ ((yIn C).card : ℝ) := Nat.cast_nonneg _
            linarith
          · have h3 : (yIn A).card < k := by omega
            have h3R : ((yIn A).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h3.le
            linarith
        · have h2 : (yIn B).card < k := by omega
          have h2R : ((yIn B).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2.le
          by_cases h3 : (yIn A).card < k
          · have h3R : ((yIn A).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h3.le
            have hCnn : (0 : ℝ) ≤ ((xIn C).card : ℝ) := Nat.cast_nonneg _
            linarith
          · have h4 : (xIn B).card < k := by omega
            have h4R : ((xIn B).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4.le
            linarith
      -- Helper: any walk in `Ψ.underlyingGraph \ C` starting in `A` stays in `A` (and starting in
      -- `B` stays in `B`).
      have hsepAB : ∀ (S₁ S₂ : Finset (Fin Ψ.size)),
          (S₁ = A ∧ S₂ = B) ∨ (S₁ = B ∧ S₂ = A) →
          k ≤ (xIn S₁).card → k ≤ (yIn S₂).card → r ≤ 3 * C.card := by
        intro S₁ S₂ hpair hkx hky
        obtain ⟨X₁, hX₁sub, hX₁card⟩ := Finset.exists_subset_card_eq hkx
        obtain ⟨Y₁, hY₁sub, hY₁card⟩ := Finset.exists_subset_card_eq hky
        let eX : Fin k ≃ X₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX₁card])).symm
        let eY : Fin k ≃ Y₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY₁card])).symm
        have hrk_ge := hRk (fun i => (eY i).val) (fun j => (eX j).val)
          (fun a b h => eY.injective (Subtype.ext h))
          (fun a b h => eX.injective (Subtype.ext h))
        have hrk_le := bilinear_circuit_separator_rank_le Ψ hΨbil hΨcomp C X₁ Y₁
          (fun u v hu hv hreach j hj i hi ⟨hgu, hgv⟩ => by
            obtain ⟨u', hu'S₁, hgu'⟩ := (Finset.mem_filter.mp (hX₁sub hj)).2
            obtain ⟨v', hv'S₂, hgv'⟩ := (Finset.mem_filter.mp (hY₁sub hi)).2
            have hu_eq : u = u' := (Ψ.isReadOnce_iff.mp hΨro) (.inl j) u u' hgu hgu'
            have hv_eq : v = v' := (Ψ.isReadOnce_iff.mp hΨro) (.inr i) v v' hgv hgv'
            subst hu_eq; subst hv_eq
            obtain ⟨w⟩ := hreach
            have hstay : ∀ {p q : {x : Fin Ψ.size // x ∉ C}},
                (Ψ.underlyingGraph.induce {x : Fin Ψ.size | x ∉ C}).Walk p q →
                p.val ∈ S₁ → q.val ∈ S₁ := by
              intro p q walk
              induction walk with
              | nil => exact id
              | @cons p q _ hpq _ ih =>
                intro hpS₁
                apply ih
                have hq_mem : q.val ∈ A ∪ B ∪ C := by rw [hcov]; exact Finset.mem_univ _
                have hqAB : q.val ∈ A ∪ B := (Finset.mem_union.mp hq_mem).resolve_right q.property
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (Finset.mem_union.mp hqAB).resolve_right fun hqB =>
                    hnoAB p.val hpS₁ q.val hqB hpq
                · exact (Finset.mem_union.mp hqAB).resolve_left fun hqA =>
                    hnoAB q.val hqA p.val hpS₁ hpq.symm
            have hvS₁ : v ∈ S₁ := hstay w hu'S₁
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.disjoint_left.mp hAB hvS₁ hv'S₂
            · exact Finset.disjoint_left.mp hAB hv'S₂ hvS₁)
          (fun i => (eY i).val) (fun j => (eX j).val)
          (fun i => (eY i).property) (fun j => (eX j).property)
        exact hrk_ge.trans hrk_le
      have hr_le_3C : r ≤ 3 * C.card := by
        rcases hbal with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
        · exact hsepAB A B (Or.inl ⟨rfl, rfl⟩) hxA hyB
        · exact hsepAB B A (Or.inr ⟨rfl, rfl⟩) hxB hyA
      have hrR : (r : ℝ) ≤ 6 * Real.sqrt 2 * Real.sqrt Ψ.size := by
        calc (r : ℝ) ≤ 3 * (C.card : ℝ) := by exact_mod_cast hr_le_3C
          _ ≤ 3 * (2 * Real.sqrt 2 * Real.sqrt Ψ.size) := by linarith
          _ = 6 * Real.sqrt 2 * Real.sqrt Ψ.size := by ring
      have hsq : (r : ℝ) ^ 2 ≤ (6 * Real.sqrt 2 * Real.sqrt Ψ.size) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hrR 2
      have hsq2 : (6 * Real.sqrt 2 * Real.sqrt Ψ.size) ^ 2 = 72 * (Ψ.size : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [hsq2] at hsq
      linarith
  have hΨszR : (Ψ.size : ℝ) ≤ 3000 * (Φ.size : ℝ) := by exact_mod_cast hΨsz
  linarith

/-- **`Theorem thm:ro-planar-ckt` / `thm:planar-ckt2`** (`ro-planar-circuits.tex:5-34`,
`intro.tex:72-76`): for every field `F`, there exists a universal constant `c > 0` such that for
every `n` and every totally regular `n × n` matrix `M` over `F`,
`c * n² ≤ C_p^r(yᵀ M x)`. -/
theorem ro_planar_circuit_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsTotallyRegular M →
      c * (n : ℝ) ^ 2 ≤ (readOncePlanarCircuitSize (bilinearForm M) : ℝ) := by
  refine ⟨1 / (3000 * 72 * 26 ^ 2), by positivity, fun n M hTR => ?_⟩
  let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes (bilinearForm M)}
  have hne : S.Nonempty := by
    obtain ⟨Φ, hfi, hP, hro, hcomp⟩ := exists_readOncePlanarCircuit_bilinearForm M
    exact ⟨Φ.size, Φ, rfl, hfi, (Φ.isReadOncePlanar_iff).mpr ⟨hP, hro⟩, hcomp⟩
  obtain ⟨Φ, hsz, hfi, hroP, hcomp⟩ := Nat.sInf_mem hne
  have hEq : readOncePlanarCircuitSize (bilinearForm M) = Φ.size := hsz.symm
  rw [hEq]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn26 : 26 ≤ n
    · have hlb := ro_planar_circuit_size_ge_of_submatrix_rank (r := n / 13) hn26 (by omega)
        (fun row col hr hc => by rw [rank_eq_of_isTotallyRegular hTR row col hr hc])
        Φ hfi hroP hcomp
      have hdiv : (n : ℝ) ≤ 26 * ((n / 13 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 26 * (n / 13))
      have hsq : (n : ℝ) ^ 2 ≤ 26 ^ 2 * ((n / 13 : ℕ) : ℝ) ^ 2 := by nlinarith
      have : (1 / (3000 * 72 * 26 ^ 2)) * (n : ℝ) ^ 2 ≤ ((n / 13 : ℕ) : ℝ) ^ 2 / (3000 * 72) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact this.trans hlb
    · have hΦ1 : (1 : ℝ) ≤ (Φ.size : ℝ) := by
        exact_mod_cast circuit_size_pos_of_computes Φ hcomp
      have hn_le : (n : ℝ) ≤ 26 := by exact_mod_cast (by omega : n ≤ 26)
      have hsq : (n : ℝ) ^ 2 ≤ 26 ^ 2 := by nlinarith
      calc (1 / (3000 * 72 * 26 ^ 2)) * (n : ℝ) ^ 2
          ≤ (1 / (3000 * 72 * 26 ^ 2)) * 26 ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
        _ ≤ (Φ.size : ℝ) := hΦ1

/-- **`Theorem thm:ro-lb-smallfields`** (`ro-planar-circuits.tex:57-59`): for every prime `p ≥ 17`
and finite field `F` of cardinality `q = p²`, there exists a universal constant `c > 0` such that
for every `n ≥ 5000`, there exists an `n × n` matrix `M` over `F` with
`c * n² ≤ C_p^r(yᵀ M x)`. -/
theorem ro_planar_lower_bound_smallfields [Fintype F] {p : ℕ} (hp : Nat.Prime p) (hp17 : 17 ≤ p)
    (hq : Fintype.card F = p ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ 5000, ∃ M : Matrix (Fin n) (Fin n) F,
      c * (n : ℝ) ^ 2 ≤ (readOncePlanarCircuitSize (bilinearForm M) : ℝ) := by
  refine ⟨1 / (3000 * 72 * 28 ^ 2), by positivity, fun n hn => ?_⟩
  obtain ⟨M, hRk⟩ := exists_approx_totallyRegular_finiteField (F := F) hp hp17 hq hn
  refine ⟨M, ?_⟩
  let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes (bilinearForm M)}
  have hne : S.Nonempty := by
    obtain ⟨Φ, hfi, hP, hro, hcomp⟩ := exists_readOncePlanarCircuit_bilinearForm M
    exact ⟨Φ.size, Φ, rfl, hfi, (Φ.isReadOncePlanar_iff).mpr ⟨hP, hro⟩, hcomp⟩
  obtain ⟨Φ, hsz, hfi, hroP, hcomp⟩ := Nat.sInf_mem hne
  have hEq : readOncePlanarCircuitSize (bilinearForm M) = Φ.size := hsz.symm
  rw [hEq]
  have hlb := ro_planar_circuit_size_ge_of_submatrix_rank (r := n / 27) (by omega) (by omega)
    hRk Φ hfi hroP hcomp
  have hdiv : (n : ℝ) ≤ 28 * ((n / 27 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 28 * (n / 27))
  have hsq : (n : ℝ) ^ 2 ≤ 28 ^ 2 * ((n / 27 : ℕ) : ℝ) ^ 2 := by nlinarith
  have : (1 / (3000 * 72 * 28 ^ 2)) * (n : ℝ) ^ 2 ≤ ((n / 27 : ℕ) : ℝ) ^ 2 / (3000 * 72) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact this.trans hlb

/-- **`Theorem abplowerbound` / `thm:planar-abp`** (`planar-abps.tex:26-32`, `intro.tex:112-116`):
for every field `F`, there exists a universal constant `c > 0` such that for every `n` and every
totally regular `n × n` matrix `M` over `F`, `c * n * log n ≤ A_p(yᵀ M x)`. -/
theorem planar_abp_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsTotallyRegular M →
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (planarAbpSize (bilinearForm M) : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := planar_circuit_lower_bound (F := F)
  refine ⟨c / 10, by positivity, fun n M hTR => ?_⟩
  have h1 := (hlb n M hTR).1
  have h2 : (planarCircuitSize (bilinearForm M) : ℝ) ≤
    10 * (planarAbpSize (bilinearForm M) : ℝ) := by
    exact_mod_cast planarCircuitSize_le_ten_mul_planarAbpSize (exists_planar_abp_bilinearForm M)
  linarith

end MainLowerBounds

end Papers.arxiv_2509_11322

