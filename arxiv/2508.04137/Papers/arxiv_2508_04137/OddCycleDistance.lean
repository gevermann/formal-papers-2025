module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priti Prasanna Mondal, M. Rajesh Kannan,
   Fouzul Atik, "When Are Standard Graph Products Isomorphic?", arXiv:2508.04137v1,
   https://arxiv.org/abs/2508.04137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Papers.arxiv_2508_04137.DistanceSpectrum

import Papers.arxiv_2508_04137.CartKron
import Papers.arxiv_2508_04137.Prelims

/-!
# Distance Spectra and Non-Distance-Regularity of Odd-Cycle Products

This module formalizes the odd-cycle distance eigenvalue bounds, the Kronecker square distance
spectrum of odd cycles, the non-distance-regularity of `C_5 □ C_5`, `C_{2n+1} □ C_{2n+1}`, and
`C_m ⊗ C_m`, and the distinct distance eigenvalue counts answering Atik–Panigrahi's question from
*When Are Standard Graph Products Isomorphic?* (`arXiv:2508.04137v1`) under standard Lean axioms.

## Main declarations

- **Odd-cycle distance spectrum and Kronecker squares**: `distEigenvalues_cycleGraph_odd_zero_eq`,
  `distEigenvalues_cycleGraph_odd_lt_zero_of_ne_zero`,
  `distEigenvalues_cycleGraph_odd_one_lt_zero`,
  `roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd`.
- **Non-distance-regularity**: `neighborSphereCount_boxProd_cycleGraph_five`,
  `not_isDistanceRegular_boxProd_cycleGraph_five`,
  `neighborSphereCount_boxProd_cycleGraph_odd`, `not_isDistanceRegular_boxProd_cycleGraph_odd`,
  `not_isDistanceRegular_tensorProd_cycleGraph_odd`.
- **Distinct distance eigenvalue counts**:
  `card_toFinset_roots_charpoly_distanceMatrix_cycleGraph_odd`,
  `card_toFinset_roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd`, `remark_iso_family`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:
- Theorem 3.3 (`main.tex:287–293`): `distEigenvalues_cycleGraph_odd_zero_eq`,
  `distEigenvalues_cycleGraph_odd_one_lt_zero`, and
  `roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd`.
- Section 3 (`main.tex:304`, Figure 1): `neighborSphereCount_boxProd_cycleGraph_five`,
  `not_isDistanceRegular_boxProd_cycleGraph_five`, `neighborSphereCount_boxProd_cycleGraph_odd`,
  `not_isDistanceRegular_boxProd_cycleGraph_odd`, and
  `not_isDistanceRegular_tensorProd_cycleGraph_odd`.
- Remark 3.1 (`main.tex:306–308`):
  `card_toFinset_roots_charpoly_distanceMatrix_cycleGraph_odd`,
  `card_toFinset_roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd`, and `remark_iso_family`.

## Formalization Notes

The general non-distance-regularity argument for `C_{2n+1} □ C_{2n+1}` (`main.tex:304`) and the
infinite family in Remark 3.1 (`main.tex:306–308`) require the threshold `n ≥ 2` (`2n + 1 ≥ 5`),
where `(1, 3)` (`(0, 2)` in zero-based indexing) has distance `2` from `(1, 1)` (`(0, 0)`),
whereas `C_3 □ C_3 ≃g C_3 ⊗ C_3` is the distance-regular Hamming graph `H(2, 3)` (verified in
`Errata.lean` and documented in `README.md` §4 under Formalization Notes).
-/

public section

namespace Papers.arxiv_2508_04137

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Odd-Cycle Eigenvalue Signs, Injectivity, and Kronecker Square Spectrum -/

section OddCycleEigenvalueBounds

private lemma theta_cos_bounds {n j : ℕ} (hodd : Odd n) (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
    0 < Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) ∧
      Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) < 1 := by
  obtain ⟨m, rfl⟩ := hodd
  have hθ_pos : 0 < Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    positivity
  have hθ_lt : Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have h2j : (2 * j : ℝ) < (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 2 * j < 2 * m + 1)
    nlinarith [Real.pi_pos]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩, ?_⟩
  simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos

private lemma cycleDistEigval_parity_eq {n j : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
    cycleDistEigval n j =
      if Even j then -1 / (2 * (1 + Real.cos (Real.pi * (j : ℝ) / (n : ℝ))))
      else -1 / (2 * (1 - Real.cos (Real.pi * (j : ℝ) / (n : ℝ)))) := by
  set θ : ℝ := Real.pi * (j : ℝ) / (n : ℝ)
  obtain ⟨hcos_pos, hcos_lt⟩ := theta_cos_bounds hodd hj1 hj2
  have hsin_sq : (Real.sin θ) ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hne1 : 1 - Real.cos θ ≠ 0 := by linarith
  have hne2 : 1 + Real.cos θ ≠ 0 := by linarith
  rw [cycleDistEigval_eq_of_pos_le hn hodd hj1 hj2]
  change ((-1 : ℝ) ^ j * Real.cos θ - 1) / (2 * (Real.sin θ) ^ 2) = _
  rw [hsin_sq]
  split_ifs with hev
  · rw [hev.neg_one_pow, one_mul]; field_simp [hne1, hne2]; ring
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_one_mul]; field_simp [hne1, hne2]; ring

private lemma cycleDistEigval_lt_zero_of_pos_le {n j : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
    cycleDistEigval n j < 0 := by
  obtain ⟨hcos_pos, hcos_lt⟩ := theta_cos_bounds hodd hj1 hj2
  rw [cycleDistEigval_parity_eq hn hodd hj1 hj2]
  split_ifs <;> exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

private lemma cycleDistEigval_injOn {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Set.InjOn (cycleDistEigval n) (Finset.Icc 0 (n / 2)) := by
  obtain ⟨m, rfl⟩ := hodd
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
  have hpos0 : 0 < cycleDistEigval (2 * m + 1) 0 := by
    rw [cycleDistEigval_zero ⟨m, rfl⟩]
    have hm1 : 1 ≤ m := by omega
    have : (2 * m + 1) ^ 2 ≥ 9 := by nlinarith
    exact Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos j₁ with rfl | hj₁_pos <;>
    rcases Nat.eq_zero_or_pos j₂ with rfl | hj₂_pos
  · rfl
  · exfalso; linarith [cycleDistEigval_lt_zero_of_pos_le hn ⟨m, rfl⟩ hj₂_pos hj₂.2]
  · exfalso; linarith [cycleDistEigval_lt_zero_of_pos_le hn ⟨m, rfl⟩ hj₁_pos hj₁.2]
  · have hcos_inj : Real.cos (Real.pi * (j₁ : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
        Real.cos (Real.pi * (j₂ : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) → j₁ = j₂ := fun hcos ↦ by
      have hmem : ∀ j : ℕ, j ≤ (2 * m + 1) / 2 →
          Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := fun j hj ↦
        ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
          have : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * m + 1)
          nlinarith [Real.pi_pos])⟩
      have hinj := Real.strictAntiOn_cos.injOn (hmem j₁ hj₁.2) (hmem j₂ hj₂.2) hcos
      have hmul := congrArg (· * ((2 * m + 1 : ℕ) : ℝ)) hinj
      have hn_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne] at hmul
      exact Nat.cast_injective (mul_left_cancel₀ Real.pi_pos.ne' hmul)
    obtain ⟨hc1_pos, hc1_lt⟩ := theta_cos_bounds ⟨m, rfl⟩ hj₁_pos hj₁.2
    obtain ⟨hc2_pos, hc2_lt⟩ := theta_cos_bounds ⟨m, rfl⟩ hj₂_pos hj₂.2
    rw [cycleDistEigval_parity_eq hn ⟨m, rfl⟩ hj₁_pos hj₁.2,
      cycleDistEigval_parity_eq hn ⟨m, rfl⟩ hj₂_pos hj₂.2] at heq
    have hev_gt : ∀ c : ℝ, 0 < c → c < 1 → (-1 / 2 : ℝ) < -1 / (2 * (1 + c)) := fun c hc _ ↦ by
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith
    have hod_lt : ∀ c : ℝ, 0 < c → c < 1 → -1 / (2 * (1 - c)) < (-1 / 2 : ℝ) := fun c hc h1 ↦ by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
    split_ifs at heq with hev1 hev2 hev2
    · have h1 : 2 * (1 + Real.cos (Real.pi * (j₁ : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) ≠ 0 := by linarith
      have h2 : 2 * (1 + Real.cos (Real.pi * (j₂ : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) ≠ 0 := by linarith
      field_simp [h1, h2] at heq; exact hcos_inj (by linarith)
    · exfalso; linarith [hev_gt _ hc1_pos hc1_lt, hod_lt _ hc2_pos hc2_lt]
    · exfalso; linarith [hod_lt _ hc1_pos hc1_lt, hev_gt _ hc2_pos hc2_lt]
    · have h1 : 2 * (1 - Real.cos (Real.pi * (j₁ : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) ≠ 0 := by linarith
      have h2 : 2 * (1 - Real.cos (Real.pi * (j₂ : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) ≠ 0 := by linarith
      field_simp [h1, h2] at heq; exact hcos_inj (by linarith)

/-- For an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`), the largest distance eigenvalue
`distEigenvalues (cycleGraph n) 0` equals `(n ^ 2 - 1) / 4`. -/
theorem distEigenvalues_cycleGraph_odd_zero_eq {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    distEigenvalues (cycleGraph n) ⟨0, by simp; omega⟩ = (((n ^ 2 - 1) / 4 : ℕ) : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa using distEigenvalues_zero_eq_of_isTransmissionRegular
    (isTransmissionRegular_cycleGraph_odd hn hodd)

/-- Every non-leading distance eigenvalue of an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`) is
strictly negative. -/
theorem distEigenvalues_cycleGraph_odd_lt_zero_of_ne_zero {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {i : Fin (Fintype.card (Fin n))} (hi : i ≠ ⟨0, by simp; omega⟩) :
    distEigenvalues (cycleGraph n) i < 0 := by
  have hmem : distEigenvalues (cycleGraph n) i ∈
      ((cycleGraph n).distanceMatrix ℝ).charpoly.roots := by
    rw [roots_charpoly_distanceMatrix_real]
    exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i))
  rw [roots_charpoly_distanceMatrix_cycleGraph_odd hn hodd, Multiset.mem_map] at hmem
  obtain ⟨k, -, hk⟩ := hmem; rw [← hk]
  have hfreq_le : cycleFourierFreq n k ≤ n / 2 := by have := two_mul_cycleFourierFreq_le k; omega
  by_cases hfreq0 : cycleFourierFreq n k = 0
  · exfalso
    have heq_pos : distEigenvalues (cycleGraph n) i = (((n ^ 2 - 1) / 4 : ℕ) : ℝ) := by
      rw [← hk, hfreq0, cycleDistEigval_zero hodd]
    have hcnt1 : Multiset.count (((n ^ 2 - 1) / 4 : ℕ) : ℝ)
        (Finset.univ.val.map fun k : Fin n ↦ cycleDistEigval n (cycleFourierFreq n k)) = 1 := by
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert ⟨0, by omega⟩ (Finset.univ.erase ⟨0, by omega⟩) := by
        ext x; by_cases hx : x = ⟨0, by omega⟩ <;> simp [hx]
      have hcnt0 : Multiset.count (((n ^ 2 - 1) / 4 : ℕ) : ℝ)
          ((Finset.univ.erase ⟨0, by omega⟩).val.map
            fun k : Fin n ↦ cycleDistEigval n (cycleFourierFreq n k)) = 0 := by
        rw [Multiset.count_eq_zero, Multiset.mem_map]; rintro ⟨x, hx, hxq⟩
        have hx0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_val.mp hx)).1
        have hfx_pos : 1 ≤ cycleFourierFreq n x := by
          rw [cycleFourierFreq_apply]; have hxlt := x.isLt; split_ifs with hle
          · exact Nat.pos_of_ne_zero fun h0 ↦ hx0 (Fin.ext h0)
          · omega
        have hfx_le : cycleFourierFreq n x ≤ n / 2 := by
          have := two_mul_cycleFourierFreq_le x; omega
        have hlt := cycleDistEigval_lt_zero_of_pos_le hn hodd hfx_pos hfx_le
        have hnn : (0 : ℝ) ≤ (((n ^ 2 - 1) / 4 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      conv_lhs => rw [huniv]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons,
        show cycleFourierFreq n ⟨0, by omega⟩ = 0 by simp [cycleFourierFreq_apply],
        cycleDistEigval_zero hodd, Multiset.count_cons_self, hcnt0]
    have hcnt2 : 2 ≤ Multiset.count (((n ^ 2 - 1) / 4 : ℕ) : ℝ)
        (Finset.univ.val.map (distEigenvalues (cycleGraph n))) := by
      have hpair : ({⟨0, by simp; omega⟩, i} : Finset (Fin (Fintype.card (Fin n)))).val ≤
          Finset.univ.val := (Multiset.le_iff_subset (Finset.nodup _)).mpr fun _ _ ↦
        Finset.mem_val.mpr (Finset.mem_univ _)
      have hle := Multiset.count_le_of_le (((n ^ 2 - 1) / 4 : ℕ) : ℝ)
        (Multiset.map_le_map (f := distEigenvalues (cycleGraph n)) hpair)
      rw [Finset.insert_val_of_notMem (by simp [hi.symm]), Finset.singleton_val,
        Multiset.map_cons, Multiset.map_singleton, distEigenvalues_cycleGraph_odd_zero_eq hn hodd,
        heq_pos, Multiset.count_cons_self, Multiset.count_singleton_self] at hle
      exact hle
    have heq_roots := (roots_charpoly_distanceMatrix_real (cycleGraph n)).symm.trans
      (roots_charpoly_distanceMatrix_cycleGraph_odd hn hodd)
    rw [heq_roots, hcnt1] at hcnt2; omega
  · exact cycleDistEigval_lt_zero_of_pos_le hn hodd (Nat.pos_of_ne_zero hfreq0) hfreq_le

/-- Strict Perron separation for odd cycles (`3 ≤ n`, `Odd n`): `λ₂ < λ₁`. -/
theorem distEigenvalues_cycleGraph_odd_one_lt_zero {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    distEigenvalues (cycleGraph n) ⟨1, by simp; omega⟩ <
      distEigenvalues (cycleGraph n) ⟨0, by simp; omega⟩ := by
  have h1 : distEigenvalues (cycleGraph n) ⟨1, by simp; omega⟩ < 0 :=
    distEigenvalues_cycleGraph_odd_lt_zero_of_ne_zero hn hodd (by simp [Fin.ext_iff])
  have h0 : 0 < distEigenvalues (cycleGraph n) ⟨0, by simp; omega⟩ := by
    rw [distEigenvalues_cycleGraph_odd_zero_eq hn hodd]
    obtain ⟨m, rfl⟩ := hodd; have hm : 1 ≤ m := by omega
    have : (2 * m + 1) ^ 2 ≥ 9 := by nlinarith
    exact Nat.cast_pos.mpr (by omega)
  linarith

private lemma multiset_map_add_self_eq_bind_replicate_two {α β : Type*} (s : Multiset α)
    (f : α → β) :
    s.map f + s.map f = s.bind fun x ↦ Multiset.replicate 2 (f x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.cons_bind, ← ih, Multiset.replicate_succ,
      Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add, Multiset.add_cons,
      Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]

/-- For an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`) with ordered distance eigenvalues
`lam := distEigenvalues (cycleGraph n)` (where `lam 0 > lam 1`), the distance eigenvalues of
`(cycleGraph n).tensorProd (cycleGraph n)` (with algebraic multiplicities) are `2 * n * lam 0`,
`n * lam i` with multiplicity `2` for each `i ≠ 0`, and `0` with multiplicity `(n - 1) ^ 2`. -/
theorem roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) :
    let lam := distEigenvalues (cycleGraph n)
    (((cycleGraph n).tensorProd (cycleGraph n)).distanceMatrix ℝ).charpoly.roots =
      {2 * (n : ℝ) * lam ⟨0, by simp; omega⟩} +
        ((Finset.univ.erase ⟨0, by simp; omega⟩).val.bind
          fun i ↦ Multiset.replicate 2 ((n : ℝ) * lam i)) +
        Multiset.replicate ((n - 1) ^ 2) (0 : ℝ) := by
  intro lam
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← Iso.charpoly_distanceMatrix_eq (oddCycleBoxTensorIso hn hodd)]
  have hbox := roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular
    (isTransmissionRegular_cycleGraph_odd hn hodd) (isTransmissionRegular_cycleGraph_odd hn hodd)
  have hlam0 : lam ⟨0, by simp; omega⟩ = (((n ^ 2 - 1) / 4 : ℕ) : ℝ) :=
    distEigenvalues_cycleGraph_odd_zero_eq hn hodd
  have htop : (Fintype.card (Fin n) : ℝ) * (((n ^ 2 - 1) / 4 : ℕ) : ℝ) +
      (Fintype.card (Fin n) : ℝ) * (((n ^ 2 - 1) / 4 : ℕ) : ℝ) =
      2 * (n : ℝ) * lam ⟨0, by simp; omega⟩ := by
    simp only [Fintype.card_fin, hlam0]; ring
  have hzero : (Fintype.card (Fin n) - 1) * (Fintype.card (Fin n) - 1) = (n - 1) ^ 2 := by
    rw [Fintype.card_fin, sq]
  rw [hbox, htop, hzero]; simp only [Fintype.card_fin]
  have h0eq : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n))) = ⟨0, by simp; omega⟩ := rfl
  rw [add_assoc ({2 * (n : ℝ) * lam ⟨0, by simp; omega⟩} : Multiset ℝ), h0eq,
    multiset_map_add_self_eq_bind_replicate_two]

end OddCycleEigenvalueBounds

/-! ### 2. Non-Distance-Regularity of `C_5 □ C_5`, `C_{2n+1} □ C_{2n+1}`, and `C_m ⊗ C_m` -/

section NonDistanceRegular

private lemma neighborSphereCount_boxProd_cycleGraph_of_five_le {m : ℕ} [NeZero m]
    (hm : 5 ≤ m) (hodd : Odd m) :
    let G := cycleGraph m □ cycleGraph m
    let x : Fin m × Fin m := (0, 0)
    let y : Fin m × Fin m := (0, ⟨2, by omega⟩)
    let z : Fin m × Fin m := (⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩)
    G.dist x y = 2 ∧ G.dist x z = 2 ∧
      G.neighborSphereCount x y 1 = 1 ∧ G.neighborSphereCount x z 1 = 2 := by
  intro G x y z
  have hconn_cm : (cycleGraph m).Connected := connected_cycleGraph_of_one_le (by omega : 1 ≤ m)
  have hconn_G : G.Connected := hconn_cm.boxProd hconn_cm
  have hdist0 : ∀ a : Fin m, (cycleGraph m).dist 0 a = min a.val (m - a.val) := fun a ↦ by
    rw [dist_cycleGraph_of_odd (by omega : 3 ≤ m) hodd, cycleDist_def, sub_zero, zero_sub,
      Fin.val_neg]
    split_ifs with h0
    · simp [congrArg Fin.val h0]
    · rfl
  have hd0 : G.dist x (0, ⟨1, by omega⟩) = 1 := by
    rw [dist_boxProd_of_connected hconn_cm hconn_cm, SimpleGraph.dist_self, zero_add, hdist0]
    simp; omega
  have hd_last : (cycleGraph m).dist 0 ⟨m - 1, by omega⟩ = 1 := by rw [hdist0]; simp; omega
  have hxy : G.dist x y = 2 := by
    dsimp [x, y]
    rw [dist_boxProd_of_connected hconn_cm hconn_cm, SimpleGraph.dist_self, zero_add, hdist0]
    simp; omega
  have hxz : G.dist x z = 2 := by
    rw [dist_boxProd_of_connected hconn_cm hconn_cm]
    change (cycleGraph m).dist 0 ⟨m - 1, by omega⟩ + (cycleGraph m).dist 0 ⟨m - 1, by omega⟩ = 2
    rw [hd_last]
  have hadj_last : (cycleGraph m).Adj ⟨m - 1, by omega⟩ 0 :=
    (cycleGraph_adj_iff_sub_eq_pm_one (by omega : 3 ≤ m) _ _).mpr (Or.inl (Fin.ext (by
      rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
      change 0 = (m - 1 + 1) % m; rw [show m - 1 + 1 = m by omega, Nat.mod_self])))
  have hy_set : G.neighborSphereFinset x y 1 = {(0, ⟨1, by omega⟩)} := by
    ext w; rw [hconn_G.mem_neighborSphereFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hd1⟩ ↦ ?_, ?_⟩
    · rw [dist_boxProd_of_connected hconn_cm hconn_cm] at hd1
      rcases boxProd_adj.mp hadj with ⟨_, hG2⟩ | ⟨hG2, hG1⟩
      · have hw2 : (cycleGraph m).dist 0 w.2 = 2 := by
          rw [← hG2]; dsimp [y]; rw [hdist0]; simp; omega
        dsimp [x] at hd1; rw [hw2] at hd1; omega
      · have hw1_0 : w.1 = 0 := hG1.symm
        have hw2_1 : (cycleGraph m).dist 0 w.2 = 1 := by
          dsimp [x] at hd1; rw [hw1_0, SimpleGraph.dist_self, zero_add] at hd1; exact hd1
        rcases (cycleGraph_adj_iff_sub_eq_pm_one (by omega : 3 ≤ m)
            ⟨2, by omega⟩ w.2).mp hG2 with hw2 | hy2
        · exfalso; have hw2val : w.2.val = 3 := by
            rw [hw2, Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
            simp [Nat.mod_eq_of_lt (by omega : 3 < m)]
          rw [hdist0, hw2val] at hw2_1; omega
        · have hw2val : w.2.val = 1 := by
            have := congrArg Fin.val hy2
            rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
            have hlt := w.2.isLt; by_cases hwlt : w.2.val + 1 < m
            · rw [Nat.mod_eq_of_lt hwlt] at this; simp at this; omega
            · rw [show w.2.val + 1 = m by omega, Nat.mod_self] at this; simp at this
          exact Prod.ext hw1_0 (Fin.ext hw2val)
    · rintro rfl; refine ⟨boxProd_adj.mpr (Or.inr ⟨?_, rfl⟩), hd0⟩
      exact (cycleGraph_adj_iff_sub_eq_pm_one (by omega : 3 ≤ m) _ _).mpr (Or.inr (Fin.ext (by
        dsimp [y]; rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
        simp [Nat.mod_eq_of_lt (by omega : 2 < m)])))
  have hz_set : G.neighborSphereFinset x z 1 =
      {(⟨m - 1, by omega⟩, 0), (0, ⟨m - 1, by omega⟩)} := by
    ext w; rw [hconn_G.mem_neighborSphereFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hd1⟩ ↦ ?_, ?_⟩
    · rw [dist_boxProd_of_connected hconn_cm hconn_cm] at hd1; dsimp [x, z] at hd1 hadj
      rcases boxProd_adj.mp hadj with ⟨_, hG2⟩ | ⟨_, hG1⟩
      · have hw2 : (cycleGraph m).dist 0 w.2 = 1 := by rw [← hG2]; exact hd_last
        have hw1 : (cycleGraph m).dist w.1 0 = 0 := by rw [SimpleGraph.dist_comm]; omega
        exact Or.inr (Prod.ext (hconn_cm.dist_eq_zero_iff.mp hw1) hG2.symm)
      · have hw1 : (cycleGraph m).dist 0 w.1 = 1 := by rw [← hG1]; exact hd_last
        have hw2 : (cycleGraph m).dist w.2 0 = 0 := by rw [SimpleGraph.dist_comm]; omega
        exact Or.inl (Prod.ext hG1.symm (hconn_cm.dist_eq_zero_iff.mp hw2))
    · rintro (rfl | rfl)
      · refine ⟨boxProd_adj.mpr (Or.inr ⟨hadj_last, rfl⟩), ?_⟩
        rw [dist_boxProd_of_connected hconn_cm hconn_cm, SimpleGraph.dist_self, add_zero]
        exact hd_last
      · refine ⟨boxProd_adj.mpr (Or.inl ⟨hadj_last, rfl⟩), ?_⟩
        rw [dist_boxProd_of_connected hconn_cm hconn_cm, SimpleGraph.dist_self, zero_add]
        exact hd_last
  have hne_z : (⟨m - 1, by omega⟩, (0 : Fin m)) ≠ ((0 : Fin m), ⟨m - 1, by omega⟩) := fun h ↦ by
    have := congrArg (fun p : Fin m × Fin m ↦ p.1.val) h; simp at this; omega
  exact ⟨hxy, hxz,
    by rw [neighborSphereCount_eq_card_neighborSphereFinset, hy_set, Finset.card_singleton],
    by rw [neighborSphereCount_eq_card_neighborSphereFinset, hz_set, Finset.card_pair hne_z]⟩

/-- Concrete `C_5 □ C_5` distance-2 witness: `x = (0, 0)`, `y = (0, 2)`, and `z = (4, 4)` both
have distance `2` from `x`, yet `c_2^y = 1` and `c_2^z = 2`. -/
theorem neighborSphereCount_boxProd_cycleGraph_five :
    let G := cycleGraph 5 □ cycleGraph 5
    let x : Fin 5 × Fin 5 := (0, 0)
    let y : Fin 5 × Fin 5 := (0, 2)
    let z : Fin 5 × Fin 5 := (4, 4)
    G.dist x y = 2 ∧ G.dist x z = 2 ∧
      G.neighborSphereCount x y 1 = 1 ∧ G.neighborSphereCount x z 1 = 2 :=
  neighborSphereCount_boxProd_cycleGraph_of_five_le (by omega) ⟨2, rfl⟩

/-- The Cartesian product `cycleGraph 5 □ cycleGraph 5` is not distance-regular. -/
theorem not_isDistanceRegular_boxProd_cycleGraph_five :
    ∀ (k ρ : ℕ) (arr : IntersectionArray ρ),
      ¬ (cycleGraph 5 □ cycleGraph 5).IsDistanceRegular k ρ arr := by
  intro k ρ arr hdr
  obtain ⟨hxy, hxz, hcy, hcz⟩ := neighborSphereCount_boxProd_cycleGraph_five
  have h1 := hdr.cVal_spec (u := (0, 0)) (v := (0, 2)) (l := 2) (by omega) hxy
  have h2 := hdr.cVal_spec (u := (0, 0)) (v := (4, 4)) (l := 2) (by omega) hxz
  simp only [Nat.reduceSub] at h1 h2; omega

/-- General `C_{2n+1} □ C_{2n+1}` (`2 ≤ n`) distance-2 witness: `x = (0, 0)`, `y = (0, 2)`, and
`z = (2n, 2n)` both have distance `2` from `x`, yet `c_2^y = 1` and `c_2^z = 2`. -/
theorem neighborSphereCount_boxProd_cycleGraph_odd {n : ℕ} (hn : 2 ≤ n) :
    let m := 2 * n + 1
    let G := cycleGraph m □ cycleGraph m
    let x : Fin m × Fin m := (0, 0)
    let y : Fin m × Fin m := (0, ⟨2, by omega⟩)
    let z : Fin m × Fin m := (⟨2 * n, by omega⟩, ⟨2 * n, by omega⟩)
    G.dist x y = 2 ∧ G.dist x z = 2 ∧
      G.neighborSphereCount x y 1 = 1 ∧ G.neighborSphereCount x z 1 = 2 :=
  neighborSphereCount_boxProd_cycleGraph_of_five_le (m := 2 * n + 1) (by omega) ⟨n, rfl⟩

/-- For every `n ≥ 2` (`m = 2 * n + 1 ≥ 5`), the Cartesian product
`cycleGraph (2 * n + 1) □ cycleGraph (2 * n + 1)` is not distance-regular. -/
theorem not_isDistanceRegular_boxProd_cycleGraph_odd {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k ρ : ℕ) (arr : IntersectionArray ρ),
      ¬ (cycleGraph (2 * n + 1) □ cycleGraph (2 * n + 1)).IsDistanceRegular k ρ arr := by
  intro k ρ arr hdr
  obtain ⟨hxy, hxz, hcy, hcz⟩ := neighborSphereCount_boxProd_cycleGraph_odd hn
  have h1 := hdr.cVal_spec (u := (0, 0)) (v := (0, ⟨2, by omega⟩)) (l := 2) (by omega) hxy
  have h2 := hdr.cVal_spec (u := (0, 0))
    (v := (⟨2 * n, by omega⟩, ⟨2 * n, by omega⟩)) (l := 2) (by omega) hxz
  simp only [Nat.reduceSub] at h1 h2; omega

/-- For every odd `m ≥ 5`, the Kronecker product `(cycleGraph m).tensorProd (cycleGraph m)` is not
distance-regular. -/
theorem not_isDistanceRegular_tensorProd_cycleGraph_odd {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    ∀ (k ρ : ℕ) (arr : IntersectionArray ρ),
      ¬ ((cycleGraph m).tensorProd (cycleGraph m)).IsDistanceRegular k ρ arr := by
  obtain ⟨n, rfl⟩ := hodd; have hn : 2 ≤ n := by omega
  intro k ρ arr hdr
  exact not_isDistanceRegular_boxProd_cycleGraph_odd hn k ρ arr
    ((oddCycleBoxTensorIso (by omega : 3 ≤ 2 * n + 1) ⟨n, rfl⟩).isDistanceRegular_iff.mpr hdr)

end NonDistanceRegular

/-! ### 3. Distinct Distance Eigenvalue Counts and Infinite Family Answering Atik–Panigrahi -/

section DistinctDistanceEigenvalues

/-- For every odd `n ≥ 3`, the cycle graph `cycleGraph n` has `(n + 1) / 2` distinct real distance
eigenvalues. -/
theorem card_toFinset_roots_charpoly_distanceMatrix_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) :
    ((cycleGraph n).distanceMatrix ℝ).charpoly.roots.toFinset.card = (n + 1) / 2 := by
  rw [roots_charpoly_distanceMatrix_cycleGraph_odd hn hodd]
  have himg_eq :
      ((Finset.univ : Finset (Fin n)).image
          fun k : Fin n ↦ cycleDistEigval n (cycleFourierFreq n k)) =
        (Finset.Icc 0 (n / 2)).image (cycleDistEigval n) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, Nat.zero_le]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩; have hk := two_mul_cycleFourierFreq_le k
      exact ⟨cycleFourierFreq n k, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; refine ⟨⟨j, by omega⟩, ?_⟩
      simp [cycleFourierFreq_apply, show 2 * j ≤ n by omega]
  have htofin :
      (Finset.univ.val.map fun k : Fin n ↦ cycleDistEigval n (cycleFourierFreq n k)).toFinset =
        (Finset.univ : Finset (Fin n)).image
          fun k : Fin n ↦ cycleDistEigval n (cycleFourierFreq n k) := by ext x; simp
  rw [htofin, himg_eq, Finset.card_image_of_injOn (cycleDistEigval_injOn hn hodd), Nat.card_Icc]
  obtain ⟨m, rfl⟩ := hodd; omega

/-- For every odd `n ≥ 3`, the Kronecker square `(cycleGraph n).tensorProd (cycleGraph n)` has
`(n + 3) / 2` distinct real distance eigenvalues. -/
theorem card_toFinset_roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) :
    (((cycleGraph n).tensorProd (cycleGraph n)).distanceMatrix ℝ).charpoly.roots.toFinset.card =
      (n + 3) / 2 := by
  rw [roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd hn hodd]
  set lam := distEigenvalues (cycleGraph n)
  set S : Finset ℝ := (Finset.univ.erase ⟨0, by simp; omega⟩).image fun i ↦ (n : ℝ) * lam i
  have h0_pos : 0 < 2 * (n : ℝ) * lam ⟨0, by simp; omega⟩ := by
    have hlam0 := distEigenvalues_cycleGraph_odd_zero_eq hn hodd
    have htr_pos : 0 < (((n ^ 2 - 1) / 4 : ℕ) : ℝ) := by
      obtain ⟨m, rfl⟩ := hodd; have hm : 1 ≤ m := by omega
      have : (2 * m + 1) ^ 2 ≥ 9 := by nlinarith
      exact Nat.cast_pos.mpr (by omega)
    dsimp [lam]; rw [hlam0]; positivity
  have hS_neg : ∀ x ∈ S, x < 0 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < n)
      (distEigenvalues_cycleGraph_odd_lt_zero_of_ne_zero hn hodd (Finset.mem_erase.mp hi).1)
  have htofin :
      ({2 * (n : ℝ) * lam ⟨0, by simp; omega⟩} +
          ((Finset.univ.erase ⟨0, by simp; omega⟩).val.bind
            fun i ↦ Multiset.replicate 2 ((n : ℝ) * lam i)) +
          Multiset.replicate ((n - 1) ^ 2) (0 : ℝ)).toFinset =
        insert (2 * (n : ℝ) * lam ⟨0, by simp; omega⟩) (insert 0 S) := by
    have hpow_ne : (n - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    ext x
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_bind,
      Multiset.mem_replicate, Finset.mem_insert, S, Finset.mem_image, Finset.mem_val]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | ⟨i, hi, _, hx⟩) | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i, hi, hx.symm⟩)
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨hpow_ne, rfl⟩
      · exact Or.inl (Or.inr ⟨i, hi, by simp, rfl⟩)
  rw [htofin, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨h0_pos.ne', fun hmem ↦ by linarith [hS_neg _ hmem]⟩),
    Finset.card_insert_of_notMem (fun hmem ↦ (hS_neg 0 hmem).ne rfl)]
  have hS_card : S.card = (n + 1) / 2 - 1 := by
    have hinj_n : Set.InjOn (fun x : ℝ ↦ (n : ℝ) * x)
        ((Finset.univ.erase ⟨0, by simp; omega⟩).image lam) := fun a _ b _ hab ↦
      mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0) hab
    have hS_eq : S = ((Finset.univ.erase ⟨0, by simp; omega⟩).image lam).image ((n : ℝ) * ·) := by
      ext x; simp [S]
    rw [hS_eq, Finset.card_image_of_injOn hinj_n]
    have hlam_all :
        ((Finset.univ : Finset (Fin (Fintype.card (Fin n)))).image lam).card = (n + 1) / 2 := by
      have hto : ((cycleGraph n).distanceMatrix ℝ).charpoly.roots.toFinset =
          (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).image lam := by
        rw [roots_charpoly_distanceMatrix_real]; ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
          true_and, Finset.mem_image, lam]
      rw [← hto]; exact card_toFinset_roots_charpoly_distanceMatrix_cycleGraph_odd hn hodd
    have huniv :
        (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).image lam =
          insert (lam ⟨0, by simp; omega⟩) ((Finset.univ.erase ⟨0, by simp; omega⟩).image lam) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · by_cases hi0 : i = ⟨0, by simp; omega⟩
        · exact Or.inl (by rw [← hi, hi0])
        · exact Or.inr ⟨i, ⟨hi0, trivial⟩, hi⟩
      · rintro (rfl | ⟨i, _, rfl⟩)
        · exact ⟨⟨0, by simp; omega⟩, rfl⟩
        · exact ⟨i, rfl⟩
    have hnot0 : lam ⟨0, by simp; omega⟩ ∉ (Finset.univ.erase ⟨0, by simp; omega⟩).image lam := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have hneg :=
        distEigenvalues_cycleGraph_odd_lt_zero_of_ne_zero hn hodd (Finset.mem_erase.mp hi).1
      have hpos : 0 < lam ⟨0, by simp; omega⟩ :=
        (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp h0_pos
      linarith
    rw [huniv, Finset.card_insert_of_notMem hnot0] at hlam_all; omega
  rw [hS_card]; obtain ⟨m, rfl⟩ := hodd; omega

/-- For every odd `n ≥ 5`, `G = (cycleGraph n).tensorProd (cycleGraph n)` is a connected,
`4`-regular, non-distance-regular graph of diameter `n - 1` whose number of distinct real
distance eigenvalues `(n + 3) / 2` is strictly less than `G.diam + 1`. -/
theorem remark_iso_family {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    let G := (cycleGraph n).tensorProd (cycleGraph n)
    G.Connected ∧
      G.IsRegularOfDegree 4 ∧
      (∀ (k ρ : ℕ) (arr : IntersectionArray ρ), ¬ G.IsDistanceRegular k ρ arr) ∧
      G.diam = n - 1 ∧
      (G.distanceMatrix ℝ).charpoly.roots.toFinset.card = (n + 3) / 2 ∧
      (G.distanceMatrix ℝ).charpoly.roots.toFinset.card < G.diam + 1 := by
  intro G
  have hn3 : 3 ≤ n := by omega
  have hconn : G.Connected :=
    (oddCycleBoxTensorIso hn3 hodd).connected_iff.mp
      ((connected_cycleGraph_of_one_le (by omega : 1 ≤ n)).boxProd
        (connected_cycleGraph_of_one_le (by omega : 1 ≤ n)))
  have hreg_c : (cycleGraph n).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph hn3
  have hreg_G : G.IsRegularOfDegree 4 := fun p ↦ by
    rw [degree_tensorProd_pair, hreg_c p.1, hreg_c p.2]
  have hnot_dr := not_isDistanceRegular_tensorProd_cycleGraph_odd hn hodd
  have hdiam : G.diam = n - 1 := diam_tensorProd_cycleGraph_odd_self hn3 hodd
  have hcard := card_toFinset_roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd hn3 hodd
  have hlt : (G.distanceMatrix ℝ).charpoly.roots.toFinset.card < G.diam + 1 := by
    rw [hcard, hdiam]; obtain ⟨m, rfl⟩ := hodd; omega
  exact ⟨hconn, hreg_G, hnot_dr, hdiam, hcard, hlt⟩

end DistinctDistanceEigenvalues

end Papers.arxiv_2508_04137
