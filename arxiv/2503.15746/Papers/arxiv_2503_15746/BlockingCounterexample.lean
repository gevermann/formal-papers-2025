module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.BlockingPath
public import Papers.arxiv_2503_15746.VertAugFinal

/-!
# Polluted Modified Bootstrap Percolation: Counterexample to Unaugmented Lemma 2.2

This module provides a compiling genuine-carrier counterexample showing that Lemma 2.2
(`\label{lemma:blocking}`, `main.tex:491-502`) fails as literally stated when `k = 3`, `m = 5`,
`ε = δ = 1`, `p = 1 / 100` (where `blockHeight 5 1 (1/100) = 200`, `vertProtHeight 3 1 (1/100)
= 300`, so `H_V < 3 * N = 600` leaves vertical corridors shorter than the vertical staircase jump):
for every valid `(S1)`–`(S3)` witness choice along the staircase, every occupied cluster of
`mbpFinal ξ_c` has $\ell^\infty$-diameter `0 ≤ 5 / 4`, yet `((blockWidth 1 (1/100) + 10, 101) ∉ A)`
satisfies `mbpFinal ξ_o u = .occupied ≠ .openSite = mbpFinal ξ_c u`.
-/

public section

namespace Papers.arxiv_2503_15746

open Combinatorics.Grid

private lemma exp_one_lt_three : Real.exp 1 < (3 : ℝ) := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6
        ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
  have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [show (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6 by norm_num]
  have hmul : (1 / 3 : ℝ) * Real.exp 1 < (Real.exp 1)⁻¹ * Real.exp 1 :=
    mul_lt_mul_of_pos_right hinv (Real.exp_pos 1)
  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul
  linarith

private lemma blockWidth_one_inv100_ge_400 : 400 ≤ blockWidth 1 (1 / 100) := by
  rw [blockWidth_def]
  have hexp4 : Real.exp 4 < (100 : ℝ) := by
    calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
      _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by decide)
      _ < 100 := by norm_num
  have hlog4 : (4 : ℝ) < Real.log 100 := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ < Real.log 100 := Real.log_lt_log (Real.exp_pos 4) hexp4
  have hprod : (400 : ℝ) ≤ 1 * (1 / 100 : ℝ)⁻¹ * Real.log (1 / 100 : ℝ)⁻¹ := by norm_num; linarith
  exact Nat.le_floor hprod

private lemma blockHeight_five_one_inv100 : blockHeight 5 1 (1 / 100) = 200 := by
  rw [blockHeight_def]
  have h20 : (1 : ℝ) / ((5 : ℕ) * (1 / 100 : ℝ)) = ((20 : ℕ) : ℝ) := by norm_num
  rw [h20, Nat.ceil_natCast]

/-- **Counterexample to unaugmented Lemma 2.2 (`main.tex:491-502`)**: for `m = 5`, `k = 3`,
`ε = 1`, `δ = 1`, `p = 1/100` (where `3 * N = 600 > 300 = H_V`), there exist a valid bi-infinite
block path `z` and configuration `ξ₀` of safe blocks such that for every valid `(S1)`–`(S3)` witness
choice at the turn blocks `turnIndexSeq z hz r`, every occupied cluster of `mbpFinal ξ_c` has
$\ell^\infty$-diameter `0 ≤ 5 / 4`, yet `u = (blockWidth 1 (1/100) + 10, 101) ∉ A` satisfies
`mbpFinal ξ_o u = .occupied ≠ .openSite = mbpFinal ξ_c u`. -/
theorem lemma_blocking_counterexample_k3_m5 :
    let m := 5
    let k := 3
    let ε : ℝ := 1
    let δ : ℝ := 1
    let p : ℝ := 1 / 100
    let M := blockWidth δ p
    ∃ (z : ℤ → ℤ × ℤ) (hz : IsValidBlockPath z) (ξ₀ : (ℤ × ℤ) → SiteState),
      (∀ i : ℤ, IsSafeBlock m k ε δ p (z i) ξ₀) ∧
      ∀ (x_pt : ℤ → ℤ × ℤ) (y_H : ℤ → ℤ),
        (∀ r : ℤ, IsSafeBlockWith m k ε δ p (z (turnIndexSeq z hz r)) (x_pt r) (y_H r) ξ₀) →
        let A := aboveBlocking (fun r ↦ (x_pt r).1) (fun r ↦ y_H r + 2) (fun r ↦ (x_pt r).2)
        let ξ_o := overrideOn A .occupied ξ₀
        let ξ_c := overrideOn A .closed ξ₀
        (∀ u v : ℤ × ℤ,
          Relation.ReflTransGen
            (fun a b ↦ gridGraphZ2.Adj a b ∧
              mbpFinal ξ_c a = .occupied ∧ mbpFinal ξ_c b = .occupied)
            u v → (lInfDistZ2 u v : ℝ) ≤ (m : ℝ) / 4) ∧
        ((M : ℤ) + 10, 101) ∉ A ∧
        mbpFinal ξ_o ((M : ℤ) + 10, 101) = .occupied ∧
        mbpFinal ξ_c ((M : ℤ) + 10, 101) = .openSite := by
  classical
  let m := 5
  let k := 3
  let ε : ℝ := 1
  let δ : ℝ := 1
  let p : ℝ := 1 / 100
  have hM : 400 ≤ blockWidth δ p := blockWidth_one_inv100_ge_400
  have hN : blockHeight m ε p = 200 := blockHeight_five_one_inv100
  have hHV : vertProtHeight k ε p = 300 := by
    rw [vertProtHeight_def]
    dsimp only [k, ε, p]
    rw [show (1 : ℝ) * (1 / 100 : ℝ)⁻¹ = ((100 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  let z : ℤ → ℤ × ℤ := fun i ↦ (i / 3, 2 * (i / 3) + i % 3)
  have hz_step (i : ℤ) :
      (i % 3 = 0 → z (i + 1) - z i = (0, 1)) ∧
      (i % 3 = 1 → z (i + 1) - z i = (0, 1)) ∧
      (i % 3 = 2 → z (i + 1) - z i = (1, 0)) := by
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;>
    · ext <;> simp [z] <;> omega
  have hz : IsValidBlockPath z := by
    rw [isValidBlockPath_def]
    refine ⟨fun i ↦ ?_, fun i h3 ↦ ?_⟩
    · rcases show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega with h0 | h1 | h2
      · exact Or.inr ((hz_step i).1 h0)
      · exact Or.inr ((hz_step i).2.1 h1)
      · exact Or.inl ((hz_step i).2.2 h2)
    · have s0 := hz_step i; have s1 := hz_step (i + 1); have s2 := hz_step (i + 2)
      rcases show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega with h0 | h1 | h2
      · have a1 := s1.2.1 (by omega); have a2 := s2.2.2 (by omega)
        rw [show i + 1 + 1 = i + 2 by omega] at a1
        rw [show i + 2 + 1 = i + 3 by omega] at a2
        rw [a1, a2] at h3; exact absurd h3.2 (by decide)
      · have a0 := s0.2.1 h1; have a1 := s1.2.2 (by omega)
        rw [show i + 1 + 1 = i + 2 by omega] at a1
        rw [a0, a1] at h3; exact absurd h3.1 (by decide)
      · have a0 := s0.2.2 h2; have a1 := s1.1 (by omega)
        rw [show i + 1 + 1 = i + 2 by omega] at a1
        rw [a0, a1] at h3; exact absurd h3.1 (by decide)
  have hturn_iff (i : ℤ) : IsTurnIndex z i ↔ i % 3 = 0 := by
    rw [isTurnIndex_def]
    constructor
    · rintro ⟨hi0, hi1⟩
      rcases show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega with h0 | h1 | h2
      · exact h0
      · have hp : z i - z (i - 1) = (0, 1) := by
          simpa [show i - 1 + 1 = i by omega] using (hz_step (i - 1)).1 (by omega)
        rw [hp] at hi0; exact absurd hi0 (by decide)
      · have hn : z (i + 1) - z i = (1, 0) := (hz_step i).2.2 h2
        rw [hn] at hi1; exact absurd hi1 (by decide)
    · intro h0
      refine ⟨?_, (hz_step i).1 h0⟩
      simpa [show i - 1 + 1 = i by omega] using (hz_step (i - 1)).2.2 (by omega)
  have ht_eq (r : ℤ) : turnIndexSeq z hz r = 3 * r := by
    have hstep_pos (n : ℕ) : turnIndexSeq z hz (n : ℤ) = 3 * (n : ℤ) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, turnIndexSeq_zero_eq_nextTurn]
        have hn := nextTurn_spec hz (-1)
        rcases hn with ⟨hgt, _, hturn, hmin⟩
        have hmod := (hturn_iff _).mp hturn
        by_contra hne
        exact hmin 0 (by omega) (by omega) ((hturn_iff 0).mpr (by omega))
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, (turnIndexSeq_succ_step z hz n).1, ih]
        have hn := nextTurn_spec hz (3 * (n : ℤ))
        rcases hn with ⟨hgt, _, hturn, hmin⟩
        have hmod := (hturn_iff _).mp hturn
        by_contra hne
        exact hmin (3 * (n : ℤ) + 3) (by omega) (by omega) ((hturn_iff _).mpr (by omega))
    have hstep_neg (n : ℕ) : turnIndexSeq z hz (-((n : ℤ))) = 3 * (-((n : ℤ))) := by
      induction n with
      | zero => simpa using hstep_pos 0
      | succ n ih =>
        have hs := (turnIndexSeq_succ_step z hz (-((n + 1 : ℕ) : ℤ))).1
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, ih] at hs
        have hn := nextTurn_spec hz (turnIndexSeq z hz (-((n + 1 : ℕ) : ℤ)))
        rw [← hs] at hn
        rcases hn with ⟨hgt, _, hturn, hmin⟩
        have hturn_l : IsTurnIndex z (turnIndexSeq z hz (-((n + 1 : ℕ) : ℤ))) :=
          (turnIndexSeq_succ_step z hz (-((n + 1 : ℕ) : ℤ))).2
        have hmod := (hturn_iff _).mp hturn_l
        have hno_between := hmin (3 * (-((n + 1 : ℕ) : ℤ)))
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · have hgap := turnIndexSeq_gap hz (-((n + 1 : ℕ) : ℤ))
          rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, ih,
            show 3 * -((n : ℤ)) = -(3 * (n : ℤ)) by omega] at hgap
          have hd3 : (turnIndexSeq z hz (-((n + 1 : ℕ) : ℤ))) / 3 ≤ -(n : ℤ) - 2 := by omega
          have hgap2 : (z (-(3 * (n : ℤ)))).2 -
              (z (turnIndexSeq z hz (-((n + 1 : ℕ) : ℤ)))).2 ≤ 2 := hgap.2.2.2
          simp only [z] at hgap2
          omega
        · exact absurd hmod (by omega)
    rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
    · exact hstep_pos n
    · exact hstep_neg n
  let ξ₀ : (ℤ × ℤ) → SiteState := fun u ↦
    if u = ((blockWidth δ p : ℤ) + 10, 100) then .occupied
    else if ∃ i : ℤ, u = ((blockWidth δ p : ℤ) * (z i).1 + 10, 200 * (z i).2 + 100) then .closed
    else .openSite
  have hsafe : ∀ i : ℤ, IsSafeBlock m k ε δ p (z i) ξ₀ := by
    intro i
    rw [isSafeBlock_iff]
    refine ⟨((blockWidth δ p : ℤ) * (z i).1 + 10, 200 * (z i).2 + 100), 200 * (z i).2, ?_⟩
    have hnot_occ :
        ((blockWidth δ p : ℤ) * (z i).1 + 10, 200 * (z i).2 + 100) ≠
          ((blockWidth δ p : ℤ) + 10, 100) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hzi1 : (z i).1 = 1 := by
        have hM_ne : (blockWidth δ p : ℤ) ≠ 0 := by omega
        nlinarith
      have hzi2 : (z i).2 = 0 := by omega
      simp only [z] at hzi1 hzi2
      omega
    refine ⟨?_, ?_, ⟨by decide, by rw [hHV]; decide⟩, ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blockUpperHalf_def, mem_rectFinset_iff, hN]
      simp only [Nat.reduceDiv]
      constructor <;> omega
    · simp only [ξ₀, hnot_occ, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, rfl⟩ h
    · rw [hN, hHV]; omega
    · intro u hu hocc
      rw [vertProtRect_def, mem_rectFinset_iff, hN, hHV] at hu
      have hu_eq : u = ((blockWidth δ p : ℤ) + 10, 100) := by
        by_contra hne
        simp only [ξ₀, hne, ↓reduceIte] at hocc
        split_ifs at hocc
      rw [hu_eq] at hu
      have hzi1 : (z i).1 = 1 := by
        rcases lt_or_gt_of_ne (show (z i).1 ≠ 1 by
            intro h1; simp only [z] at h1 hu; omega) with hlt | hgt
        · have : (blockWidth δ p : ℤ) * (z i).1 ≤ 0 := by nlinarith
          omega
        · have : (2 : ℤ) * (blockWidth δ p : ℤ) ≤ (blockWidth δ p : ℤ) * (z i).1 := by nlinarith
          omega
      simp only [z] at hzi1
      have : 2 ≤ (z i).2 := by simp [z]; omega
      omega
    · rw [horizProtWidth_def]; omega
    · rw [hN]; simp only [Nat.reduceDiv]; omega
    · intro u hu hocc
      rw [horizProtRect_def, mem_rectFinset_iff] at hu
      have hu_eq : u = ((blockWidth δ p : ℤ) + 10, 100) := by
        by_contra hne
        simp only [ξ₀, hne, ↓reduceIte] at hocc
        split_ifs at hocc
      rw [hu_eq] at hu
      omega
  refine ⟨z, hz, ξ₀, hsafe, fun x_pt y_H hw ↦ ?_⟩
  have hxw_val (r : ℤ) :
      (x_pt r).1 = (blockWidth δ p : ℤ) * r + 10 ∧ (x_pt r).2 = 400 * r + 100 := by
    have hmem := (hw r).mem_upper
    have hs1 := (hw r).s1
    rw [ht_eq r] at hmem
    have hzr : z (3 * r) = (r, 2 * r) := by ext <;> simp [z]
    rw [hzr, blockUpperHalf_def, mem_rectFinset_iff, hN] at hmem
    dsimp only at hmem
    by_cases hocc : x_pt r = ((blockWidth δ p : ℤ) + 10, 100)
    · simp [ξ₀, hocc] at hs1
    · simp only [ξ₀, hocc, ↓reduceIte] at hs1
      split_ifs at hs1 with hex
      · obtain ⟨j, hj⟩ := hex
        have hx_bnd : (blockWidth δ p : ℤ) * r ≤ (blockWidth δ p : ℤ) * (z j).1 + 10 ∧
            (blockWidth δ p : ℤ) * (z j).1 + 10 <
              (blockWidth δ p : ℤ) * r + (blockWidth δ p : ℤ) := by
          rw [hj] at hmem; dsimp only [δ, p] at hmem ⊢; exact hmem.1
        have hy_bnd : 200 * (2 * r) + 100 ≤ 200 * (z j).2 + 100 ∧
            200 * (z j).2 + 100 < 200 * (2 * r) + 100 + 100 := by
          rw [hj] at hmem; exact hmem.2
        have hzj1 : (z j).1 = r := by
          by_contra hne
          dsimp only [δ, p] at hx_bnd hM
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (blockWidth 1 (1 / 100) : ℤ) * (z j).1 ≤
                (blockWidth 1 (1 / 100) : ℤ) * r - (blockWidth 1 (1 / 100) : ℤ) := by nlinarith
            omega
          · have : (blockWidth 1 (1 / 100) : ℤ) * r + (blockWidth 1 (1 / 100) : ℤ) ≤
                (blockWidth 1 (1 / 100) : ℤ) * (z j).1 := by nlinarith
            omega
        have hzj2 : (z j).2 = 2 * r := by omega
        rw [hzj1, hzj2] at hj
        exact ⟨by rw [hj], by rw [hj]; ring⟩
  have hyw_val (r : ℤ) : 400 * r + 2 ≤ y_H r + 2 ∧ y_H r + 2 ≤ 400 * r + 97 := by
    have hv := (hw r).s3_vert
    rw [ht_eq r] at hv
    have hzr : z (3 * r) = (r, 2 * r) := by ext <;> simp [z]
    rw [hzr, hN] at hv
    simp only [Nat.reduceDiv] at hv
    omega
  let x_w : ℤ → ℤ := fun r ↦ (x_pt r).1
  let y_w : ℤ → ℤ := fun r ↦ y_H r + 2
  let y_c : ℤ → ℤ := fun r ↦ (x_pt r).2
  let A := aboveBlocking x_w y_w y_c
  let ξ_o := overrideOn A .occupied ξ₀
  let ξ_c := overrideOn A .closed ξ₀
  have h101_nA : ((blockWidth δ p : ℤ) + 10, 101) ∉ A := by
    rw [mem_aboveBlocking_iff]
    rintro ⟨r, ⟨hx1, hx2, _⟩ | ⟨hx, hy⟩⟩
    · have h1 := (hxw_val r).1; have h2 := (hxw_val (r + 1)).1
      dsimp only [x_w] at hx1 hx2; rw [h1] at hx1; rw [h2] at hx2
      rcases le_or_gt r 0 with hr0 | hr1
      · have : (blockWidth δ p : ℤ) * (r + 1) ≤ (blockWidth δ p : ℤ) * 1 := by nlinarith
        omega
      · have : (blockWidth δ p : ℤ) * 2 ≤ (blockWidth δ p : ℤ) * r := by nlinarith
        omega
    · have h1 := (hxw_val r).1; have h2 := (hxw_val r).2
      dsimp only [x_w, y_c] at hx hy; rw [h1] at hx; rw [h2] at hy
      have hr1 : r = 1 :=
        Int.eq_of_mul_eq_mul_left (by omega) (show (blockWidth δ p : ℤ) * r =
          (blockWidth δ p : ℤ) * 1 by omega)
      subst hr1; omega
  have h100_nA : ((blockWidth δ p : ℤ) + 10, 100) ∉ A := by
    rw [mem_aboveBlocking_iff]
    rintro ⟨r, ⟨hx1, hx2, _⟩ | ⟨hx, hy⟩⟩
    · have h1 := (hxw_val r).1; have h2 := (hxw_val (r + 1)).1
      dsimp only [x_w] at hx1 hx2; rw [h1] at hx1; rw [h2] at hx2
      rcases le_or_gt r 0 with hr0 | hr1
      · have : (blockWidth δ p : ℤ) * (r + 1) ≤ (blockWidth δ p : ℤ) * 1 := by nlinarith
        omega
      · have : (blockWidth δ p : ℤ) * 2 ≤ (blockWidth δ p : ℤ) * r := by nlinarith
        omega
    · have h1 := (hxw_val r).1; have h2 := (hxw_val r).2
      dsimp only [x_w, y_c] at hx hy; rw [h1] at hx; rw [h2] at hy
      have hr1 : r = 1 :=
        Int.eq_of_mul_eq_mul_left (by omega) (show (blockWidth δ p : ℤ) * r =
          (blockWidth δ p : ℤ) * 1 by omega)
      subst hr1; omega
  have hM9_memA : ((blockWidth δ p : ℤ) + 9, 101) ∈ A := by
    rw [mem_aboveBlocking_iff]
    refine ⟨0, Or.inl ⟨?_, ?_, ?_⟩⟩
    · have h0 := (hxw_val 0).1; dsimp only [x_w]; omega
    · have h1 := (hxw_val 1).1
      rw [show (0 : ℤ) + 1 = 1 by rfl]
      dsimp only [x_w]; omega
    · have hy0 := (hyw_val 0).2; dsimp only [y_w]; omega
  have hfix_c : mbpStep ξ_c = ξ_c := by
    ext w
    have hocc_only (v : ℤ × ℤ) : ξ_c v = .occupied ↔ v = ((blockWidth δ p : ℤ) + 10, 100) := by
      by_cases hvA : v ∈ A
      · have hcl : ξ_c v = .closed := overrideOn_of_mem hvA
        exact ⟨fun h ↦ by rw [hcl] at h; exact absurd h (by decide),
          fun h ↦ False.elim (h100_nA (h ▸ hvA))⟩
      · dsimp only [ξ_c]
        rw [overrideOn_of_notMem hvA]
        by_cases hveq : v = ((blockWidth δ p : ℤ) + 10, 100)
        · simp [ξ₀, hveq]
        · have hne : ξ₀ v ≠ .occupied := by
            simp only [ξ₀, hveq, ↓reduceIte]; split_ifs <;> decide
          exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hveq⟩
    rcases hw_st : ξ_c w with _ | _ | _
    · exact mbpStep_of_closed hw_st
    · rw [mbpStep_of_openSite hw_st]
      split_ifs with g
      · exfalso
        rcases g with ⟨hH, hV⟩
        rw [hasHorizOccupied_iff] at hH; rw [hasVertOccupied_iff] at hV
        rcases hH with h | h <;> rw [hocc_only] at h <;>
          rcases hV with h' | h' <;> rw [hocc_only] at h' <;>
          · have := (Prod.mk.inj h).1; have := (Prod.mk.inj h').1; omega
      · rfl
    · exact mbpStep_of_occupied hw_st
  have hfin_c : mbpFinal ξ_c = ξ_c := by
    ext w
    have hiter : ∀ n, mbpIter n ξ_c = ξ_c := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [mbpIter_succ, ih, hfix_c]
    rcases hw_st : ξ_c w with _ | _ | _
    · exact mbpFinal_eq_closed_iff.mpr hw_st
    · refine mbpFinal_eq_openSite_iff.mpr ⟨by rw [hw_st]; decide, ?_⟩
      rw [eventuallyOccupied_iff]
      rintro ⟨n, hn⟩; rw [hiter, hw_st] at hn; exact absurd hn (by decide)
    · exact mbpFinal_eq_occupied_iff.mpr (eventuallyOccupied_iff.mpr ⟨0, by simpa using hw_st⟩)
  have hdiam : ∀ u v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧ mbpFinal ξ_c a = .occupied ∧ mbpFinal ξ_c b = .occupied)
        u v → (lInfDistZ2 u v : ℝ) ≤ (m : ℝ) / 4 := by
    intro u v huv
    have hocc_only (w : ℤ × ℤ) :
        mbpFinal ξ_c w = .occupied ↔ w = ((blockWidth δ p : ℤ) + 10, 100) := by
      rw [hfin_c]
      by_cases hwA : w ∈ A
      · have hcl : ξ_c w = .closed := overrideOn_of_mem hwA
        exact ⟨fun h ↦ by rw [hcl] at h; exact absurd h (by decide),
          fun h ↦ False.elim (h100_nA (h ▸ hwA))⟩
      · dsimp only [ξ_c]
        rw [overrideOn_of_notMem hwA]
        by_cases hweq : w = ((blockWidth δ p : ℤ) + 10, 100)
        · simp [ξ₀, hweq]
        · have hne : ξ₀ w ≠ .occupied := by
            simp only [ξ₀, hweq, ↓reduceIte]; split_ifs <;> decide
          exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hweq⟩
    induction huv with
    | refl => rw [lInfDistZ2_self, Nat.cast_zero]; positivity
    | tail _ hab _ =>
      have ha := (hocc_only _).mp hab.2.1
      have hb := (hocc_only _).mp hab.2.2
      rw [ha, hb] at hab
      exact absurd hab.1 (gridGraphZ2.loopless.irrefl _)
  have h101_0 : ξ₀ ((blockWidth δ p : ℤ) + 10, 101) = .openSite := by
    simp only [ξ₀]
    split_ifs with h1 h2
    · exfalso; have := (Prod.mk.inj h1).2; omega
    · exfalso; rcases h2 with ⟨i, heq⟩; rcases Prod.mk.inj heq with ⟨_, h3⟩; omega
    · rfl
  have h101_o : mbpFinal ξ_o ((blockWidth δ p : ℤ) + 10, 101) = .occupied := by
    refine mbpFinal_eq_occupied_iff.mpr (eventuallyOccupied_iff.mpr ⟨1, ?_⟩)
    rw [show mbpIter 1 ξ_o = mbpStep ξ_o by simp, mbpStep_eq_occupied_iff,
      hasHorizOccupied_iff, hasVertOccupied_iff]
    right
    refine ⟨by simp [ξ_o, h101_nA, h101_0], ?_, ?_⟩
    · left
      simpa [show (blockWidth δ p : ℤ) + 10 - 1 = (blockWidth δ p : ℤ) + 9 by omega] using
        overrideOn_of_mem hM9_memA (s := .occupied) (ξ := ξ₀)
    · left
      have h100_occ : ξ_o ((blockWidth δ p : ℤ) + 10, 100) = .occupied := by
        dsimp only [ξ_o]
        rw [overrideOn_of_notMem h100_nA]
        simp [ξ₀]
      simpa using h100_occ
  have h101_c : mbpFinal ξ_c ((blockWidth δ p : ℤ) + 10, 101) = .openSite := by
    rw [hfin_c]
    exact (overrideOn_of_notMem h101_nA).trans h101_0
  exact ⟨hdiam, h101_nA, h101_o, h101_c⟩

end Papers.arxiv_2503_15746
