module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.Basic
public import PaperLib.Combinatorics.HadamardMatrix.Generalized
public import PaperLib.InformationTheory.Coding.BSymbolBounds

/-!
# Combinatorial Bounds on $N_b(\mathbf{B})$ (`arXiv:2503.12894v1`, Section 4.1–4.4)

This module formalizes the combinatorial lower and upper bounds on the minimum length
`minIrregularBSymbolLength F b B` ($N_b(\mathbf{B})$) and `minIrregularHammingLength F B`
($N_H(\mathbf{B})$) of irregular $b$-symbol and Hamming distance codes from Section 4 of
Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi, *"Function-Correcting Codes for $b$-Symbol
Read Channels"* (`arXiv:2503.12894v1`):

## Main declarations

* `isIrregularBSymbolCode_one_iff`, `minIrregularBSymbolLength_one`,
  `bSymbolBallVolume_one_eq_hammingBallVolume`: specializations at `b = 1` bridging irregular
  $b$-symbol codes and balls with irregular Hamming codes and balls.
* `bSymbolDist_upperTri_sum_eq`, `card_fiber_mul_sub_sum_le`, `lemma_4_1_nat`, `lemma_4_1_real`,
  `lemma_4_1`, `lemma_4_1_mod_zero`, `lemma_4_1_mod_one`, `lemma_4_1_mod_gt_one`,
  `remark_4_2_plotkin_constOffDiag`, `remark_4_2_missing_D_counterexample`: Plotkin-type
  double-counting identity and lower bounds on $N_b(\mathbf{B})$ across residue classes `M % q ^ b`
  (Lemma 4.1 and Remark 4.2).
* `lemma_4_3_asymm`, `lemma_4_3`, `lemma_4_3_counterexample_asymm`, `remark_4_4_gv_constOffDiag`,
  `gv_hamming_constOffDiag`: permutation-indexed Gilbert–Varshamov upper bound on $N_b(\mathbf{B})$
  (Lemma 4.3 and Remark 4.4).
* `lemma_4_4`, `lemma_4_4_of_two_le`, `lemma_4_4_sharpness_D_eq_one`, `lemma_4_5`:
  recursive reduction $N_{b+1}(M, D) \le N_b(M, D - 1)$ under `2 < b` and `b - 1 ≤ D` (and more
  generally `1 ≤ b` and `2 ≤ D`, with `b = 2, D = 1` sharpness witness), and Hamming reduction
  $N_b(M, D) \le N_H(M, D - b + 1)$ (Lemma 4.5).
* `lemma_4_6`, `lemma_4_6_div`, `lemma_4_7`, `lemma_4_7_div`,
  `lemma_4_7_counterexample_small_M`: generalized Hadamard matrix code constructions and upper
  bounds on $N_H(M, D)$ and $N_b(M, D)$ (Lemmas 4.6 and 4.7).
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. Specializations at `b = 1` and Symmetry Helpers -/

section BaseHelpers

/-- At `b = 1`, `IsIrregularBSymbolCode 1 B p` coincides with `IsIrregularDistCode B p`. -/
theorem isIrregularBSymbolCode_one_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → Fin r → F) :
    IsIrregularBSymbolCode 1 B p ↔ IsIrregularDistCode B p := by
  simp only [isIrregularBSymbolCode_iff, isIrregularDistCode_iff, TauCeti.bSymbolDist_one]

/-- At `b = 1` over a nontrivial alphabet `F`, `minIrregularBSymbolLength F 1 B` equals
`minIrregularHammingLength F B`. -/
@[simp]
theorem minIrregularBSymbolLength_one {F : Type*} [DecidableEq F] (hF : Nontrivial F) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    minIrregularBSymbolLength F 1 B = minIrregularHammingLength F B := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_isIrregularDistCode_minIrregularHammingLength hF B
    exact minIrregularBSymbolLength_le ((isIrregularBSymbolCode_one_iff B p).mpr hp)
  · obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF le_rfl B
    exact minIrregularDistLength_le ((isIrregularBSymbolCode_one_iff B p).mp hp)

/-- At `b = 1` and `1 ≤ q`, `bSymbolBallVolume 1 q r t` equals `hammingBallVolume q r t`. -/
theorem bSymbolBallVolume_one_eq_hammingBallVolume {q : ℕ} (hq1 : 1 ≤ q) (r t : ℕ) :
    TauCeti.bSymbolBallVolume 1 q r t = TauCeti.hammingBallVolume q r t := by
  have : NeZero q := ⟨by omega⟩; rw [TauCeti.bSymbolBallVolume_eq_card]
  have hball : TauCeti.bSymbolBall 1 (0 : Fin r → Fin q) t =
      TauCeti.hammingBall (0 : Fin r → Fin q) t := by
    ext y; rw [TauCeti.mem_bSymbolBall, TauCeti.mem_hammingBall, TauCeti.bSymbolDist_one,
      hammingDist_comm]
  rw [hball, TauCeti.card_hammingBall, Fintype.card_fin, Fintype.card_fin]

/-- The constant-off-diagonal distance matrix `constOffDiagMatrix M D` is symmetric. -/
theorem constOffDiagMatrix_isSymm (M D : ℕ) : (constOffDiagMatrix M D).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, constOffDiagMatrix_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

/-- If all off-diagonal entries of `B` vanish and `F` is nonempty, `minIrregularBSymbolLength`
is `0`. -/
theorem minIrregularBSymbolLength_eq_zero_of_offDiag_eq_zero {F : Type*} [DecidableEq F]
    [Nonempty F] (b : ℕ) {M : ℕ} {B : Matrix (Fin M) (Fin M) ℕ}
    (hB : ∀ i j : Fin M, i ≠ j → B i j = 0) :
    minIrregularBSymbolLength F b B = 0 := by
  inhabit F
  refine Nat.eq_zero_of_le_zero (minIrregularBSymbolLength_le (p := fun _ _ ↦ default) ?_)
  exact (isIrregularBSymbolCode_iff b B _).mpr fun i j hij ↦ by
    rw [hB i j hij]; exact Nat.zero_le _

end BaseHelpers

/-! ### 2. Plotkin-Type Lower Bound on $N_b(\mathbf{B})$ (Lemma 4.1 & Remark 4.2) -/

section PlotkinBound

private lemma two_mul_upperTri_sum_eq {M : ℕ} (d : Fin M → Fin M → ℕ)
    (hdiag : ∀ i : Fin M, d i i = 0) (hsym : ∀ i j : Fin M, d i j = d j i) :
    2 * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), d i j =
      ∑ i : Fin M, ∑ j : Fin M, d i j := by
  have hlt_eq : ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), d i j =
      ∑ i : Fin M, ∑ j : Fin M, if i < j then d i j else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
  have hgt_eq : ∑ i : Fin M, ∑ j : Fin M, (if j < i then d i j else 0) =
      ∑ i : Fin M, ∑ j : Fin M, if i < j then d i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]
  calc 2 * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), d i j
      = (∑ i : Fin M, ∑ j : Fin M, if i < j then d i j else 0) +
          (∑ i : Fin M, ∑ j : Fin M, if j < i then d i j else 0) := by
        rw [two_mul, hlt_eq, hgt_eq]
    _ = ∑ i : Fin M, ∑ j : Fin M, d i j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, asymm hij]
        · simp [hdiag i]
        · simp [hji, asymm hji]

/-- **Column-multiplicity identity (Section 4, Lemma 4.1 proof)**: twice the upper-triangular sum
of pairwise $b$-symbol distances among `p : Fin M → Fin r → F` equals the sum over read positions
`l : Fin r` and $b$-tuples `α : Fin b → F` of `M_l(α) * (M - M_l(α))`. -/
theorem bSymbolDist_upperTri_sum_eq {F : Type*} [Fintype F] [DecidableEq F] (b : ℕ)
    {M r : ℕ} (p : Fin M → Fin r → F) :
    2 * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
        TauCeti.bSymbolDist b (p i) (p j) =
      ∑ l : Fin r, ∑ α : Fin b → F,
        (Finset.univ.filter fun i : Fin M ↦ TauCeti.bSymbolRead b r (p i) l = α).card *
          (M - (Finset.univ.filter fun i : Fin M ↦
            TauCeti.bSymbolRead b r (p i) l = α).card) := by
  rw [two_mul_upperTri_sum_eq (fun i j ↦ TauCeti.bSymbolDist b (p i) (p j))
    (fun i ↦ TauCeti.bSymbolDist_self b (p i))
    (fun i j ↦ TauCeti.bSymbolDist_comm b (p i) (p j))]
  let u : Fin M → Fin r → Fin b → F := fun i ↦ TauCeti.bSymbolRead b r (p i)
  have hdist : ∀ i j : Fin M,
      TauCeti.bSymbolDist b (p i) (p j) = ∑ l : Fin r, if u i l ≠ u j l then 1 else 0 := fun i j ↦
    by rw [TauCeti.bSymbolDist_def, hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hdist]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpair : ∀ i j : Fin M, (if u i l ≠ u j l then (1 : ℕ) else 0) =
      ∑ α : Fin b → F, (if u i l = α then 1 else 0) * (if u j l ≠ α then 1 else 0) := fun i j ↦ by
    rw [Finset.sum_eq_single (u i l)]
    · by_cases hij : u i l = u j l <;> simp [hij, Ne.symm]
    · intro α _ hα; simp [Ne.symm hα]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hpair]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_mul_sum]
  have hc1 : (∑ x : Fin M, if u x l = α then (1 : ℕ) else 0) =
      (Finset.univ.filter fun x : Fin M ↦ u x l = α).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hc2 : (∑ y : Fin M, if u y l ≠ α then (1 : ℕ) else 0) =
      M - (Finset.univ.filter fun x : Fin M ↦ u x l = α).card := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M))) (p := fun y : Fin M ↦ u y l = α)
    rw [Finset.card_univ, Fintype.card_fin] at hcomp
    rw [show (∑ y : Fin M, if u y l ≠ α then (1 : ℕ) else 0) =
      (Finset.univ.filter fun y : Fin M ↦ ¬ u y l = α).card by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]]
    omega
  rw [hc1, hc2]

/-- **Balanced-column quadratic upper bound**: for any map `u : Fin M → A` into a finite alphabet
`A` of size `Q ≥ 1`,
`Q * ∑ α, n_α * (M - n_α) ≤ M ^ 2 * (Q - 1) - (M % Q) * (Q - M % Q)`. -/
theorem card_fiber_mul_sub_sum_le {A : Type*} [Fintype A] [DecidableEq A] {Q : ℕ}
    (hQ : Fintype.card A = Q) (hQ1 : 1 ≤ Q) {M : ℕ} (u : Fin M → A) :
    Q * ∑ α : A,
        (Finset.univ.filter fun i : Fin M ↦ u i = α).card *
          (M - (Finset.univ.filter fun i : Fin M ↦ u i = α).card) ≤
      M ^ 2 * (Q - 1) - (M % Q) * (Q - M % Q) := by
  let n : A → ℕ := fun α ↦ (Finset.univ.filter fun i : Fin M ↦ u i = α).card
  have hn_le : ∀ α : A, n α ≤ M := fun α ↦ by
    simpa [n] using (Finset.card_filter_le (Finset.univ : Finset (Fin M)) fun i ↦ u i = α)
  have hsum_n : ∑ α : A, n α = M := by
    have h1 : ∀ α : A, n α = ∑ i : Fin M, if u i = α then 1 else 0 := fun α ↦ by
      simp only [n, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ i : Fin M, (∑ α : A, if u i = α then (1 : ℕ) else 0) = 1 := fun i ↦ by
      rw [Finset.sum_eq_single (u i)]
      · simp
      · intro α _ hα; simp [Ne.symm hα]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp [h2]
  let k₀ : ℕ := M / Q; let m : ℕ := M % Q
  have hM_div : Q * k₀ + m = M := Nat.div_add_mod M Q
  have hm_lt : m < Q := Nat.mod_lt M (by omega)
  have hquad_int : ∀ α : A, (n α : ℤ) * ((M : ℤ) - (n α : ℤ)) ≤
      ((M : ℤ) - 2 * (k₀ : ℤ) - 1) * (n α : ℤ) + (k₀ : ℤ) * ((k₀ : ℤ) + 1) := fun α ↦ by
    rcases le_or_gt (n α) k₀ with hle | hgt
    · linarith [mul_nonneg_of_nonpos_of_nonpos (by omega : (n α : ℤ) - k₀ ≤ 0)
        (by omega : (n α : ℤ) - (k₀ + 1) ≤ 0)]
    · linarith [mul_nonneg (by omega : 0 ≤ (n α : ℤ) - k₀) (by omega : 0 ≤ (n α : ℤ) - (k₀ + 1))]
  have hsum_int : ∑ α : A, (n α : ℤ) * ((M : ℤ) - (n α : ℤ)) ≤
      ((M : ℤ) - 2 * (k₀ : ℤ) - 1) * (M : ℤ) + (Q : ℤ) * (k₀ : ℤ) * ((k₀ : ℤ) + 1) := by
    calc ∑ α : A, (n α : ℤ) * ((M : ℤ) - (n α : ℤ))
        ≤ ∑ α : A, (((M : ℤ) - 2 * (k₀ : ℤ) - 1) * (n α : ℤ) + (k₀ : ℤ) * ((k₀ : ℤ) + 1)) :=
          Finset.sum_le_sum fun α _ ↦ hquad_int α
      _ = ((M : ℤ) - 2 * (k₀ : ℤ) - 1) * (M : ℤ) + (Q : ℤ) * (k₀ : ℤ) * ((k₀ : ℤ) + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Nat.cast_sum, hsum_n, hQ]; ring
  have hmul_int : (Q : ℤ) * ∑ α : A, (n α : ℤ) * ((M : ℤ) - (n α : ℤ)) ≤
      (M : ℤ) ^ 2 * ((Q : ℤ) - 1) - (m : ℤ) * ((Q : ℤ) - (m : ℤ)) := by
    have hM_int : (M : ℤ) = (Q : ℤ) * (k₀ : ℤ) + (m : ℤ) := by exact_mod_cast hM_div.symm
    have hstep := mul_le_mul_of_nonneg_left hsum_int (by positivity : (0 : ℤ) ≤ (Q : ℤ))
    have hid : (Q : ℤ) * (((M : ℤ) - 2 * (k₀ : ℤ) - 1) * (M : ℤ) +
        (Q : ℤ) * (k₀ : ℤ) * ((k₀ : ℤ) + 1)) =
        (M : ℤ) ^ 2 * ((Q : ℤ) - 1) - (m : ℤ) * ((Q : ℤ) - (m : ℤ)) := by rw [hM_int]; ring
    linarith
  have hcast_lhs : ((Q * ∑ α : A, n α * (M - n α) : ℕ) : ℤ) =
      (Q : ℤ) * ∑ α : A, (n α : ℤ) * ((M : ℤ) - (n α : ℤ)) := by
    push_cast; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [Nat.cast_sub (hn_le α)]
  have hnonneg_lhs : (0 : ℤ) ≤ (Q : ℤ) * ∑ α : A, (n α : ℤ) * ((M : ℤ) - (n α : ℤ)) := by
    rw [← hcast_lhs]; exact Nat.cast_nonneg _
  have hrhs_nonneg := hnonneg_lhs.trans hmul_int
  have hsub_le : m * (Q - m) ≤ M ^ 2 * (Q - 1) := by zify [hm_lt.le, hQ1]; linarith
  have hcast_rhs : ((M ^ 2 * (Q - 1) - m * (Q - m) : ℕ) : ℤ) =
      (M : ℤ) ^ 2 * ((Q : ℤ) - 1) - (m : ℤ) * ((Q : ℤ) - (m : ℤ)) := by
    zify [hsub_le, hQ1, hm_lt.le]
  rw [← hcast_lhs, ← hcast_rhs] at hmul_int; exact Int.ofNat_le.mp hmul_int

/-- Division-free Plotkin inequality for any `B`-irregular $b$-symbol code `p` of length `r`. -/
theorem isIrregularBSymbolCode_plotkin_mul_le {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq1 : 1 ≤ q) (b : ℕ) {M r : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → Fin r → F)
    (hp : IsIrregularBSymbolCode b B p) :
    2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j ≤
      (M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b)) * r := by
  have hp' := (isIrregularBSymbolCode_iff b B p).mp hp
  have hB_le : ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
        TauCeti.bSymbolDist b (p i) (p j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
      hp' i j (ne_of_lt (Finset.mem_filter.mp hj).2)
  have hcard_pow : Fintype.card (Fin b → F) = q ^ b := by
    rw [Fintype.card_fun, Fintype.card_fin, hq]
  have hQ1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq1
  calc 2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j
      ≤ 2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
          TauCeti.bSymbolDist b (p i) (p j) := Nat.mul_le_mul_left _ hB_le
    _ = q ^ b * (2 * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
          TauCeti.bSymbolDist b (p i) (p j)) := by ring
    _ = ∑ l : Fin r, q ^ b * ∑ α : Fin b → F,
          (Finset.univ.filter fun i : Fin M ↦ TauCeti.bSymbolRead b r (p i) l = α).card *
            (M - (Finset.univ.filter fun i : Fin M ↦
              TauCeti.bSymbolRead b r (p i) l = α).card) := by
        rw [bSymbolDist_upperTri_sum_eq, Finset.mul_sum]
    _ ≤ ∑ _l : Fin r, (M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b)) :=
        Finset.sum_le_sum fun l _ ↦
          card_fiber_mul_sub_sum_le hcard_pow hQ1 (fun i ↦ TauCeti.bSymbolRead b r (p i) l)
    _ = (M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b)) * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Lemma 4.1 (division-free `ℕ` form)**: for `2 ≤ q` and `1 ≤ b`,
`2 * q ^ b * ∑_{i < j} B_{ij} ≤ (M^2 (q^b - 1) - m (q^b - m)) * N_b(B)` where `m = M % q ^ b`. -/
theorem lemma_4_1_nat {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j ≤
      (M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b)) *
        minIrregularBSymbolLength F b B := by
  have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb B
  exact isIrregularBSymbolCode_plotkin_mul_le hq (by omega) b B p hp

/-- Positivity of the Plotkin denominator `M ^ 2 * (q ^ b - 1) - m * (q ^ b - m)` for `2 ≤ q`,
`1 ≤ b`, and `2 ≤ M`. -/
theorem plotkinDenom_pos {q b M : ℕ} (hq2 : 2 ≤ q) (hb : 1 ≤ b) (hM2 : 2 ≤ M) :
    0 < M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b) := by
  have hQ2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega : b ≠ 0) q)
  let Q := q ^ b; let m := M % Q
  have hm_lt : m < Q := Nat.mod_lt M (by omega)
  by_cases hMQ : M < Q
  · have hm_eq : m = M := Nat.mod_eq_of_lt hMQ
    change 0 < M ^ 2 * (Q - 1) - m * (Q - m); rw [hm_eq]
    have hid : M * (Q - M) + M * Q * (M - 1) = M ^ 2 * (Q - 1) := by
      zify [show 1 ≤ Q by omega, hMQ.le, show 1 ≤ M by omega]; ring
    have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < M) (by omega : 0 < Q)) (by omega : 0 < M - 1)
    omega
  · push Not at hMQ; change 0 < M ^ 2 * (Q - 1) - m * (Q - m)
    by_cases hm0 : m = 0
    · rw [hm0, zero_mul, Nat.sub_zero]; exact Nat.mul_pos (by positivity) (by omega)
    · have h2 : m * (Q - m) ≤ m * (Q - 1) := Nat.mul_le_mul_left m (by omega)
      have hM_sq : M ≤ M ^ 2 := by nlinarith
      have := Nat.mul_lt_mul_of_pos_right (by omega : m < M ^ 2) (by omega : 0 < Q - 1); omega

private lemma upperTri_sum_eq_zero_of_lt_two {M : ℕ} (hM : M < 2)
    (B : Matrix (Fin M) (Fin M) ℕ) :
    (∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
    have hij : i.1 < j.1 := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
    have := i.2; have := j.2; omega

/-- **Lemma 4.1 (unified real-valued lower bound)**: for any `2 ≤ q`, `1 ≤ b`, and
`B : Matrix (Fin M) (Fin M) ℕ`,
`2 * q^b * (∑_{i < j} B_{ij}) / (M^2 (q^b - 1) - m (q^b - m)) ≤ N_b(B)` with `m = M % q ^ b`. -/
theorem lemma_4_1_real {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    ((2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j : ℕ) : ℝ) /
        ((M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b) : ℕ) : ℝ) ≤
      (minIrregularBSymbolLength F b B : ℝ) := by
  by_cases hM2 : 2 ≤ M
  · have hden_pos : 0 < ((M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (plotkinDenom_pos hq2 hb hM2)
    rw [div_le_iff₀ hden_pos, mul_comm (minIrregularBSymbolLength F b B : ℝ), ← Nat.cast_mul]
    exact Nat.cast_le.mpr (lemma_4_1_nat hq hq2 hb B)
  · push Not at hM2
    rw [upperTri_sum_eq_zero_of_lt_two hM2 B, mul_zero, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _

/-- **Lemma 4.1, Case 1 (`M % q ^ b = 0`)**:
`(2 * q^b / ((q^b - 1) * M^2)) * ∑_{i < j} B_{ij} ≤ N_b(B)`. -/
theorem lemma_4_1_mod_zero {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) (hmod : M % q ^ b = 0) :
    ((2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j : ℕ) : ℝ) /
        (((q ^ b - 1) * M ^ 2 : ℕ) : ℝ) ≤
      (minIrregularBSymbolLength F b B : ℝ) := by
  have h := lemma_4_1_real hq hq2 hb B
  rwa [hmod, zero_mul, Nat.sub_zero, mul_comm (M ^ 2)] at h

/-- **Lemma 4.1, Case 2 (`M % q ^ b = 1`)**:
`(2 * q^b / ((q^b - 1) * (M^2 - 1))) * ∑_{i < j} B_{ij} ≤ N_b(B)`. -/
theorem lemma_4_1_mod_one {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) (hmod : M % q ^ b = 1) :
    ((2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j : ℕ) : ℝ) /
        (((q ^ b - 1) * (M ^ 2 - 1) : ℕ) : ℝ) ≤
      (minIrregularBSymbolLength F b B : ℝ) := by
  have hden_eq : M ^ 2 * (q ^ b - 1) - 1 * (q ^ b - 1) = (q ^ b - 1) * (M ^ 2 - 1) := by
    rw [one_mul, mul_comm (q ^ b - 1), Nat.sub_one_mul]
  have h := lemma_4_1_real hq hq2 hb B
  rwa [hmod, hden_eq] at h

/-- **Lemma 4.1, Case 3 (`1 < M % q ^ b`)**:
`(2 * q^b / (M^2 (q^b - 1) - m (q^b - m))) * ∑_{i < j} B_{ij} ≤ N_b(B)` for `m = M % q ^ b`. -/
theorem lemma_4_1_mod_gt_one {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    ((2 * q ^ b * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j : ℕ) : ℝ) /
        ((M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b) : ℕ) : ℝ) ≤
      (minIrregularBSymbolLength F b B : ℝ) :=
  lemma_4_1_real hq hq2 hb B

/-- **Lemma 4.1 (`\label{Lemma 4.1}`)**: 3-case Plotkin-type lower bound on
`minIrregularBSymbolLength F b B` ($N_b(\mathbf{B})$) according to `M % q ^ b = 0`,
`M % q ^ b = 1`, or `1 < M % q ^ b`. -/
theorem lemma_4_1 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) :
    let S : ℕ := ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j), B i j
    let m : ℕ := M % q ^ b
    (if m = 0 then ((2 * q ^ b * S : ℕ) : ℝ) / (((q ^ b - 1) * M ^ 2 : ℕ) : ℝ)
     else if m = 1 then ((2 * q ^ b * S : ℕ) : ℝ) / (((q ^ b - 1) * (M ^ 2 - 1) : ℕ) : ℝ)
     else ((2 * q ^ b * S : ℕ) : ℝ) /
       ((M ^ 2 * (q ^ b - 1) - m * (q ^ b - m) : ℕ) : ℝ)) ≤
      (minIrregularBSymbolLength F b B : ℝ) := by
  dsimp only; split_ifs with hm0 hm1
  · exact lemma_4_1_mod_zero hq hq2 hb B hm0
  · exact lemma_4_1_mod_one hq hq2 hb B hm1
  · exact lemma_4_1_real hq hq2 hb B

/-- **Remark 4.2 (Plotkin-like bound for constant distance `D`)**: for every `M, D : ℕ`,
`(q ^ b * (M - 1) * D) / ((q ^ b - 1) * M) ≤ N_b(M, D)`. -/
theorem remark_4_2_plotkin_constOffDiag {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) {M D : ℕ} :
    ((q ^ b * (M - 1) * D : ℕ) : ℝ) / (((q ^ b - 1) * M : ℕ) : ℝ) ≤
      (minIrregularBSymbolLength F b (constOffDiagMatrix M D) : ℝ) := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  let S : ℕ := ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
    constOffDiagMatrix M D i j
  have hsum : 2 * S = M * (M - 1) * D := by
    dsimp only [S]
    rw [two_mul_upperTri_sum_eq (fun i j ↦ constOffDiagMatrix M D i j)
      (fun i ↦ by simp) (fun i j ↦ (constOffDiagMatrix_isSymm M D).apply j i)]
    have hrow : ∀ i : Fin M, (∑ j : Fin M, constOffDiagMatrix M D i j) = (M - 1) * D := fun i ↦ by
      have hrew : ∀ j : Fin M, constOffDiagMatrix M D i j = if ¬ i = j then D else 0 := fun j ↦ by
        simp only [constOffDiagMatrix_apply]; by_cases h : i = j <;> simp [h]
      simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M))) (p := fun j : Fin M ↦ i = j)
      have heq : (Finset.univ.filter fun j : Fin M ↦ i = j) = {i} := by ext j; simp [eq_comm]
      rw [heq, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      congr 1; omega
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hplotkin := lemma_4_1_nat hq hq2 hb (constOffDiagMatrix M D)
  have hden_le : M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b) ≤ M ^ 2 * (q ^ b - 1) :=
    Nat.sub_le _ _
  have hweak : 2 * q ^ b * S ≤ M ^ 2 * (q ^ b - 1) *
      minIrregularBSymbolLength F b (constOffDiagMatrix M D) :=
    hplotkin.trans (Nat.mul_le_mul_right _ hden_le)
  have hnum : 2 * q ^ b * S = M * (q ^ b * (M - 1) * D) := by
    calc 2 * q ^ b * S = q ^ b * (2 * S) := by ring
      _ = q ^ b * (M * (M - 1) * D) := by rw [hsum]
      _ = M * (q ^ b * (M - 1) * D) := by ring
  have hden : M ^ 2 * (q ^ b - 1) = M * ((q ^ b - 1) * M) := by ring
  rw [hnum, hden, mul_assoc M] at hweak
  have hcancel : q ^ b * (M - 1) * D ≤
      (q ^ b - 1) * M * minIrregularBSymbolLength F b (constOffDiagMatrix M D) :=
    Nat.le_of_mul_le_mul_left hweak (Nat.pos_of_ne_zero hM0)
  have hqb2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega : b ≠ 0) q)
  have hden_pos : (0 : ℝ) < (((q ^ b - 1) * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < q ^ b - 1) (Nat.pos_of_ne_zero hM0)
  rw [div_le_iff₀ hden_pos, mul_comm (minIrregularBSymbolLength F b (constOffDiagMatrix M D) : ℝ),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr hcancel

/-- **Counterexample to the un-multiplied RHS in Remark 4.2**: Over `ZMod 2` (`q = 2`) with `b = 3`,
`M = 8 = 2 ^ 3`, and `D = 0`, `minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 8 0) = 0`,
whereas the printed RHS `q^b (M - 1) / (M (q^b - 1))` without the factor `D` equals `1 > 0`. -/
theorem remark_4_2_missing_D_counterexample :
    Fintype.card (ZMod 2) = 2 ∧ 2 < 3 ∧
      minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 8 0) = 0 ∧
      ¬ (((2 ^ 3 * (8 - 1) : ℕ) : ℝ) / (((2 ^ 3 - 1) * 8 : ℕ) : ℝ) ≤
        (minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 8 0) : ℝ)) := by
  have hz : minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 8 0) = 0 :=
    minIrregularBSymbolLength_eq_zero_of_offDiag_eq_zero 3 fun i j hij ↦ by simp [hij]
  refine ⟨ZMod.card 2, by decide, hz, ?_⟩
  rw [hz]
  norm_num

end PlotkinBound

/-! ### 3. Generalized Gilbert–Varshamov Upper Bound (Lemma 4.3 & Remark 4.4) -/

section GilbertVarshamov

/-- General (possibly asymmetric) permutation-indexed Gilbert–Varshamov bound on
`minIrregularBSymbolLength F b B`, using `max (B (σ i) (σ j)) (B (σ j) (σ i))`. -/
theorem lemma_4_3_asymm {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq1 : 1 ≤ q) (b : ℕ) {M r : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) (σ : Equiv.Perm (Fin M))
    (hvol : ∀ j : Fin M,
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < j),
        (if max (B (σ i) (σ j)) (B (σ j) (σ i)) = 0 then 0
         else TauCeti.bSymbolBallVolume b q r (max (B (σ i) (σ j)) (B (σ j) (σ i)) - 1)) <
        q ^ r) :
    minIrregularBSymbolLength F b B ≤ r := by
  have hF_ne : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  inhabit F
  let req : Fin M → Fin M → ℕ := fun i j ↦ max (B (σ i) (σ j)) (B (σ j) (σ i))
  have hind : ∀ m : ℕ, m ≤ M →
      ∃ f : Fin M → Fin r → F,
        ∀ i j : Fin M, i < j → j.1 < m → req i j ≤ TauCeti.bSymbolDist b (f i) (f j) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨fun _ _ ↦ default, fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm1
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hm1)
      let j₀ : Fin M := ⟨m, hm1⟩
      let forbid : Fin M → Finset (Fin r → F) := fun i ↦
        if req i j₀ = 0 then ∅ else TauCeti.bSymbolBall b (f i) (req i j₀ - 1)
      let U : Finset (Fin r → F) :=
        (Finset.univ.filter fun i : Fin M ↦ i < j₀).biUnion forbid
      have hU_card : U.card < (Finset.univ : Finset (Fin r → F)).card := by
        have hle2 :
            (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < j₀), (forbid i).card) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < j₀),
                (if req i j₀ = 0 then 0
                 else TauCeti.bSymbolBallVolume b q r (req i j₀ - 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [forbid]
            split_ifs with hz
            · simp
            · exact TauCeti.card_bSymbolBall_eq b q hq (f i) (req i j₀ - 1)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hq]
        exact (Finset.card_biUnion_le.trans_eq hle2).trans_lt (hvol j₀)
      have hex_w : (Finset.univ \ U).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
        exact not_le_of_gt hU_card (Finset.card_le_card hem)
      obtain ⟨w, hw⟩ := hex_w
      have hw_not : w ∉ U := (Finset.mem_sdiff.mp hw).2
      refine ⟨Function.update f j₀ w, fun i j hij hj_lt ↦ ?_⟩
      have hij_val : i.1 < j.1 := Fin.lt_def.mp hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj_lt_m | hj_eq_m
      · have hi_ne : i ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega
        have hj_ne : j ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega
        rw [Function.update_of_ne hi_ne, Function.update_of_ne hj_ne]
        exact hf i j hij hj_lt_m
      · have hj_eq : j = j₀ := Fin.ext hj_eq_m; subst hj_eq
        rw [Function.update_of_ne (ne_of_lt hij), Function.update_self]
        by_cases hz : req i j₀ = 0
        · rw [hz]; exact Nat.zero_le _
        · have hnot_mem : w ∉ forbid i := fun hmem ↦ hw_not (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hmem⟩)
          dsimp only [forbid] at hnot_mem
          simp only [hz, ↓reduceIte, TauCeti.mem_bSymbolBall] at hnot_mem; omega
  obtain ⟨p', hp'⟩ := hind M le_rfl
  refine minIrregularBSymbolLength_le (p := fun k ↦ p' (σ.symm k))
    ((isIrregularBSymbolCode_iff b B _).mpr fun k₁ k₂ hk ↦ ?_)
  rcases lt_or_gt_of_ne (σ.symm.injective.ne hk) with hlt | hgt
  · refine (?_ : B k₁ k₂ ≤ req (σ.symm k₁) (σ.symm k₂)).trans
      (hp' (σ.symm k₁) (σ.symm k₂) hlt (σ.symm k₂).2)
    dsimp only [req]; rw [σ.apply_symm_apply, σ.apply_symm_apply]; exact le_max_left _ _
  · have hstep := hp' (σ.symm k₂) (σ.symm k₁) hgt (σ.symm k₁).2
    rw [TauCeti.bSymbolDist_comm] at hstep
    refine (?_ : B k₁ k₂ ≤ req (σ.symm k₂) (σ.symm k₁)).trans hstep
    dsimp only [req]; rw [σ.apply_symm_apply, σ.apply_symm_apply]; exact le_max_right _ _

/-- **Lemma 4.3 (`\label{Lemma 4.3}`)**: Permutation-indexed Gilbert–Varshamov upper bound on
`minIrregularBSymbolLength F b B` ($N_b(\mathbf{B})$) for any symmetric distance matrix `B`. -/
theorem lemma_4_3 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq1 : 1 ≤ q) {b M r : ℕ}
    (B : Matrix (Fin M) (Fin M) ℕ) (hB : B.IsSymm) (σ : Equiv.Perm (Fin M))
    (hvol : ∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < j),
      (if B (σ i) (σ j) = 0 then 0
       else TauCeti.bSymbolBallVolume b q r (B (σ i) (σ j) - 1)) < q ^ r) :
    minIrregularBSymbolLength F b B ≤ r := by
  refine lemma_4_3_asymm hq hq1 b B σ fun j ↦ ?_
  have heq : ∀ i : Fin M, max (B (σ i) (σ j)) (B (σ j) (σ i)) = B (σ i) (σ j) := fun i ↦ by
    rw [hB.apply (σ i) (σ j), max_self]
  simp_rw [heq]; exact hvol j

/-- **Counterexample showing `B.IsSymm` (or symmetrization `lemma_4_3_asymm`) is required in
Lemma 4.3**: Over `ZMod 2` (`q = 2`) with `b = 3`, `M = 2`, `r = 1`, `σ = 1`, and the asymmetric
matrix `B = !![0, 0; 4, 0]`, every upper-triangular sum `∑_{i < j} V(3, 1, B_{ij} - 1)` is `0 < 2^1`
since `B 0 1 = 0`, yet `B 1 0 = 4` forces `4 ≤ bSymbolDist 3 (p 1) (p 0) ≤ r`, so
`4 ≤ minIrregularBSymbolLength (ZMod 2) 3 B`. -/
theorem lemma_4_3_counterexample_asymm :
    let B : Matrix (Fin 2) (Fin 2) ℕ := !![0, 0; 4, 0]
    Fintype.card (ZMod 2) = 2 ∧ 2 < 3 ∧
      (∀ j : Fin 2, ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i < j),
        (if B i j = 0 then 0 else TauCeti.bSymbolBallVolume 3 2 1 (B i j - 1)) < 2 ^ 1) ∧
      4 ≤ minIrregularBSymbolLength (ZMod 2) 3 B := by
  intro B
  refine ⟨ZMod.card 2, by decide, ?_, ?_⟩
  · intro j
    have hB0 : ∀ i : Fin 2, i < j → B i j = 0 := by
      intro i hij
      fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢
    have hsum0 : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i < j),
        (if B i j = 0 then 0 else TauCeti.bSymbolBallVolume 3 2 1 (B i j - 1))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hB0 i (Finset.mem_filter.mp hi).2]
    rw [hsum0]; decide
  · obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength
      (inferInstance : Nontrivial (ZMod 2)) (by decide : 1 ≤ 3) B
    have hp' := (isIrregularBSymbolCode_iff 3 B p).mp hp
    have hd : 4 ≤ TauCeti.bSymbolDist 3 (p 1) (p 0) := by
      simpa [B] using hp' 1 0 (by decide)
    exact hd.trans (TauCeti.bSymbolDist_le 3 (p 1) (p 0))

/-- **Remark 4.4 (constant-distance $b$-symbol GV bound)**: if
`(M - 1) * bSymbolBallVolume b q r (D - 1) < q ^ r`, then
`minIrregularBSymbolLength F b (constOffDiagMatrix M D) ≤ r`. -/
theorem remark_4_4_gv_constOffDiag {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq1 : 1 ≤ q) {b M D r : ℕ}
    (hvol : (M - 1) * TauCeti.bSymbolBallVolume b q r (D - 1) < q ^ r) :
    minIrregularBSymbolLength F b (constOffDiagMatrix M D) ≤ r := by
  refine lemma_4_3 hq hq1 (constOffDiagMatrix M D) (constOffDiagMatrix_isSymm M D)
    (Equiv.refl _) fun j ↦ ?_
  have hle_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i < j),
      (if constOffDiagMatrix M D i j = 0 then 0
       else TauCeti.bSymbolBallVolume b q r (constOffDiagMatrix M D i j - 1))) ≤
      (Finset.univ.filter fun i : Fin M ↦ i < j).card *
        TauCeti.bSymbolBallVolume b q r (D - 1) := by
    calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin M ↦ i < j),
            TauCeti.bSymbolBallVolume b q r (D - 1) := Finset.sum_le_sum fun i hi ↦ by
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hi).2
          simp only [constOffDiagMatrix_apply, hij, ↓reduceIte]
          split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hnot : j ∉ Finset.univ.filter (fun i : Fin M ↦ i < j) := by simp
  have hc := Finset.card_le_card (Finset.subset_univ (insert j
    (Finset.univ.filter fun i : Fin M ↦ i < j)))
  rw [Finset.card_insert_of_notMem hnot, Finset.card_univ, Fintype.card_fin] at hc
  exact (hle_sum.trans (Nat.mul_le_mul_right _ (by omega))).trans_lt hvol

/-- Hamming specialization of Remark 4.4 (`b = 1` over `2 ≤ q`): if
`(M - 1) * hammingBallVolume q r (D - 1) < q ^ r`, then
`minIrregularHammingLength F (constOffDiagMatrix M D) ≤ r`. -/
theorem gv_hamming_constOffDiag {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {M D r : ℕ}
    (hvol : (M - 1) * TauCeti.hammingBallVolume q r (D - 1) < q ^ r) :
    minIrregularHammingLength F (constOffDiagMatrix M D) ≤ r := by
  have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← minIrregularBSymbolLength_one hF]
  rw [← bSymbolBallVolume_one_eq_hammingBallVolume (by omega : 1 ≤ q)] at hvol
  exact remark_4_4_gv_constOffDiag hq (by omega) hvol

end GilbertVarshamov

/-! ### 4. Recursive `(b + 1)`-to-`b` and `b`-to-Hamming Reductions (Lemmas 4.4 & 4.5) -/

section ReductionBounds

/-- Sharp recursive reduction $N_{b+1}(M, D) \le N_b(M, D - 1)$ for all `2 ≤ D` when `1 ≤ b`,
`2 ≤ q`, and `q ^ b < M`. -/
theorem lemma_4_4_of_two_le {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b M D : ℕ} (hb : 1 ≤ b)
    (hM : q ^ b < M) (hD2 : 2 ≤ D) :
    minIrregularBSymbolLength F (b + 1) (constOffDiagMatrix M D) ≤
      minIrregularBSymbolLength F b (constOffDiagMatrix M (D - 1)) := by
  have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r := minIrregularBSymbolLength F b (constOffDiagMatrix M (D - 1))
  obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb
    (constOffDiagMatrix M (D - 1))
  have hp' := (isIrregularBSymbolCode_iff b _ p).mp hp
  have hinj : Function.Injective p := fun i j hij_eq ↦ by
    by_contra hij
    have hd : D - 1 ≤ TauCeti.bSymbolDist b (p i) (p j) := by
      simpa only [constOffDiagMatrix_apply, hij, ↓reduceIte] using hp' i j hij
    rw [hij_eq, TauCeti.bSymbolDist_self] at hd; omega
  have hM_le_pow : M ≤ q ^ r := by
    have hc := Fintype.card_le_of_injective p hinj
    rwa [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hq] at hc
  have hbr : b + 1 ≤ r := by
    by_contra hle; have := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : r ≤ b); omega
  have hD_le_r : D ≤ r := by
    by_cases hDb : b ≤ D - 1
    · have hM2 : 2 ≤ M := by
        have := le_trans hq2 (Nat.le_self_pow (by omega : b ≠ 0) q); omega
      let C : Set (Fin r → F) := Set.range p
      have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
      have hC : C.Nontrivial :=
        ⟨p ⟨0, by omega⟩, ⟨_, rfl⟩, p ⟨1, by omega⟩, ⟨_, rfl⟩, hinj.ne h01⟩
      have hd_min : D - 1 ≤ TauCeti.bSymbolMinDist b C := by
        rw [TauCeti.le_bSymbolMinDist_iff hC]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        have hij : i ≠ j := fun h ↦ hne (congrArg p h)
        simpa only [constOffDiagMatrix_apply, hij, ↓reduceIte] using hp' i j hij
      have hsing := bSymbol_singleton_bound hb (by omega : b ≤ r) hDb hq hC hd_min
      rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hsing
      have hexp : b < r - (D - 1) + b := by
        by_contra hle
        have := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : r - (D - 1) + b ≤ b); omega
      omega
    · omega
  refine minIrregularBSymbolLength_le (p := p) ((isIrregularBSymbolCode_iff (b + 1) _ p).mpr
    fun i j hij ↦ ?_)
  simp only [constOffDiagMatrix_apply, hij, ↓reduceIte]
  have hd_ij : D - 1 ≤ TauCeti.bSymbolDist b (p i) (p j) := by
    simpa only [constOffDiagMatrix_apply, hij, ↓reduceIte] using hp' i j hij
  rcases (TauCeti.bSymbolDist_le b (p i) (p j) : TauCeti.bSymbolDist b (p i) (p j) ≤ r).eq_or_lt
    with heq | hlt
  · rw [bSymbolDist_succ_eq_of_eq_card (p i) (p j) heq]; exact hD_le_r
  · have := prop_2_1 (p i) (p j) hlt (by omega); omega

/-- **Lemma 4.4** (Section 4, lines 729–754 of `arXiv:2503.12894v1`): under the standing channel
assumption `2 < b`, for `2 ≤ q`, `q ^ b < M`, and `b - 1 ≤ D`,
$N_{b+1}(M, D) \le N_b(M, D - 1)$. -/
theorem lemma_4_4 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b M D : ℕ} (hb : 2 < b)
    (hM : q ^ b < M) (hD : b - 1 ≤ D) :
    minIrregularBSymbolLength F (b + 1) (constOffDiagMatrix M D) ≤
      minIrregularBSymbolLength F b (constOffDiagMatrix M (D - 1)) :=
  lemma_4_4_of_two_le hq hq2 (by omega) hM (by omega)

/-- **Sharpness of `2 ≤ D` in `lemma_4_4_of_two_le` when `b = 2`**: outside the paper's `2 < b`
regime, at `b = 2`, `q = 2`, `M = 5`, and `D = 1` (`D = b - 1 = 1`),
`minIrregularBSymbolLength (ZMod 2) 2 (constOffDiagMatrix 5 (1 - 1)) = 0` while
`3 ≤ minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 5 1)`. -/
theorem lemma_4_4_sharpness_D_eq_one :
    Fintype.card (ZMod 2) = 2 ∧ 2 ^ 2 < 5 ∧ 2 - 1 ≤ 1 ∧
      minIrregularBSymbolLength (ZMod 2) 2 (constOffDiagMatrix 5 (1 - 1)) = 0 ∧
      (∃ p : Fin 5 → Fin 1 → ZMod 2, IsIrregularBSymbolCode 2 (constOffDiagMatrix 5 (1 - 1)) p) ∧
      3 ≤ minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 5 1) := by
  refine ⟨ZMod.card 2, by decide, by decide, ?_,
    ⟨fun _ _ ↦ 0, (isIrregularBSymbolCode_iff 2 _ _).mpr fun _ _ _ ↦ by simp⟩, ?_⟩
  · exact minIrregularBSymbolLength_eq_zero_of_offDiag_eq_zero 2 fun i j hij ↦ by simp [hij]
  · obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength
      (inferInstance : Nontrivial (ZMod 2)) (by decide : 1 ≤ 3) (constOffDiagMatrix 5 1)
    have hp' := (isIrregularBSymbolCode_iff 3 _ p).mp hp
    let r := minIrregularBSymbolLength (ZMod 2) 3 (constOffDiagMatrix 5 1)
    have hinj : Function.Injective p := fun i j hij_eq ↦ by
      by_contra hij; have hd := hp' i j hij
      simp only [constOffDiagMatrix_apply, hij, ↓reduceIte] at hd
      rw [hij_eq, TauCeti.bSymbolDist_self] at hd; omega
    have hcard : 5 ≤ 2 ^ r := by
      have hc := Fintype.card_le_of_injective p hinj
      rwa [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card 2] at hc
    by_contra hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 2); omega

/-- **Lemma 4.5 (`\label{Lemma 4.5}`)**: for `2 ≤ q`, `1 ≤ b`, `q ^ (b - 1) < M`, and `b ≤ D`,
$N_b(M, D) \le N_H(M, D - b + 1)$. -/
theorem lemma_4_5 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b M D : ℕ} (hb : 1 ≤ b)
    (hM : q ^ (b - 1) < M) (hD : b ≤ D) :
    minIrregularBSymbolLength F b (constOffDiagMatrix M D) ≤
      minIrregularHammingLength F (constOffDiagMatrix M (D - b + 1)) := by
  have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r := minIrregularHammingLength F (constOffDiagMatrix M (D - b + 1))
  obtain ⟨p, hp⟩ := exists_isIrregularDistCode_minIrregularHammingLength hF
    (constOffDiagMatrix M (D - b + 1))
  have hp' := (isIrregularDistCode_iff _ p).mp hp
  have hinj : Function.Injective p := fun i j hij_eq ↦ by
    by_contra hij; have hd := hp' i j hij
    simp only [constOffDiagMatrix_apply, hij, ↓reduceIte] at hd
    rw [hij_eq, hammingDist_self] at hd; omega
  have hM2 : 2 ≤ M := by have := Nat.one_le_pow (b - 1) q (by omega); omega
  have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ :=
    Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  have hd_le_r : D - b + 1 ≤ r := by
    have hd := hp' ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    simp only [constOffDiagMatrix_apply, h01, ↓reduceIte] at hd
    have hcard_le : hammingDist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) ≤ Fintype.card (Fin r) :=
      hammingDist_le_card_fintype
    rw [Fintype.card_fin] at hcard_le; exact hd.trans hcard_le
  let C : Set (Fin r → F) := Set.range p
  have hC : C.Nontrivial :=
    ⟨p ⟨0, by omega⟩, ⟨_, rfl⟩, p ⟨1, by omega⟩, ⟨_, rfl⟩, hinj.ne h01⟩
  have hd_min : D - b + 1 ≤ TauCeti.bSymbolMinDist 1 C := by
    rw [TauCeti.le_bSymbolMinDist_iff hC]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg p h)
    rw [TauCeti.bSymbolDist_one]
    simpa only [constOffDiagMatrix_apply, hij, ↓reduceIte] using hp' i j hij
  have hsing := bSymbol_singleton_bound le_rfl (by omega : 1 ≤ r) (by omega : 1 ≤ D - b + 1)
    hq hC hd_min
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hsing
  have hD_le_r : D ≤ r := by
    have hexp : b - 1 < r - (D - b + 1) + 1 := by
      by_contra hle
      have := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : r - (D - b + 1) + 1 ≤ b - 1)
      omega
    omega
  have hbr : b ≤ r := le_trans hD hD_le_r
  refine minIrregularBSymbolLength_le (p := p)
    ((isIrregularBSymbolCode_iff b _ p).mpr fun i j hij ↦ ?_)
  simp only [constOffDiagMatrix_apply, hij, ↓reduceIte]
  have hd_ij : D - b + 1 ≤ hammingDist (p i) (p j) := by
    simpa only [constOffDiagMatrix_apply, hij, ↓reduceIte] using hp' i j hij
  have hrel := lemma_2_1 hb hbr (p i) (p j)
  by_cases hle : hammingDist (p i) (p j) ≤ r - (b - 1)
  · have hlower := (hrel.1 (by omega) hle).1; omega
  · rw [hrel.2.1 (by omega : r - b + 1 < hammingDist (p i) (p j))]; exact hD_le_r

end ReductionBounds

/-! ### 5. Generalized Hadamard Matrix Bounds (Lemmas 4.6 & 4.7) -/

section GeneralizedHadamardBounds

/-- **Lemma 4.6 (`\label{Lemma 4.6}`)**: for any generalized Hadamard matrix
`H : Matrix ι ι G` with parameters `(q, lam)` over a finite group `G` and `M ≤ q ^ 2 * lam`,
`minIrregularHammingLength G (constOffDiagMatrix M ((q - 1) * lam)) ≤ q * lam`. -/
theorem lemma_4_6 {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    {H : Matrix ι ι G} {q lam M : ℕ} (hH : Matrix.IsGeneralizedHadamard H q lam)
    (hM : M ≤ q ^ 2 * lam) :
    minIrregularHammingLength G (constOffDiagMatrix M ((q - 1) * lam)) ≤ q * lam := by
  have hcard_prod : Fintype.card (ι × G) = q ^ 2 * lam := by
    rw [Fintype.card_prod, hH.card_index_eq, hH.card_group_eq]; ring
  let emb : Fin M ↪ ι × G := (Fin.castLEEmb (hM.trans_eq hcard_prod.symm)).trans
    (Fintype.equivFin (ι × G)).symm.toEmbedding
  let e : Fin (q * lam) ≃ ι := (Fintype.equivFinOfCardEq hH.card_index_eq).symm
  let p : Fin M → Fin (q * lam) → G := fun m j ↦ (emb m).2 * H (emb m).1 (e j)
  refine minIrregularDistLength_le (p := p) ((isIrregularDistCode_iff _ p).mpr fun m₁ m₂ hm ↦ ?_)
  simp only [constOffDiagMatrix_apply, hm, ↓reduceIte]
  have hdist_reindex : hammingDist (p m₁) (p m₂) =
      hammingDist (fun k : ι ↦ (emb m₁).2 * H (emb m₁).1 k)
        (fun k : ι ↦ (emb m₂).2 * H (emb m₂).1 k) := by
    rw [hammingDist, hammingDist]
    exact Finset.card_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun k hk ↦ ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [p, e.apply_symm_apply] using (Finset.mem_filter.mp hk).2⟩,
        e.apply_symm_apply k⟩)
  rw [hdist_reindex]
  exact hH.ge_hammingDist_const_mul_row (emb.injective.ne hm)

/-- Divisibility phrasing of Lemma 4.6 (`(q - 1) ∣ D`). -/
theorem lemma_4_6_div {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    {H : Matrix ι ι G} {q D M : ℕ} (hdvd : (q - 1) ∣ D)
    (hH : Matrix.IsGeneralizedHadamard H q (D / (q - 1)))
    (hM : M ≤ q ^ 2 * (D / (q - 1))) :
    minIrregularHammingLength G (constOffDiagMatrix M D) ≤ q * (D / (q - 1)) := by
  have h := lemma_4_6 hH hM; rwa [Nat.mul_div_cancel' hdvd] at h

/-- **Lemma 4.7 (`\label{Lemma 4.7}`)**: combining Lemmas 4.5 and 4.6, for `1 ≤ b`, `2 ≤ q`,
`1 ≤ lam`, `q ^ (b - 1) < M ≤ q ^ 2 * lam`, and `H : Matrix ι ι G` satisfying
`IsGeneralizedHadamard H q lam`,
`minIrregularBSymbolLength G b (constOffDiagMatrix M ((q - 1) * lam + b - 1)) ≤ q * lam`. -/
theorem lemma_4_7 {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    {H : Matrix ι ι G} {b q lam M : ℕ} (hb : 1 ≤ b)
    (hH : Matrix.IsGeneralizedHadamard H q lam) (hq2 : 2 ≤ q) (hlam : 1 ≤ lam)
    (hM_gt : q ^ (b - 1) < M) (hM : M ≤ q ^ 2 * lam) :
    minIrregularBSymbolLength G b (constOffDiagMatrix M ((q - 1) * lam + b - 1)) ≤ q * lam := by
  have hpos : 1 ≤ (q - 1) * lam := Nat.mul_pos (by omega) hlam
  have hsub : ((q - 1) * lam + b - 1) - b + 1 = (q - 1) * lam := by omega
  calc minIrregularBSymbolLength G b (constOffDiagMatrix M ((q - 1) * lam + b - 1))
      ≤ minIrregularHammingLength G
          (constOffDiagMatrix M (((q - 1) * lam + b - 1) - b + 1)) :=
        lemma_4_5 hH.card_group_eq hq2 hb hM_gt (by omega)
    _ = minIrregularHammingLength G (constOffDiagMatrix M ((q - 1) * lam)) := by rw [hsub]
    _ ≤ q * lam := lemma_4_6 hH hM

/-- Divisibility phrasing of Lemma 4.7 (`b ≤ D`, `(q - 1) ∣ (D - b + 1)`, `q ^ (b - 1) < M`). -/
theorem lemma_4_7_div {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    {H : Matrix ι ι G} {b q D M : ℕ} (hb : 1 ≤ b) (hq2 : 2 ≤ q) (hD : b ≤ D)
    (hdvd : (q - 1) ∣ (D - b + 1))
    (hH : Matrix.IsGeneralizedHadamard H q ((D - b + 1) / (q - 1)))
    (hM_gt : q ^ (b - 1) < M) (hM : M ≤ q ^ 2 * ((D - b + 1) / (q - 1))) :
    minIrregularBSymbolLength G b (constOffDiagMatrix M D) ≤ q * ((D - b + 1) / (q - 1)) := by
  have hmul : (q - 1) * ((D - b + 1) / (q - 1)) = D - b + 1 := Nat.mul_div_cancel' hdvd
  have hlam : 1 ≤ (D - b + 1) / (q - 1) := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; omega
  have hD_eq : (q - 1) * ((D - b + 1) / (q - 1)) + b - 1 = D := by rw [hmul]; omega
  have h := lemma_4_7 hb hH hq2 hlam hM_gt hM; rwa [hD_eq] at h

/-- **Counterexample showing `q ^ (b - 1) < M` is necessary in Lemma 4.7**: for
`G = Multiplicative (ZMod 2)` (`q = 2`), `lam = 1` (`GH(2, 1)` from field multiplication on
`ZMod 2`), `b = 4`, `D = 4`, and `M = 2` (`2 ≤ 2 ^ 2 * 1`, but `2 ≤ 2 ^ (4 - 1) = 8`), there is a
generalized Hadamard matrix `GH(2, 1)` of order `2`, yet
`4 ≤ minIrregularBSymbolLength (Multiplicative (ZMod 2)) 4 (constOffDiagMatrix 2 4)` while
`q * lam = 2`. -/
theorem lemma_4_7_counterexample_small_M :
    Matrix.IsGeneralizedHadamard
      (Matrix.of fun x y : ZMod 2 ↦ Multiplicative.ofAdd (x * y)) 2 1 ∧
    4 ≤ minIrregularBSymbolLength (Multiplicative (ZMod 2)) 4 (constOffDiagMatrix 2 4) := by
  refine ⟨by simpa [ZMod.card 2] using Matrix.isGeneralizedHadamard_fieldMul (ZMod 2), ?_⟩
  obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength
    (inferInstance : Nontrivial (Multiplicative (ZMod 2))) (by decide : 1 ≤ 4)
    (constOffDiagMatrix 2 4)
  have hij : (0 : Fin 2) ≠ 1 := by decide
  have hd := (isIrregularBSymbolCode_iff 4 _ p).mp hp 0 1 hij
  simp only [constOffDiagMatrix_apply, hij, ↓reduceIte] at hd
  exact hd.trans (TauCeti.bSymbolDist_le 4 (p 0) (p 1))

end GeneralizedHadamardBounds

end Papers.arxiv_2503_12894
