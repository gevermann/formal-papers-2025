module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs

/-!
# Spatial-Copy and Counting Lemmas for 1D Garden-of-Eden Surjectivity

Helper lemmas (`Papers.arxiv_2507_06896.nat_pow_sub_one_bound` and
`Papers.arxiv_2507_06896.exists_disjoint_rule_copies`) supporting
`Papers.arxiv_2507_06896.surjective_of_recurrent_of_injective` in
`Papers/arxiv_2507_06896/ReversibilitySurj.lean`.
-/

public section

namespace Papers.arxiv_2507_06896

/-- Exponential counting bound `(s^L - 1)^m * s^(2r) < (s^L)^m` for large `m`. -/
theorem nat_pow_sub_one_bound {s L r : ℕ} (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ m : ℕ, 0 < m ∧ (s ^ L - 1) ^ m * s ^ (2 * r) < (s ^ L) ^ m := by
  let B := s ^ L
  have hB2 : 2 ≤ B := by
    calc 2 ≤ s := hs
      _ = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ L := Nat.pow_le_pow_right (by omega) hL
  have hbern : ∀ k : ℕ, 1 ≤ k → (B - 1) ^ k + k * (B - 1) ^ (k - 1) ≤ B ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [zero_add, pow_one, one_mul, tsub_self, pow_zero]
        omega
      · have ih' := ih (by omega)
        have hBsplit : B = (B - 1) + 1 := by omega
        have hstep : B ^ (k + 1) = (B - 1) * B ^ k + B ^ k := by
          calc B ^ (k + 1) = B * B ^ k := pow_succ' B k
            _ = ((B - 1) + 1) * B ^ k := by rw [← hBsplit]
            _ = (B - 1) * B ^ k + B ^ k := by ring
        have h1 : (B - 1) * ((B - 1) ^ k + k * (B - 1) ^ (k - 1)) ≤ (B - 1) * B ^ k :=
          Nat.mul_le_mul_left (B - 1) ih'
        have h2 : (B - 1) ^ k ≤ B ^ k := Nat.pow_le_pow_left (by omega) k
        have hpow : (B - 1) * (B - 1) ^ (k - 1) = (B - 1) ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hstep]
        calc (B - 1) ^ (k + 1) + (k + 1) * (B - 1) ^ k
            = ((B - 1) * (B - 1) ^ k + k * ((B - 1) * (B - 1) ^ (k - 1))) + (B - 1) ^ k := by
              rw [hpow, pow_succ']
              ring
          _ = (B - 1) * ((B - 1) ^ k + k * (B - 1) ^ (k - 1)) + (B - 1) ^ k := by ring
          _ ≤ (B - 1) * B ^ k + B ^ k := Nat.add_le_add h1 h2
  have hdouble : 2 * (B - 1) ^ B ≤ B ^ B := by
    have h1 := hbern B (by omega)
    have hpow : (B - 1) * (B - 1) ^ (B - 1) = (B - 1) ^ B := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc 2 * (B - 1) ^ B = (B - 1) ^ B + (B - 1) * (B - 1) ^ (B - 1) := by rw [hpow]; ring
      _ ≤ (B - 1) ^ B + B * (B - 1) ^ (B - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ B ^ B := h1
  let t := s ^ (2 * r) + 1
  refine ⟨B * t, Nat.mul_pos (by omega) (by omega), ?_⟩
  have hpow1 : (B - 1) ^ (B * t) = ((B - 1) ^ B) ^ t := pow_mul (B - 1) B t
  have hpow2 : B ^ (B * t) = (B ^ B) ^ t := pow_mul B B t
  have h2t : s ^ (2 * r) < 2 ^ t :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt Nat.lt_two_pow_self)
  rw [hpow1, hpow2]
  calc ((B - 1) ^ B) ^ t * s ^ (2 * r)
      < ((B - 1) ^ B) ^ t * 2 ^ t :=
        Nat.mul_lt_mul_of_pos_left h2t (pow_pos (pow_pos (Nat.sub_pos_of_lt hB2) B) t)
    _ = (2 * (B - 1) ^ B) ^ t := by rw [mul_comm, ← mul_pow]
    _ ≤ (B ^ B) ^ t := Nat.pow_le_pow_left hdouble t

private lemma exists_distinct_rule_copies {S : Type*} (θ : ℤ → GradedLocalRule S)
    (hrec : IsSpatiallyRecurrent θ) (a b : ℤ) (N : ℕ) :
    ∃ ks : Fin (N + 1) → ℤ,
      Function.Injective ks ∧ ∀ i : Fin (N + 1), ∀ y ∈ Finset.Icc a b, θ (y + ks i) = θ y := by
  let I₀ := Finset.Icc a b
  induction N with
  | zero =>
    refine ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by omega), fun _ y _ ↦ ?_⟩
    simp
  | succ N ih =>
    obtain ⟨ks, hinj_ks, hcopy_ks⟩ := ih
    let lo : ℤ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ a + ks i
    let hi : ℤ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ b + ks i
    let U : Finset ℤ := Finset.Icc lo hi
    obtain ⟨δ, hδ0, hδcopy⟩ := hrec U
    have hcopy_at : ∀ i₀ : Fin (N + 1), ∀ y ∈ I₀, θ (y + (ks i₀ + δ)) = θ y := by
      intro i₀ y hy
      have hy' := Finset.mem_Icc.1 hy
      have hlo : lo ≤ a + ks i₀ := Finset.inf'_le (fun j ↦ a + ks j) (Finset.mem_univ i₀)
      have hhi : b + ks i₀ ≤ hi := Finset.le_sup' (fun j ↦ b + ks j) (Finset.mem_univ i₀)
      have hyU : y + ks i₀ ∈ U := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [show y + (ks i₀ + δ) = y + ks i₀ + δ by ring, ← hδcopy _ hyU, hcopy_ks i₀ y hy]
    have hnew : ∃ k_new : ℤ,
        (∀ i : Fin (N + 1), ks i ≠ k_new) ∧ (∀ y ∈ I₀, θ (y + k_new) = θ y) := by
      rcases lt_or_gt_of_ne hδ0 with hδneg | hδpos
      · obtain ⟨iMin, _, hiMin⟩ :=
          Finset.exists_min_image Finset.univ ks Finset.univ_nonempty
        exact ⟨ks iMin + δ, fun i h ↦ by have := hiMin i (Finset.mem_univ i); omega,
          hcopy_at iMin⟩
      · obtain ⟨iMax, _, hiMax⟩ :=
          Finset.exists_max_image Finset.univ ks Finset.univ_nonempty
        exact ⟨ks iMax + δ, fun i h ↦ by have := hiMax i (Finset.mem_univ i); omega,
          hcopy_at iMax⟩
    obtain ⟨k_new, hk_new_ne, hk_new_copy⟩ := hnew
    refine ⟨Fin.snoc ks k_new, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact fun _ ↦ rfl
      · intro hij; rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hk_new_ne j' hij.symm)
      · intro hij; rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact False.elim (hk_new_ne i' hij)
      · intro hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hinj_ks hij)
    · refine Fin.lastCases (fun y hy ↦ ?_) (fun i' y hy ↦ ?_)
      · rw [Fin.snoc_last]; exact hk_new_copy y hy
      · rw [Fin.snoc_castSucc]; exact hcopy_ks i' y hy

private lemma exists_far_rule_copy {S : Type*} (θ : ℤ → GradedLocalRule S)
    (hrec : IsSpatiallyRecurrent θ) (a b : ℤ) (B : ℕ) :
    ∃ k : ℤ, (B : ℤ) < |k| ∧ ∀ y ∈ Finset.Icc a b, θ (y + k) = θ y := by
  obtain ⟨ks, hinj_ks, hcopy_ks⟩ := exists_distinct_rule_copies θ hrec a b (2 * B + 1)
  by_contra hnone
  have hsub : Finset.univ.image ks ⊆ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    have hle : |ks i| ≤ (B : ℤ) := by
      by_contra hgt
      push Not at hgt
      exact hnone ⟨ks i, hgt, hcopy_ks i⟩
    rw [Finset.mem_Icc]
    exact abs_le.1 hle
  have hcard1 : (Finset.univ.image ks).card = 2 * B + 2 := by
    rw [Finset.card_image_of_injective _ hinj_ks, Finset.card_fin]
  have hcard2 : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hle := Finset.card_le_card hsub
  omega

/-- Extraction of `n` pairwise-disjoint `r`-padded translated copies of `θ|_{[a, b]}`. -/
theorem exists_disjoint_rule_copies {S : Type*} (θ : ℤ → GradedLocalRule S)
    (hrec : IsSpatiallyRecurrent θ) (a b : ℤ) (r n : ℕ) :
    ∃ ks : Fin n → ℤ,
      (∀ i : Fin n, ∀ y ∈ Finset.Icc a b, θ (y + ks i) = θ y) ∧
      (∀ i j : Fin n, i ≠ j →
        Disjoint (Finset.Icc (a + ks i - (r : ℤ)) (b + ks i + (r : ℤ)))
          (Finset.Icc (a + ks j - (r : ℤ)) (b + ks j + (r : ℤ)))) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨ks, hcopy_prev, hdisj_prev⟩ := ih
    let B : ℕ :=
      (Finset.univ.sup fun i : Fin n ↦ (ks i).natAbs) + (b - a).natAbs + 2 * r + 2
    obtain ⟨k_new, hk_far, hk_copy⟩ := exists_far_rule_copy θ hrec a b B
    refine ⟨Fin.snoc ks k_new, ?_, ?_⟩
    · refine Fin.lastCases (fun y hy ↦ ?_) (fun i' y hy ↦ ?_)
      · rw [Fin.snoc_last]; exact hk_copy y hy
      · rw [Fin.snoc_castSucc]; exact hcopy_prev i' y hy
    · have hdisj_one : ∀ i' : Fin n,
          Disjoint (Finset.Icc (a + ks i' - (r : ℤ)) (b + ks i' + (r : ℤ)))
            (Finset.Icc (a + k_new - (r : ℤ)) (b + k_new + (r : ℤ))) := by
        intro i'
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_Icc] at hz1 hz2
        have hsup : (ks i').natAbs ≤ Finset.univ.sup (fun i : Fin n ↦ (ks i).natAbs) :=
          Finset.le_sup (f := fun i : Fin n ↦ (ks i).natAbs) (Finset.mem_univ i')
        have hsup_z : ((ks i').natAbs : ℤ) ≤
            (B : ℤ) - ((b - a).natAbs : ℤ) - 2 * (r : ℤ) - 2 := by
          dsimp only [B]
          omega
        have h1 : |ks i'| ≤ (B : ℤ) - ((b - a).natAbs : ℤ) - 2 * (r : ℤ) - 2 := by
          rw [Int.abs_eq_natAbs]; exact hsup_z
        have hks_abs := abs_le.1 h1
        have hba : b - a ≤ ((b - a).natAbs : ℤ) := Int.le_natAbs
        rcases lt_abs.1 hk_far with hkpos | hkneg <;> omega
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · exact fun hij ↦ False.elim (hij rfl)
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact (hdisj_one j').symm
      · intro _; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hdisj_one i'
      · intro hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hdisj_prev i' j' (fun h ↦ hij (congrArg Fin.castSucc h))

end Papers.arxiv_2507_06896
