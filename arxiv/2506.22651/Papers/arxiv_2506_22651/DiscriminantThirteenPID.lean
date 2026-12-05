module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2506_22651.DiscriminantThirteen

/-!
# PID, Maximality, and Non-Euclideanity of $\mathcal{H}_{7,13}$

Completion of Section 5.2 of Adriana Cardoso and António Machiavelo, *The Dedekind–Hasse
Criterion in Quaternion Algebras* (`arXiv:2506.22651`, lines 837–844):

* `mem_dedekindHasseSet_orderDisc13_of_prime_ge_seven`: verification of the Dedekind–Hasse
  condition at all primes $p \ge 7$ via a non-divisible $2 \times 2$ minor of the left
  multiplication matrix, an index-$p^2$ sublattice, and Minkowski's convex body theorem.
* `isPrincipalIdealRing_orderDisc13`, `isPrincipalIdealRing_mulOpposite_orderDisc13`, and
  `isMaximalOrder_orderDisc13`: proof that $\mathcal{H}_{7,13}$ is a left and right principal
  ideal domain and a maximal order in $\left(\frac{-7,-13}{\mathbb{Q}}\right)$.
* `not_isNormEuclidean_orderDisc13`: proof that $\mathcal{H}_{7,13}$ is not norm-Euclidean,
  witnessed by the deep hole $\frac{1}{2}(v_0 + v_1 + v_2 + v_3)$.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section MinkowskiLargePrimes

private theorem minor_identity_orderDisc13 (d0 d1 d2 d3 : ℤ) :
    let m2 := -d2 ^ 2 - d2 * d3 - 2 * d3 ^ 2
    let m3 := d1 ^ 2 + 2 * d3 ^ 2
    let m4 := d0 * d1 + d1 * d3 + 2 * d2 * d3
    let m6 := d0 * d1 + d1 ^ 2 - 2 * d2 * d3
    let s := m6 - m4 - m3
    26 * d3 ^ 4 = -s ^ 2 - 2 * d1 * d3 * s - d3 ^ 2 * (16 * m2 + m3) := by
  dsimp only; ring

private theorem thirteen_not_dvd_sq_add_two_sq {a b : ℤ}
    (hdvd : (13 : ℤ) ∣ a ^ 2 + 2 * b ^ 2) : (13 : ℤ) ∣ a ∧ (13 : ℤ) ∣ b := by
  have hmod : (a ^ 2 + 2 * b ^ 2) % 13 = 0 := Int.emod_eq_zero_of_dvd hdvd
  have hmod_expand : ((a % 13) ^ 2 + 2 * (b % 13) ^ 2) % 13 = 0 := by
    have h1 : (a ^ 2 + 2 * b ^ 2) % 13 = ((a % 13) ^ 2 + 2 * (b % 13) ^ 2) % 13 := by
      simp [sq, Int.add_emod, Int.mul_emod]
    linarith
  have ha_nn : 0 ≤ a % 13 := Int.emod_nonneg a (by decide)
  have ha_lt : a % 13 < 13 := Int.emod_lt_of_pos a (by decide)
  have hb_nn : 0 ≤ b % 13 := Int.emod_nonneg b (by decide)
  have hb_lt : b % 13 < 13 := Int.emod_lt_of_pos b (by decide)
  have hzero_rem : a % 13 = 0 ∧ b % 13 = 0 := by
    set x := a % 13
    set y := b % 13
    interval_cases x <;> interval_cases y <;> revert hmod_expand <;> decide
  exact ⟨Int.dvd_of_emod_eq_zero hzero_rem.1, Int.dvd_of_emod_eq_zero hzero_rem.2⟩

private theorem exists_minor_not_dvd_orderDisc13
    {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (d : Fin 4 → ℤ)
    (hnot_all : ¬ ∀ i : Fin 4, (p : ℤ) ∣ d i)
    (hdvd : (p : ℤ) ∣ norm13Int (d 0) (d 1) (d 2) (d 3)) :
    ∃ (r0 r1 c0 c1 : Fin 4), r0 ≠ r1 ∧
      ¬ ((p : ℤ) ∣
        (leftMulMatrix13 (d 0) (d 1) (d 2) (d 3) r0 c0 *
          leftMulMatrix13 (d 0) (d 1) (d 2) (d 3) r1 c1 -
        leftMulMatrix13 (d 0) (d 1) (d 2) (d 3) r0 c1 *
          leftMulMatrix13 (d 0) (d 1) (d 2) (d 3) r1 c0)) := by
  let L := leftMulMatrix13 (d 0) (d 1) (d 2) (d 3)
  have hm2 : L 2 0 * L 3 1 - L 2 1 * L 3 0 = -(d 2) ^ 2 - d 2 * d 3 - 2 * (d 3) ^ 2 := by
    simp [L, leftMulMatrix13_apply]; ring
  have hm3 : L 1 0 * L 3 2 - L 1 2 * L 3 0 = (d 1) ^ 2 + 2 * (d 3) ^ 2 := by
    simp [L, leftMulMatrix13_apply]; ring
  have hm4 : L 0 0 * L 3 2 - L 0 2 * L 3 0 = d 0 * d 1 + d 1 * d 3 + 2 * d 2 * d 3 := by
    simp [L, leftMulMatrix13_apply]; ring
  have hm6 : L 1 0 * L 3 3 - L 1 3 * L 3 0 = d 0 * d 1 + (d 1) ^ 2 - 2 * d 2 * d 3 := by
    simp [L, leftMulMatrix13_apply]; ring
  by_contra hall_dvd
  push Not at hall_dvd
  have h2 : (p : ℤ) ∣ -(d 2) ^ 2 - d 2 * d 3 - 2 * (d 3) ^ 2 := by
    rw [← hm2]; exact hall_dvd 2 3 0 1 (by decide)
  have h3 : (p : ℤ) ∣ (d 1) ^ 2 + 2 * (d 3) ^ 2 := by
    rw [← hm3]; exact hall_dvd 1 3 0 2 (by decide)
  have h4 : (p : ℤ) ∣ d 0 * d 1 + d 1 * d 3 + 2 * d 2 * d 3 := by
    rw [← hm4]; exact hall_dvd 0 3 0 2 (by decide)
  have h6 : (p : ℤ) ∣ d 0 * d 1 + (d 1) ^ 2 - 2 * d 2 * d 3 := by
    rw [← hm6]; exact hall_dvd 1 3 0 3 (by decide)
  have hp_prime_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hdvd_d3 : (p : ℤ) ∣ d 3 := by
    by_cases hp13 : p = 13
    · subst hp13; exact (thirteen_not_dvd_sq_add_two_sq h3).2
    · have hid := minor_identity_orderDisc13 (d 0) (d 1) (d 2) (d 3)
      dsimp only at hid
      have hs_dvd :
          (p : ℤ) ∣
            ((d 0 * d 1 + (d 1) ^ 2 - 2 * d 2 * d 3) -
              (d 0 * d 1 + d 1 * d 3 + 2 * d 2 * d 3) -
              ((d 1) ^ 2 + 2 * (d 3) ^ 2)) :=
        dvd_sub (dvd_sub h6 h4) h3
      have hrhs_dvd :
          (p : ℤ) ∣
            (-((d 0 * d 1 + (d 1) ^ 2 - 2 * d 2 * d 3) -
                (d 0 * d 1 + d 1 * d 3 + 2 * d 2 * d 3) -
                ((d 1) ^ 2 + 2 * (d 3) ^ 2)) ^ 2 -
              2 * d 1 * d 3 *
                ((d 0 * d 1 + (d 1) ^ 2 - 2 * d 2 * d 3) -
                  (d 0 * d 1 + d 1 * d 3 + 2 * d 2 * d 3) -
                  ((d 1) ^ 2 + 2 * (d 3) ^ 2)) -
              (d 3) ^ 2 *
                (16 * (-(d 2) ^ 2 - d 2 * d 3 - 2 * (d 3) ^ 2) +
                  ((d 1) ^ 2 + 2 * (d 3) ^ 2))) :=
        dvd_sub
          (dvd_sub (dvd_neg.mpr (dvd_pow hs_dvd (by decide : 2 ≠ 0)))
            (dvd_mul_of_dvd_right hs_dvd _))
          (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right h2 _) h3) _)
      rw [← hid] at hrhs_dvd
      have hp_ndvd_26 : ¬ ((p : ℤ) ∣ (26 : ℤ)) := by
        intro h26
        have hnat26 : p ∣ 26 := Int.ofNat_dvd.mp h26
        have hle := Nat.le_of_dvd (by decide) hnat26
        interval_cases p <;> first | exact absurd hp (by decide) | omega
      exact hp_prime_int.dvd_of_dvd_pow
        ((hp_prime_int.dvd_or_dvd hrhs_dvd).resolve_left hp_ndvd_26)
  have hdvd_d1 : (p : ℤ) ∣ d 1 := by
    have hsq : (p : ℤ) ∣ (d 1) ^ 2 := by
      simpa using dvd_sub h3 (dvd_mul_of_dvd_right (dvd_pow hdvd_d3 (by decide : 2 ≠ 0)) 2)
    exact hp_prime_int.dvd_of_dvd_pow hsq
  have hdvd_d2 : (p : ℤ) ∣ d 2 := by
    have hsq : (p : ℤ) ∣ (d 2) ^ 2 := by
      have hadd := dvd_add (dvd_add h2 (dvd_mul_of_dvd_right hdvd_d3 (d 2)))
        (dvd_mul_of_dvd_right (dvd_pow hdvd_d3 (by decide : 2 ≠ 0)) 2)
      have heq :
          -(d 2) ^ 2 - d 2 * d 3 - 2 * (d 3) ^ 2 + d 2 * d 3 + 2 * (d 3) ^ 2 = -(d 2) ^ 2 := by
        ring
      rw [heq] at hadd; exact Int.dvd_neg.mp hadd
    exact hp_prime_int.dvd_of_dvd_pow hsq
  have hdvd_d0 : (p : ℤ) ∣ d 0 := by
    have hsq : (p : ℤ) ∣ (d 0) ^ 2 := by
      have hrest :
          (p : ℤ) ∣
            (d 0 * d 1 + d 0 * d 3 + 2 * (d 1) ^ 2 + d 1 * d 2 + d 1 * d 3 +
              2 * (d 2) ^ 2 + 2 * d 2 * d 3 + 4 * (d 3) ^ 2) :=
        dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
          (dvd_mul_of_dvd_right hdvd_d1 _) (dvd_mul_of_dvd_right hdvd_d3 _))
          (dvd_mul_of_dvd_right (dvd_pow hdvd_d1 (by decide : 2 ≠ 0)) _))
          (dvd_mul_of_dvd_left hdvd_d1 _)) (dvd_mul_of_dvd_left hdvd_d1 _))
          (dvd_mul_of_dvd_right (dvd_pow hdvd_d2 (by decide : 2 ≠ 0)) _))
          (dvd_mul_of_dvd_right hdvd_d3 _))
          (dvd_mul_of_dvd_right (dvd_pow hdvd_d3 (by decide : 2 ≠ 0)) _)
      have hsub := dvd_sub hdvd hrest
      have heq : norm13Int (d 0) (d 1) (d 2) (d 3) -
          (d 0 * d 1 + d 0 * d 3 + 2 * (d 1) ^ 2 + d 1 * d 2 + d 1 * d 3 +
            2 * (d 2) ^ 2 + 2 * d 2 * d 3 + 4 * (d 3) ^ 2) = (d 0) ^ 2 := by
        rw [norm13Int_def]; ring
      rw [heq] at hsub; exact hsub
    exact hp_prime_int.dvd_of_dvd_pow hsq
  apply hnot_all
  intro i; fin_cases i <;> assumption

private theorem exists_index_p_sq_submatrix
    {p : ℕ} (hp : Nat.Prime p) (L : Matrix (Fin 4) (Fin 4) ℤ)
    {r0 r1 c0 c1 : Fin 4} (hr : r0 ≠ r1)
    (hminor : ¬ ((p : ℤ) ∣ L r0 c0 * L r1 c1 - L r0 c1 * L r1 c0)) :
    ∃ (M A B : Matrix (Fin 4) (Fin 4) ℤ),
      |M.det| = (p : ℤ) ^ 2 ∧
      ∀ i j : Fin 4, M i j = (L * A - (p : ℤ) • B) i j := by
  let Δ : ℤ := L r0 c0 * L r1 c1 - L r0 c1 * L r1 c0
  have hcop : Nat.Coprime Δ.natAbs p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd_nat
    exact hminor (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd_nat))
  let u0 : ℤ := Nat.gcdA Δ.natAbs p
  let v0 : ℤ := Nat.gcdB Δ.natAbs p
  have hbez_nat : (Δ.natAbs : ℤ) * u0 + (p : ℤ) * v0 = 1 := by
    have hg := Nat.gcd_eq_gcd_ab Δ.natAbs p
    rw [hcop, Nat.cast_one] at hg; dsimp only [u0, v0]; linarith
  let u : ℤ := Δ.sign * u0
  have hbez : u * Δ + (p : ℤ) * v0 = 1 := by
    have hsign : Δ.sign * (Δ.natAbs : ℤ) = Δ := Int.sign_mul_natAbs Δ
    have hsign_sq : Δ.sign * Δ.sign = 1 := by
      rcases lt_trichotomy Δ 0 with hlt | heq0 | hgt
      · have hs : Δ.sign = -1 := by
          generalize Δ = k at hlt ⊢
          cases k with
          | ofNat _ => rw [Int.ofNat_eq_natCast] at hlt; exact absurd hlt (by omega)
          | negSucc _ => rfl
        rw [hs]; norm_num
      · exfalso; apply hminor; change (p : ℤ) ∣ Δ; rw [heq0]; exact dvd_zero _
      · have hs : Δ.sign = 1 := by
          generalize Δ = k at hgt ⊢
          cases k with
          | ofNat n =>
            cases n with
            | zero => simp at hgt
            | succ _ => rfl
          | negSucc _ => exact absurd hgt (by omega)
        rw [hs]; norm_num
    calc u * Δ + (p : ℤ) * v0
        = (Δ.sign * u0) * (Δ.sign * (Δ.natAbs : ℤ)) + (p : ℤ) * v0 := by
            dsimp only [u]; rw [hsign]
      _ = (Δ.sign * Δ.sign) * ((Δ.natAbs : ℤ) * u0) + (p : ℤ) * v0 := by ring
      _ = 1 := by rw [hsign_sq, one_mul]; exact hbez_nat
  obtain ⟨r2, r3, hr_all⟩ :
      ∃ r2 r3 : Fin 4, r2 ≠ r0 ∧ r2 ≠ r1 ∧ r3 ≠ r0 ∧ r3 ≠ r1 ∧ r2 ≠ r3 := by
    fin_cases r0 <;> fin_cases r1 <;> simp at hr <;> decide
  rcases hr_all with ⟨hr20, hr21, hr30, hr31, hr23⟩
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun k j ↦
    if j = 0 then
      (if k = c0 then u * L r1 c1 else 0) + (if k = c1 then -u * L r1 c0 else 0)
    else if j = 1 then
      (if k = c0 then -u * L r0 c1 else 0) + (if k = c1 then u * L r0 c0 else 0)
    else 0
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦
    if j = 0 then if i = r0 then -v0 else 0
    else if j = 1 then if i = r1 then -v0 else 0
    else if j = 2 then if i = r2 then -1 else 0
    else if i = r3 then -1 else 0
  let M : Matrix (Fin 4) (Fin 4) ℤ := L * A - (p : ℤ) • B
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (![r0, r1, r2, r3]) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab ↦ ?_, rfl⟩
      fin_cases a <;> fin_cases b <;> simp_all)
  have hM_col0 : ∀ i : Fin 4,
      M i 0 =
        u * (L i c0 * L r1 c1 - L i c1 * L r1 c0) + (if i = r0 then (p : ℤ) * v0 else 0) := by
    intro i
    simp only [M, A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, ↓reduceIte, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    split_ifs <;> ring
  have hM_col1 : ∀ i : Fin 4,
      M i 1 =
        u * (-L i c0 * L r0 c1 + L i c1 * L r0 c0) + (if i = r1 then (p : ℤ) * v0 else 0) := by
    intro i
    simp only [M, A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, one_ne_zero, ↓reduceIte, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    split_ifs <;> ring
  have hM_col2 : ∀ i : Fin 4, M i 2 = if i = r2 then (p : ℤ) else 0 := by
    intro i
    simp only [M, A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    split_ifs <;> simp_all
  have hM_col3 : ∀ i : Fin 4, M i 3 = if i = r3 then (p : ℤ) else 0 := by
    intro i
    simp only [M, A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    split_ifs <;> simp_all
  have hM_r00 : M r0 0 = 1 := by
    simp only [hM_col0, ↓reduceIte]; dsimp only [Δ] at hbez; linarith
  have hM_r10 : M r1 0 = 0 := by
    simp only [hM_col0, hr.symm, ↓reduceIte]; ring
  have hM_r01 : M r0 1 = 0 := by
    simp only [hM_col1, hr, ↓reduceIte]; ring
  have hM_r11 : M r1 1 = 1 := by
    simp only [hM_col1, ↓reduceIte]; dsimp only [Δ] at hbez; linarith
  have hσ0 : σ 0 = r0 := rfl
  have hσ1 : σ 1 = r1 := rfl
  have hσ2 : σ 2 = r2 := rfl
  have hσ3 : σ 3 = r3 := rfl
  have hupper : (Matrix.transpose (M.submatrix σ id)).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · change M (σ 0) 1 = 0; rw [hσ0, hM_r01]
    · change M (σ 0) 2 = 0; rw [hσ0, hM_col2, ite_eq_right_iff]; intro h; exact absurd h hr20.symm
    · change M (σ 1) 2 = 0; rw [hσ1, hM_col2, ite_eq_right_iff]; intro h; exact absurd h hr21.symm
    · change M (σ 0) 3 = 0; rw [hσ0, hM_col3, ite_eq_right_iff]; intro h; exact absurd h hr30.symm
    · change M (σ 1) 3 = 0; rw [hσ1, hM_col3, ite_eq_right_iff]; intro h; exact absurd h hr31.symm
    · change M (σ 2) 3 = 0; rw [hσ2, hM_col3, ite_eq_right_iff]; intro h; exact absurd h hr23
  have hsub_det : (M.submatrix σ id).det = (p : ℤ) ^ 2 := by
    rw [← Matrix.det_transpose (M.submatrix σ id), Matrix.det_of_isUpperTriangular hupper,
      Fin.prod_univ_four]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, hσ0, hσ1, hσ2, hσ3,
      hM_r00, hM_r11, hM_col2, hM_col3, ↓reduceIte]
    ring
  have hperm := Matrix.det_permute σ M
  rw [hsub_det] at hperm
  simp only [Int.cast_id] at hperm
  have hM_det : |M.det| = (p : ℤ) ^ 2 := by
    have habs := congrArg abs hperm
    have hsign_abs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hsign_abs, one_mul, abs_of_nonneg (sq_nonneg _)] at habs
    exact habs.symm
  exact ⟨M, A, B, hM_det, fun _ _ ↦ rfl⟩

/-- Dedekind–Hasse membership for `p⁻¹ • δ` for all primes `p ≥ 7` via Minkowski's convex body
theorem on an index-`p²` sublattice of $\mathcal{H}_{7,13}$. -/
theorem mem_dedekindHasseSet_orderDisc13_of_prime_ge_seven
    {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) (d : Fin 4 → ℤ)
    (hd_ne : d ≠ 0) (hd_bound : ∀ i, |d i| ≤ (p : ℤ) / 2)
    (hdvd : (p : ℤ) ∣ intNorm isOrder_orderDisc13 (basisLinComb basisOrderDisc13 d)) :
    ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) ∈ dedekindHasseSet orderDisc13 := by
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hnot_mem :
      ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc13 d : AlgDisc13)) ∉ orderDisc13 :=
    (div_prime_basisLinComb_not_mem_iff basisOrderDisc13 hp hd_bound).mpr hd_ne
  have hnot_all_dvd : ¬ ∀ i : Fin 4, (p : ℤ) ∣ d i := by
    intro hall
    apply hd_ne
    ext i
    obtain ⟨qᵢ, hqᵢ⟩ := hall i
    have hbi := hd_bound i
    rw [hqᵢ, abs_mul, abs_of_pos hp_pos_int] at hbi
    have hqi0 : qᵢ = 0 := by
      by_contra hqi_ne
      have h1 : 1 ≤ |qᵢ| := Int.one_le_abs hqi_ne
      have h2 : (p : ℤ) * 1 ≤ (p : ℤ) * |qᵢ| := Int.mul_le_mul_of_nonneg_left h1 hp_pos_int.le
      omega
    simp [hqᵢ, hqi0]
  have hdvd13 : (p : ℤ) ∣ norm13Int (d 0) (d 1) (d 2) (d 3) := by
    rw [intNorm_basisLinComb_orderDisc13] at hdvd; exact hdvd
  obtain ⟨r0, r1, c0, c1, hr_ne, hminor⟩ :=
    exists_minor_not_dvd_orderDisc13 hp (by omega) d hnot_all_dvd hdvd13
  let L := leftMulMatrix13 (d 0) (d 1) (d 2) (d 3)
  obtain ⟨M, A, B, hM_det, hM_eq⟩ := exists_index_p_sq_submatrix hp L hr_ne hminor
  let w : Fin 4 → orderDisc13 := fun j ↦ basisLinComb basisOrderDisc13 (fun i ↦ M i j)
  let u : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j ↦ embedEuclid13 (w j : AlgDisc13)
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ u j i
  have hW_eq : W = basisMat13 * M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    have hw_coe :
        (w j : AlgDisc13) =
          ∑ k : Fin 4, (M k j : ℚ) • (basisOrderDisc13 k : AlgDisc13) := by
      dsimp only [w]
      rw [coe_basisLinComb_orderDisc13]
      ext <;>
        simp [linComb13_apply, basisOrderDisc13_apply, Fin.sum_univ_four] <;>
        ring
    have hu_apply :
        u j = ∑ k : Fin 4, (M k j : ℝ) • embedEuclid13 (basisOrderDisc13 k : AlgDisc13) := by
      simp only [u, hw_coe, Fin.sum_univ_four, embedEuclid13_add, embedEuclid13_smul,
        Rat.cast_intCast]
    dsimp only [W]
    rw [Matrix.of_apply, hu_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.map_apply, basisMat13_apply, Fin.sum_univ_four]
    ring
  have hW_det : |W.det| = (13 / 4 : ℝ) * (p : ℝ) ^ 2 := by
    rw [hW_eq, Matrix.det_mul, abs_mul, det_basisMat13]
    have hmap_det : |(M.map (Int.cast : ℤ → ℝ)).det| = (p : ℝ) ^ 2 := by
      have hdet_eq : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) M).symm
      rw [hdet_eq, ← Int.cast_abs, hM_det]
      push_cast
      ring
    rw [hmap_det, abs_of_neg (by norm_num : -(13 / 4 : ℝ) < 0)]
    ring
  have hW_det_ne : W.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hW_det
    have hpos : (0 : ℝ) < (13 / 4 : ℝ) * (p : ℝ) ^ 2 := by positivity
    linarith
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_eq : c = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hW_det_ne (funext fun k ↦ ?_)
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v k) hc
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, W, Matrix.of_apply, Fin.sum_univ_four] at hk ⊢
      calc (u 0).ofLp k * c 0 + (u 1).ofLp k * c 1 + (u 2).ofLp k * c 2 + (u 3).ofLp k * c 3
          = c 0 * (u 0).ofLp k + c 1 * (u 1).ofLp k + c 2 * (u 2).ofLp k + c 3 * (u 3).ofLp k := by
              ring
        _ = 0 := hk
    exact congrFun hc_eq i
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    intro y _
    let Winv : Matrix (Fin 4) (Fin 4) ℝ := W⁻¹
    let c : Fin 4 → ℝ := Winv.mulVec (fun i ↦ y i)
    have hy_eq : y = ∑ j : Fin 4, c j • u j := by
      ext i
      have hmul := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW_det_ne)
      have hvec : (W * Winv).mulVec (fun k ↦ y k) i = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
          (fun k ↦ y k) i := by
        rw [hmul]
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hvec
      dsimp only [c, Matrix.mulVec, dotProduct]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        W, Matrix.of_apply, Fin.sum_univ_four] at hvec ⊢
      calc y.ofLp i
          = (u 0).ofLp i * (Winv 0 0 * y.ofLp 0 + Winv 0 1 * y.ofLp 1 +
              Winv 0 2 * y.ofLp 2 + Winv 0 3 * y.ofLp 3) +
            (u 1).ofLp i * (Winv 1 0 * y.ofLp 0 + Winv 1 1 * y.ofLp 1 +
              Winv 1 2 * y.ofLp 2 + Winv 1 3 * y.ofLp 3) +
            (u 2).ofLp i * (Winv 2 0 * y.ofLp 0 + Winv 2 1 * y.ofLp 1 +
              Winv 2 2 * y.ofLp 2 + Winv 2 3 * y.ofLp 3) +
            (u 3).ofLp i * (Winv 3 0 * y.ofLp 0 + Winv 3 1 * y.ofLp 1 +
              Winv 3 2 * y.ofLp 2 + Winv 3 3 * y.ofLp 3) := hvec.symm
        _ = _ := by ring
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bL : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := Module.Basis.mk hu_li hu_span
  have hbL_apply : ∀ j : Fin 4, bL j = u j := fun j ↦ by
    simp [bL, Module.Basis.coe_mk]
  let f : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toLinearEquiv
  have hvol_F :
      MeasureTheory.volume (ZSpan.fundamentalDomain bL) =
        ENNReal.ofReal ((13 / 4 : ℝ) * (p : ℝ) ^ 2) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 4)
    have hpre :
        MeasureTheory.volume (ZSpan.fundamentalDomain (bL.map f)) =
          MeasureTheory.volume (ZSpan.fundamentalDomain bL) := by
      rw [← hmp.measure_preimage
        (ZSpan.fundamentalDomain_measurableSet (bL.map f)).nullMeasurableSet,
        ← ZSpan.map_fundamentalDomain bL f]
      congr 1
      exact Set.preimage_image_eq _ (WithLp.ofLp_injective _)
    rw [← hpre, ZSpan.volume_fundamentalDomain]
    have hmat_eq : (Matrix.of (bL.map f)).det = W.det := by
      rw [← Matrix.det_transpose]
      congr 1
      ext i j
      simp [Matrix.transpose_apply, Matrix.of_apply, Module.Basis.map_apply, hbL_apply, f, W]
    rw [hmat_eq, hW_det]
  let s : Set (EuclideanSpace ℝ (Fin 4)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (p : ℝ)
  have hvol_s :
      MeasureTheory.volume s =
        ENNReal.ofReal ((p : ℝ) ^ 4 * (Real.pi ^ 2 / 2)) := by
    have hv := InnerProductSpace.volume_ball_of_dim_even
      (E := EuclideanSpace ℝ (Fin 4)) (k := 2) (by simp) 0 (p : ℝ)
    simp only [finrank_euclideanSpace_fin, Nat.factorial_two, Nat.cast_ofNat] at hv
    rw [hv, ← ENNReal.ofReal_pow hp_pos_real.le, ← ENNReal.ofReal_mul (by positivity)]
  have hmink_lt :
      MeasureTheory.volume (ZSpan.fundamentalDomain bL) *
        2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) <
        MeasureTheory.volume s := by
    rw [hvol_F, hvol_s, finrank_euclideanSpace_fin]
    have h16 : (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hp_real7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hp4 : 49 * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
      have hp2 : (49 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (p : ℝ)]
    nlinarith
  have hcount :
      Countable
        (Submodule.span ℤ (Set.range (bL : Fin 4 → EuclideanSpace ℝ (Fin 4)))).toAddSubgroup :=
    inferInstanceAs
      (Countable (Submodule.span ℤ (Set.range (bL : Fin 4 → EuclideanSpace ℝ (Fin 4)))))
  obtain ⟨x, hx_ne, hx_ball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' bL MeasureTheory.volume)
      (fun y hy ↦ by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff])
      (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) (p : ℝ))
      hmink_lt
  obtain ⟨z, hz_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.2
  have hz_sum : (∑ i : Fin 4, z i • bL i) = (x : EuclideanSpace ℝ (Fin 4)) := by
    rw [← hz_eq]
    exact (Finsupp.sum_fintype z (fun i (a : ℤ) ↦ a • bL i) (fun _ ↦ zero_smul ℤ _)).symm
  let γ : orderDisc13 := ∑ j : Fin 4, z j • w j
  have hγ_euclid : embedEuclid13 (γ : AlgDisc13) = (x : EuclideanSpace ℝ (Fin 4)) := by
    have hcoe : (γ : AlgDisc13) = ∑ j : Fin 4, z j • (w j : AlgDisc13) := by
      dsimp only [γ]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Subalgebra.coe_add, AddSubgroupClass.coe_zsmul]
    rw [← hz_sum, hcoe, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [embedEuclid13_add, embedEuclid13_zsmul, hbL_apply, u]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hx_ne
    apply Subtype.ext
    rw [← hγ_euclid, h0, ZeroMemClass.coe_zero, embedEuclid13_zero, ZeroMemClass.coe_zero]
  have hnorm_γ_lt : qNorm (γ : AlgDisc13) < (p : ℚ) ^ 2 := by
    have hball' : ‖embedEuclid13 (γ : AlgDisc13)‖ < (p : ℝ) := by
      rw [hγ_euclid]; simpa [mem_ball_zero_iff] using hx_ball
    have hsq_real : (qNorm (γ : AlgDisc13) : ℝ) < ((p : ℚ) ^ 2 : ℚ) := by
      rw [← norm_sq_embedEuclid13]; push_cast
      nlinarith [norm_nonneg (embedEuclid13 (γ : AlgDisc13))]
    exact_mod_cast hsq_real
  have hcol_decomp : ∀ j : Fin 4,
      ∃ αⱼ βⱼ : orderDisc13, w j = αⱼ * basisLinComb basisOrderDisc13 d - (p : ℤ) • βⱼ := by
    intro j
    refine ⟨basisLinComb basisOrderDisc13 (fun k ↦ A k j),
      basisLinComb basisOrderDisc13 (fun k ↦ B k j), ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, zsmul_eq_mul, Subalgebra.coe_mul,
      coe_basisLinComb_orderDisc13, coe_basisLinComb_orderDisc13, coe_basisLinComb_orderDisc13,
      coe_basisLinComb_orderDisc13, coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
      QuaternionAlgebra.coe_mul_eq_smul, linComb13_mul,
      quatMatrix13_mulVec_eq_leftMulMatrix13 (fun k ↦ A k j) d]
    have hq : ∀ i : Fin 4,
        (M i j : ℚ) =
          ((L i 0 : ℚ) * A 0 j + L i 1 * A 1 j + L i 2 * A 2 j + L i 3 * A 3 j) -
            (p : ℚ) * B i j := by
      intro i
      have ei := hM_eq i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four] at ei
      have qi : (M i j : ℚ) =
          ((L i 0 * A 0 j + L i 1 * A 1 j + L i 2 * A 2 j + L i 3 * A 3 j : ℤ) : ℚ) -
            ((p : ℤ) * B i j : ℤ) := by exact_mod_cast ei
      push_cast at qi; exact qi
    symm
    push_cast
    rw [quat_sub_smul_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [linComb13_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      push_cast <;>
      linarith [hq 0, hq 1, hq 2, hq 3]
  choose αs βs hαβ using hcol_decomp
  let α : orderDisc13 := ∑ j : Fin 4, z j • αs j
  let β : orderDisc13 := ∑ j : Fin 4, z j • βs j
  have hγ_comb : γ = α * basisLinComb basisOrderDisc13 d - (p : ℤ) • β := by
    dsimp only [γ, α, β]
    simp_rw [hαβ, zsmul_sub, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc,
      smul_comm (z _) (p : ℤ) (βs _), ← Finset.smul_sum]
  exact mem_dedekindHasseSet_of_mul_sub_prime_smul hp hnot_mem hγ_ne hnorm_γ_lt hγ_comb.symm

end MinkowskiLargePrimes

section MainTheorems

/-- **Theorem (`OrdersPID_ArXiv.tex`, Section 5.2, line 841)**: The maximal order
$\mathcal{H}_{7,13}$ of discriminant $13$ in $\left(\frac{-7,-13}{\mathbb{Q}}\right)$ is a left
principal ideal domain. -/
theorem isPrincipalIdealRing_orderDisc13 : IsPrincipalIdealRing orderDisc13 := by
  refine isPrincipalIdealRing_orderDisc13_of_lt_125 fun p hp _ d hd_ne hd0 hd_bound hdvd ↦ ?_
  by_cases hp7 : 7 ≤ p
  · exact mem_dedekindHasseSet_orderDisc13_of_prime_ge_seven hp hp7 d hd_ne hd_bound hdvd
  · have hp_mem : p ∈ ({2, 3, 5} : Finset ℕ) := by
      have hp_ge2 := hp.two_le
      interval_cases p
      · simp
      · simp
      · exfalso; revert hp; decide
      · simp
      · exfalso; revert hp; decide
    exact mem_dedekindHasseSet_orderDisc13_of_small_primes hp_mem d hd_ne hd0 hd_bound hdvd

/-- Right-PID property of $\mathcal{H}_{7,13}$, deduced from `isPrincipalIdealRing_orderDisc13` via
quaternion conjugation. -/
theorem isPrincipalIdealRing_mulOpposite_orderDisc13 : IsPrincipalIdealRing orderDisc13ᵐᵒᵖ :=
  (isPrincipalIdealRing_iff_mulOpposite isOrder_orderDisc13).mp isPrincipalIdealRing_orderDisc13

/-- Maximality of $\mathcal{H}_{7,13}$ in $\left(\frac{-7,-13}{\mathbb{Q}}\right)$, deduced from
`isPrincipalIdealRing_orderDisc13` via `isMaximalOrder_of_isPrincipalIdealRing`. -/
theorem isMaximalOrder_orderDisc13 : IsMaximalOrder ℚ orderDisc13 :=
  isMaximalOrder_of_isPrincipalIdealRing (by norm_num) (by norm_num) isOrder_orderDisc13
    isPrincipalIdealRing_orderDisc13

private theorem odd_sq_ge_one {k : ℤ} : (1 : ℚ) ≤ ((1 - 2 * k : ℤ) : ℚ) ^ 2 := by
  have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
  have habs : (1 : ℤ) ≤ |1 - 2 * k| := Int.one_le_abs hne
  have hsq : (1 : ℤ) ≤ (1 - 2 * k) ^ 2 := by
    nlinarith [abs_nonneg (1 - 2 * k), sq_abs (1 - 2 * k)]
  exact_mod_cast hsq

/-- **Non-Euclideanity of $\mathcal{H}_{7,13}$**: the maximal order $\mathcal{H}_{7,13}$ is not
norm-Euclidean, witnessed by the deep hole $\rho = \frac{1}{2}(v_0 + v_1 + v_2 + v_3)$ where
$16\,\mathrm{N}(\rho - \beta) \ge 20 > 16$ for all $\beta \in \mathcal{H}_{7,13}$. -/
theorem not_isNormEuclidean_orderDisc13 : ¬ IsNormEuclidean orderDisc13 := by
  intro hEuc
  let ρ : AlgDisc13 := (1 / 2 : ℚ) • (v0_13 + v1_13 + v2_13 + v3_13)
  obtain ⟨β, hlt⟩ := hEuc ρ
  obtain ⟨d, hd⟩ := β.2
  let m0 : ℤ := 1 - 2 * d 0
  let m1 : ℤ := 1 - 2 * d 1
  let m2 : ℤ := 1 - 2 * d 2
  let m3 : ℤ := 1 - 2 * d 3
  have hm3 : (1 : ℚ) ≤ (m3 : ℚ) ^ 2 := odd_sq_ge_one (k := d 3)
  have h2m2m3 : (1 : ℚ) ≤ (2 * (m2 : ℚ) + (m3 : ℚ)) ^ 2 := by
    have h := odd_sq_ge_one (k := 2 * d 2 + d 3 - 1)
    have heq : ((1 - 2 * (2 * d 2 + d 3 - 1) : ℤ) : ℚ) = 2 * (m2 : ℚ) + (m3 : ℚ) := by
      dsimp only [m2, m3]; push_cast; ring
    rwa [heq] at h
  have h16_norm_eq :
      16 * qNorm (ρ - (β : AlgDisc13)) =
        (2 * (m0 : ℚ) + (m1 : ℚ) + (m3 : ℚ)) ^ 2 +
          ((7 * (m1 : ℚ) + 2 * (m2 : ℚ) + (m3 : ℚ)) ^ 2 +
            13 * (2 * (m2 : ℚ) + (m3 : ℚ)) ^ 2) / 7 +
          13 * (m3 : ℚ) ^ 2 := by
    have hβ : (β : AlgDisc13) = linComb13 d := hd.symm
    rw [hβ, linComb13_apply, qNorm_apply]
    simp [ρ, m0, m1, m2, m3]
    ring
  have hnum_ge :
      (21 : ℚ) ≤
        (7 * (m1 : ℚ) + 2 * (m2 : ℚ) + (m3 : ℚ)) ^ 2 +
          13 * (2 * (m2 : ℚ) + (m3 : ℚ)) ^ 2 := by
    by_cases hbig : (9 : ℚ) ≤ (2 * (m2 : ℚ) + (m3 : ℚ)) ^ 2
    · nlinarith [sq_nonneg (7 * (m1 : ℚ) + 2 * (m2 : ℚ) + (m3 : ℚ))]
    · have hlt9 : ((2 * m2 + m3 : ℤ) : ℚ) ^ 2 < 9 := by push_cast; linarith
      have hlt9_int : (2 * m2 + m3) ^ 2 < 9 := by exact_mod_cast hlt9
      have habs_le2 : |2 * m2 + m3| ≤ 2 := by
        nlinarith [abs_nonneg (2 * m2 + m3), sq_abs (2 * m2 + m3)]
      have h_abs_bounds : -2 ≤ 2 * m2 + m3 ∧ 2 * m2 + m3 ≤ 2 := abs_le.mp habs_le2
      have hodd_val : 2 * m2 + m3 = 1 ∨ 2 * m2 + m3 = -1 := by
        dsimp only [m2, m3] at h_abs_bounds ⊢; omega
      have hm1_sq : (1 : ℚ) ≤ (m1 : ℚ) ^ 2 := odd_sq_ge_one (k := d 1)
      have habs_m1 : (1 : ℤ) ≤ |m1| := Int.one_le_abs (by dsimp only [m1]; omega)
      have hm1_cases : m1 ≤ -1 ∨ 1 ≤ m1 := by
        rcases le_or_gt 0 m1 with h0 | h0
        · right; rw [abs_of_nonneg h0] at habs_m1; omega
        · left; rw [abs_of_neg h0] at habs_m1; omega
      have h7m1_sq : (49 : ℚ) ≤ (7 * (m1 : ℚ)) ^ 2 := by nlinarith
      rcases hodd_val with hpos1 | hneg1
      · have hpos1_q : 2 * (m2 : ℚ) + (m3 : ℚ) = 1 := by exact_mod_cast hpos1
        have hcross : (36 : ℚ) ≤ (7 * (m1 : ℚ) + 1) ^ 2 := by
          rcases hm1_cases with hle | hge
          · have hq : (m1 : ℚ) ≤ -1 := by exact_mod_cast hle
            nlinarith
          · have hq : (1 : ℚ) ≤ (m1 : ℚ) := by exact_mod_cast hge
            nlinarith
        have heq_sum :
            7 * (m1 : ℚ) + 2 * (m2 : ℚ) + (m3 : ℚ) = 7 * (m1 : ℚ) + 1 := by linarith
        rw [heq_sum]; nlinarith
      · have hneg1_q : 2 * (m2 : ℚ) + (m3 : ℚ) = -1 := by exact_mod_cast hneg1
        have hcross : (36 : ℚ) ≤ (7 * (m1 : ℚ) - 1) ^ 2 := by
          rcases hm1_cases with hle | hge
          · have hq : (m1 : ℚ) ≤ -1 := by exact_mod_cast hle
            nlinarith
          · have hq : (1 : ℚ) ≤ (m1 : ℚ) := by exact_mod_cast hge
            nlinarith
        have heq_sum :
            7 * (m1 : ℚ) + 2 * (m2 : ℚ) + (m3 : ℚ) = 7 * (m1 : ℚ) - 1 := by linarith
        rw [heq_sum]; nlinarith
  have h16_le : (16 : ℚ) ≤ 16 * qNorm (ρ - (β : AlgDisc13)) := by
    rw [h16_norm_eq]
    have hsq_first : (0 : ℚ) ≤ (2 * (m0 : ℚ) + (m1 : ℚ) + (m3 : ℚ)) ^ 2 := sq_nonneg _
    linarith
  linarith

end MainTheorems

end Papers.arxiv_2506_22651
