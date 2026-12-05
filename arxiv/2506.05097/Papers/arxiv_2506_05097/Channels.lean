module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.HWMapUnitality

/-!
# Heisenberg-Weyl Generalized Pauli Channels and Prime-Dimension MUBs

Formalizes Section 4.1 (lines 824–865) of `arXiv:2506.05097v1`, publicly re-exporting Section 2,
Section 4.0, and the Section 4.1 channel definitions (`\label{GP1}`–`\label{GP}`, lines 802–823)
from `Papers.arxiv_2506_05097.HWMapUnitality`:
* **Proposition 4.2** (lines 824–861): explicit construction of a complete system of $d + 1$
  mutually unbiased bases (`hwMUBSystem`) in every prime dimension $d$, proving exact equality of
  the Heisenberg-Weyl pinching, direction, and generalized Pauli channels with the MUB definitions
  of Section 2.
* **Joint eigenbasis and canonical MUB bridge** (Section 2 line 181 and Section 4.1 line 864):
  `isCompleteMUBSet_hwMUBSystem` and the exact joint eigenvector equations for `weylOp` and
  `hwObservable` on `(hwMUBSystem d).vec α r`.

See `Papers.arxiv_2506_05097.RefinedChannels` for the odd-dimension paired-direction
refinement (`\label{GGP}`, lines 866–894) and prime-dimension ray partitions.

## Main declarations

* `Papers.arxiv_2506_05097.hwMUBSystem`,
  `Papers.arxiv_2506_05097.isCompleteMUBSet_hwMUBSystem`,
  `Papers.arxiv_2506_05097.weylOp_mulVec_hwMUBSystem`,
  `Papers.arxiv_2506_05097.hwObservable_mulVec_hwMUBSystem`,
  `Papers.arxiv_2506_05097.hwPinchingMap_eq_mub_pinchingMap`,
  `Papers.arxiv_2506_05097.hwDirectionMap_eq_mub_directionMap`,
  `Papers.arxiv_2506_05097.hwGeneralizedPauliChannel_eq_mubGeneralizedPauliChannel`:
  Proposition 4.2 and prime-dimension MUB eigenbasis identities.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 2
  (line 181) and Section 4.1 (lines 824–865).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Explicit prime-dimension MUB construction and Proposition 4.2 -/

private def modNeg' {d : ℕ} [NeZero d] (a : Fin d) : Fin d :=
  ⟨(d - a.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩

private lemma modNeg'_modNeg' {d : ℕ} [NeZero d] (a : Fin d) : modNeg' (modNeg' a) = a := by
  apply Fin.ext; simp only [modNeg']
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) (Nat.pos_of_ne_zero ha)),
      Nat.sub_sub_self a.isLt.le, Nat.mod_eq_of_lt a.isLt]

private def modNegEquiv' (d : ℕ) [NeZero d] : Fin d ≃ Fin d :=
  ⟨modNeg', modNeg', modNeg'_modNeg', modNeg'_modNeg'⟩

private lemma add_modNeg'_mod {d : ℕ} [NeZero d] (a : Fin d) :
    (a.val + (modNeg' a).val) % d = 0 := by
  simp only [modNeg']
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) (Nat.pos_of_ne_zero ha)),
      Nat.add_sub_of_le a.isLt.le, Nat.mod_self]

private lemma dvd_modNeg'_sub_neg {d : ℕ} [NeZero d] (a : Fin d) :
    (d : ℤ) ∣ ((modNeg' a).val : ℤ) - -(a.val : ℤ) := by
  rcases Nat.dvd_of_mod_eq_zero (add_modNeg'_mod a) with ⟨q, hq⟩
  have hcast : ((a.val : ℤ) + (modNeg' a).val) = (d : ℤ) * q := by exact_mod_cast hq
  exact ⟨q, by linarith⟩

private lemma fin_eq_of_dvd_int_sub {d : ℕ} {r s : Fin d}
    (h : (d : ℤ) ∣ (r.val : ℤ) - s.val) : r = s := by
  rcases h with ⟨q, hq⟩; apply Fin.ext
  have hr : (r.val : ℤ) < d := Int.ofNat_lt.mpr r.isLt
  have hs : (s.val : ℤ) < d := Int.ofNat_lt.mpr s.isLt
  have hq0 : q = 0 := by
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  subst hq0; omega

private lemma hwDirectionPair_nonneg (d : ℕ) (α : Fin (d + 1)) :
    0 ≤ (hwDirectionPair d α).1 ∧ 0 ≤ (hwDirectionPair d α).2 := by
  rw [hwDirectionPair_def]; split_ifs <;> refine ⟨by positivity, by positivity⟩

private noncomputable def hwGenUnitary (d : ℕ) [NeZero d] (α : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((-1 : ℂ) ^ ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs) •
    displacementOp d (hwDirectionPair d α).1 (hwDirectionPair d α).2

private lemma hwGenUnitary_pow (d : ℕ) [NeZero d] (α : Fin (d + 1)) (n : ℕ) :
    hwGenUnitary d α ^ n =
      ((-1 : ℂ) ^ (n * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) •
        displacementOp d ((n : ℤ) * (hwDirectionPair d α).1)
          ((n : ℤ) * (hwDirectionPair d α).2) := by
  rw [hwGenUnitary, smul_pow, displacementOp_pow, ← pow_mul, mul_comm]

private lemma hwGenUnitary_mem_unitaryGroup (d : ℕ) [NeZero d] (α : Fin (d + 1)) :
    hwGenUnitary d α ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hwGenUnitary,
    Matrix.conjTranspose_smul, conjTranspose_displacementOp, smul_mul_smul,
    displacementOp_mul_neg_self]
  set m := ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs
  have hstar : star ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by simp
  rw [hstar, ← sq, ← pow_mul, mul_comm m 2, pow_mul]; norm_num

private lemma hwGenUnitary_pow_self (d : ℕ) [NeZero d] (α : Fin (d + 1)) :
    hwGenUnitary d α ^ d = 1 := by
  rw [hwGenUnitary_pow, displacementOp_def]
  set k := (hwDirectionPair d α).1; set l := (hwDirectionPair d α).2
  have hnonneg := hwDirectionPair_nonneg d α
  have hm : ((k * l).natAbs : ℤ) = k * l :=
    Int.natAbs_of_nonneg (mul_nonneg hnonneg.1 hnonneg.2)
  have hP : (phaseUnitary d ^ ((d : ℤ) * k) : Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
    rw [zpow_mul, zpow_natCast, phaseUnitary_pow_self, one_zpow]
  have hS : (shiftUnitary d ^ ((d : ℤ) * l) : Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
    rw [zpow_mul, zpow_natCast, shiftUnitary_pow_self, one_zpow]
  rw [hP, hS, OneMemClass.coe_one, mul_one, smul_smul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hmZ : ((d * (k * l).natAbs : ℕ) : ℤ) = (d : ℤ) * (k * l) := by rw [Nat.cast_mul, hm]
  have hexp : -Real.pi * Complex.I * ((d : ℤ) * k : ℤ) * ((d : ℤ) * l : ℤ) / d =
      (-(d * (k * l).natAbs : ℕ) : ℤ) * (Real.pi * Complex.I) := by
    rw [Int.cast_neg, hmZ]; push_cast; field_simp [hd]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, zpow_natCast]
  have hinv : ((-1 : ℂ) ^ (d * (k * l).natAbs))⁻¹ = (-1 : ℂ) ^ (d * (k * l).natAbs) := by
    rw [← inv_pow]; norm_num
  rw [hinv, ← sq, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num

private lemma hwGenUnitary_pow_mod (d : ℕ) [NeZero d] (α : Fin (d + 1)) (n : ℕ) :
    hwGenUnitary d α ^ (n % d) = hwGenUnitary d α ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hwGenUnitary_pow_self, one_pow, one_mul]

private lemma hwGenUnitary_conjTranspose_pow (d : ℕ) [NeZero d] (α : Fin (d + 1)) (m : Fin d) :
    (hwGenUnitary d α ^ m.val)ᴴ = hwGenUnitary d α ^ (modNeg' m).val := by
  have hum : (hwGenUnitary d α ^ m.val)ᴴ * hwGenUnitary d α ^ m.val = 1 := by
    have hmem := Submonoid.pow_mem _ (hwGenUnitary_mem_unitaryGroup d α) m.val
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hmem
  have hprod : hwGenUnitary d α ^ m.val * hwGenUnitary d α ^ (modNeg' m).val = 1 := by
    rw [← pow_add, ← hwGenUnitary_pow_mod, add_modNeg'_mod, pow_zero]
  calc
    (hwGenUnitary d α ^ m.val)ᴴ =
        (hwGenUnitary d α ^ m.val)ᴴ *
          (hwGenUnitary d α ^ m.val * hwGenUnitary d α ^ (modNeg' m).val) := by rw [hprod, mul_one]
    _ = hwGenUnitary d α ^ (modNeg' m).val := by rw [← mul_assoc, hum, one_mul]

private noncomputable def hwSpectralProj (d : ℕ) [NeZero d] (α : Fin (d + 1)) (r : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / (d : ℂ)) • ∑ m : Fin d, omega d ^ (-(m.val : ℤ) * r.val) • hwGenUnitary d α ^ m.val

private lemma sum_omega_zpow (d : ℕ) [NeZero d] (k : ℤ) :
    ∑ m : Fin d, omega d ^ ((m.val : ℤ) * k) = if (d : ℤ) ∣ k then (d : ℂ) else 0 := by
  have htr : (displacementOp d k 0).trace = ∑ m : Fin d, omega d ^ ((m.val : ℤ) * k) := by
    rw [displacementOp_def, coe_phaseUnitary_zpow, zpow_zero, OneMemClass.coe_one, mul_one]
    simp [Matrix.trace, mul_comm k]
  rw [← htr]
  by_cases hk : (d : ℤ) ∣ k
  · rcases hk with ⟨q, rfl⟩; rw [htr]
    have h1 : ∀ m : Fin d, omega d ^ ((m.val : ℤ) * ((d : ℤ) * q)) = 1 := fun m ↦ by
      rw [show (m.val : ℤ) * ((d : ℤ) * q) = (d : ℤ) * ((m.val : ℤ) * q) by ring,
        zpow_mul, zpow_natCast, omega_pow_self, one_zpow]
    simp [h1]
  · simp [hk, trace_displacementOp_of_not_dvd d (k := k) (l := 0) (by simp [hk])]

private lemma omega_zpow_congr_dvd {d : ℕ} [NeZero d] {a b : ℤ} (h : (d : ℤ) ∣ a - b) :
    omega d ^ a = omega d ^ b := by
  rcases h with ⟨q, hq⟩
  rw [show a = b + (d : ℤ) * q by linarith, zpow_add₀ (omega_ne_zero d), zpow_mul, zpow_natCast,
    omega_pow_self, one_zpow, mul_one]

private lemma isHermitian_hwSpectralProj (d : ℕ) [NeZero d] (α : Fin (d + 1)) (r : Fin d) :
    (hwSpectralProj d α r).IsHermitian := by
  rw [Matrix.IsHermitian, hwSpectralProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hdstar : star (1 / (d : ℂ)) = 1 / (d : ℂ) := by simp
  rw [hdstar]; congr 1
  conv_rhs => rw [← (modNegEquiv' d).sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [modNegEquiv', Equiv.coe_fn_mk, Matrix.conjTranspose_smul,
    hwGenUnitary_conjTranspose_pow]
  congr 1
  rw [Complex.star_def, map_zpow₀, ← Complex.star_def, star_omega, inv_zpow, ← zpow_neg]
  apply omega_zpow_congr_dvd
  rcases dvd_modNeg'_sub_neg m with ⟨q, hq⟩
  exact ⟨q * r.val, by linear_combination (r.val : ℤ) * hq⟩

private lemma hwGenUnitary_pow_mul_hwSpectralProj (d : ℕ) [NeZero d] (α : Fin (d + 1))
    (n : ℕ) (s : Fin d) :
    hwGenUnitary d α ^ n * hwSpectralProj d α s =
      omega d ^ ((n : ℤ) * s.val) • hwSpectralProj d α s := by
  conv_lhs => rw [hwSpectralProj, mul_smul_comm, Finset.mul_sum]
  conv_rhs => rw [hwSpectralProj, smul_comm, Finset.smul_sum]
  congr 1
  set a : ℕ := n % d
  have ha : a < d := Nat.mod_lt n (NeZero.pos d)
  let shiftEquiv : Fin d ≃ Fin d :=
    { toFun := fun m ↦ ⟨(a + m.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩
      invFun := fun j ↦ ⟨(j.val + (d - a)) % d, Nat.mod_lt _ (NeZero.pos d)⟩
      left_inv := fun m ↦ by
        apply Fin.ext; dsimp only; have hm := m.isLt
        by_cases hlt : a + m.val < d
        · rw [Nat.mod_eq_of_lt hlt, show a + m.val + (d - a) = m.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hinner : (a + m.val) % d = a + m.val - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hinner, show a + m.val - d + (d - a) = m.val by omega, Nat.mod_eq_of_lt hm]
      right_inv := fun j ↦ by
        apply Fin.ext; dsimp only; have hj := j.isLt
        by_cases hlt : j.val + (d - a) < d
        · rw [Nat.mod_eq_of_lt hlt, show a + (j.val + (d - a)) = j.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hinner : (j.val + (d - a)) % d = j.val + (d - a) - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hinner, show a + (j.val + (d - a) - d) = j.val by omega, Nat.mod_eq_of_lt hj] }
  rw [← shiftEquiv.sum_comp (fun j : Fin d ↦
    omega d ^ ((n : ℤ) * s.val) • (omega d ^ (-(j.val : ℤ) * s.val) • hwGenUnitary d α ^ j.val))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmod_eq : (a + m.val) % d = (n + m.val) % d := by
    dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [shiftEquiv, Equiv.coe_fn_mk, mul_smul_comm, smul_smul, ← pow_add, hmod_eq,
    hwGenUnitary_pow_mod, ← zpow_add₀ (omega_ne_zero d)]
  congr 1; apply omega_zpow_congr_dvd
  rcases @Nat.dvd_sub_mod d (n + m.val) with ⟨q, hq⟩
  have hcast : ((n : ℤ) + m.val) - ((n + m.val) % d : ℕ) = (d : ℤ) * q := by
    have := Nat.mod_le (n + m.val) d; omega
  exact ⟨-(q * s.val), by linear_combination -(s.val : ℤ) * hcast⟩

private lemma hwSpectralProj_mul_hwSpectralProj (d : ℕ) [NeZero d] (α : Fin (d + 1))
    (r s : Fin d) :
    hwSpectralProj d α r * hwSpectralProj d α s =
      if r = s then hwSpectralProj d α r else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  calc
    hwSpectralProj d α r * hwSpectralProj d α s =
        (1 / (d : ℂ)) • ∑ m : Fin d,
          omega d ^ (-(m.val : ℤ) * r.val) •
            (hwGenUnitary d α ^ m.val * hwSpectralProj d α s) := by
      rw [hwSpectralProj, smul_mul_assoc, Finset.sum_mul]; simp_rw [smul_mul_assoc]
    _ = ((1 / (d : ℂ)) * ∑ m : Fin d, omega d ^ ((m.val : ℤ) * ((s.val : ℤ) - r.val))) •
          hwSpectralProj d α s := by
      simp_rw [hwGenUnitary_pow_mul_hwSpectralProj, smul_smul, ← zpow_add₀ (omega_ne_zero d)]
      have hexp : ∀ m : Fin d,
          -(m.val : ℤ) * r.val + (m.val : ℤ) * s.val = (m.val : ℤ) * ((s.val : ℤ) - r.val) :=
        fun _ ↦ by ring
      simp_rw [hexp, ← Finset.sum_smul, smul_smul]
    _ = if r = s then hwSpectralProj d α r else 0 := by
      rw [sum_omega_zpow]
      by_cases hrs : r = s
      · subst hrs; simp [hd]
      · have hnd : ¬ ((d : ℤ) ∣ (s.val : ℤ) - r.val) :=
          fun hdvd ↦ hrs (fin_eq_of_dvd_int_sub hdvd).symm
        simp [hrs, hnd]

private lemma hwDirectionPair_one_entry {d : ℕ} (α : Fin (d + 1)) :
    (hwDirectionPair d α).1 = 1 ∨ (hwDirectionPair d α).2 = 1 := by
  rw [hwDirectionPair_def]; split_ifs <;> simp

private lemma trace_hwSpectralProj (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1)) (r : Fin d) :
    (hwSpectralProj d α r).trace = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [hwSpectralProj, Matrix.trace_smul, Matrix.trace_sum]
  let z₀ : Fin d := ⟨0, NeZero.pos d⟩
  rw [Finset.sum_eq_single z₀]
  · simp [z₀, hd]
  · intro m _ hm
    rw [Matrix.trace_smul, hwGenUnitary_pow, Matrix.trace_smul]
    have hndvd : ¬ ((d : ℤ) ∣ (m.val : ℤ) * (hwDirectionPair d α).1 ∧
        (d : ℤ) ∣ (m.val : ℤ) * (hwDirectionPair d α).2) := by
      rintro ⟨hk, hl⟩
      have hmpos : 0 < m.val := Nat.pos_of_ne_zero (fun h0 ↦ hm (Fin.ext h0))
      have hndvd_m : ¬ (d ∣ m.val) := Nat.not_dvd_of_pos_of_lt hmpos m.isLt
      rcases hwDirectionPair_one_entry α with h1 | h1
      · rw [h1, mul_one] at hk; exact hndvd_m (Int.ofNat_dvd.mp hk)
      · rw [h1, mul_one] at hl; exact hndvd_m (Int.ofNat_dvd.mp hl)
    rw [trace_displacementOp_of_not_dvd d hndvd]; simp
  · intro hmem; exact absurd (Finset.mem_univ z₀) hmem

private lemma not_dvd_hwDirectionPair_det (d : ℕ) [Fact (Nat.Prime d)] {α β : Fin (d + 1)}
    (hαβ : α ≠ β) :
    ¬ ((d : ℤ) ∣ (hwDirectionPair d α).1 * (hwDirectionPair d β).2 -
        (hwDirectionPair d α).2 * (hwDirectionPair d β).1) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hαlt := α.isLt; have hβlt := β.isLt
  have hne_val : α.val ≠ β.val := fun h ↦ hαβ (Fin.ext h)
  have hnot_small : ∀ {x : ℤ}, x ≠ 0 → -((d : ℤ)) < x → x < d → ¬ ((d : ℤ) ∣ x) := by
    intro x hx0 hlow hhigh ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    subst hq0; exact hx0 (by linarith)
  apply hnot_small <;> (rw [hwDirectionPair_def d α, hwDirectionPair_def d β]; split_ifs <;> omega)

private lemma int_dvd_natAbs_iff (d : ℕ) (z : ℤ) : (d : ℤ) ∣ z ↔ d ∣ z.natAbs := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.natAbs, ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · simpa [Int.natAbs_mul] using congrArg Int.natAbs hq
  · rcases Int.natAbs_eq z with hz | hz
    · exact ⟨q, by rw [hz]; exact_mod_cast hq⟩
    · have hqZ : (z.natAbs : ℤ) = (d : ℤ) * q := by exact_mod_cast hq
      exact ⟨-(q : ℤ), by linarith⟩

private lemma trace_hwSpectralProj_mul_of_ne (d : ℕ) [Fact (Nat.Prime d)]
    {α β : Fin (d + 1)} (hαβ : α ≠ β) (r s : Fin d) :
    (hwSpectralProj d α r * hwSpectralProj d β s).trace = 1 / (d : ℂ) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [hwSpectralProj, hwSpectralProj, smul_mul_smul, Matrix.trace_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
  let z₀ : Fin d := ⟨0, NeZero.pos d⟩
  rw [Finset.sum_eq_single z₀]
  · rw [Finset.sum_eq_single z₀]
    · simp only [z₀, Int.ofNat_zero, neg_zero, zero_mul, zpow_zero, pow_zero, one_smul,
        mul_one, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp [hd]
    · intro n _ hn
      simp only [z₀, Int.ofNat_zero, neg_zero, zero_mul, zpow_zero, pow_zero, one_smul,
        one_mul, Matrix.trace_smul, hwGenUnitary_pow]
      have hndvd : ¬ ((d : ℤ) ∣ (n.val : ℤ) * (hwDirectionPair d β).1 ∧
          (d : ℤ) ∣ (n.val : ℤ) * (hwDirectionPair d β).2) := by
        rintro ⟨hk, hl⟩
        have hnpos : 0 < n.val := Nat.pos_of_ne_zero (fun h0 ↦ hn (Fin.ext h0))
        have hndvd_n : ¬ (d ∣ n.val) := Nat.not_dvd_of_pos_of_lt hnpos n.isLt
        rcases hwDirectionPair_one_entry β with h1 | h1
        · rw [h1, mul_one] at hk; exact hndvd_n (Int.ofNat_dvd.mp hk)
        · rw [h1, mul_one] at hl; exact hndvd_n (Int.ofNat_dvd.mp hl)
      rw [trace_displacementOp_of_not_dvd d hndvd]; simp
    · intro hmem; exact absurd (Finset.mem_univ z₀) hmem
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp only [smul_mul_smul, hwGenUnitary_pow, displacementOp_mul, smul_smul, Matrix.trace_smul]
    set kα := (hwDirectionPair d α).1; set lα := (hwDirectionPair d α).2
    set kβ := (hwDirectionPair d β).1; set lβ := (hwDirectionPair d β).2
    have hndvd : ¬ ((d : ℤ) ∣ (m.val : ℤ) * kα + (n.val : ℤ) * kβ ∧
        (d : ℤ) ∣ (m.val : ℤ) * lα + (n.val : ℤ) * lβ) := by
      rintro ⟨h1, h2⟩
      have hdet_mul : (d : ℤ) ∣ (m.val : ℤ) * (kα * lβ - lα * kβ) := by
        rcases h1 with ⟨q₁, hq₁⟩; rcases h2 with ⟨q₂, hq₂⟩
        exact ⟨lβ * q₁ - kβ * q₂, by linear_combination lβ * hq₁ - kβ * hq₂⟩
      rw [int_dvd_natAbs_iff, Int.natAbs_mul, Int.natAbs_natCast] at hdet_mul
      rcases (Fact.out : Nat.Prime d).dvd_mul.mp hdet_mul with hdm | hddet
      · have hmpos : 0 < m.val := Nat.pos_of_ne_zero (fun h0 ↦ hm (Fin.ext h0))
        exact Nat.not_dvd_of_pos_of_lt hmpos m.isLt hdm
      · exact not_dvd_hwDirectionPair_det d hαβ ((int_dvd_natAbs_iff d _).mpr hddet)
    rw [trace_displacementOp_of_not_dvd d hndvd, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ z₀) hmem

private lemma trace_vecMulVec_mul' {d : ℕ} (u w : Fin d → ℂ) :
    (Matrix.vecMulVec u (star u) * Matrix.vecMulVec w (star w)).trace =
      (‖star u ⬝ᵥ w‖ ^ 2 : ℂ) := by
  have hmul : (Matrix.vecMulVec u (star u) * Matrix.vecMulVec w (star w)).trace =
      (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private lemma exists_unit_vecMulVec_of_proj {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hH : P.IsHermitian) (hIdem : P * P = P) (hTr : P.trace = 1) :
    ∃ v : Fin d → ℂ, star v ⬝ᵥ v = 1 ∧ Matrix.vecMulVec v (star v) = P := by
  have hstar : ∀ a b : Fin d, star (P a b) = P b a := fun a b ↦ congr_fun₂ hH.eq b a
  have hsq : ∀ a b : Fin d, ∑ c : Fin d, P a c * P c b = P a b := fun a b ↦ congr_fun₂ hIdem a b
  have hsum_sq : ∑ a : Fin d, ∑ b : Fin d, P a b * P b a = 1 := by simp_rw [hsq]; exact hTr
  have hdiag_real : ∀ j : Fin d, P j j = ((P j j).re : ℂ) := fun j ↦
    (Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def, hstar])).symm
  have hex_pos : ∃ j₀ : Fin d, 0 < (P j₀ j₀).re := by
    by_contra hall; push Not at hall
    have hle : ∑ j : Fin d, (P j j).re ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
    have htr_re : ∑ j : Fin d, (P j j).re = 1 := by
      simpa [Matrix.trace] using congrArg Complex.re hTr
    linarith
  rcases hex_pos with ⟨j₀, hj₀⟩
  set r : ℝ := Real.sqrt (P j₀ j₀).re
  have hr_sq : (r : ℂ) * (r : ℂ) = P j₀ j₀ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hj₀.le, ← hdiag_real j₀]
  have hr_ne : P j₀ j₀ ≠ 0 := by rw [hdiag_real j₀]; exact Complex.ofReal_ne_zero.mpr hj₀.ne'
  have hsr : star (r : ℂ) = (r : ℂ) := by simp
  let v : Fin d → ℂ := fun i ↦ P i j₀ / (r : ℂ)
  have hunit : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply, v, star_div₀, hsr, hstar, div_mul_div_comm, hr_sq,
      ← Finset.sum_div, hsq]
    exact div_self hr_ne
  have hPv : ∀ i : Fin d, ∑ k : Fin d, P i k * v k = v i := fun i ↦ by
    simp only [v, mul_div_assoc', ← Finset.sum_div, hsq]
  have hfrob_C : ∑ x : Fin d × Fin d,
      ((‖P x.1 x.2 - v x.1 * star (v x.2)‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hterm : ∀ i k : Fin d,
        ((‖P i k - v i * star (v k)‖ ^ 2 : ℝ) : ℂ) =
          P i k * P k i + (star (v i) * v i) * (star (v k) * v k) -
            star (v i) * (P i k * v k) - star (v k) * (P k i * v i) := fun i k ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sub,
        star_mul', star_star, hstar]
      ring
    rw [Fintype.sum_prod_type]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hunit' : ∑ i : Fin d, star (v i) * v i = 1 := hunit
    have ht2 : ∑ i : Fin d, ∑ k : Fin d, (star (v i) * v i) * (star (v k) * v k) = 1 := by
      simp_rw [← Finset.mul_sum, hunit', mul_one]; exact hunit'
    have ht3 : ∑ i : Fin d, ∑ k : Fin d, star (v i) * (P i k * v k) = 1 := by
      simp_rw [← Finset.mul_sum, hPv]; exact hunit
    have ht4 : ∑ i : Fin d, ∑ k : Fin d, star (v k) * (P k i * v i) = 1 := by
      rw [Finset.sum_comm]; exact ht3
    rw [hsum_sq, ht2, ht3, ht4]; ring
  have hfrob_R : ∑ x ∈ (Finset.univ : Finset (Fin d × Fin d)),
      ‖P x.1 x.2 - v x.1 * star (v x.2)‖ ^ 2 = 0 := by
    rw [← Complex.ofReal_eq_zero, Complex.ofReal_sum]; exact hfrob_C
  refine ⟨v, hunit, ?_⟩
  ext i k
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hfrob_R (i, k)
    (Finset.mem_univ _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

private noncomputable def hwMUBVec (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1))
    (r : Fin d) : Fin d → ℂ :=
  Classical.choose
    (exists_unit_vecMulVec_of_proj (isHermitian_hwSpectralProj d α r)
      (by simpa using hwSpectralProj_mul_hwSpectralProj d α r r)
      (trace_hwSpectralProj d α r))

private lemma hwMUBVec_spec (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1)) (r : Fin d) :
    star (hwMUBVec d α r) ⬝ᵥ hwMUBVec d α r = 1 ∧
      Matrix.vecMulVec (hwMUBVec d α r) (star (hwMUBVec d α r)) = hwSpectralProj d α r :=
  Classical.choose_spec
    (exists_unit_vecMulVec_of_proj (isHermitian_hwSpectralProj d α r)
      (by simpa using hwSpectralProj_mul_hwSpectralProj d α r r)
      (trace_hwSpectralProj d α r))

/-- Explicit complete system of $d + 1$ mutually unbiased bases on $\mathbb{C}^d$ for prime $d$,
constructed from the spectral projections of the commuting Heisenberg-Weyl / Weyl directions
$(1, 1), \dots, (1, d-1), (1, 0), (0, 1)$ (Section 2 line 181 and Proposition 4.2,
lines 824–861). -/
noncomputable def hwMUBSystem (d : ℕ) [Fact (Nat.Prime d)] : MUBSystem d where
  vec := hwMUBVec d
  orthonormal α r s := by
    by_cases hrs : r = s
    · subst hrs; simpa using (hwMUBVec_spec d α r).1
    · simp only [hrs, ↓reduceIte]
      have htr : (‖star (hwMUBVec d α r) ⬝ᵥ hwMUBVec d α s‖ ^ 2 : ℂ) = 0 := by
        rw [← trace_vecMulVec_mul', (hwMUBVec_spec d α r).2, (hwMUBVec_spec d α s).2,
          hwSpectralProj_mul_hwSpectralProj]; simp [hrs]
      rw [← Complex.ofReal_pow] at htr
      have htrR : ‖star (hwMUBVec d α r) ⬝ᵥ hwMUBVec d α s‖ ^ 2 = 0 := by exact_mod_cast htr
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp htrR)
  unbiased α β hαβ r s := by
    have htr : (‖star (hwMUBVec d α r) ⬝ᵥ hwMUBVec d β s‖ ^ 2 : ℂ) = 1 / (d : ℂ) := by
      rw [← trace_vecMulVec_mul', (hwMUBVec_spec d α r).2, (hwMUBVec_spec d β s).2,
        trace_hwSpectralProj_mul_of_ne d hαβ]
    rw [← Complex.ofReal_pow, show (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) by push_cast; rfl] at htr
    exact Complex.ofReal_injective htr

private lemma hwMUBSystem_proj (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1)) (r : Fin d) :
    (hwMUBSystem d).proj α r = hwSpectralProj d α r := by
  rw [MUBSystem.proj_def]; exact (hwMUBVec_spec d α r).2

private lemma sum_hwSpectralProj_omega_pow (d : ℕ) [NeZero d] (α : Fin (d + 1)) (n : Fin d) :
    ∑ r : Fin d, omega d ^ ((n.val : ℤ) * r.val) • hwSpectralProj d α r =
      hwGenUnitary d α ^ n.val := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [hwSpectralProj, smul_smul, Finset.smul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ m : Fin d,
      (∑ r : Fin d,
          (omega d ^ ((n.val : ℤ) * r.val) *
              (1 / (d : ℂ) * omega d ^ (-(m.val : ℤ) * r.val))) •
            hwGenUnitary d α ^ m.val) =
        ((1 / (d : ℂ)) * ∑ r : Fin d, omega d ^ ((r.val : ℤ) * ((n.val : ℤ) - m.val))) •
          hwGenUnitary d α ^ m.val := fun m ↦ by
    rw [← Finset.sum_smul, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm (omega d ^ ((n.val : ℤ) * r.val)), ← zpow_add₀ (omega_ne_zero d)]
    congr 2; ring
  simp_rw [hterm, sum_omega_zpow]
  rw [Finset.sum_eq_single n]
  · simp [hd]
  · intro m _ hmn
    have hnd : ¬ ((d : ℤ) ∣ (n.val : ℤ) - m.val) :=
      fun hdvd ↦ hmn (fin_eq_of_dvd_int_sub hdvd).symm
    simp [hnd]
  · intro hmem; exact absurd (Finset.mem_univ n) hmem

private lemma hwObservable_eq_sum_hwSpectralProj (d : ℕ) [NeZero d] (χ : ℂ)
    (α : Fin (d + 1)) (n : Fin d) :
    hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
        ((n.val : ℤ) * (hwDirectionPair d α).2) =
      ∑ r : Fin d,
        (((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
          (χ * omega d ^ ((n.val : ℤ) * r.val) +
            star χ * omega d ^ (-(n.val : ℤ) * r.val))) •
          hwSpectralProj d α r := by
  set sgn : ℂ := (-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsgn_star : star sgn = sgn := by simp [sgn]
  have hD : displacementOp d ((n.val : ℤ) * (hwDirectionPair d α).1)
      ((n.val : ℤ) * (hwDirectionPair d α).2) = sgn • hwGenUnitary d α ^ n.val := by
    rw [hwGenUnitary_pow, smul_smul, hsgn_sq, one_smul]
  have hDh : (displacementOp d ((n.val : ℤ) * (hwDirectionPair d α).1)
      ((n.val : ℤ) * (hwDirectionPair d α).2))ᴴ = sgn • (hwGenUnitary d α ^ n.val)ᴴ := by
    rw [hD, Matrix.conjTranspose_smul, hsgn_star]
  have hUn : hwGenUnitary d α ^ n.val =
      ∑ r : Fin d, omega d ^ ((n.val : ℤ) * r.val) • hwSpectralProj d α r :=
    (sum_hwSpectralProj_omega_pow d α n).symm
  have hUnh : (hwGenUnitary d α ^ n.val)ᴴ =
      ∑ r : Fin d, omega d ^ (-(n.val : ℤ) * r.val) • hwSpectralProj d α r := by
    rw [hUn, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (isHermitian_hwSpectralProj d α r).eq,
      Complex.star_def, map_zpow₀, ← Complex.star_def, star_omega, inv_zpow, ← zpow_neg]
    congr 2; ring
  rw [hwObservable_def, hDh, hD, hUnh, hUn, smul_smul, smul_smul, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring

private lemma sum_hwCoeff_orthog (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ)
    (α : Fin (d + 1)) (r s : Fin d) :
    (1 / (d : ℂ)) * ∑ n : Fin d,
        (((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
          (χ * omega d ^ ((n.val : ℤ) * r.val) +
            star χ * omega d ^ (-(n.val : ℤ) * r.val))) *
        (((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
          (χ * omega d ^ ((n.val : ℤ) * s.val) +
            star χ * omega d ^ (-(n.val : ℤ) * s.val))) =
      if r = s then 1 else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hterm : ∀ n : Fin d,
      (((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
        (χ * omega d ^ ((n.val : ℤ) * r.val) +
          star χ * omega d ^ (-(n.val : ℤ) * r.val))) *
      (((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
        (χ * omega d ^ ((n.val : ℤ) * s.val) +
          star χ * omega d ^ (-(n.val : ℤ) * s.val))) =
        χ ^ 2 * omega d ^ ((n.val : ℤ) * ((r.val : ℤ) + s.val)) +
          star χ ^ 2 * omega d ^ ((n.val : ℤ) * (-((r.val : ℤ) + s.val))) +
          (1 / 2 : ℂ) * omega d ^ ((n.val : ℤ) * ((r.val : ℤ) - s.val)) +
          (1 / 2 : ℂ) * omega d ^ ((n.val : ℤ) * ((s.val : ℤ) - r.val)) := fun n ↦ by
    have hsgn :
        ((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
          ((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) =
          1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      _ = (χ * omega d ^ ((n.val : ℤ) * r.val) + star χ * omega d ^ (-(n.val : ℤ) * r.val)) *
            (χ * omega d ^ ((n.val : ℤ) * s.val) + star χ * omega d ^ (-(n.val : ℤ) * s.val)) := by
        linear_combination
          (χ * omega d ^ ((n.val : ℤ) * r.val) + star χ * omega d ^ (-(n.val : ℤ) * r.val)) *
            (χ * omega d ^ ((n.val : ℤ) * s.val) + star χ * omega d ^ (-(n.val : ℤ) * s.val)) *
            hsgn
      _ = (χ * χ) * (omega d ^ ((n.val : ℤ) * r.val) * omega d ^ ((n.val : ℤ) * s.val)) +
            (star χ * star χ) *
              (omega d ^ (-(n.val : ℤ) * r.val) * omega d ^ (-(n.val : ℤ) * s.val)) +
            (χ * star χ) *
              (omega d ^ ((n.val : ℤ) * r.val) * omega d ^ (-(n.val : ℤ) * s.val)) +
            (star χ * χ) *
              (omega d ^ (-(n.val : ℤ) * r.val) * omega d ^ ((n.val : ℤ) * s.val)) := by ring
      _ = _ := by
        rw [← sq, ← sq, hχ.mul_star, hχ.star_mul, ← zpow_add₀ (omega_ne_zero d),
          ← zpow_add₀ (omega_ne_zero d), ← zpow_add₀ (omega_ne_zero d),
          ← zpow_add₀ (omega_ne_zero d)]
        congr 4 <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_omega_zpow, dvd_neg]
  have hsq_cancel :
      χ ^ 2 * (if (d : ℤ) ∣ (r.val : ℤ) + s.val then (d : ℂ) else 0) +
        star χ ^ 2 * (if (d : ℤ) ∣ (r.val : ℤ) + s.val then (d : ℂ) else 0) = 0 := by
    rw [← add_mul, hχ.sq_add_star_sq, zero_mul]
  rw [hsq_cancel, zero_add]
  by_cases hrs : r = s
  · subst hrs; simp only [sub_self, dvd_zero, ↓reduceIte]; field_simp [hd]; ring
  · have hnd1 : ¬ ((d : ℤ) ∣ (r.val : ℤ) - s.val) :=
      fun hdvd ↦ hrs (fin_eq_of_dvd_int_sub hdvd)
    have hnd2 : ¬ ((d : ℤ) ∣ (s.val : ℤ) - r.val) :=
      fun hdvd ↦ hrs (fin_eq_of_dvd_int_sub hdvd).symm
    simp [hrs, hnd1, hnd2]

/-- Equality of each Heisenberg-Weyl pinching map $\Phi_\alpha$ with the projective pinching map of
`hwMUBSystem d` for prime $d$ (proof of Proposition 4.2, lines 850–859). -/
theorem hwPinchingMap_eq_mub_pinchingMap (d : ℕ) [Fact (Nat.Prime d)] {χ : ℂ}
    (hχ : IsHWPhase χ) (α : Fin (d + 1)) :
    hwPinchingMap d χ α = (hwMUBSystem d).pinchingMap α := by
  ext1 X; rw [hwPinchingMap_apply, MUBSystem.pinchingMap_apply]
  set c : Fin d → Fin d → ℂ := fun n r ↦
    ((-1 : ℂ) ^ (n.val * ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs)) *
      (χ * omega d ^ ((n.val : ℤ) * r.val) + star χ * omega d ^ (-(n.val : ℤ) * r.val))
  have hQ : ∀ n : Fin d,
      hwObservable d χ ((n.val : ℤ) * (hwDirectionPair d α).1)
          ((n.val : ℤ) * (hwDirectionPair d α).2) =
        ∑ r : Fin d, c n r • (hwMUBSystem d).proj α r := fun n ↦ by
    simpa [c, hwMUBSystem_proj] using hwObservable_eq_sum_hwSpectralProj d χ α n
  simp_rw [hQ]
  have hexpand : ∀ n : Fin d,
      (∑ r : Fin d, c n r • (hwMUBSystem d).proj α r) * X *
          (∑ s : Fin d, c n s • (hwMUBSystem d).proj α s) =
        ∑ r : Fin d, ∑ s : Fin d,
          (c n r * c n s) • ((hwMUBSystem d).proj α r * X * (hwMUBSystem d).proj α s) := fun n ↦ by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rw [mul_comm (c n s) (c n r)]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  conv_lhs => arg 2; arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.smul_sum]
  have hinner : ∀ s : Fin d,
      (1 / (d : ℂ)) • ∑ n : Fin d,
          (c n r * c n s) • ((hwMUBSystem d).proj α r * X * (hwMUBSystem d).proj α s) =
        ((1 / (d : ℂ)) * ∑ n : Fin d, c n r * c n s) •
          ((hwMUBSystem d).proj α r * X * (hwMUBSystem d).proj α s) := fun s ↦ by
    rw [← Finset.sum_smul, smul_smul]
  have horth : ∀ s : Fin d, (1 / (d : ℂ)) * ∑ n : Fin d, c n r * c n s = if r = s then 1 else 0 :=
    fun s ↦ sum_hwCoeff_orthog d hχ α r s
  simp_rw [hinner, horth]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte, one_smul]
  · intro s _ hsr; simp only [Ne.symm hsr, ↓reduceIte, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ r) hmem

/-- Equality of each Heisenberg-Weyl direction map $\mathbf{U}_\alpha$ with the MUB direction map
$\mathbf{V}_\alpha$ of `hwMUBSystem d` for prime $d$. -/
theorem hwDirectionMap_eq_mub_directionMap (d : ℕ) [Fact (Nat.Prime d)] {χ : ℂ}
    (hχ : IsHWPhase χ) (α : Fin (d + 1)) :
    hwDirectionMap d χ α = (hwMUBSystem d).directionMap α := by
  rw [hwDirectionMap_eq_smul_hwPinchingMap_sub_id d hχ, hwPinchingMap_eq_mub_pinchingMap d hχ,
    MUBSystem.directionMap_def]

/-- **Proposition 4.2** (lines 824–861 of `arXiv:2506.05097v1`): for prime dimension $d$, the
Heisenberg-Weyl generalized Pauli channel (`\label{GP}`) coincides identically with the MUB
generalized Pauli channel (`\label{GPauli}`) constructed from `hwMUBSystem d`. -/
theorem hwGeneralizedPauliChannel_eq_mubGeneralizedPauliChannel (d : ℕ) [Fact (Nat.Prime d)]
    {χ : ℂ} (hχ : IsHWPhase χ) (p₀ : ℝ) (p : Fin (d + 1) → ℝ) :
    hwGeneralizedPauliChannel d χ p₀ p = mubGeneralizedPauliChannel (hwMUBSystem d) p₀ p := by
  rw [hwGeneralizedPauliChannel_def, mubGeneralizedPauliChannel_def]; congr 2
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hwDirectionMap_eq_mub_directionMap d hχ α]

/-! ### Canonical complete MUB bridge and joint eigenbasis equations -/

/-- In prime dimension $d$, the explicit basis family `(hwMUBSystem d).toMUBSet` is a complete
system of $d + 1$ mutually unbiased bases in `EuclideanSpace ℂ (Fin d)` (Section 2, line 181,
and Proposition 4.2). -/
theorem isCompleteMUBSet_hwMUBSystem (d : ℕ) [Fact (Nat.Prime d)] :
    QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin d)) (hwMUBSystem d).toMUBSet :=
  (hwMUBSystem d).isCompleteMUBSet (Fact.out : Nat.Prime d).two_le

private lemma hwSpectralProj_mulVec_hwMUBVec (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1))
    (r s : Fin d) :
    hwSpectralProj d α r *ᵥ (hwMUBSystem d).vec α s =
      if r = s then (hwMUBSystem d).vec α s else 0 := by
  have hv_self : hwSpectralProj d α s *ᵥ (hwMUBSystem d).vec α s = (hwMUBSystem d).vec α s := by
    rw [← (hwMUBVec_spec d α s).2]; ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
    change hwMUBVec d α s i * (star (hwMUBVec d α s) ⬝ᵥ hwMUBVec d α s) = hwMUBVec d α s i
    rw [(hwMUBVec_spec d α s).1, mul_one]
  rw [← hv_self, Matrix.mulVec_mulVec, hwSpectralProj_mul_hwSpectralProj]
  split_ifs with hrs
  · subst hrs; rfl
  · simp

/-- Joint eigenvector equation for the generating Weyl operators $W_{k_\alpha, l_\alpha}$ on
the prime-dimension MUB vectors $|\eta^\alpha_r\rangle$ (Section 2, line 181, and Section 4.1,
lines 836–849). -/
theorem weylOp_mulVec_hwMUBSystem (d : ℕ) [Fact (Nat.Prime d)] (α : Fin (d + 1)) (r : Fin d) :
    weylOp d (hwDirectionPair d α).1 (hwDirectionPair d α).2 *ᵥ (hwMUBSystem d).vec α r =
      (((-1 : ℂ) ^ ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs) *
        Complex.exp (-Real.pi * Complex.I * (hwDirectionPair d α).1 *
          (hwDirectionPair d α).2 / d) * omega d ^ r.val) •
      (hwMUBSystem d).vec α r := by
  set k := (hwDirectionPair d α).1; set l := (hwDirectionPair d α).2; set m := (k * l).natAbs
  have hU_vec : hwGenUnitary d α *ᵥ (hwMUBSystem d).vec α r =
      omega d ^ r.val • (hwMUBSystem d).vec α r := by
    have hproj := hwGenUnitary_pow_mul_hwSpectralProj d α 1 r
    simp only [pow_one, Nat.cast_one, one_mul, zpow_natCast] at hproj
    have hself : hwSpectralProj d α r *ᵥ (hwMUBSystem d).vec α r = (hwMUBSystem d).vec α r := by
      simp [hwSpectralProj_mulVec_hwMUBVec]
    rw [← hself, Matrix.mulVec_mulVec, hproj, Matrix.smul_mulVec, hself]
  have hsgn_sq : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hW_eq : weylOp d k l =
      (((-1 : ℂ) ^ m) * Complex.exp (-Real.pi * Complex.I * k * l / d)) • hwGenUnitary d α := by
    rw [hwGenUnitary, displacementOp_eq_exp_weylOp, smul_smul, smul_smul]
    have h0 : -Real.pi * Complex.I * (k : ℂ) * l / d + Real.pi * Complex.I * k * l / d = 0 := by
      ring
    have hcoeff :
        (((-1 : ℂ) ^ m) * Complex.exp (-Real.pi * Complex.I * k * l / d)) *
          (-1 : ℂ) ^ m * Complex.exp (Real.pi * Complex.I * k * l / d) = 1 := by
      rw [mul_right_comm _ _ ((-1 : ℂ) ^ m), mul_assoc _ _ (Complex.exp _), hsgn_sq,
        ← Complex.exp_add, h0, Complex.exp_zero, mul_one]
    rw [hcoeff, one_smul]
  rw [hW_eq, Matrix.smul_mulVec, hU_vec, smul_smul]

/-- Exact eigenvalue equation for the generating Heisenberg-Weyl observables
$Q_{k_\alpha, l_\alpha}$ on the prime-dimension MUB vectors $|\eta^\alpha_r\rangle$
(Section 4.1, line 864):
$Q_{k_\alpha, l_\alpha} |\eta^\alpha_r\rangle = (-1)^{k_\alpha l_\alpha}
(\chi \omega_d^r + \overline{\chi} \omega_d^{-r}) |\eta^\alpha_r\rangle$. -/
theorem hwObservable_mulVec_hwMUBSystem (d : ℕ) [Fact (Nat.Prime d)] (χ : ℂ)
    (α : Fin (d + 1)) (r : Fin d) :
    hwObservable d χ (hwDirectionPair d α).1 (hwDirectionPair d α).2 *ᵥ (hwMUBSystem d).vec α r =
      (((-1 : ℂ) ^ ((hwDirectionPair d α).1 * (hwDirectionPair d α).2).natAbs) *
        (χ * omega d ^ (r.val : ℤ) + star χ * omega d ^ (-(r.val : ℤ)))) •
      (hwMUBSystem d).vec α r := by
  let oneFin : Fin d := ⟨1, (Fact.out : Nat.Prime d).one_lt⟩
  have hQ := hwObservable_eq_sum_hwSpectralProj d χ α oneFin
  simp only [oneFin, Nat.cast_one, one_mul, neg_one_mul] at hQ
  rw [hQ, Matrix.sum_mulVec, Finset.sum_eq_single r]
  · simp [Matrix.smul_mulVec, hwSpectralProj_mulVec_hwMUBVec]
  · intro s _ hsr
    rw [Matrix.smul_mulVec, hwSpectralProj_mulVec_hwMUBVec,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsr), smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ r) hmem

end Papers.arxiv_2506_05097
