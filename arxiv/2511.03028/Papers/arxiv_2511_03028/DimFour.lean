module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.DimThree

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of `4 × 2` Standardized Abelian Cayley Graphs (`arXiv:2511.03028`)

Formalizes the `4 × 2` chromatic-number results under standard Lean axioms: every loopless
`4 × 2` matrix without zero rows and with a `3`-divisible row satisfies `χ ≤ 3`, and every
non-bipartite loopless `4 × 2` matrix without zero rows satisfies `χ = 4` iff equivalent to
`[[1, a], [1, b], [1, c], [0, 1]]` with `3 ∣ a + b + c`, and `χ = 3` otherwise.

## Main declarations

- `Papers.«arxiv-2511.03028».four_by_two_three_div_row`, `IsExceptional4x2Form`,
  `isExceptional4x2Form_iff`, `four_by_two_chromaticNumber_eq_four_iff`,
  `four_by_two_chromaticNumber_eq_three_of_not_exceptional`, `four_by_two_chromaticNumber`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Lemma 2.9 (`lem:4-by-2-three-div-row`) and Theorem 2.10
  (`thm:four-by-two`) in Section 2.4.
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Private Algebraic, Matrix, and Homomorphism Helpers -/

private def signedPermOf4 (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if j = σ i then ε i else 0

private lemma isSignedPermMatrix_signedPermOf4 (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : IsSignedPermMatrix (signedPermOf4 σ ε) :=
  (isSignedPermMatrix_iff _).mpr ⟨σ, ε, hε, fun _ _ => rfl⟩

private lemma signedPermOf4_mul_apply (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ)
    (M : Matrix (Fin 4) (Fin 2) ℤ) (i : Fin 4) (j : Fin 2) :
    (signedPermOf4 σ ε * M) i j = ε i * M (σ i) j := by
  simp [signedPermOf4, Matrix.mul_apply]

private lemma isSignedPermMatrix_mul {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℤ}
    (hP : IsSignedPermMatrix P) (hQ : IsSignedPermMatrix Q) : IsSignedPermMatrix (P * Q) := by
  rw [isSignedPermMatrix_iff] at hP hQ ⊢
  rcases hP with ⟨σ, ε, hε, hP⟩; rcases hQ with ⟨τ, δ, hδ, hQ⟩
  refine ⟨σ.trans τ, fun i => ε i * δ (σ i), fun i => ?_, fun i j => ?_⟩
  · rcases hε i with h1 | h1 <;> rcases hδ (σ i) with h2 | h2 <;> simp [h1, h2]
  · simp only [Matrix.mul_apply, hP, hQ, Equiv.trans_apply]
    rw [Finset.sum_eq_single (σ i) (fun _ _ hk => by simp [hk]) (by simp)]
    by_cases h : j = τ (σ i) <;> simp [h]

private lemma isUnimodular_mul {r : ℕ} {U V : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsUnimodular U) (hV : IsUnimodular V) : IsUnimodular (U * V) := by
  rw [isUnimodular_iff] at hU hV ⊢; rw [Matrix.det_mul]
  rcases hU with h1 | h1 <;> rcases hV with h2 | h2 <;> simp [h1, h2]

private lemma signedPerm_preserves {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} (hP : IsSignedPermMatrix P)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3) :
    ¬ HasZeroRow (P * M) ∧ ¬ SACGLoop (P * M) ∧ ¬ SACGChromaticNumber (P * M) ≤ 3 :=
  let hiso := sacgIso_signedPerm_mul hP M
  ⟨(hasZeroRow_signedPerm_mul_iff hP M).not.mpr hnz, (sacgLoop_iff_of_iso hiso).not.mp hnl,
    by rwa [← sacgChromaticNumber_eq_of_iso hiso]⟩

private lemma unimodular_preserves {M : Matrix (Fin 4) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3) :
    ¬ HasZeroRow (M * U) ∧ ¬ SACGLoop (M * U) ∧ ¬ SACGChromaticNumber (M * U) ≤ 3 :=
  let hiso := sacgIso_mul_unimodular M hU
  ⟨(hasZeroRow_mul_unimodular_iff M hU).not.mpr hnz, (sacgLoop_iff_of_iso hiso).not.mp hnl,
    by rwa [← sacgChromaticNumber_eq_of_iso hiso]⟩

private lemma dvd_three_add_or_sub {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    (3 : ℤ) ∣ a + b ∨ (3 : ℤ) ∣ a - b := by
  rw [Int.dvd_iff_emod_eq_zero] at ha hb ⊢; rw [Int.dvd_iff_emod_eq_zero]
  rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with h1 | h1 <;>
    rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h2 | h2 <;> [right; left; left; right] <;>
    omega

private lemma not_one_of_dvd_three_comb {a b x y : ℤ} (ha : (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b)
    (h : x * a + y * b = 1) : False := by
  have : (3 : ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
  omega

private lemma gcd_one_of_linear_comb {a b c d : ℤ} (h : a * c + b * d = 1) : Int.gcd a b = 1 :=
  Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (by
    rw [Nat.cast_one, ← h]; exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) c)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) d)))

private lemma exists_prim_factor {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ w0 w1 : ℤ, a = (Int.gcd a b : ℤ) * w0 ∧ b = (Int.gcd a b : ℤ) * w1 ∧
      Int.gcd w0 w1 = 1 := by
  set g : ℤ := (Int.gcd a b : ℤ)
  have hg_ne : g ≠ 0 := fun hg =>
    have hz := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg)
    h.elim (· hz.1) (· hz.2)
  rcases Int.gcd_dvd_left a b with ⟨w0, hw0⟩; rcases Int.gcd_dvd_right a b with ⟨w1, hw1⟩
  have hbez := Int.gcd_eq_gcd_ab a b
  have h1 : w0 * Int.gcdA a b + w1 * Int.gcdB a b = 1 :=
    mul_left_cancel₀ hg_ne (by linear_combination -hbez - Int.gcdA a b * hw0 - Int.gcdB a b * hw1)
  exact ⟨w0, w1, hw0, hw1, gcd_one_of_linear_comb h1⟩

private lemma dvd_of_dvd_mul_of_gcd_one_4 {a b c : ℤ} (hg : Int.gcd a b = 1) (h : a ∣ b * c) :
    a ∣ c := by
  have hbez : (1 : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := by
    have := Int.gcd_eq_gcd_ab a b; rwa [hg, Nat.cast_one] at this
  rcases h with ⟨k, hk⟩
  exact ⟨Int.gcdA a b * c + k * Int.gcdB a b, by linear_combination c * hbez + Int.gcdB a b * hk⟩

private lemma primitive_collinear_eq_pm {a b c d : ℤ}
    (h1 : Int.gcd a b = 1) (h2 : Int.gcd c d = 1) (hcr : a * d = b * c) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ c = δ * a ∧ d = δ * b := by
  have hda : a ∣ c := dvd_of_dvd_mul_of_gcd_one_4 h1 ⟨d, by linarith⟩
  by_cases ha : a = 0
  · subst ha
    have hb1 : b = 1 ∨ b = -1 := Int.natAbs_eq_iff.mp (by simpa using h1)
    have hc0 : c = 0 := by rcases hda with ⟨k, hk⟩; simp [hk]
    have hd1 : d = 1 ∨ d = -1 := Int.natAbs_eq_iff.mp (by simpa [hc0] using h2)
    exact ⟨b * d, by rcases hb1 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> simp,
      by simp [hc0], by rcases hb1 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> norm_num⟩
  · rcases hda with ⟨δ, hδ⟩
    have hdb' : d = δ * b := mul_left_cancel₀ ha (by linear_combination hcr + b * hδ)
    have hδ_dvd : δ.natAbs ∣ 1 := by
      rw [← h2]; exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨a, by rw [hδ]; ring⟩)
        (Int.natAbs_dvd_natAbs.mpr ⟨b, by rw [hdb']⟩)
    exact ⟨δ, Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one hδ_dvd), by rw [hδ]; ring, hdb'⟩

private lemma exists_unimodular_reduce_row (a b : ℤ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnimodular U ∧
      a * U 0 0 + b * U 1 0 = (Int.gcd a b : ℤ) ∧ a * U 0 1 + b * U 1 1 = 0 := by
  by_cases h0 : a = 0 ∧ b = 0
  · exact ⟨1, (isUnimodular_iff _).mpr (Or.inl Matrix.det_one),
      by simp [h0.1, h0.2], by simp [h0.1, h0.2]⟩
  · rcases exists_prim_factor (show a ≠ 0 ∨ b ≠ 0 by tauto) with ⟨a', b', ha', hb', _⟩
    set g : ℤ := (Int.gcd a b : ℤ)
    have hg_ne : g ≠ 0 := fun hg => h0 (Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg))
    have hbez : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hdet1 : a' * Int.gcdA a b + b' * Int.gcdB a b = 1 :=
      mul_left_cancel₀ hg_ne (by linear_combination -hbez - Int.gcdA a b * ha' - Int.gcdB a b * hb')
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![Int.gcdA a b, -b'; Int.gcdB a b, a']
    exact ⟨U, (isUnimodular_iff U).mpr (Or.inl (by simp [U, Matrix.det_fin_two]; linarith)),
      by simpa [U] using hbez.symm, by simp [U]; linear_combination -b' * ha' + a' * hb'⟩

private def cross2 (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

private lemma cross_sq_eq_gcd_sq {u r v : Fin 2 → ℤ}
    (hu : v 0 * u 0 + v 1 * u 1 = 0) (hr : v 0 * r 0 + v 1 * r 1 = 1) :
    (cross2 u r) ^ 2 = ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) ^ 2 := by
  by_cases hz : u 0 = 0 ∧ u 1 = 0
  · simp [cross2, hz.1, hz.2]
  · set g : ℤ := (Int.gcd (u 0) (u 1) : ℤ)
    have hg_ne : g ≠ 0 := fun hg => hz (Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg))
    rcases exists_prim_factor (show u 0 ≠ 0 ∨ u 1 ≠ 0 by tauto) with ⟨w0, w1, hw0, hw1, hgw⟩
    have hvw : v 0 * w0 + v 1 * w1 = 0 :=
      mul_left_cancel₀ hg_ne (by linear_combination hu - v 0 * hw0 - v 1 * hw1)
    rcases primitive_collinear_eq_pm (by rw [Int.gcd_comm, Int.gcd_neg]; exact hgw)
        (gcd_one_of_linear_comb hr) (by linarith) with ⟨δ, hδ, hv0, hv1⟩
    have h1 : δ * (w0 * r 1 - w1 * r 0) = 1 := by linear_combination hr - r 0 * hv0 - r 1 * hv1
    have hcr : δ * cross2 u r = g := by
      dsimp only [cross2]; linear_combination g * h1 + δ * r 1 * hw0 - δ * r 0 * hw1
    have hδsq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
    change (cross2 u r) ^ 2 = g ^ 2
    linear_combination -(cross2 u r) ^ 2 * hδsq + (δ * cross2 u r + g) * hcr

private lemma sacgLoop_of_hom_3x2_three_div {M : Matrix (Fin 4) (Fin 2) ℤ}
    {N : Matrix (Fin 3) (Fin 2) ℤ} (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hhom : SACGHom M N) (hnzN : ¬ HasZeroRow N) (h3N : RowDivBy N 3) : SACGLoop N :=
  not_not.mp fun hnlN => hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhom)
    (three_by_two_three_div_row N hnzN hnlN h3N))

private lemma sacgLoop_of_hom_2x2_three_div {M : Matrix (Fin 4) (Fin 2) ℤ}
    {R : Matrix (Fin 2) (Fin 2) ℤ} (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hhom : SACGHom M R) (h3R : RowDivBy R 3) : SACGLoop R :=
  not_not.mp fun hnlR => hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhom)
    (sacgChromaticNumber_twoByTwo_le_three_of_rowDivBy_three R hnlR h3R))

private lemma sacgChromaticNumber_ge_four_of_not_colorable_three_4x2 {M : Matrix (Fin 4) (Fin 2) ℤ}
    (hn3 : ¬ CayleyColorable (SACGGroup M) (sacgGenSet M) 3) : 4 ≤ SACGChromaticNumber M := by
  rw [sacgChromaticNumber_def, cayleyChromaticNumber_def]
  refine le_iInf₂ fun n hn => by
    have hge4 : 4 ≤ n := by_contra fun hlt => by
      rcases (cayleyColorable_iff).mp hn with ⟨c, hc⟩
      exact hn3 ((cayleyColorable_iff).mpr ⟨fun x => ⟨(c x).val, by omega⟩, fun u v huv heq =>
        hc u v huv (Fin.ext (by simpa using congrArg Fin.val heq))⟩)
    exact_mod_cast hge4

private lemma sacgChromaticNumber_le_three_of_zmod3_hom (M : Matrix (Fin 4) (Fin 2) ℤ)
    (c : Fin 4 → ZMod 3) (hc : ∀ i, c i ≠ 0)
    (hcol0 : ∑ i : Fin 4, c i * (M i 0 : ZMod 3) = 0)
    (hcol1 : ∑ i : Fin 4, c i * (M i 1 : ZMod 3) = 0) : SACGChromaticNumber M ≤ 3 := by
  let φ : (Fin 4 → ℤ) →+ ZMod 3 :=
    { toFun := fun v => ∑ i : Fin 4, c i * (v i : ZMod 3)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib] }
  have hker : ∀ v ∈ colSpan M, φ v = 0 := fun v hv =>
    ((colSpan_def M ▸ AddSubgroup.closure_le (K := φ.ker)).mpr (by
      rintro _ ⟨j, rfl⟩; fin_cases j <;> [exact hcol0; exact hcol1])) hv
  let ψ : SACGGroup M →+ ZMod 3 := QuotientAddGroup.lift (colSpan M) φ hker
  have hψ_mk : ∀ v, ψ (sacgMk M v) = φ v := fun _ => by rw [sacgMk_def]; rfl
  have hφ_single : ∀ i, φ (Pi.single i 1) = c i := fun i => by
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single i (fun _ _ hki => by simp [hki]) (by simp)]; simp
  change SACGChromaticNumber M ≤ ((3 : ℕ) : ℕ∞)
  rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
  refine ⟨fun x => ⟨(ψ x).val, ZMod.val_lt (ψ x)⟩, fun u v huv heq => ?_⟩
  have hsub0 : ψ (v - u) = 0 := by
    rw [map_sub, show ψ u = ψ v from ZMod.val_injective 3 (by simpa using congrArg Fin.val heq),
      sub_self]
  rcases (sacgGenSet_mem_iff M _).mp huv with ⟨i, h | h⟩
  · rw [h, hψ_mk, hφ_single] at hsub0; exact hc i hsub0
  · rw [h, map_neg, hψ_mk, hφ_single] at hsub0; exact hc i (neg_eq_zero.mp hsub0)

/-! ### Part 1: Lemma 2.9 (`four_by_two_three_div_row`) -/

private lemma four_by_two_three_div_row_of_row3 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M)
    (h30 : (3 : ℤ) ∣ M 3 0) (h31 : (3 : ℤ) ∣ M 3 1) : SACGChromaticNumber M ≤ 3 := by
  by_contra hgt3
  have hloop_merge : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      SACGLoop !![M 0 0 + ε * M 1 0, M 0 1 + ε * M 1 1; M 2 0, M 2 1; M 3 0, M 3 1] := by
    intro ε hε
    let N : Matrix (Fin 3) (Fin 2) ℤ :=
      !![M 0 0 + ε * M 1 0, M 0 1 + ε * M 1 1; M 2 0, M 2 1; M 3 0, M 3 1]
    have hhom : SACGHom M N := sacgHom_of_signedRowMerge M N ![0, 0, 1, 2] ![1, ε, 1, 1]
      (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε)
      (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, N])
    have h3N : RowDivBy N 3 := (rowDivBy_iff N 3).mpr ⟨2, fun j => by fin_cases j <;> simpa [N]⟩
    by_cases hnzN : HasZeroRow N
    · rcases (hasZeroRow_iff N).mp hnzN with ⟨i₀, hi₀⟩
      have hi₀0 : i₀ = 0 := by
        fin_cases i₀
        · rfl
        · exact (hnz ((hasZeroRow_iff M).mpr ⟨2, Fin.forall_fin_two.mpr
            ⟨by simpa [N] using hi₀ 0, by simpa [N] using hi₀ 1⟩⟩)).elim
        · exact (hnz ((hasZeroRow_iff M).mpr ⟨3, Fin.forall_fin_two.mpr
            ⟨by simpa [N] using hi₀ 0, by simpa [N] using hi₀ 1⟩⟩)).elim
      subst hi₀0
      let K : Matrix (Fin 2) (Fin 2) ℤ := !![M 2 0, M 2 1; M 3 0, M 3 1]
      have hdel := sacgChromaticNumber_deleteZeroRow N K 0 hi₀
        (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      have hlK : SACGLoop K := not_not.mp fun hnlK =>
        hgt3 (le_trans (sacgChromaticNumber_le_of_hom hhom)
          (hdel ▸ sacgChromaticNumber_twoByTwo_le_three_of_rowDivBy_three K hnlK
            ((rowDivBy_iff K 3).mpr ⟨1, fun j => by fin_cases j <;> simpa [K]⟩)))
      rcases (sacgLoop_iff_exists_coeff K).mp hlK with ⟨k, c, hc⟩
      refine (sacgLoop_iff_exists_coeff N).mpr ⟨k.succ, c, fun i => ?_⟩; fin_cases i
      · simp only [Fin.sum_univ_two, Fin.zero_eta, hi₀ 0, hi₀ 1, mul_zero, add_zero]
        exact (ite_eq_right_iff.mpr fun h => absurd h.symm (Fin.succ_ne_zero k)).symm
      · have h0 := hc 0; fin_cases k <;> simpa [Fin.sum_univ_two, N, K] using h0
      · have h1 := hc 1; fin_cases k <;> simpa [Fin.sum_univ_two, N, K] using h1
    · exact sacgLoop_of_hom_3x2_three_div hgt3 hhom hnzN h3N
  rcases (sacgLoop_iff_exists_coeff _).mp (hloop_merge 1 (Or.inl rfl)) with ⟨ap, vp, hvp⟩
  rcases (sacgLoop_iff_exists_coeff _).mp (hloop_merge (-1) (Or.inr rfl)) with ⟨am, vm, hvm⟩
  have hap_ne2 : ap ≠ 2 := fun h =>
    not_one_of_dvd_three_comb h30 h31 (by simpa [Fin.sum_univ_two, h] using hvp 2)
  have ham_ne2 : am ≠ 2 := fun h =>
    not_one_of_dvd_three_comb h30 h31 (by simpa [Fin.sum_univ_two, h] using hvm 2)
  have hvp3 : vp 0 * M 3 0 + vp 1 * M 3 1 = 0 := by
    simpa [Fin.sum_univ_two, hap_ne2.symm] using hvp 2
  have hvm3 : vm 0 * M 3 0 + vm 1 * M 3 1 = 0 := by
    simpa [Fin.sum_univ_two, ham_ne2.symm] using hvm 2
  have hr3_ne : M 3 0 ≠ 0 ∨ M 3 1 ≠ 0 := by_contra fun h => by
    push Not at h; exact hnz ((hasZeroRow_iff M).mpr ⟨3, Fin.forall_fin_two.mpr ⟨h.1, h.2⟩⟩)
  have hcr : vp 0 * vm 1 = vp 1 * vm 0 := hr3_ne.elim
    (fun h0 => mul_left_cancel₀ h0 (by linear_combination vm 1 * hvp3 - vp 1 * hvm3))
    (fun h1 => mul_left_cancel₀ h1 (by linear_combination vp 0 * hvm3 - vm 0 * hvp3))
  rcases primitive_collinear_eq_pm
      (gcd_one_of_linear_comb (by simpa [Fin.sum_univ_two] using hvp ap))
      (gcd_one_of_linear_comb (by simpa [Fin.sum_univ_two] using hvm am)) hcr with
    ⟨δ, hδ, hvm0, hvm1⟩
  set x0 : ℤ := vp 0 * M 0 0 + vp 1 * M 0 1
  set x1 : ℤ := vp 0 * M 1 0 + vp 1 * M 1 1
  set x2 : ℤ := vp 0 * M 2 0 + vp 1 * M 2 1
  have hp0 : x0 + x1 = if (0 : Fin 3) = ap then 1 else 0 := by
    have h := hvp 0; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul] at h
    dsimp [x0, x1]; linarith
  have hp1 : x2 = if (1 : Fin 3) = ap then 1 else 0 := by simpa [Fin.sum_univ_two, x2] using hvp 1
  have hm0 : δ * (x0 - x1) = if (0 : Fin 3) = am then 1 else 0 := by
    have h := hvm 0; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one] at h
    rw [hvm0, hvm1] at h; dsimp [x0, x1]; linarith
  have hm1 : δ * x2 = if (1 : Fin 3) = am then 1 else 0 := by
    have h := hvm 1; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one] at h
    rw [hvm0, hvm1] at h; dsimp [x2]; linarith
  apply hnl; rw [sacgLoop_iff_exists_coeff]
  fin_cases ap <;> fin_cases am <;> try first | exact absurd rfl hap_ne2 | exact absurd rfl ham_ne2
  · simp at hp0 hp1 hm0 hm1; rcases hδ with rfl | rfl
    · refine ⟨0, vp, fun k => ?_⟩
      fin_cases k <;> simp only [Fin.sum_univ_two, Fin.isValue] <;>
        [change x0 = 1; change x1 = 0; change x2 = 0; exact hvp3] <;> omega
    · refine ⟨1, vp, fun k => ?_⟩
      fin_cases k <;> simp only [Fin.sum_univ_two, Fin.isValue] <;>
        [change x0 = 0; change x1 = 1; change x2 = 0; exact hvp3] <;> omega
  · simp at hp0 hp1 hm0 hm1; rcases hδ with rfl | rfl <;> omega
  · simp at hp0 hp1 hm0 hm1; rcases hδ with rfl | rfl <;> omega
  · simp at hp0 hp1 hm0 hm1; refine ⟨2, vp, fun k => ?_⟩
    fin_cases k <;> simp only [Fin.sum_univ_two, Fin.isValue] <;>
      [change x0 = 0; change x1 = 0; change x2 = 1; exact hvp3] <;>
      (rcases hδ with rfl | rfl <;> omega)

/-- Every loopless `4 × 2` integer Heuberger matrix without zero rows that has a row divisible by
`3` has SACG chromatic number at most `3`. -/
theorem four_by_two_three_div_row (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (h3 : RowDivBy M 3) :
    SACGChromaticNumber M ≤ 3 := by
  rcases (rowDivBy_iff M 3).mp h3 with ⟨i₀, hi₀⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap i₀ 3
  let M' : Matrix (Fin 4) (Fin 2) ℤ := M.submatrix σ id
  have hiso : SACGIso M M' := sacgIso_permRows M σ
  rw [sacgChromaticNumber_eq_of_iso hiso]
  exact four_by_two_three_div_row_of_row3 M'
    (fun h => let ⟨i, hi⟩ := (hasZeroRow_iff M').mp h; hnz ((hasZeroRow_iff M).mpr ⟨σ i, hi⟩))
    ((sacgLoop_iff_of_iso hiso).not.mp hnl)
    (by simpa [M', σ] using hi₀ 0) (by simpa [M', σ] using hi₀ 1)

/-! ### Part 2: Canonical Exceptional `4 × 2` Form and Equivalence Invariance -/

/-- A `4 × 2` integer matrix is in exceptional `4 × 2` form if signed row permutations and
unimodular column operations bring it to `[[1, a], [1, b], [1, c], [0, 1]]` with
`3 ∣ a + b + c`. -/
def IsExceptional4x2Form (M : Matrix (Fin 4) (Fin 2) ℤ) : Prop :=
  ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℤ),
    IsSignedPermMatrix P ∧ IsUnimodular U ∧ (3 : ℤ) ∣ a + b + c ∧
    P * M * U = !![1, a; 1, b; 1, c; 0, 1]

/-- Unfolding characterization of `IsExceptional4x2Form`. -/
@[simp]
theorem isExceptional4x2Form_iff (M : Matrix (Fin 4) (Fin 2) ℤ) :
    IsExceptional4x2Form M ↔
      ∃ (P : Matrix (Fin 4) (Fin 4) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℤ),
        IsSignedPermMatrix P ∧ IsUnimodular U ∧ (3 : ℤ) ∣ a + b + c ∧
        P * M * U = !![1, a; 1, b; 1, c; 0, 1] := by rfl

private lemma isExceptional4x2Form_of_signedPerm_mul_unimodular {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} {U : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsSignedPermMatrix P) (hU : IsUnimodular U) (h : IsExceptional4x2Form (P * M * U)) :
    IsExceptional4x2Form M := by
  rcases (isExceptional4x2Form_iff _).mp h with ⟨P', U', a, b, c, hP', hU', h3, heq⟩
  exact (isExceptional4x2Form_iff M).mpr ⟨P' * P, U * U', a, b, c, isSignedPermMatrix_mul hP' hP,
    isUnimodular_mul hU hU', h3, by simpa [Matrix.mul_assoc] using heq⟩

private lemma isExceptional4x2Form_of_signedPerm_mul {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} (hP : IsSignedPermMatrix P)
    (h : IsExceptional4x2Form (P * M)) : IsExceptional4x2Form M :=
  isExceptional4x2Form_of_signedPerm_mul_unimodular hP
    ((isUnimodular_iff _).mpr (Or.inl Matrix.det_one)) (by simpa using h)

private lemma isExceptional4x2Form_of_mul_unimodular {M : Matrix (Fin 4) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (h : IsExceptional4x2Form (M * U)) : IsExceptional4x2Form M :=
  isExceptional4x2Form_of_signedPerm_mul_unimodular
    ((isSignedPermMatrix_iff (1 : Matrix (Fin 4) (Fin 4) ℤ)).mpr
      ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i j => by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]⟩) hU (by simpa using h)

/-! ### Part 3: Direction 1 (`IsExceptional4x2Form M → SACGChromaticNumber M = 4`) -/

private lemma three_ones_loop_cases {x b c : ℤ} (hl : SACGLoop !![1, x; 1, b; 1, c]) :
    (b = c ∧ (x - b = 1 ∨ x - b = -1)) ∨ (x = c ∧ (b - c = 1 ∨ b - c = -1)) ∨
      (x = b ∧ (c - b = 1 ∨ c - b = -1)) := by
  rcases (sacgLoop_iff_exists_coeff _).mp hl with ⟨k, v, hv⟩; fin_cases k
  · have h0 : v 0 + v 1 * x = 1 := by simpa [Fin.sum_univ_two] using hv 0
    have h1 : v 0 + v 1 * b = 0 := by simpa [Fin.sum_univ_two] using hv 1
    have h2 : v 0 + v 1 * c = 0 := by simpa [Fin.sum_univ_two] using hv 2
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show v 1 * (x - b) = 1 by linarith) with
      ⟨hv1, _⟩ | ⟨hv1, _⟩ <;> exact Or.inl ⟨by rw [hv1] at h1 h2; linarith, by omega⟩
  · have h0 : v 0 + v 1 * x = 0 := by simpa [Fin.sum_univ_two] using hv 0
    have h1 : v 0 + v 1 * b = 1 := by simpa [Fin.sum_univ_two] using hv 1
    have h2 : v 0 + v 1 * c = 0 := by simpa [Fin.sum_univ_two] using hv 2
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show v 1 * (b - c) = 1 by linarith) with
      ⟨hv1, _⟩ | ⟨hv1, _⟩ <;> exact Or.inr (Or.inl ⟨by rw [hv1] at h0 h2; linarith, by omega⟩)
  · have h0 : v 0 + v 1 * x = 0 := by simpa [Fin.sum_univ_two] using hv 0
    have h1 : v 0 + v 1 * b = 0 := by simpa [Fin.sum_univ_two] using hv 1
    have h2 : v 0 + v 1 * c = 1 := by simpa [Fin.sum_univ_two] using hv 2
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show v 1 * (c - b) = 1 by linarith) with
      ⟨hv1, _⟩ | ⟨hv1, _⟩ <;> exact Or.inr (Or.inr ⟨by rw [hv1] at h0 h1; linarith, by omega⟩)

private lemma isExceptional4x2Form_chromaticNumber_eq_four {M : Matrix (Fin 4) (Fin 2) ℤ}
    (hnl : ¬ SACGLoop M) (hex : IsExceptional4x2Form M) : SACGChromaticNumber M = 4 := by
  rcases (isExceptional4x2Form_iff M).mp hex with ⟨P, U, a, b, c, hP, hU, h3, heq⟩
  let M₀ : Matrix (Fin 4) (Fin 2) ℤ := !![1, a; 1, b; 1, c; 0, 1]
  have hiso : SACGIso M M₀ := (show P * M * U = M₀ from heq) ▸
    sacgIso_signedPerm_mul_unimodular hP hU M
  rw [sacgChromaticNumber_eq_of_iso hiso]
  have hnl₀ : ¬ SACGLoop M₀ := (sacgLoop_iff_of_iso hiso).not.mp hnl
  refine le_antisymm ?_ (sacgChromaticNumber_ge_four_of_not_colorable_three_4x2
    (exceptional4x2_not_colorable_three M₀ a b c rfl rfl rfl rfl rfl rfl rfl rfl h3))
  let Np : Matrix (Fin 3) (Fin 2) ℤ := !![1, a + 1; 1, b; 1, c]
  let Nm : Matrix (Fin 3) (Fin 2) ℤ := !![1, a - 1; 1, b; 1, c]
  have hhom_p : SACGHom M₀ Np := sacgHom_of_signedRowMerge M₀ Np ![0, 1, 2, 0] (fun _ => 1)
    (fun _ => Or.inl rfl) (fun k j => by fin_cases k <;> fin_cases j <;>
      simp [Fin.sum_univ_four, M₀, Np])
  have hhom_m : SACGHom M₀ Nm := sacgHom_of_signedRowMerge M₀ Nm ![0, 1, 2, 0] ![1, 1, 1, -1]
    (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, M₀, Nm]; ring)
  have hnz_p : ¬ HasZeroRow Np := fun h => by
    rcases (hasZeroRow_iff Np).mp h with ⟨i, hi⟩; have h0 := hi 0; fin_cases i <;> simp [Np] at h0
  have hnz_m : ¬ HasZeroRow Nm := fun h => by
    rcases (hasZeroRow_iff Nm).mp h with ⟨i, hi⟩; have h0 := hi 0; fin_cases i <;> simp [Nm] at h0
  by_cases hlp : SACGLoop Np
  · by_cases hlm : SACGLoop Nm
    · exfalso
      have habc : ¬ (a = b ∧ b = c) := fun ⟨hab, hbc⟩ => hnl₀ ((sacgLoop_iff_exists_coeff M₀).mpr
        ⟨3, ![-a, 1], fun k => by fin_cases k <;> simp [Fin.sum_univ_two, M₀, hab, hbc]⟩)
      rcases three_ones_loop_cases hlp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases three_ones_loop_cases hlm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · exact le_trans (sacgChromaticNumber_le_of_hom hhom_m)
        (sacgChromaticNumber_threeByTwo_le_four Nm hnz_m hlm)
  · exact le_trans (sacgChromaticNumber_le_of_hom hhom_p)
      (sacgChromaticNumber_threeByTwo_le_four Np hnz_p hlp)

/-! ### Part 4: Direction 2 — Step 1 (Duplicate Row Up to Sign) -/

private lemma exceptional_of_dup_row_top (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hdup0 : M 0 0 = M 1 0) (hdup1 : M 0 1 = M 1 1) : IsExceptional4x2Form M := by
  rcases exists_unimodular_reduce_row (M 0 0) (M 0 1) with ⟨U₀, hU₀, hgcd, hzero⟩
  let M₁ : Matrix (Fin 4) (Fin 2) ℤ := M * U₀
  rcases unimodular_preserves hU₀ hnz hnl hgt3 with ⟨hnz₁, hnl₁, hgt3₁⟩
  have hndiv3₁ : ¬ RowDivBy M₁ 3 := fun h3 => hgt3₁ (four_by_two_three_div_row M₁ hnz₁ hnl₁ h3)
  set g : ℤ := (Int.gcd (M 0 0) (M 0 1) : ℤ)
  have hg_pos : 0 < g := by
    have : Int.gcd (M 0 0) (M 0 1) ≠ 0 := fun hz =>
      have h := Int.gcd_eq_zero_iff.mp hz
      hnz ((hasZeroRow_iff M).mpr ⟨0, Fin.forall_fin_two.mpr ⟨h.1, h.2⟩⟩)
    omega
  have hM₁01 : M₁ 0 0 = g ∧ M₁ 0 1 = 0 ∧ M₁ 1 0 = g ∧ M₁ 1 1 = 0 := by
    simp [M₁, Matrix.mul_apply, Fin.sum_univ_two, ← hdup0, ← hdup1, hgcd, hzero]
  have hnd3_g : ¬ (3 : ℤ) ∣ g := fun hd => hndiv3₁ ((rowDivBy_iff M₁ 3).mpr
    ⟨0, fun j => by fin_cases j <;> [simpa [hM₁01.1]; simp [hM₁01.2.1]]⟩)
  apply isExceptional4x2Form_of_mul_unimodular hU₀
  by_cases hdiv_y : (3 : ℤ) ∣ M₁ 2 1 ∨ (3 : ℤ) ∣ M₁ 3 1
  · let σ₁ : Equiv.Perm (Fin 4) := if (3 : ℤ) ∣ M₁ 2 1 then Equiv.refl _ else Equiv.swap 2 3
    have hσ01 : σ₁ 0 = 0 ∧ σ₁ 1 = 1 := by dsimp only [σ₁]; split_ifs <;> decide
    let P₁ := signedPermOf4 σ₁ (fun _ => 1)
    have hP₁ : IsSignedPermMatrix P₁ := isSignedPermMatrix_signedPermOf4 σ₁ _ (fun _ => Or.inl rfl)
    let M₂ := P₁ * M₁
    rcases signedPerm_preserves hP₁ hnz₁ hnl₁ hgt3₁ with ⟨hnz₂, hnl₂, hgt3₂⟩
    have hndiv3₂ : ¬ RowDivBy M₂ 3 := fun h3 => hgt3₂ (four_by_two_three_div_row M₂ hnz₂ hnl₂ h3)
    apply isExceptional4x2Form_of_signedPerm_mul hP₁
    have hM₂01 : M₂ 0 0 = g ∧ M₂ 0 1 = 0 ∧ M₂ 1 0 = g ∧ M₂ 1 1 = 0 := by
      simp [M₂, P₁, signedPermOf4_mul_apply, hσ01.1, hσ01.2, hM₁01]
    have h3_y2 : (3 : ℤ) ∣ M₂ 2 1 := by
      simp only [M₂, P₁, signedPermOf4_mul_apply, one_mul, σ₁]
      split_ifs with h <;> [simpa using h; simpa using hdiv_y.resolve_left h]
    set x2 := M₂ 2 0; set y2 := M₂ 2 1; set x3 := M₂ 3 0; set y3 := M₂ 3 1
    have hnd3_x2 : ¬ (3 : ℤ) ∣ x2 := fun hx =>
      hndiv3₂ ((rowDivBy_iff M₂ 3).mpr ⟨2, fun j => by fin_cases j <;> [exact hx; exact h3_y2]⟩)
    rcases (show ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ) ∣ g + ε * x2 by
      rcases dvd_three_add_or_sub hnd3_g hnd3_x2 with h | h <;>
        [exact ⟨1, Or.inl rfl, by simpa using h⟩;
          exact ⟨-1, Or.inr rfl, by simpa [sub_eq_add_neg] using h⟩]) with ⟨ε, hε, h3_sum⟩
    by_cases hsum0 : g + ε * x2 = 0 ∧ y2 = 0
    · exfalso
      let R : Matrix (Fin 2) (Fin 2) ℤ := !![3 * g, 0; x3, y3]
      have hlR : SACGLoop R := sacgLoop_of_hom_2x2_three_div hgt3₂
        (sacgHom_of_signedRowMerge M₂ R ![0, 0, 0, 1] ![1, 1, -ε, 1]
          (fun i => by fin_cases i <;> first | exact Or.inl rfl |
            (rcases hε with rfl | rfl <;> simp))
          (fun k j => by
            rcases hε with rfl | rfl <;> fin_cases k <;> fin_cases j <;>
              simp [Fin.sum_univ_four, R, hM₂01, x3, y3] <;> linarith))
        ((rowDivBy_iff R 3).mpr ⟨0, fun j => by fin_cases j <;> simp [R]⟩)
      rcases (sacgLoop_iff_exists_coeff R).mp hlR with ⟨k, v, hv⟩; fin_cases k
      · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
          (show v 0 * (3 * g) = 1 by simpa [Fin.sum_univ_two, R] using hv 0) with
          ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (by simpa [Fin.sum_univ_two, R] using hv 0)).resolve_right (by omega)
        exact hnl₂ ((sacgLoop_iff_exists_coeff M₂).mpr ⟨3, ![0, v 1], fun i => by
          fin_cases i <;> simp [Fin.sum_univ_two, hM₂01, show M₂ 2 1 = 0 from hsum0.2]
          simpa [Fin.sum_univ_two, R, hv0] using hv 1⟩)
    · let N₂ : Matrix (Fin 3) (Fin 2) ℤ := !![g + ε * x2, ε * y2; g, 0; x3, y3]
      have hlN₂ : SACGLoop N₂ := sacgLoop_of_hom_3x2_three_div hgt3₂
        (sacgHom_of_signedRowMerge M₂ N₂ ![0, 1, 0, 2] ![1, 1, ε, 1]
          (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε)
          (fun k j => by fin_cases k <;> fin_cases j <;>
            simp [Fin.sum_univ_four, N₂, hM₂01, x2, y2, x3, y3]))
        (by
          rw [hasZeroRow_iff]; rintro ⟨i, hi⟩; fin_cases i
          · exact hsum0 ⟨by simpa [N₂] using hi 0,
              (mul_eq_zero.mp (by simpa [N₂] using hi 1)).resolve_left
                (by rcases hε with rfl | rfl <;> omega)⟩
          · exact absurd (show g = 0 by simpa [N₂] using hi 0) (by omega)
          · exact hnz₂ ((hasZeroRow_iff M₂).mpr ⟨3, Fin.forall_fin_two.mpr
              ⟨by simpa [N₂, x3] using hi 0, by simpa [N₂, y3] using hi 1⟩⟩))
        ((rowDivBy_iff N₂ 3).mpr ⟨0, Fin.forall_fin_two.mpr
          ⟨by simpa [N₂] using h3_sum, by simpa [N₂] using dvd_mul_of_dvd_right h3_y2 ε⟩⟩)
      rcases (sacgLoop_iff_exists_coeff N₂).mp hlN₂ with ⟨k, v, hv⟩; fin_cases k
      · exact (not_one_of_dvd_three_comb h3_sum (dvd_mul_of_dvd_right h3_y2 ε)
          (by simpa [Fin.sum_univ_two, N₂] using hv 0)).elim
      · have h0 : v 0 * (g + ε * x2) + v 1 * (ε * y2) = 0 := by
          simpa [Fin.sum_univ_two, N₂] using hv 0
        have h1 : v 0 * g = 1 := by simpa [Fin.sum_univ_two, N₂] using hv 1
        have h2 : v 0 * x3 + v 1 * y3 = 0 := by simpa [Fin.sum_univ_two, N₂] using hv 2
        have hg1 : g = 1 ∧ v 0 = 1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with h | h <;> omega
        rw [hg1.1, hg1.2, one_mul] at h0; rw [hg1.2, one_mul] at h2
        have hx2_eq : x2 + v 1 * y2 = -ε := by rcases hε with rfl | rfl <;> linarith
        let U₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; v 1, 1]
        have hU₁ : IsUnimodular U₁ := (isUnimodular_iff U₁).mpr (Or.inl (by
          simp [U₁, Matrix.det_fin_two]))
        let P₂ := signedPermOf4 (Equiv.refl _) ![1, 1, -ε, 1]
        have hP₂ : IsSignedPermMatrix P₂ := isSignedPermMatrix_signedPermOf4 _ _ fun i => by
          fin_cases i <;> first | exact Or.inl rfl | (rcases hε with rfl | rfl <;> simp)
        let M₃ := P₂ * (M₂ * U₁)
        have hM₃_eq : M₃ = !![1, 0; 1, 0; 1, -ε * y2; 0, y3] := by
          dsimp [x2, y2] at hx2_eq; dsimp [x3, y3] at h2; ext i j
          rw [show M₃ = signedPermOf4 (Equiv.refl _) ![1, 1, -ε, 1] * (M₂ * U₁) from rfl,
            signedPermOf4_mul_apply]
          rcases hε with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, U₁, hM₂01, hg1.1, y2, y3] <;> linarith
        rcases unimodular_preserves hU₁ hnz₂ hnl₂ hgt3₂ with ⟨hnz₂', hnl₂', hgt3₂'⟩
        rcases signedPerm_preserves hP₂ hnz₂' hnl₂' hgt3₂' with ⟨hnz₃, _, hgt3₃⟩
        have hy3_ne0 : y3 ≠ 0 := fun hz =>
          hnz₃ ((hasZeroRow_iff M₃).mpr ⟨3, fun j => by rw [hM₃_eq]; fin_cases j <;> simp [hz]⟩)
        have hy3_pm : y3 = 1 ∨ y3 = -1 := by
          by_contra hnot
          have hy3_ge2 : 2 ≤ |y3| := by rcases abs_cases y3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          let R : Matrix (Fin 2) (Fin 2) ℤ := !![3, -ε * y2; 0, y3]
          have hlR : SACGLoop R := sacgLoop_of_hom_2x2_three_div hgt3₃
            (sacgHom_of_signedRowMerge M₃ R ![0, 0, 0, 1] (fun _ => 1) (fun _ => Or.inl rfl)
              (fun k j => by rw [hM₃_eq]; fin_cases k <;> fin_cases j <;>
                simp [Fin.sum_univ_four, R]))
            ((rowDivBy_iff R 3).mpr ⟨0, Fin.forall_fin_two.mpr
              ⟨by simp [R], by simpa [R] using dvd_mul_of_dvd_right h3_y2 (-ε)⟩⟩)
          rcases (sacgLoop_iff_exists_coeff R).mp hlR with ⟨r, w, hw⟩; fin_cases r
          · exact not_one_of_dvd_three_comb (dvd_refl 3) (dvd_mul_of_dvd_right h3_y2 (-ε))
              (by simpa [Fin.sum_univ_two, R] using hw 0)
          · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
              (show w 1 * y3 = 1 by simpa [Fin.sum_univ_two, R] using hw 1) with
              ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at hy3_ge2; norm_num at hy3_ge2)
        let P₃ := signedPermOf4 (Equiv.refl _) ![1, 1, 1, y3]
        have hP₃ : IsSignedPermMatrix P₃ := isSignedPermMatrix_signedPermOf4 _ _ fun i => by
          fin_cases i <;> first | exact Or.inl rfl | exact hy3_pm
        refine (isExceptional4x2Form_iff M₂).mpr
          ⟨P₃ * P₂, U₁, 0, 0, -ε * y2, isSignedPermMatrix_mul hP₃ hP₂, hU₁,
            by simpa using dvd_mul_of_dvd_right h3_y2 (-ε), ?_⟩
        rw [show (P₃ * P₂) * M₂ * U₁ = P₃ * M₃ by simp [M₃, Matrix.mul_assoc], hM₃_eq]
        ext i j; rcases hy3_pm with h | h <;>
          (fin_cases i <;> fin_cases j <;> simp [P₃, signedPermOf4_mul_apply, h])
      · exfalso
        have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (by simpa [Fin.sum_univ_two, N₂] using hv 1)).resolve_right (by omega)
        have h0 : v 1 * (ε * y2) = 0 := by simpa [Fin.sum_univ_two, N₂, hv0] using hv 0
        have h2 : v 1 * y3 = 1 := by simpa [Fin.sum_univ_two, N₂, hv0] using hv 2
        have hy2z : y2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
          (fun hz => by rw [hz, zero_mul] at h2; omega))).resolve_left
          (by rcases hε with rfl | rfl <;> omega)
        exact hnl₂ ((sacgLoop_iff_exists_coeff M₂).mpr ⟨3, ![0, v 1], fun i => by
          fin_cases i <;> simp [Fin.sum_univ_two, hM₂01, show M₂ 2 1 = 0 from hy2z,
            show v 1 * M₂ 3 1 = 1 from h2]⟩)
  · exfalso; push Not at hdiv_y; rcases hdiv_y with ⟨hnd2, hnd3⟩
    have hmod := (dvd_three_add_or_sub hnd2 hnd3).symm
    let s : ℤ := if (3 : ℤ) ∣ M₁ 2 1 - M₁ 3 1 then 1 else -1
    have hs_pm : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
    let P₁ := signedPermOf4 (Equiv.refl _) ![1, 1, 1, s]
    have hP₁ : IsSignedPermMatrix P₁ := isSignedPermMatrix_signedPermOf4 _ _ fun i => by
      fin_cases i <;> first | exact Or.inl rfl | exact hs_pm
    let M₂ := P₁ * M₁
    rcases signedPerm_preserves hP₁ hnz₁ hnl₁ hgt3₁ with ⟨hnz₂, hnl₂, hgt3₂⟩
    have hM₂ : M₂ 0 0 = g ∧ M₂ 0 1 = 0 ∧ M₂ 1 0 = g ∧ M₂ 1 1 = 0 ∧
        M₂ 2 1 = M₁ 2 1 ∧ M₂ 3 1 = s * M₁ 3 1 := by
      simp [M₂, P₁, signedPermOf4_mul_apply, hM₁01]
    have h3_diff : (3 : ℤ) ∣ M₂ 2 1 - M₂ 3 1 := by
      rw [hM₂.2.2.2.2.1, hM₂.2.2.2.2.2]; dsimp [s]; split_ifs with h <;>
        [simpa using h; simpa [sub_eq_add_neg] using hmod.resolve_left h]
    let N₁ : Matrix (Fin 3) (Fin 2) ℤ := !![2 * g, 0; M₂ 2 0, M₂ 2 1; M₂ 3 0, M₂ 3 1]
    have hhomN₁ : SACGHom M₂ N₁ := sacgHom_of_signedRowMerge M₂ N₁ ![0, 0, 1, 2] (fun _ => 1)
      (fun _ => Or.inl rfl) (fun k j => by fin_cases k <;> fin_cases j <;>
        simp [Fin.sum_univ_four, N₁, hM₂.1, hM₂.2.1, hM₂.2.2.1, hM₂.2.2.2.1]; ring)
    have hnzN₁ : ¬ HasZeroRow N₁ := by
      rw [hasZeroRow_iff]; rintro ⟨i, hi⟩; fin_cases i
      · exact absurd (show 2 * g = 0 by simpa [N₁] using hi 0) (by omega)
      · exact hnz₂ ((hasZeroRow_iff M₂).mpr ⟨2, Fin.forall_fin_two.mpr
          ⟨by simpa [N₁] using hi 0, by simpa [N₁] using hi 1⟩⟩)
      · exact hnz₂ ((hasZeroRow_iff M₂).mpr ⟨3, Fin.forall_fin_two.mpr
          ⟨by simpa [N₁] using hi 0, by simpa [N₁] using hi 1⟩⟩)
    have hnlN₁ : ¬ SACGLoop N₁ := by
      rw [sacgLoop_iff_exists_coeff]; rintro ⟨k, v, hv⟩
      by_cases hk0 : k = 0
      · subst hk0; rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
          (show v 0 * (2 * g) = 1 by simpa [Fin.sum_univ_two, N₁] using hv 0) with
          ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · have hv0 : v 0 = 0 := (mul_eq_zero.mp
          (by simpa [Fin.sum_univ_two, N₁, Ne.symm hk0] using hv 0)).resolve_right (by omega)
        have h1 : v 1 * M₂ 2 1 = if (1 : Fin 3) = k then 1 else 0 := by
          simpa [Fin.sum_univ_two, N₁, hv0] using hv 1
        have h2 : v 1 * M₂ 3 1 = if (2 : Fin 3) = k then 1 else 0 := by
          simpa [Fin.sum_univ_two, N₁, hv0] using hv 2
        exact hnl₂ ((sacgLoop_iff_exists_coeff M₂).mpr ⟨k.succ, ![0, v 1], fun i => by
          fin_cases k <;> try exact absurd rfl hk0
          all_goals fin_cases i <;> simp [Fin.sum_univ_two, hM₂.2.1, hM₂.2.2.2.1, h1, h2]⟩)
    have h21_ne0 : N₁ 1 1 ≠ 0 := fun hz =>
      hnd2 (by rw [show M₁ 2 1 = 0 by simpa [N₁, hM₂.2.2.2.2.1] using hz]; exact dvd_zero 3)
    rcases exists_mhnf_iso_of_top_row_ready N₁ hnzN₁ (by simp [N₁]; omega) rfl
        (by simpa [N₁] using dvd_mul_of_dvd_right h3_diff (2 * g)) (Or.inl h21_ne0) with
      ⟨N'', hMHNF, hiso'', hN''00, _⟩
    have hgt3'' : ¬ SACGChromaticNumber N'' ≤ 3 := fun hle =>
      hgt3₂ (le_trans (sacgChromaticNumber_le_of_hom hhomN₁)
        (by rwa [sacgChromaticNumber_eq_of_iso hiso'']))
    have hcls := three_by_two_chromaticNumber hMHNF
    have hex'' : IsExceptional3x2 N'' := by
      by_contra hne''
      exact hgt3'' (by rw [hcls.2.2.2 ((sacgLoop_iff_of_iso hiso'').not.mp hnlN₁)
        (fun hev => hgt3'' (by rw [hcls.2.1 hev]; norm_num)) hne''])
    have h1 : N'' 0 0 = 1 := by
      rcases (isExceptional3x2_iff N'').mp hex'' with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> exact h
    have : 2 * g = 1 := by simpa [N₁, h1] using hN''00.symm
    omega

private lemma exists_perm_move_pair_to_01 {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap (0 : Fin 4) i
  have hj' : τ.symm j ≠ 0 := fun h => hij ((by simpa [τ] using congrArg τ h : j = i).symm)
  exact ⟨(Equiv.swap (1 : Fin 4) (τ.symm j)).trans τ, by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj'.symm]
    exact Equiv.swap_apply_left 0 i, by simp⟩

private lemma exceptional_of_dup_row (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hdup : ∃ i j : Fin 4, i ≠ j ∧
      ((M i 0 = M j 0 ∧ M i 1 = M j 1) ∨ (M i 0 = -M j 0 ∧ M i 1 = -M j 1))) :
    IsExceptional4x2Form M := by
  rcases hdup with ⟨i, j, hij, heq⟩
  rcases exists_perm_move_pair_to_01 hij with ⟨σ, hσ0, hσ1⟩
  let s : ℤ := if M i 0 = M j 0 ∧ M i 1 = M j 1 then 1 else -1
  let P := signedPermOf4 σ ![1, s, 1, 1]
  have hP : IsSignedPermMatrix P := isSignedPermMatrix_signedPermOf4 σ _ fun k => by
    fin_cases k <;> first | exact Or.inl rfl | (dsimp [s]; split_ifs <;> simp)
  apply isExceptional4x2Form_of_signedPerm_mul hP
  rcases signedPerm_preserves hP hnz hnl hgt3 with ⟨hnz', hnl', hgt3'⟩
  refine exceptional_of_dup_row_top (P * M) hnz' hnl' hgt3' ?_ ?_ <;>
    (simp only [P, signedPermOf4_mul_apply, hσ0, hσ1, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, s]; split_ifs with h)
  · simpa using h.1
  · linarith [(heq.resolve_left h).1]
  · simpa using h.2
  · linarith [(heq.resolve_left h).2]

/-! ### Part 5: Direction 2 — Step 2 (Two Rows in the Same Projective Line mod 3) -/

private lemma exceptional_of_collinear_mod3_reduced (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hndup : ∀ i j : Fin 4, i ≠ j →
      ¬ ((M i 0 = M j 0 ∧ M i 1 = M j 1) ∨ (M i 0 = -M j 0 ∧ M i 1 = -M j 1)))
    (x0 x1 x2 t : ℤ) (hM : M = !![x0, t; x1, -t; x2, 0; 0, 1])
    (hsum3 : (3 : ℤ) ∣ x0 + x1) (hx2 : 0 < x2) : IsExceptional4x2Form M := by
  have hndiv3 : ¬ RowDivBy M 3 := fun h3 => hgt3 (four_by_two_three_div_row M hnz hnl h3)
  have ht_ne0 : t ≠ 0 := fun ht0 => hnl ((sacgLoop_iff_exists_coeff M).mpr ⟨3, ![0, 1], fun k => by
    rw [hM, ht0]; fin_cases k <;> simp [Fin.sum_univ_two]⟩)
  have hnd3_x2 : ¬ (3 : ℤ) ∣ x2 := fun hx => hndiv3 ((rowDivBy_iff M 3).mpr ⟨2, fun j => by
    rw [hM]; fin_cases j <;> [exact hx; simp]⟩)
  by_cases h3t : (3 : ℤ) ∣ t
  · rcases h3t with ⟨s, hs⟩
    have hs_ne0 : s ≠ 0 := fun h0 => ht_ne0 (by simp [hs, h0])
    have hnd3_x0 : ¬ (3 : ℤ) ∣ x0 := fun h0 => hndiv3 ((rowDivBy_iff M 3).mpr ⟨0, fun j => by
      rw [hM]; fin_cases j <;> [exact h0; exact ⟨s, hs⟩]⟩)
    have hmod := (dvd_three_add_or_sub hnd3_x0 hnd3_x2).symm
    let ε₂ : ℤ := if (3 : ℤ) ∣ x0 - x2 then 1 else -1
    have hε₂ : ε₂ = 1 ∨ ε₂ = -1 := by dsimp only [ε₂]; split_ifs <;> simp
    let P₂ := signedPermOf4 (Equiv.refl _) ![1, 1, ε₂, 1]
    have hP₂ : IsSignedPermMatrix P₂ := isSignedPermMatrix_signedPermOf4 _ _ fun i => by
      fin_cases i <;> [exact Or.inl rfl; exact Or.inl rfl; exact hε₂; exact Or.inl rfl]
    apply isExceptional4x2Form_of_signedPerm_mul hP₂
    let M' := P₂ * M; set z2 : ℤ := ε₂ * x2
    have hM' : M' = !![x0, 3 * s; x1, -3 * s; z2, 0; 0, 1] := by
      ext i j; rw [show M' = P₂ * M from rfl, signedPermOf4_mul_apply, hM, hs]
      fin_cases i <;> fin_cases j <;> simp [z2]
    rcases signedPerm_preserves hP₂ hnz hnl hgt3 with ⟨_, _, hgt3'⟩
    have hz2_ne0 : z2 ≠ 0 := by rcases hε₂ with h | h <;> simp [z2, h] <;> omega
    have h3_sub : (3 : ℤ) ∣ x0 - z2 := by
      dsimp only [z2, ε₂]; split_ifs with h <;>
        [simpa using h; simpa [sub_eq_add_neg] using hmod.resolve_left h]
    have h3_add : (3 : ℤ) ∣ x1 + z2 := by omega
    let A : Matrix (Fin 3) (Fin 2) ℤ := !![x0 - z2, 3 * s; x1, -3 * s; 0, 1]
    let B : Matrix (Fin 3) (Fin 2) ℤ := !![x0, 3 * s; x1 + z2, -3 * s; 0, 1]
    have hlA : SACGLoop A := sacgLoop_of_hom_3x2_three_div hgt3'
      (sacgHom_of_signedRowMerge M' A ![0, 1, 0, 2] ![1, 1, -1, 1]
        (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl)
        (fun k j => by rw [hM']; fin_cases k <;> fin_cases j <;>
          simp [Fin.sum_univ_four, A]; ring))
      (fun h => by rcases (hasZeroRow_iff A).mp h with ⟨i, hi⟩
                   have h1 := hi 1; fin_cases i <;> simp [A] at h1 <;> omega)
      ((rowDivBy_iff A 3).mpr ⟨0, Fin.forall_fin_two.mpr ⟨h3_sub, ⟨s, by simp [A]⟩⟩⟩)
    have hlB : SACGLoop B := sacgLoop_of_hom_3x2_three_div hgt3'
      (sacgHom_of_signedRowMerge M' B ![0, 1, 1, 2] (fun _ => 1) (fun _ => Or.inl rfl)
        (fun k j => by rw [hM']; fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, B]))
      (fun h => by rcases (hasZeroRow_iff B).mp h with ⟨i, hi⟩
                   have h1 := hi 1; fin_cases i <;> simp [B] at h1 <;> omega)
      ((rowDivBy_iff B 3).mpr ⟨1, Fin.forall_fin_two.mpr ⟨h3_add, ⟨-s, by simp [B]⟩⟩⟩)
    have hA_cases : ((x1 = 1 ∨ x1 = -1) ∧ x0 = z2) ∨ x0 + x1 = z2 := by
      rcases (sacgLoop_iff_exists_coeff A).mp hlA with ⟨k, v, hv⟩; fin_cases k
      · exact (not_one_of_dvd_three_comb h3_sub ⟨s, rfl⟩
          (by simpa [Fin.sum_univ_two, A] using hv 0)).elim
      · have h2 : v 1 = 0 := by simpa [Fin.sum_univ_two, A] using hv 2
        have h0 : v 0 * (x0 - z2) = 0 := by simpa [Fin.sum_univ_two, A, h2] using hv 0
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
          (show v 0 * x1 = 1 by simpa [Fin.sum_univ_two, A, h2] using hv 1) with
          ⟨hv0, hx1⟩ | ⟨hv0, hx1⟩ <;> exact Or.inl ⟨by simp [hx1], by rw [hv0] at h0; linarith⟩
      · have h2 : v 1 = 1 := by simpa [Fin.sum_univ_two, A] using hv 2
        have h0 : v 0 * (x0 - z2) + 3 * s = 0 := by simpa [Fin.sum_univ_two, A, h2] using hv 0
        have h1 : v 0 * x1 + -3 * s = 0 := by simpa [Fin.sum_univ_two, A, h2] using hv 1
        exact Or.inr (by linarith [(mul_eq_zero.mp (show v 0 * (x0 + x1 - z2) = 0 by
          linarith)).resolve_left (fun hz => by rw [hz, zero_mul, zero_add] at h1; omega)])
    have hB_cases : ((x0 = 1 ∨ x0 = -1) ∧ x1 = -z2) ∨ x0 + x1 = -z2 := by
      rcases (sacgLoop_iff_exists_coeff B).mp hlB with ⟨k, v, hv⟩; fin_cases k
      · have h2 : v 1 = 0 := by simpa [Fin.sum_univ_two, B] using hv 2
        have h1 : v 0 * (x1 + z2) = 0 := by simpa [Fin.sum_univ_two, B, h2] using hv 1
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
          (show v 0 * x0 = 1 by simpa [Fin.sum_univ_two, B, h2] using hv 0) with
          ⟨hv0, hx0⟩ | ⟨hv0, hx0⟩ <;> exact Or.inl ⟨by simp [hx0], by rw [hv0] at h1; linarith⟩
      · exact (not_one_of_dvd_three_comb (x := v 0) (y := v 1) h3_add
          (⟨-s, by ring⟩ : (3 : ℤ) ∣ -(3 * s))
          (by have := hv 1; simp [Fin.sum_univ_two, B] at this; linarith)).elim
      · have h2 : v 1 = 1 := by simpa [Fin.sum_univ_two, B] using hv 2
        have h0 : v 0 * x0 + 3 * s = 0 := by simpa [Fin.sum_univ_two, B, h2] using hv 0
        have h1 : v 0 * (x1 + z2) + -3 * s = 0 := by simpa [Fin.sum_univ_two, B, h2] using hv 1
        exact Or.inr (by linarith [(mul_eq_zero.mp (show v 0 * (x0 + x1 + z2) = 0 by
          linarith)).resolve_left (fun hz => by rw [hz, zero_mul, zero_add] at h0; omega)])
    rcases hA_cases with ⟨hx1_pm, hx0_eq⟩ | hA2 <;> rcases hB_cases with ⟨hx0_pm, hx1_eq⟩ | hB2
    · have hz2_pm : z2 = 1 ∨ z2 = -1 := by omega
      let P₃ := signedPermOf4 (Equiv.refl _) ![x0, x1, z2, 1]
      have hP₃ : IsSignedPermMatrix P₃ := isSignedPermMatrix_signedPermOf4 _ _ fun i => by
        fin_cases i <;> [exact hx0_pm; exact hx1_pm; exact hz2_pm; exact Or.inl rfl]
      refine (isExceptional4x2Form_iff M').mpr ⟨P₃, 1, x0 * (3 * s), x0 * (3 * s), 0, hP₃,
        (isUnimodular_iff _).mpr (Or.inl Matrix.det_one), ⟨2 * x0 * s, by ring⟩, ?_⟩
      rw [Matrix.mul_one, hM']; ext i j
      have hx1_neg : x1 = -x0 := by omega
      rcases hx0_pm with h0 | h0 <;> rcases hz2_pm with h2 | h2 <;>
        (fin_cases i <;> fin_cases j <;> simp [P₃, signedPermOf4_mul_apply, hx1_neg, h0, h2])
    · exfalso; rcases hx1_pm with h | h <;> omega
    · exfalso; rcases hx0_pm with h | h <;> omega
    · exfalso; omega
  · by_cases hdiff3 : (3 : ℤ) ∣ x0 - x1
    · rcases (show (3 : ℤ) ∣ x0 by omega) with ⟨k0, hk0⟩
      rcases (show (3 : ℤ) ∣ x1 by omega) with ⟨k1, hk1⟩
      rcases (show ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ) ∣ t + ε by
        by_cases h1 : t % 3 = 1 <;>
          [exact ⟨-1, Or.inr rfl, by omega⟩; exact ⟨1, Or.inl rfl, by omega⟩]) with ⟨ε, hε, h3_te⟩
      have h3_neg_te : (3 : ℤ) ∣ -t - ε := by
        rw [show -t - ε = -(t + ε) by ring]; exact dvd_neg.mpr h3_te
      by_cases ht2 : 2 ≤ |t|
      · exfalso
        have hte_ne0 : t + ε ≠ 0 := by
          rcases abs_cases t with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hε with rfl | rfl <;> omega
        have hloop_3k : ∀ (p q : ℤ), ((3 : ℤ) ∣ p ∨ 2 ≤ |p|) → ((3 : ℤ) ∣ q ∨ 2 ≤ |q|) →
            SACGLoop !![3 * k0, p; 3 * k1, q; x2, 0] →
            ∃ β : ℤ, 3 * k0 + p * β = 0 ∧ 3 * k1 + q * β = 0 := by
          intro p q hp hq hl
          have hbad : ∀ (c r : ℤ) (v : Fin 2 → ℤ), ((3 : ℤ) ∣ r ∨ 2 ≤ |r|) →
              v 0 * (3 * c) + v 1 * r = 1 → v 0 * x2 = 0 → False := fun c r v hr h1 h2 => by
            rcases hr with h3r | h2r
            · exact not_one_of_dvd_three_comb ⟨c, rfl⟩ h3r h1
            · have hv0 : v 0 = 0 := (mul_eq_zero.mp h2).resolve_right (by omega)
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by simpa [hv0] using h1) with
                ⟨_, h⟩ | ⟨_, h⟩ <;> (rcases abs_cases r with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          rcases (sacgLoop_iff_exists_coeff _).mp hl with ⟨k, v, hv⟩; fin_cases k
          · exact (hbad k0 p v hp (by simpa [Fin.sum_univ_two] using hv 0)
              (by simpa [Fin.sum_univ_two] using hv 2)).elim
          · exact (hbad k1 q v hq (by simpa [Fin.sum_univ_two] using hv 1)
              (by simpa [Fin.sum_univ_two] using hv 2)).elim
          · have hv0 : v 0 = 1 := by
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
                (show v 0 * x2 = 1 by simpa [Fin.sum_univ_two] using hv 2) with
                ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have h0 : 3 * k0 + v 1 * p = 0 := by simpa [Fin.sum_univ_two, hv0] using hv 0
            have h1 : 3 * k1 + v 1 * q = 0 := by simpa [Fin.sum_univ_two, hv0] using hv 1
            exact ⟨v 1, by linarith, by linarith⟩
        have hlA : SACGLoop !![3 * k0, t + ε; 3 * k1, -t; x2, 0] :=
          sacgLoop_of_hom_3x2_three_div hgt3
            (sacgHom_of_signedRowMerge M _ ![0, 1, 2, 0] ![1, 1, 1, ε]
              (fun i => by fin_cases i <;> first | exact Or.inl rfl | exact hε)
              (fun k j => by rw [hM, hk0, hk1]; fin_cases k <;> fin_cases j <;>
                simp [Fin.sum_univ_four]))
            (fun h => by rcases (hasZeroRow_iff _).mp h with ⟨i, hi⟩
                         have h0 := hi 0; have h1 := hi 1; fin_cases i <;> simp at h0 h1 <;> omega)
            ((rowDivBy_iff _ 3).mpr ⟨0, Fin.forall_fin_two.mpr ⟨⟨k0, by simp⟩, by simpa⟩⟩)
        have hlB : SACGLoop !![3 * k0, t; 3 * k1, -t - ε; x2, 0] :=
          sacgLoop_of_hom_3x2_three_div hgt3
            (sacgHom_of_signedRowMerge M _ ![0, 1, 2, 1] ![1, 1, 1, -ε]
              (fun i => by fin_cases i <;> first | exact Or.inl rfl |
                (rcases hε with rfl | rfl <;> simp))
              (fun k j => by rw [hM, hk0, hk1]; fin_cases k <;> fin_cases j <;>
                simp [Fin.sum_univ_four]; ring))
            (fun h => by rcases (hasZeroRow_iff _).mp h with ⟨i, hi⟩
                         have h0 := hi 0; have h1 := hi 1; fin_cases i <;> simp at h0 h1 <;> omega)
            ((rowDivBy_iff _ 3).mpr ⟨1, Fin.forall_fin_two.mpr ⟨⟨k1, by simp⟩, by simpa⟩⟩)
        rcases hloop_3k (t + ε) (-t) (Or.inl h3_te) (Or.inr (by simpa using ht2)) hlA with
          ⟨β₀, hA0, hA1⟩
        rcases hloop_3k t (-t - ε) (Or.inr ht2) (Or.inl h3_neg_te) hlB with ⟨β₁, hB0, hB1⟩
        have hmul0 : ((t + ε) ^ 2 - t ^ 2) * β₀ = 0 := by
          linear_combination (t + ε) * (hA0 - hB0) - t * (hB1 - hA1)
        have hdiff_ne0 : (t + ε) ^ 2 - t ^ 2 ≠ 0 := by
          have : (t + ε) ^ 2 - t ^ 2 = 2 * t * ε + 1 := by rcases hε with rfl | rfl <;> ring
          rw [this]; rcases hε with rfl | rfl <;> omega
        have hβ₀ : β₀ = 0 := (mul_eq_zero.mp hmul0).resolve_left hdiff_ne0
        rw [hβ₀, mul_zero, add_zero] at hA0 hA1
        exact hndup 0 1 (by decide) (Or.inr (by rw [hM, hk0, hk1]; simp; omega))
      · have ht_pm : t = 1 ∨ t = -1 := by rcases abs_cases t with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        by_cases hx2_ge2 : 2 ≤ x2
        · exfalso
          let R : Matrix (Fin 2) (Fin 2) ℤ := !![3 * (k0 - k1), 3 * t; x2, 0]
          have hlR : SACGLoop R := sacgLoop_of_hom_2x2_three_div hgt3
            (sacgHom_of_signedRowMerge M R ![0, 0, 1, 0] ![1, -1, 1, t]
              (fun i => by fin_cases i <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact ht_pm)
              (fun k j => by rw [hM, hk0, hk1]; fin_cases k <;> fin_cases j <;>
                simp [Fin.sum_univ_four, R] <;> ring))
            ((rowDivBy_iff R 3).mpr ⟨0, Fin.forall_fin_two.mpr
              ⟨⟨k0 - k1, by simp [R]⟩, ⟨t, by simp [R]⟩⟩⟩)
          rcases (sacgLoop_iff_exists_coeff R).mp hlR with ⟨r, w, hw⟩; fin_cases r
          · exact not_one_of_dvd_three_comb ⟨k0 - k1, rfl⟩ ⟨t, rfl⟩
              (by simpa [Fin.sum_univ_two, R] using hw 0)
          · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
              (show w 0 * x2 = 1 by simpa [Fin.sum_univ_two, R] using hw 1) with
              ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        · have hx2_1 : x2 = 1 := by omega
          let P₃ := signedPermOf4 (Equiv.swap 2 3) ![t, -t, 1, 1]
          have hP₃ : IsSignedPermMatrix P₃ := isSignedPermMatrix_signedPermOf4 _ _ fun i => by
            fin_cases i <;> [exact ht_pm; (rcases ht_pm with h | h <;> simp [h]);
              exact Or.inl rfl; exact Or.inl rfl]
          let U₃ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
          refine (isExceptional4x2Form_iff M).mpr ⟨P₃, U₃, t * (3 * k0), -t * (3 * k1), 0, hP₃,
            (isUnimodular_iff U₃).mpr (Or.inr (by simp [U₃, Matrix.det_fin_two])),
            ⟨t * (k0 - k1), by ring⟩, ?_⟩
          have hsw : (Equiv.swap (2 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (2 : Fin 4) 3) 1 = 1 ∧
              (Equiv.swap (2 : Fin 4) 3) 2 = 3 ∧ (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, show P₃ * M = signedPermOf4 _ _ * M from rfl,
            signedPermOf4_mul_apply, signedPermOf4_mul_apply, hM, hk0, hk1, hx2_1]
          rcases ht_pm with h | h <;> (fin_cases i <;> fin_cases j <;>
            simp [U₃, hsw.1, hsw.2.1, hsw.2.2.1, hsw.2.2.2, h])
    · exfalso
      let c : Fin 4 → ZMod 3 := ![1, -1, -(((x0 - x1) * x2 : ℤ) : ZMod 3), (t : ZMod 3)]
      have hnz3 : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z → (z : ZMod 3) ≠ 0 :=
        fun z h hz => h ((ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz)
      have hx2_sq : (x2 : ZMod 3) * (x2 : ZMod 3) = 1 :=
        (by decide : ∀ a : ZMod 3, a ≠ 0 → a * a = 1) _ (hnz3 x2 hnd3_x2)
      apply hgt3; apply sacgChromaticNumber_le_three_of_zmod3_hom M c
      · intro i; fin_cases i <;> first | (simp [c]; done) | (simpa [c] using hnz3 t h3t) |
          (change -(((x0 - x1) * x2 : ℤ) : ZMod 3) ≠ 0; rw [neg_ne_zero, Int.cast_mul];
           exact (by decide : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
             _ _ (hnz3 _ hdiff3) (hnz3 _ hnd3_x2))
      · rw [hM, Fin.sum_univ_four]; simp [c]
        linear_combination -((x0 : ZMod 3) - (x1 : ZMod 3)) * hx2_sq
      · rw [hM, Fin.sum_univ_four]; simp [c]
        have h3z : (3 : ZMod 3) = 0 := rfl; linear_combination (t : ZMod 3) * h3z

private lemma not_dup_signedPerm_mul {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} (hP : IsSignedPermMatrix P)
    (hndup : ∀ i j : Fin 4, i ≠ j →
      ¬ ((M i 0 = M j 0 ∧ M i 1 = M j 1) ∨ (M i 0 = -M j 0 ∧ M i 1 = -M j 1))) :
    ∀ i j : Fin 4, i ≠ j →
      ¬ (((P * M) i 0 = (P * M) j 0 ∧ (P * M) i 1 = (P * M) j 1) ∨
        ((P * M) i 0 = -(P * M) j 0 ∧ (P * M) i 1 = -(P * M) j 1)) := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, hP⟩
  intro i j hij h
  have hPM : ∀ k l, (P * M) k l = ε k * M (σ k) l := fun k l => by simp [Matrix.mul_apply, hP]
  simp only [hPM] at h; apply hndup (σ i) (σ j) (fun heq => hij (σ.injective heq))
  rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
    simp only [hi, hj, one_mul, neg_one_mul, neg_neg] at h <;>
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩

private lemma not_dup_mul_unimodular {M : Matrix (Fin 4) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (hndup : ∀ i j : Fin 4, i ≠ j →
      ¬ ((M i 0 = M j 0 ∧ M i 1 = M j 1) ∨ (M i 0 = -M j 0 ∧ M i 1 = -M j 1))) :
    ∀ i j : Fin 4, i ≠ j →
      ¬ (((M * U) i 0 = (M * U) j 0 ∧ (M * U) i 1 = (M * U) j 1) ∨
        ((M * U) i 0 = -(M * U) j 0 ∧ (M * U) i 1 = -(M * U) j 1)) := by
  have hdet : U.det = 1 ∨ U.det = -1 := (isUnimodular_iff U).mp hU
  let V : Matrix (Fin 2) (Fin 2) ℤ := if U.det = 1 then U.adjugate else -U.adjugate
  have hUV : U * V = 1 := by
    dsimp [V]; split_ifs with hd <;> [rw [Matrix.mul_adjugate, hd, one_smul];
      rw [Matrix.mul_neg, Matrix.mul_adjugate, hdet.resolve_left hd, neg_smul, one_smul, neg_neg]]
  intro i j hij h; apply hndup i j hij
  have hrec : ∀ k l, M k l = (M * U) k 0 * V 0 l + (M * U) k 1 * V 1 l := fun k l => by
    have hM := show M = (M * U) * V by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM k) l
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨by rw [hrec i, hrec j, h0, h1], by rw [hrec i, hrec j, h0, h1]⟩
  · exact Or.inr ⟨by rw [hrec i, hrec j, h0, h1]; ring, by rw [hrec i, hrec j, h0, h1]; ring⟩

private lemma exceptional_of_collinear_mod3 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hndup : ∀ i j : Fin 4, i ≠ j →
      ¬ ((M i 0 = M j 0 ∧ M i 1 = M j 1) ∨ (M i 0 = -M j 0 ∧ M i 1 = -M j 1)))
    (hcol : ∃ i j : Fin 4, i ≠ j ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) : IsExceptional4x2Form M := by
  rcases hcol with ⟨i, j, hij, ε, hε, hd0, hd1⟩
  rcases exists_perm_move_pair_to_01 hij with ⟨σ, hσ0, hσ1⟩
  let P₀ := signedPermOf4 σ ![1, ε, 1, 1]
  have hP₀ : IsSignedPermMatrix P₀ := isSignedPermMatrix_signedPermOf4 σ _ fun k => by
    fin_cases k <;> first | exact Or.inl rfl | exact hε
  apply isExceptional4x2Form_of_signedPerm_mul hP₀
  let M₀ := P₀ * M; rcases signedPerm_preserves hP₀ hnz hnl hgt3 with ⟨hnz₀, hnl₀, hgt3₀⟩
  have hndup₀ := not_dup_signedPerm_mul hP₀ hndup
  have h3_0 : (3 : ℤ) ∣ M₀ 0 0 + M₀ 1 0 := by
    simpa [M₀, P₀, signedPermOf4_mul_apply, hσ0, hσ1] using hd0
  have h3_1 : (3 : ℤ) ∣ M₀ 0 1 + M₀ 1 1 := by
    simpa [M₀, P₀, signedPermOf4_mul_apply, hσ0, hσ1] using hd1
  let N : Matrix (Fin 3) (Fin 2) ℤ :=
    !![M₀ 0 0 + M₀ 1 0, M₀ 0 1 + M₀ 1 1; M₀ 2 0, M₀ 2 1; M₀ 3 0, M₀ 3 1]
  have hlN : SACGLoop N := sacgLoop_of_hom_3x2_three_div hgt3₀
    (sacgHom_of_signedRowMerge M₀ N ![0, 0, 1, 2] (fun _ => 1) (fun _ => Or.inl rfl)
      (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, N]))
    (fun h => by
      rcases (hasZeroRow_iff N).mp h with ⟨k, hk⟩; fin_cases k
      · exact hndup₀ 0 1 (by decide) (Or.inr ⟨by have := hk 0; simp [N] at this; linarith,
          by have := hk 1; simp [N] at this; linarith⟩)
      · exact hnz₀ ((hasZeroRow_iff M₀).mpr ⟨2, Fin.forall_fin_two.mpr
          ⟨by simpa [N] using hk 0, by simpa [N] using hk 1⟩⟩)
      · exact hnz₀ ((hasZeroRow_iff M₀).mpr ⟨3, Fin.forall_fin_two.mpr
          ⟨by simpa [N] using hk 0, by simpa [N] using hk 1⟩⟩))
    ((rowDivBy_iff N 3).mpr ⟨0, Fin.forall_fin_two.mpr ⟨h3_0, h3_1⟩⟩)
  rcases (sacgLoop_iff_exists_coeff N).mp hlN with ⟨k, v, hv⟩
  have hk_ne0 : k ≠ 0 := fun hk0 =>
    not_one_of_dvd_three_comb h3_0 h3_1 (by simpa [Fin.sum_univ_two, N, hk0] using hv 0)
  let τ : Equiv.Perm (Fin 4) := if k = 1 then Equiv.swap 2 3 else Equiv.refl _
  have hτ01 : τ 0 = 0 ∧ τ 1 = 1 := by dsimp [τ]; split_ifs <;> decide
  let P₁ := signedPermOf4 τ (fun _ => 1)
  have hP₁ : IsSignedPermMatrix P₁ := isSignedPermMatrix_signedPermOf4 τ _ (fun _ => Or.inl rfl)
  apply isExceptional4x2Form_of_signedPerm_mul hP₁
  let M₁ := P₁ * M₀; rcases signedPerm_preserves hP₁ hnz₀ hnl₀ hgt3₀ with ⟨hnz₁, hnl₁, hgt3₁⟩
  have hndup₁ := not_dup_signedPerm_mul hP₁ hndup₀
  have hM₁_0 : ∀ l, M₁ 0 l = M₀ 0 l := fun l => by simp [M₁, P₁, signedPermOf4_mul_apply, hτ01.1]
  have hM₁_1 : ∀ l, M₁ 1 l = M₀ 1 l := fun l => by simp [M₁, P₁, signedPermOf4_mul_apply, hτ01.2]
  have hv_sum : v 0 * (M₁ 0 0 + M₁ 1 0) + v 1 * (M₁ 0 1 + M₁ 1 1) = 0 := by
    simpa [Fin.sum_univ_two, N, hk_ne0.symm, hM₁_0, hM₁_1] using hv 0
  have hv_r23 : (v 0 * M₁ 2 0 + v 1 * M₁ 2 1 = 0) ∧ (v 0 * M₁ 3 0 + v 1 * M₁ 3 1 = 1) := by
    fin_cases k
    · exact absurd rfl hk_ne0
    · exact ⟨by simpa [Fin.sum_univ_two, N, M₁, P₁, signedPermOf4_mul_apply, τ] using hv 2,
             by simpa [Fin.sum_univ_two, N, M₁, P₁, signedPermOf4_mul_apply, τ] using hv 1⟩
    · exact ⟨by simpa [Fin.sum_univ_two, N, M₁, P₁, signedPermOf4_mul_apply, τ] using hv 1,
             by simpa [Fin.sum_univ_two, N, M₁, P₁, signedPermOf4_mul_apply, τ] using hv 2⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![-M₁ 3 1, v 0; M₁ 3 0, v 1]
  have hU : IsUnimodular U :=
    (isUnimodular_iff U).mpr (Or.inr (by simp [U, Matrix.det_fin_two]; linarith [hv_r23.2]))
  apply isExceptional4x2Form_of_mul_unimodular hU
  let M₂ := M₁ * U; rcases unimodular_preserves hU hnz₁ hnl₁ hgt3₁ with ⟨hnz₂, hnl₂, hgt3₂⟩
  have hx2_ne : M₂ 2 0 ≠ 0 := fun hz => hnz₂ ((hasZeroRow_iff M₂).mpr ⟨2, Fin.forall_fin_two.mpr
    ⟨hz, by simp [M₂, Matrix.mul_apply, Fin.sum_univ_two, U]; linarith [hv_r23.1]⟩⟩)
  let s2 : ℤ := if 0 < M₂ 2 0 then 1 else -1
  let P₂ := signedPermOf4 (Equiv.refl _) ![1, 1, s2, 1]
  have hP₂ : IsSignedPermMatrix P₂ := isSignedPermMatrix_signedPermOf4 _ _ fun l => by
    fin_cases l <;> first | exact Or.inl rfl | (dsimp [s2]; split_ifs <;> simp)
  apply isExceptional4x2Form_of_signedPerm_mul hP₂
  rcases signedPerm_preserves hP₂ hnz₂ hnl₂ hgt3₂ with ⟨hnz₃, hnl₃, hgt3₃⟩
  refine exceptional_of_collinear_mod3_reduced (P₂ * M₂) hnz₃ hnl₃ hgt3₃
    (not_dup_signedPerm_mul hP₂ (not_dup_mul_unimodular hU hndup₁))
    (M₂ 0 0) (M₂ 1 0) (s2 * M₂ 2 0) (M₂ 0 1) ?_ ?_ (by dsimp [s2]; split_ifs <;> omega)
  · have h21 : M₁ 2 0 * v 0 + M₁ 2 1 * v 1 = 0 := by linarith [hv_r23.1]
    ext i j; rw [show P₂ * M₂ = signedPermOf4 (Equiv.refl _) ![1, 1, s2, 1] * M₂ from rfl,
      signedPermOf4_mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [M₂, Matrix.mul_apply, Fin.sum_univ_two, U, h21] <;> linarith [hv_r23.2]
  · rw [show M₂ 0 0 + M₂ 1 0 = (M₁ 0 0 + M₁ 1 0) * (-M₁ 3 1) + (M₁ 0 1 + M₁ 1 1) * M₁ 3 0 by
      simp [M₂, Matrix.mul_apply, Fin.sum_univ_two, U]; ring]
    exact dvd_add (dvd_mul_of_dvd_left (by simpa [hM₁_0, hM₁_1] using h3_0) _)
      (dvd_mul_of_dvd_left (by simpa [hM₁_0, hM₁_1] using h3_1) _)

/-! ### Part 6: Direction 2 — Step 3 (All Four Rows in Distinct Projective Lines mod 3) -/

private def projLineMod3 (a b : ℤ) : Fin 4 :=
  if (3 : ℤ) ∣ a then 0 else if (3 : ℤ) ∣ b then 3 else if (3 : ℤ) ∣ a - b then 1 else 2

private lemma exists_sign_for_projLine (a b : ℤ) (h : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((projLineMod3 a b = 0 → (ε * a) % 3 = 0 ∧ (ε * b) % 3 = 1) ∧
       (projLineMod3 a b = 1 → (ε * a) % 3 = 1 ∧ (ε * b) % 3 = 1) ∧
       (projLineMod3 a b = 2 → (ε * a) % 3 = 1 ∧ (ε * b) % 3 = 2) ∧
       (projLineMod3 a b = 3 → (ε * a) % 3 = 1 ∧ (ε * b) % 3 = 0)) := by
  dsimp only [projLineMod3]; by_cases ha : (3 : ℤ) ∣ a
  · by_cases hb1 : b % 3 = 1 <;>
      [exact ⟨1, Or.inl rfl, by simp [ha]; omega⟩; exact ⟨-1, Or.inr rfl, by simp [ha]; omega⟩]
  · by_cases ha1 : a % 3 = 1 <;> [refine ⟨1, Or.inl rfl, ?_⟩; refine ⟨-1, Or.inr rfl, ?_⟩] <;>
      (by_cases hb : (3 : ℤ) ∣ b <;> by_cases hd : (3 : ℤ) ∣ a - b <;> simp [ha, hb, hd] <;> omega)

private lemma projLineMod3_eq_imp_collinear {a1 b1 a2 b2 : ℤ}
    (h1 : ¬ ((3 : ℤ) ∣ a1 ∧ (3 : ℤ) ∣ b1)) (h2 : ¬ ((3 : ℤ) ∣ a2 ∧ (3 : ℤ) ∣ b2))
    (heq : projLineMod3 a1 b1 = projLineMod3 a2 b2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ) ∣ a1 + ε * a2 ∧ (3 : ℤ) ∣ b1 + ε * b2 := by
  rcases exists_sign_for_projLine a1 b1 h1 with ⟨e1, he1, hs1⟩
  rcases exists_sign_for_projLine a2 b2 h2 with ⟨e2, he2, hs2⟩
  rw [← heq] at hs2
  have hm : (e1 * a1) % 3 = (e2 * a2) % 3 ∧ (e1 * b1) % 3 = (e2 * b2) % 3 := by
    generalize projLineMod3 a1 b1 = k at hs1 hs2
    fin_cases k <;> [have := hs1.1 rfl; have := hs1.2.1 rfl;
      have := hs1.2.2.1 rfl; have := hs1.2.2.2 rfl] <;>
      [have := hs2.1 rfl; have := hs2.2.1 rfl; have := hs2.2.2.1 rfl; have := hs2.2.2.2 rfl] <;>
      omega
  refine ⟨-(e1 * e2), by rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp, ?_, ?_⟩
  all_goals rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    simp only [mul_one, mul_neg, neg_neg, one_mul, neg_one_mul] at hm ⊢ <;> omega

private lemma dvd_cross2_gcd (u1 u2 : Fin 2 → ℤ) :
    ((Int.gcd (u1 0) (u1 1) : ℕ) : ℤ) * ((Int.gcd (u2 0) (u2 1) : ℕ) : ℤ) ∣ cross2 u1 u2 :=
  dvd_sub (mul_dvd_mul (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))
    (mul_dvd_mul (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))

private lemma sq_le_sq_of_dvd_ne_zero {a b : ℤ} (hb : b ≠ 0) (h : a ∣ b) : a ^ 2 ≤ b ^ 2 := by
  rcases h with ⟨k, rfl⟩
  have hk : k ≠ 0 := fun h0 => hb (by simp [h0])
  have : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
  nlinarith [sq_nonneg a]

private lemma caseB_collinear_finish (M : Matrix (Fin 4) (Fin 2) ℤ) (σ : Equiv.Perm (Fin 4))
    (s0 s1 s2 : ℤ) (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (v ua ub uc ud : Fin 2 → ℤ)
    (hvd : v 0 * M (σ 3) 0 + v 1 * M (σ 3) 1 = 1)
    (hpa : (cross2 ua (M (σ 0))) ^ 2 = ((Int.gcd (ua 0) (ua 1) : ℕ) : ℤ) ^ 2)
    (hpb : (cross2 ub (M (σ 1))) ^ 2 = ((Int.gcd (ub 0) (ub 1) : ℕ) : ℤ) ^ 2)
    (hpc : (cross2 uc (M (σ 2))) ^ 2 = ((Int.gcd (uc 0) (uc 1) : ℕ) : ℤ) ^ 2)
    (hab : cross2 ua ub = 0) (hac : cross2 ua uc = 0) (hbc : cross2 ub uc = 0)
    (hrd : ∀ j, M (σ 3) j = ua j + ub j + uc j)
    (hra : ∀ j, s0 * M (σ 0) j = ud j - ub j + uc j)
    (hrb : ∀ j, s1 * M (σ 1) j = ud j + ua j - uc j)
    (hrc : ∀ j, s2 * M (σ 2) j = ud j - ua j + ub j) : IsExceptional4x2Form M := by
  have hua : ua 0 * (-M (σ 3) 1) + ua 1 * M (σ 3) 0 = 0 := by
    rw [hrd 0, hrd 1]; dsimp [cross2] at hab hac; linear_combination -hab - hac
  have hub : ub 0 * (-M (σ 3) 1) + ub 1 * M (σ 3) 0 = 0 := by
    rw [hrd 0, hrd 1]; dsimp [cross2] at hab hbc; linear_combination hab - hbc
  have huc : uc 0 * (-M (σ 3) 1) + uc 1 * M (σ 3) 0 = 0 := by
    rw [hrd 0, hrd 1]; dsimp [cross2] at hac hbc; linear_combination hac + hbc
  have hne : (ua 0 ≠ 0 ∨ ua 1 ≠ 0) ∨ (ub 0 ≠ 0 ∨ ub 1 ≠ 0) ∨ (uc 0 ≠ 0 ∨ uc 1 ≠ 0) := by
    by_contra h; push Not at h
    rw [hrd 0, hrd 1, h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2] at hvd; omega
  set m : ℤ := ud 0 * (-M (σ 3) 1) + ud 1 * M (σ 3) 0
  have hmul (s a b : ℤ) : s * (a * (-M (σ 3) 1) + b * M (σ 3) 0) =
      (s * a) * (-M (σ 3) 1) + (s * b) * M (σ 3) 0 := by ring
  have h0 : s0 * (M (σ 0) 0 * (-M (σ 3) 1) + M (σ 0) 1 * M (σ 3) 0) = m := by
    rw [hmul, hra 0, hra 1]; dsimp [m]; rw [hrd 0, hrd 1]
    dsimp [cross2] at hab hac hbc; linear_combination -hab + hac + 2 * hbc
  have h1 : s1 * (M (σ 1) 0 * (-M (σ 3) 1) + M (σ 1) 1 * M (σ 3) 0) = m := by
    rw [hmul, hrb 0, hrb 1]; dsimp [m]; rw [hrd 0, hrd 1]
    dsimp [cross2] at hab hac hbc; linear_combination -hab - 2 * hac - hbc
  have h2 : s2 * (M (σ 2) 0 * (-M (σ 3) 1) + M (σ 2) 1 * M (σ 3) 0) = m := by
    rw [hmul, hrc 0, hrc 1]; dsimp [m]; rw [hrd 0, hrd 1]
    dsimp [cross2] at hab hac hbc; linear_combination 2 * hab + hac - hbc
  have h3sum : (3 : ℤ) ∣ s0 * (M (σ 0) 0 * v 0 + M (σ 0) 1 * v 1) +
      s1 * (M (σ 1) 0 * v 0 + M (σ 1) 1 * v 1) + s2 * (M (σ 2) 0 * v 0 + M (σ 2) 1 * v 1) :=
    ⟨ud 0 * v 0 + ud 1 * v 1, by
      linear_combination v 0 * (hra 0 + hrb 0 + hrc 0) + v 1 * (hra 1 + hrb 1 + hrc 1)⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![-M (σ 3) 1, v 0; M (σ 3) 0, v 1]
  have hdet : U.det = -1 := by simp [U, Matrix.det_fin_two]; linarith
  have hunit (u r : Fin 2 → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (hune : u 0 ≠ 0 ∨ u 1 ≠ 0)
      (hp : (cross2 u r) ^ 2 = ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) ^ 2)
      (hu0 : u 0 * (-M (σ 3) 1) + u 1 * M (σ 3) 0 = 0)
      (hr0 : s * (r 0 * (-M (σ 3) 1) + r 1 * M (σ 3) 0) = m) : m = 1 ∨ m = -1 := by
    set g : ℤ := (Int.gcd (u 0) (u 1) : ℤ)
    have hg_ne : g ≠ 0 := fun hg =>
      let hz := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg); hune.elim (· hz.1) (· hz.2)
    rcases dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left (u 0) (u 1)) (v 0))
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right (u 0) (u 1)) (v 1)) with ⟨t, ht⟩
    change u 0 * v 0 + u 1 * v 1 = g * t at ht; change (cross2 u r) ^ 2 = g ^ 2 at hp
    have hcr_eq : -(g * t) * (r 0 * (-M (σ 3) 1) + r 1 * M (σ 3) 0) = -cross2 u r := by
      dsimp [cross2]; linear_combination -(r 0 * v 0 + r 1 * v 1) * hu0 +
        (r 0 * (-M (σ 3) 1) + r 1 * M (σ 3) 0) * ht - (u 0 * r 1 - u 1 * r 0) * hvd
    have hsq : g ^ 2 * (t * m) ^ 2 = g ^ 2 * 1 := by
      have hssq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hm_eq : r 0 * (-M (σ 3) 1) + r 1 * M (σ 3) 0 = s * m := by
        linear_combination s * hr0 - (r 0 * (-M (σ 3) 1) + r 1 * M (σ 3) 0) * hssq
      rw [hm_eq] at hcr_eq
      have h1' : (g * t * s * m) ^ 2 = (cross2 u r) ^ 2 := by
        linear_combination (-(g * t * (s * m)) - cross2 u r) * hcr_eq
      rw [hp] at h1'; linear_combination h1' - g ^ 2 * t ^ 2 * m ^ 2 * hssq
    rcases sq_eq_one_iff.mp (mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hsq) with h | h <;>
      [rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨_, hm⟩ | ⟨_, hm⟩;
       rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show (-t) * m = 1 by linarith) with
         ⟨_, hm⟩ | ⟨_, hm⟩] <;> simp [hm]
  have hm : m = 1 ∨ m = -1 := hne.elim (fun h => hunit ua (M (σ 0)) s0 hs0 h hpa hua h0)
    (fun h => h.elim (fun h => hunit ub (M (σ 1)) s1 hs1 h hpb hub h1)
      (fun h => hunit uc (M (σ 2)) s2 hs2 h hpc huc h2))
  let P := signedPermOf4 σ ![m * s0, m * s1, m * s2, 1]
  have hms (s : ℤ) (hs : s = 1 ∨ s = -1) : m * s = 1 ∨ m * s = -1 := by
    rcases hm with h | h <;> rcases hs with rfl | rfl <;> simp [h]
  have hP : IsSignedPermMatrix P := isSignedPermMatrix_signedPermOf4 σ _ fun i => by
    fin_cases i <;> [exact hms _ hs0; exact hms _ hs1; exact hms _ hs2; exact Or.inl rfl]
  refine (isExceptional4x2Form_iff M).mpr ⟨P, U,
    m * s0 * (M (σ 0) 0 * v 0 + M (σ 0) 1 * v 1), m * s1 * (M (σ 1) 0 * v 0 + M (σ 1) 1 * v 1),
    m * s2 * (M (σ 2) 0 * v 0 + M (σ 2) 1 * v 1),
    hP, (isUnimodular_iff U).mpr (Or.inr hdet), ?_, ?_⟩
  · simp only [mul_assoc]
    rw [show ∀ a b c : ℤ, m * a + m * b + m * c = m * (a + b + c) by intros; ring]
    exact dvd_mul_of_dvd_right h3sum m
  · have hmsq : m * m = 1 := by rcases hm with hm | hm <;> simp [hm]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, show P * M = signedPermOf4 σ _ * M from rfl,
      signedPermOf4_mul_apply, signedPermOf4_mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.of_apply, one_mul, U] <;>
      first | ring1 | (linear_combination hvd) | (linear_combination m * h0 + hmsq) |
        (linear_combination m * h1 + hmsq) | (linear_combination m * h2 + hmsq)

private lemma collinear_pair_gives_third {ua ub uc ud ra rb : Fin 2 → ℤ}
    {ε1 ε2 ε3 ε4 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hε3 : ε3 = 1 ∨ ε3 = -1) (hε4 : ε4 = 1 ∨ ε4 = -1) (hdiff : ε1 * ε2 = -(ε3 * ε4))
    (ha_ne : ua 0 ≠ 0 ∨ ua 1 ≠ 0) (hb_ne : ub 0 ≠ 0 ∨ ub 1 ≠ 0) (hab : cross2 ua ub = 0)
    (hpa : (cross2 ua ra) ^ 2 = ((Int.gcd (ua 0) (ua 1) : ℕ) : ℤ) ^ 2)
    (hpb : (cross2 ub rb) ^ 2 = ((Int.gcd (ub 0) (ub 1) : ℕ) : ℤ) ^ 2)
    (hra_col : cross2 ua (fun j => ra j - ε1 * uc j - ε2 * ud j) = 0)
    (hrb_col : cross2 ub (fun j => rb j - ε3 * uc j - ε4 * ud j) = 0) :
    (cross2 ua uc = 0 ∧ cross2 ub uc = 0) ∨ (cross2 ua ud = 0 ∧ cross2 ub ud = 0) := by
  set ga : ℤ := (Int.gcd (ua 0) (ua 1) : ℤ); set gb : ℤ := (Int.gcd (ub 0) (ub 1) : ℤ)
  change (cross2 ua ra) ^ 2 = ga ^ 2 at hpa; change (cross2 ub rb) ^ 2 = gb ^ 2 at hpb
  have hga_ne : ga ≠ 0 := fun hg =>
    let hz := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg); ha_ne.elim (· hz.1) (· hz.2)
  have hgb_ne : gb ≠ 0 := fun hg =>
    let hz := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg); hb_ne.elim (· hz.1) (· hz.2)
  rcases exists_prim_factor ha_ne with ⟨wa0, wa1, hwa0, hwa1, hgwa⟩
  rcases exists_prim_factor hb_ne with ⟨wb0, wb1, hwb0, hwb1, hgwb⟩
  have hw_cr : wa0 * wb1 = wa1 * wb0 := by
    have h : (ga * gb) * (wa0 * wb1 - wa1 * wb0) = 0 := by
      dsimp only [cross2] at hab
      linear_combination hab - gb * wb1 * hwa0 + gb * wb0 * hwa1 - ua 0 * hwb1 + ua 1 * hwb0
    linarith [(mul_eq_zero.mp h).resolve_left (mul_ne_zero hga_ne hgb_ne)]
  rcases primitive_collinear_eq_pm hgwa hgwb hw_cr with ⟨δ, hδ, hwb0', hwb1'⟩
  let w : Fin 2 → ℤ := ![wa0, wa1]
  set x : ℤ := cross2 w uc; set y : ℤ := cross2 w ud
  have hcr_a : cross2 ua ra = ga * (ε1 * x + ε2 * y) := by
    dsimp only [cross2, w, x, y] at hra_col ⊢; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hra_col + (ε1 * uc 1 + ε2 * ud 1) * hwa0 - (ε1 * uc 0 + ε2 * ud 0) * hwa1
  have hcr_b : cross2 ub rb = gb * δ * (ε3 * x + ε4 * y) := by
    dsimp only [cross2, w, x, y] at hrb_col ⊢; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hrb_col + (ε3 * uc 1 + ε4 * ud 1) * (hwb0 + gb * hwb0') -
      (ε3 * uc 0 + ε4 * ud 0) * (hwb1 + gb * hwb1')
  have hsq1 : (ε1 * x + ε2 * y) ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hga_ne) (by
    linear_combination -(ga * (ε1 * x + ε2 * y) + cross2 ua ra) * hcr_a + hpa)
  have hsq2 : (ε3 * x + ε4 * y) ^ 2 = 1 := by
    have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
    exact mul_left_cancel₀ (pow_ne_zero 2 hgb_ne) (by
      linear_combination -gb ^ 2 * (ε3 * x + ε4 * y) ^ 2 * hδ2 -
        (gb * δ * (ε3 * x + ε4 * y) + cross2 ub rb) * hcr_b + hpb)
  have hxy : x = 0 ∨ y = 0 := by
    have h1 := sq_eq_one_iff.mp hsq1; have h2 := sq_eq_one_iff.mp hsq2
    rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;>
      rcases hε3 with rfl | rfl <;> rcases hε4 with rfl | rfl <;> omega
  have hlift (z : Fin 2 → ℤ) (hz : cross2 w z = 0) : cross2 ua z = 0 ∧ cross2 ub z = 0 := by
    dsimp only [cross2, w] at hz ⊢; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
    exact ⟨by linear_combination ga * hz + z 1 * hwa0 - z 0 * hwa1,
      by linear_combination gb * δ * hz + z 1 * (hwb0 + gb * hwb0') - z 0 * (hwb1 + gb * hwb1')⟩
  exact hxy.elim (fun h => Or.inl (hlift uc h)) (fun h => Or.inr (hlift ud h))

private lemma triple_nonzero_magic_contradiction {ga gb gc Aab Aac Abc s1 s2 s3 : ℤ}
    (hga : 1 ≤ ga) (hgb : 1 ≤ gb) (hgc : 1 ≤ gc)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (h1 : ga ^ 2 * gb ^ 2 ≤ Aab ^ 2) (h2 : ga ^ 2 * gc ^ 2 ≤ Aac ^ 2)
    (h3 : gb ^ 2 * gc ^ 2 ≤ Abc ^ 2)
    (hm : ga ^ 2 + gb ^ 2 + gc ^ 2 =
      Aab ^ 2 + Aac ^ 2 + Abc ^ 2 + (s1 * Aab + s2 * Aac + s3 * Abc) ^ 2) : False := by
  have ⟨h1a, h1b, h1c⟩ : 1 ≤ ga ^ 2 ∧ 1 ≤ gb ^ 2 ∧ 1 ≤ gc ^ 2 :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have ⟨hle1, hle2, hle3⟩ : ga ^ 2 ≤ Aab ^ 2 ∧ gb ^ 2 ≤ Abc ^ 2 ∧ gc ^ 2 ≤ Aac ^ 2 :=
    ⟨le_trans (by nlinarith [sq_nonneg ga]) h1, le_trans (by nlinarith [sq_nonneg gb]) h3,
     le_trans (by nlinarith [sq_nonneg gc]) h2⟩
  have hsum0 : s1 * Aab + s2 * Aac + s3 * Abc = 0 := by nlinarith
  have ⟨h1', h2', h3'⟩ : (Aab = 1 ∨ Aab = -1) ∧ (Aac = 1 ∨ Aac = -1) ∧ (Abc = 1 ∨ Abc = -1) :=
    ⟨sq_eq_one_iff.mp (by nlinarith), sq_eq_one_iff.mp (by nlinarith),
     sq_eq_one_iff.mp (by nlinarith)⟩
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> rcases h3' with rfl | rfl <;> omega

private lemma four_nonzero_magic_contradiction {g0 g1 g2 g3 A01 A02 A03 A12 A13 A23 : ℤ}
    (h0 : 1 ≤ g0) (h1 : 1 ≤ g1) (h2 : 1 ≤ g2) (h3 : 1 ≤ g3)
    (s01 : g0 ^ 2 * g1 ^ 2 ≤ A01 ^ 2) (s02 : g0 ^ 2 * g2 ^ 2 ≤ A02 ^ 2)
    (s03 : g0 ^ 2 * g3 ^ 2 ≤ A03 ^ 2) (s12 : g1 ^ 2 * g2 ^ 2 ≤ A12 ^ 2)
    (s23 : g2 ^ 2 * g3 ^ 2 ≤ A23 ^ 2)
    (hm : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2 =
      A01 ^ 2 + A02 ^ 2 + A03 ^ 2 + A12 ^ 2 + A13 ^ 2 + A23 ^ 2 +
        (A01 + A02 + A03 + A12 - A13 + A23) ^ 2) : False := by
  have ⟨q0, q1, q2, q3⟩ : 1 ≤ g0 ^ 2 ∧ 1 ≤ g1 ^ 2 ∧ 1 ≤ g2 ^ 2 ∧ 1 ≤ g3 ^ 2 :=
    ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have ⟨l0, l1, l2, l3, l4⟩ :
      g0 ^ 2 ≤ A01 ^ 2 ∧ g1 ^ 2 ≤ A12 ^ 2 ∧ g2 ^ 2 ≤ A23 ^ 2 ∧ g3 ^ 2 ≤ A03 ^ 2 ∧ 1 ≤ A02 ^ 2 :=
    ⟨le_trans (by nlinarith [sq_nonneg g0]) s01, le_trans (by nlinarith [sq_nonneg g1]) s12,
     le_trans (by nlinarith [sq_nonneg g2]) s23, le_trans (by nlinarith [sq_nonneg g3]) s03,
     le_trans (by nlinarith) s02⟩
  linarith [sq_nonneg A13, sq_nonneg (A01 + A02 + A03 + A12 - A13 + A23)]

private lemma zero_u_gives_zero_cross {ua ub uc : Fin 2 → ℤ} {s1 s2 s3 : ℤ}
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hm : ((Int.gcd (ua 0) (ua 1) : ℕ) : ℤ) ^ 2 + ((Int.gcd (ub 0) (ub 1) : ℕ) : ℤ) ^ 2 +
      ((Int.gcd (uc 0) (uc 1) : ℕ) : ℤ) ^ 2 =
      cross2 ua ub ^ 2 + cross2 ua uc ^ 2 + cross2 ub uc ^ 2 +
        (s1 * cross2 ua ub + s2 * cross2 ua uc + s3 * cross2 ub uc) ^ 2) :
    cross2 ua ub = 0 ∨ cross2 ua uc = 0 ∨ cross2 ub uc = 0 := by
  by_contra h; push Not at h; rcases h with ⟨hab, hac, hbc⟩
  have hne (u v : Fin 2 → ℤ) (huv : cross2 u v ≠ 0) : 1 ≤ ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) :=
    have : ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) ≠ 0 := fun hg =>
      let ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg)
      huv (by simp [cross2, h0, h1])
    by omega
  exact triple_nonzero_magic_contradiction (hne ua ub hab)
    (hne ub ua fun h0 => hab (by dsimp [cross2] at *; linarith))
    (hne uc ua fun h0 => hac (by dsimp [cross2] at *; linarith)) hs1 hs2 hs3
    (by simpa [mul_pow] using sq_le_sq_of_dvd_ne_zero hab (dvd_cross2_gcd ua ub))
    (by simpa [mul_pow] using sq_le_sq_of_dvd_ne_zero hac (dvd_cross2_gcd ua uc))
    (by simpa [mul_pow] using sq_le_sq_of_dvd_ne_zero hbc (dvd_cross2_gcd ub uc)) hm

private lemma exceptional_of_four_lines_mod3 (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3)
    (hno_col : ∀ i j : Fin 4, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ¬ ((3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1)) :
    IsExceptional4x2Form M := by
  have hndiv3 : ¬ RowDivBy M 3 := fun h3 => hgt3 (four_by_two_three_div_row M hnz hnl h3)
  have hrow_ne3 : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1) := fun i ⟨h0, h1⟩ =>
    hndiv3 ((rowDivBy_iff M 3).mpr ⟨i, fun j => by fin_cases j <;> [exact h0; exact h1]⟩)
  let f : Fin 4 → Fin 4 := fun i => projLineMod3 (M i 0) (M i 1)
  have hf_inj : Function.Injective f := fun i j heq => by
    by_contra hij
    rcases projLineMod3_eq_imp_collinear (hrow_ne3 i) (hrow_ne3 j) heq with ⟨ε, hε, h0, h1⟩
    exact hno_col i j hij ε hε ⟨h0, h1⟩
  let σ := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).symm
  have hσ_line : ∀ k : Fin 4, projLineMod3 (M (σ k) 0) (M (σ k) 1) = k :=
    (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).apply_symm_apply
  choose ε hε hε_spec using fun k : Fin 4 =>
    exists_sign_for_projLine (M (σ k) 0) (M (σ k) 1) (hrow_ne3 (σ k))
  let P := signedPermOf4 σ ε; have hP := isSignedPermMatrix_signedPermOf4 σ ε hε
  apply isExceptional4x2Form_of_signedPerm_mul hP; let M₁ := P * M
  rcases signedPerm_preserves hP hnz hnl hgt3 with ⟨_, _, hgt3₁⟩
  have hM₁ : ∀ i j, M₁ i j = ε i * M (σ i) j := signedPermOf4_mul_apply σ ε M
  have hm0 : M₁ 0 0 % 3 = 0 ∧ M₁ 0 1 % 3 = 1 := by simpa [hM₁] using (hε_spec 0).1 (hσ_line 0)
  have hm1 : M₁ 1 0 % 3 = 1 ∧ M₁ 1 1 % 3 = 1 := by simpa [hM₁] using (hε_spec 1).2.1 (hσ_line 1)
  have hm2 : M₁ 2 0 % 3 = 1 ∧ M₁ 2 1 % 3 = 2 := by simpa [hM₁] using (hε_spec 2).2.2.1 (hσ_line 2)
  have hm3 : M₁ 3 0 % 3 = 1 ∧ M₁ 3 1 % 3 = 0 := by simpa [hM₁] using (hε_spec 3).2.2.2 (hσ_line 3)
  let s0 : Fin 2 → ℤ := fun j => M₁ 1 j + M₁ 2 j + M₁ 3 j
  let s1 : Fin 2 → ℤ := fun j => M₁ 0 j + M₁ 2 j - M₁ 3 j
  let s2 : Fin 2 → ℤ := fun j => M₁ 0 j - M₁ 1 j + M₁ 3 j
  let s3 : Fin 2 → ℤ := fun j => M₁ 0 j + M₁ 1 j - M₁ 2 j
  let u0 : Fin 2 → ℤ := fun j => s0 j / 3; let u1 : Fin 2 → ℤ := fun j => s1 j / 3
  let u2 : Fin 2 → ℤ := fun j => s2 j / 3; let u3 : Fin 2 → ℤ := fun j => s3 j / 3
  have hd3 (f : Fin 2 → ℤ) (h0 : f 0 % 3 = 0) (h1 : f 1 % 3 = 0) : ∀ j, 3 * (f j / 3) = f j :=
    Fin.forall_fin_two.mpr ⟨Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr h0),
      Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr h1)⟩
  have hu0_eq : ∀ j, 3 * u0 j = s0 j := hd3 s0 (by dsimp [s0]; omega) (by dsimp [s0]; omega)
  have hu1_eq : ∀ j, 3 * u1 j = s1 j := hd3 s1 (by dsimp [s1]; omega) (by dsimp [s1]; omega)
  have hu2_eq : ∀ j, 3 * u2 j = s2 j := hd3 s2 (by dsimp [s2]; omega) (by dsimp [s2]; omega)
  have hu3_eq : ∀ j, 3 * u3 j = s3 j := hd3 s3 (by dsimp [s3]; omega) (by dsimp [s3]; omega)
  have hr0 : ∀ j, M₁ 0 j = u1 j + u2 j + u3 j := fun j => by
    have := hu1_eq j; have := hu2_eq j; have := hu3_eq j; dsimp [s1, s2, s3] at *; omega
  have hr1 : ∀ j, M₁ 1 j = u0 j - u2 j + u3 j := fun j => by
    have := hu0_eq j; have := hu2_eq j; have := hu3_eq j; dsimp [s0, s2, s3] at *; omega
  have hr2 : ∀ j, M₁ 2 j = u0 j + u1 j - u3 j := fun j => by
    have := hu0_eq j; have := hu1_eq j; have := hu3_eq j; dsimp [s0, s1, s3] at *; omega
  have hr3 : ∀ j, M₁ 3 j = u0 j - u1 j + u2 j := fun j => by
    have := hu0_eq j; have := hu1_eq j; have := hu2_eq j; dsimp [s0, s1, s2] at *; omega
  have hex_loop : ∀ (sk uk rk : Fin 2 → ℤ) (h3k : ∀ j, 3 * uk j = sk j)
      (hhom : SACGHom M₁ !![sk 0, sk 1; rk 0, rk 1]),
      ∃ v : Fin 2 → ℤ, (v 0 * uk 0 + v 1 * uk 1 = 0) ∧ (v 0 * rk 0 + v 1 * rk 1 = 1) := by
    intro sk uk rk h3k hhom
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![sk 0, sk 1; rk 0, rk 1]
    have hlB : SACGLoop B := sacgLoop_of_hom_2x2_three_div hgt3₁ hhom
      ((rowDivBy_iff B 3).mpr ⟨0, Fin.forall_fin_two.mpr
        ⟨⟨uk 0, by simp [B, h3k 0]⟩, ⟨uk 1, by simp [B, h3k 1]⟩⟩⟩)
    rcases (sacgLoop_iff_exists_coeff B).mp hlB with ⟨k, v, hv⟩; fin_cases k
    · exact (not_one_of_dvd_three_comb ⟨uk 0, (h3k 0).symm⟩ ⟨uk 1, (h3k 1).symm⟩
        (by simpa [Fin.sum_univ_two, B] using hv 0)).elim
    · have h0 : v 0 * (3 * uk 0) + v 1 * (3 * uk 1) = 0 := by
        simpa [Fin.sum_univ_two, B, ← h3k 0, ← h3k 1] using hv 0
      exact ⟨v, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linarith),
        by simpa [Fin.sum_univ_two, B] using hv 1⟩
  obtain ⟨v0, hvu0, hvr0⟩ := hex_loop s0 u0 (M₁ 0) hu0_eq (sacgHom_of_signedRowMerge M₁ _
    ![1, 0, 0, 0] (fun _ => 1) (fun _ => Or.inl rfl)
    (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, s0]))
  obtain ⟨v1, hvu1, hvr1⟩ := hex_loop s1 u1 (M₁ 1) hu1_eq (sacgHom_of_signedRowMerge M₁ _
    ![0, 1, 0, 0] ![1, 1, 1, -1] (fun i => by fin_cases i <;> decide)
    (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, s1] <;> ring))
  obtain ⟨v2, hvu2, hvr2⟩ := hex_loop s2 u2 (M₁ 2) hu2_eq (sacgHom_of_signedRowMerge M₁ _
    ![0, 0, 1, 0] ![1, -1, 1, 1] (fun i => by fin_cases i <;> decide)
    (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, s2] <;> ring))
  obtain ⟨v3, hvu3, hvr3⟩ := hex_loop s3 u3 (M₁ 3) hu3_eq (sacgHom_of_signedRowMerge M₁ _
    ![0, 0, 0, 1] ![1, 1, -1, 1] (fun i => by fin_cases i <;> decide)
    (fun k j => by fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, s3] <;> ring))
  have hp0 := cross_sq_eq_gcd_sq hvu0 hvr0; have hp1 := cross_sq_eq_gcd_sq hvu1 hvr1
  have hp2 := cross_sq_eq_gcd_sq hvu2 hvr2; have hp3 := cross_sq_eq_gcd_sq hvu3 hvr3
  set g0 : ℤ := (Int.gcd (u0 0) (u0 1) : ℤ); set g1 : ℤ := (Int.gcd (u1 0) (u1 1) : ℤ)
  set g2 : ℤ := (Int.gcd (u2 0) (u2 1) : ℤ); set g3 : ℤ := (Int.gcd (u3 0) (u3 1) : ℤ)
  set A01 := cross2 u0 u1; set A02 := cross2 u0 u2; set A03 := cross2 u0 u3
  set A12 := cross2 u1 u2; set A13 := cross2 u1 u3; set A23 := cross2 u2 u3
  have hmagic : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2 =
      A01 ^ 2 + A02 ^ 2 + A03 ^ 2 + A12 ^ 2 + A13 ^ 2 + A23 ^ 2 +
        (A01 + A02 + A03 + A12 - A13 + A23) ^ 2 := by
    rw [← hp0, ← hp1, ← hp2, ← hp3]; dsimp only [A01, A02, A03, A12, A13, A23, cross2]
    rw [hr0 0, hr0 1, hr1 0, hr1 1, hr2 0, hr2 1, hr3 0, hr3 1]; ring
  have hneg_hp : ∀ (u r : Fin 2 → ℤ), cross2 u r ^ 2 = ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) ^ 2 →
      cross2 (fun j => -u j) r ^ 2 = ((Int.gcd (-u 0) (-u 1) : ℕ) : ℤ) ^ 2 := fun u r h => by
    rw [Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm, ← h]; dsimp [cross2]; ring
  have hsym (u v : Fin 2 → ℤ) (h : cross2 u v = 0) : cross2 v u = 0 := by
    dsimp [cross2] at *; linarith
  have hneg : ∀ u v, cross2 u v = 0 →
      cross2 u (fun j => -v j) = 0 ∧ cross2 (fun j => -u j) v = 0 := fun _ _ h => by
    dsimp [cross2] at *; exact ⟨by linear_combination -h, by linear_combination -h⟩
  suffices htri : (A12 = 0 ∧ A13 = 0 ∧ A23 = 0) ∨ (A02 = 0 ∧ A03 = 0 ∧ A23 = 0) ∨
      (A01 = 0 ∧ A03 = 0 ∧ A13 = 0) ∨ (A01 = 0 ∧ A02 = 0 ∧ A12 = 0) by
    rcases htri with ⟨h12, h13, h23⟩ | ⟨h02, h03, h23⟩ | ⟨h01, h03, h13⟩ | ⟨h01, h02, h12⟩
    · let τ := Equiv.swap (0 : Fin 4) 3
      have hτ : τ 0 = 3 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ 3 = 0 := by decide
      exact caseB_collinear_finish M₁ τ 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) v0 u3 u1 u2 u0
        (by simpa [hτ.2.2.2] using hvr0) (by simpa [hτ.1] using hp3) (by simpa [hτ.2.1] using hp1)
        (by simpa [hτ.2.2.1] using hp2) (hsym _ _ h13) (hsym _ _ h23) h12
        (fun j => by rw [hτ.2.2.2, hr0 j]; ring) (fun j => by rw [hτ.1, hr3 j]; ring)
        (fun j => by rw [hτ.2.1, hr1 j]; ring) (fun j => by rw [hτ.2.2.1, hr2 j]; ring)
    · let τ := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 2)
      have hτ : τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 3 ∧ τ 3 = 1 := by decide
      exact caseB_collinear_finish M₁ τ 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        v1 u0 (fun j => -u2 j) u3 u1 (by simpa [hτ.2.2.2] using hvr1) (by simpa [hτ.1] using hp0)
        (by simpa [hτ.2.1] using hneg_hp u2 (M₁ 2) hp2) (by simpa [hτ.2.2.1] using hp3)
        (hneg _ _ h02).1 h03 (hneg _ _ h23).2 (fun j => by rw [hτ.2.2.2, hr1 j]; ring)
        (fun j => by rw [hτ.1, hr0 j]; ring) (fun j => by rw [hτ.2.1, hr2 j]; ring)
        (fun j => by rw [hτ.2.2.1, hr3 j]; ring)
    · let τ := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)
      have hτ : τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 1 ∧ τ 3 = 2 := by decide
      exact caseB_collinear_finish M₁ τ 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        v2 u0 (fun j => -u3 j) u1 u2 (by simpa [hτ.2.2.2] using hvr2) (by simpa [hτ.1] using hp0)
        (by simpa [hτ.2.1] using hneg_hp u3 (M₁ 3) hp3) (by simpa [hτ.2.2.1] using hp1)
        (hneg _ _ h03).1 h01 (hneg _ _ (hsym _ _ h13)).2 (fun j => by rw [hτ.2.2.2, hr2 j]; ring)
        (fun j => by rw [hτ.1, hr0 j]; ring) (fun j => by rw [hτ.2.1, hr3 j]; ring)
        (fun j => by rw [hτ.2.2.1, hr1 j]; ring)
    · exact caseB_collinear_finish M₁ (Equiv.refl _) 1 1 (-1) (Or.inl rfl) (Or.inl rfl)
        (Or.inr rfl) v3 u0 (fun j => -u1 j) u2 u3 (by simpa using hvr3) (by simpa using hp0)
        (by simpa using hneg_hp u1 (M₁ 1) hp1) (by simpa using hp2) (hneg _ _ h01).1 h02
        (hneg _ _ h12).2 (fun j => by dsimp; rw [hr3 j]; ring) (fun j => by dsimp; rw [hr0 j]; ring)
        (fun j => by dsimp; rw [hr1 j]; ring) (fun j => by dsimp; rw [hr2 j]; ring)
  have hz0 (u : Fin 2 → ℤ) (hg : ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) = 0) : u 0 = 0 ∧ u 1 = 0 :=
    Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg)
  have hne_g (u : Fin 2 → ℤ) (hg : ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; exact hg (by simp [h.1, h.2])
  by_cases hg0 : g0 = 0
  · rcases hz0 u0 hg0 with ⟨a, b⟩
    have hz : A01 = 0 ∧ A02 = 0 ∧ A03 = 0 := by simp [A01, A02, A03, cross2, a, b]
    rw [hg0, hz.1, hz.2.1, hz.2.2] at hmagic
    rcases zero_u_gives_zero_cross (ua := u1) (ub := u2) (uc := u3) (s1 := 1) (s2 := -1) (s3 := 1)
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by linarith) with h | h | h <;>
      [exact Or.inr (Or.inr (Or.inr ⟨hz.1, hz.2.1, h⟩));
       exact Or.inr (Or.inr (Or.inl ⟨hz.1, hz.2.2, h⟩));
       exact Or.inr (Or.inl ⟨hz.2.1, hz.2.2, h⟩)]
  by_cases hg1 : g1 = 0
  · rcases hz0 u1 hg1 with ⟨a, b⟩
    have hz : A01 = 0 ∧ A12 = 0 ∧ A13 = 0 := by simp [A01, A12, A13, cross2, a, b]
    rw [hg1, hz.1, hz.2.1, hz.2.2] at hmagic
    rcases zero_u_gives_zero_cross (ua := u0) (ub := u2) (uc := u3) (s1 := 1) (s2 := 1) (s3 := 1)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by linarith) with h | h | h <;>
      [exact Or.inr (Or.inr (Or.inr ⟨hz.1, h, hz.2.1⟩));
       exact Or.inr (Or.inr (Or.inl ⟨hz.1, h, hz.2.2⟩)); exact Or.inl ⟨hz.2.1, hz.2.2, h⟩]
  by_cases hg2 : g2 = 0
  · rcases hz0 u2 hg2 with ⟨a, b⟩
    have hz : A02 = 0 ∧ A12 = 0 ∧ A23 = 0 := by simp [A02, A12, A23, cross2, a, b]
    rw [hg2, hz.1, hz.2.1, hz.2.2] at hmagic
    rcases zero_u_gives_zero_cross (ua := u0) (ub := u1) (uc := u3) (s1 := 1) (s2 := 1) (s3 := -1)
      (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by linarith) with h | h | h <;>
      [exact Or.inr (Or.inr (Or.inr ⟨h, hz.1, hz.2.1⟩));
       exact Or.inr (Or.inl ⟨hz.1, h, hz.2.2⟩); exact Or.inl ⟨hz.2.1, h, hz.2.2⟩]
  by_cases hg3 : g3 = 0
  · rcases hz0 u3 hg3 with ⟨a, b⟩
    have hz : A03 = 0 ∧ A13 = 0 ∧ A23 = 0 := by simp [A03, A13, A23, cross2, a, b]
    rw [hg3, hz.1, hz.2.1, hz.2.2] at hmagic
    rcases zero_u_gives_zero_cross (ua := u0) (ub := u1) (uc := u2) (s1 := 1) (s2 := 1) (s3 := 1)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by linarith) with h | h | h <;>
      [exact Or.inr (Or.inr (Or.inl ⟨h, hz.1, hz.2.1⟩));
       exact Or.inr (Or.inl ⟨h, hz.1, hz.2.2⟩); exact Or.inl ⟨h, hz.2.1, hz.2.2⟩]
  have hsome0 : A01 = 0 ∨ A02 = 0 ∨ A03 = 0 ∨ A12 = 0 ∨ A13 = 0 ∨ A23 = 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨h01, h02, h03, h12, _, h23⟩
    have hsq (u v : Fin 2 → ℤ) (h : cross2 u v ≠ 0) : ((Int.gcd (u 0) (u 1) : ℕ) : ℤ) ^ 2 *
        ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) ^ 2 ≤ cross2 u v ^ 2 := by
      simpa [mul_pow] using sq_le_sq_of_dvd_ne_zero h (dvd_cross2_gcd u v)
    exact four_nonzero_magic_contradiction (by omega) (by omega) (by omega) (by omega)
      (hsq u0 u1 h01) (hsq u0 u2 h02) (hsq u0 u3 h03) (hsq u1 u2 h12) (hsq u2 u3 h23) hmagic
  have hsub_col (u v r c d : Fin 2 → ℤ) (e1 e2 s : ℤ) (huv : cross2 u v = 0)
      (heq : ∀ j, r j - e1 * c j - e2 * d j = s * v j) :
      cross2 u (fun j => r j - e1 * c j - e2 * d j) = 0 := by
    dsimp only [cross2] at huv ⊢; rw [heq 0, heq 1]; linear_combination s * huv
  have hu0_ne := hne_g u0 hg0; have hu1_ne := hne_g u1 hg1
  have hu2_ne := hne_g u2 hg2; have hu3_ne := hne_g u3 hg3
  rcases hsome0 with h01 | h02 | h03 | h12 | h13 | h23
  · rcases collinear_pair_gives_third (ua := u0) (ub := u1) (uc := u2) (ud := u3) (ra := M₁ 0)
      (rb := M₁ 1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num) hu0_ne hu1_ne
      h01 hp0 hp1 (hsub_col u0 u1 _ _ _ 1 1 1 h01 fun j => by rw [hr0 j]; ring)
      (hsub_col u1 u0 _ _ _ (-1) 1 1 (hsym _ _ h01) fun j => by rw [hr1 j]; ring) with
      ⟨h02, h12⟩ | ⟨h03, h13⟩ <;> [exact Or.inr (Or.inr (Or.inr ⟨h01, h02, h12⟩));
      exact Or.inr (Or.inr (Or.inl ⟨h01, h03, h13⟩))]
  · rcases collinear_pair_gives_third (ua := u0) (ub := u2) (uc := u1) (ud := u3) (ra := M₁ 0)
      (rb := M₁ 2) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) hu0_ne hu2_ne
      h02 hp0 hp2 (hsub_col u0 u2 _ _ _ 1 1 1 h02 fun j => by rw [hr0 j]; ring)
      (hsub_col u2 u0 _ _ _ 1 (-1) 1 (hsym _ _ h02) fun j => by rw [hr2 j]; ring) with
      ⟨h01, h21⟩ | ⟨h03, h23⟩ <;> [exact Or.inr (Or.inr (Or.inr ⟨h01, h02, hsym _ _ h21⟩));
      exact Or.inr (Or.inl ⟨h02, h03, h23⟩)]
  · rcases collinear_pair_gives_third (ua := u0) (ub := u3) (uc := u1) (ud := u2) (ra := M₁ 0)
      (rb := M₁ 3) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num) hu0_ne hu3_ne
      h03 hp0 hp3 (hsub_col u0 u3 _ _ _ 1 1 1 h03 fun j => by rw [hr0 j]; ring)
      (hsub_col u3 u0 _ _ _ (-1) 1 1 (hsym _ _ h03) fun j => by rw [hr3 j]; ring) with
      ⟨h01, h31⟩ | ⟨h02, h32⟩ <;> [exact Or.inr (Or.inr (Or.inl ⟨h01, h03, hsym _ _ h31⟩));
      exact Or.inr (Or.inl ⟨h02, h03, hsym _ _ h32⟩)]
  · rcases collinear_pair_gives_third (ua := u1) (ub := u2) (uc := u0) (ud := u3) (ra := M₁ 1)
      (rb := M₁ 2) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) hu1_ne hu2_ne
      h12 hp1 hp2 (hsub_col u1 u2 _ _ _ 1 1 (-1) h12 fun j => by rw [hr1 j]; ring)
      (hsub_col u2 u1 _ _ _ 1 (-1) 1 (hsym _ _ h12) fun j => by rw [hr2 j]; ring) with
      ⟨h10, h20⟩ | ⟨h13, h23⟩ <;> [exact Or.inr (Or.inr (Or.inr ⟨hsym _ _ h10, hsym _ _ h20, h12⟩));
      exact Or.inl ⟨h12, h13, h23⟩]
  · rcases collinear_pair_gives_third (ua := u1) (ub := u3) (uc := u0) (ud := u2) (ra := M₁ 1)
      (rb := M₁ 3) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num) hu1_ne hu3_ne
      h13 hp1 hp3 (hsub_col u1 u3 _ _ _ 1 (-1) 1 h13 fun j => by rw [hr1 j]; ring)
      (hsub_col u3 u1 _ _ _ 1 1 (-1) (hsym _ _ h13) fun j => by rw [hr3 j]; ring) with
      ⟨h10, h30⟩ | ⟨h12, h32⟩ <;> [exact Or.inr (Or.inr (Or.inl ⟨hsym _ _ h10, hsym _ _ h30, h13⟩));
      exact Or.inl ⟨h12, h13, hsym _ _ h32⟩]
  · rcases collinear_pair_gives_third (ua := u2) (ub := u3) (uc := u0) (ud := u1) (ra := M₁ 2)
      (rb := M₁ 3) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num) hu2_ne hu3_ne
      h23 hp2 hp3 (hsub_col u2 u3 _ _ _ 1 1 (-1) h23 fun j => by rw [hr2 j]; ring)
      (hsub_col u3 u2 _ _ _ 1 (-1) 1 (hsym _ _ h23) fun j => by rw [hr3 j]; ring) with
      ⟨h20, h30⟩ | ⟨h21, h31⟩ <;> [exact Or.inr (Or.inl ⟨hsym _ _ h20, hsym _ _ h30, h23⟩);
      exact Or.inl ⟨hsym _ _ h21, hsym _ _ h31, h23⟩]

/-! ### Part 7: Theorem 2.10 (`four_by_two_chromaticNumber`) -/

private lemma exceptional_of_not_le_three (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnl : ¬ SACGLoop M) (hgt3 : ¬ SACGChromaticNumber M ≤ 3) :
    IsExceptional4x2Form M := by
  by_cases hdup : ∃ i j : Fin 4, i ≠ j ∧
      ((M i 0 = M j 0 ∧ M i 1 = M j 1) ∨ (M i 0 = -M j 0 ∧ M i 1 = -M j 1))
  · exact exceptional_of_dup_row M hnz hnl hgt3 hdup
  · by_cases hcol : ∃ i j : Fin 4, i ≠ j ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1
    · exact exceptional_of_collinear_mod3 M hnz hnl hgt3 (fun i j hij h => hdup ⟨i, j, hij, h⟩) hcol
    · exact exceptional_of_four_lines_mod3 M hnz hnl hgt3
        (fun i j hij ε hε h => hcol ⟨i, j, hij, ε, hε, h.1, h.2⟩)

/-- A non-bipartite loopless `4 × 2` integer Heuberger matrix without zero rows that is not in
exceptional `4 × 2` form has SACG chromatic number `3`. -/
theorem four_by_two_chromaticNumber_eq_three_of_not_exceptional (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) (hnz : ¬ HasZeroRow M)
    (hne : ¬ IsExceptional4x2Form M) : SACGChromaticNumber M = 3 :=
  sacgChromaticNumber_eq_three_of_le_three (by decide) hnb
    (not_not.mp fun hgt3 => hne (exceptional_of_not_le_three M hnz hnl hgt3))

/-- A non-bipartite loopless `4 × 2` integer Heuberger matrix without zero rows has SACG chromatic
number `4` iff it is in exceptional `4 × 2` form. -/
theorem four_by_two_chromaticNumber_eq_four_iff (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) (hnz : ¬ HasZeroRow M) :
    SACGChromaticNumber M = 4 ↔ IsExceptional4x2Form M :=
  ⟨fun hchi => by_contra fun hne => by
    rw [four_by_two_chromaticNumber_eq_three_of_not_exceptional M hnb hnl hnz hne] at hchi
    norm_num at hchi, isExceptional4x2Form_chromaticNumber_eq_four hnl⟩

/-- Complete chromatic-number classification for non-bipartite loopless `4 × 2` integer Heuberger
matrices without zero rows. -/
theorem four_by_two_chromaticNumber (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) (hnz : ¬ HasZeroRow M) :
    (SACGChromaticNumber M = 4 ↔ IsExceptional4x2Form M) ∧
    (¬ IsExceptional4x2Form M → SACGChromaticNumber M = 3) :=
  ⟨four_by_two_chromaticNumber_eq_four_iff M hnb hnl hnz,
   four_by_two_chromaticNumber_eq_three_of_not_exceptional M hnb hnl hnz⟩

end

end Papers.arxiv_2511_03028
