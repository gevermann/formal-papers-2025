module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.SheekeyNuclearGtHalf
public import Papers.arxiv_2511_05084.LSSNuclearParams

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Norm.Basic

/-!
# New MRD Codes for `n / 2 < k ≤ n - 1` (Final Theorem)

Formalizes the Final Theorem (`newmain.tex:1087-1094`) of
*Adjoint and duality for rank-metric codes in a skew polynomial framework*
(`arXiv:2511.05084v1`):

1. `sheekeyCode_new_mrd_gt_half` (Part 1): for `n / 2 < k ≤ n - 1` and `¬ Nat.gcd n s ∣ e`,
   `S_{n,s,k}(0, ρ, F)` yields an MRD code whose nuclear parameters do not belong to any of the
   previously known Families I--V in Table 1 (`IsKnownTable1NuclearParams`).
2. `lssCode_new_mrd_gt_half` (repaired Part 2): under the sharp conditions `Odd q` and `Even n`
   (matching Table 1 row VIII and Theorem 5.5; cf. `counterexample_final_thm2_even_q` in
   `LSSCounterexamples.lean` showing Part 2 fails over characteristic `2`), for `n / 2 < k ≤ n - 1`
   and `s ≥ 3` with `¬ n ∣ s * k`, `D_{n,s,k}(γ, F)` yields an MRD code (with `γ` guaranteed to
   exist by `exists_lssCode_nonSquare_param`) whose nuclear parameters do not belong to Families
   I--V in Table 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Table 1 nuclear-parameter classification and number-theoretic separation lemmas -/

section Table1Separation

/-- Nuclear parameter tuples `(size, |I_ℓ|, |I_r|, |Cen|, |Z|)` of the previously known additive
MRD code families I--V in `M_n(E)` (`|E| = p ^ (s * e)`, `d < n`) from Table 1 (`tab:parameters`)
of `arXiv:2511.05084v1`. -/
def IsKnownTable1NuclearParams (p n s e k : ℕ) (params : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  -- I) (Generalized) Gabidulin codes and IV) CMPZ codes
  params = (p ^ (n * s * k * e), p ^ (n * s * e), p ^ (n * s * e), p ^ (s * e), p ^ (s * e)) ∨
  -- II) (Generalized) Twisted Gabidulin codes
  (∃ h' : ℤ, params = (p ^ (n * s * k * e), p ^ Int.gcd (n * s * e) h',
    p ^ Int.gcd (n * s * e) ((k * s * e : ℕ) - h'), p ^ (s * e), p ^ Int.gcd (s * e) h')) ∨
  -- III) Trombetti-Zhou codes
  (2 ∣ n ∧ params = (p ^ (n * s * k * e), p ^ (n / 2 * (s * e)), p ^ (n / 2 * (s * e)),
    p ^ (s * e), p ^ (s * e))) ∨
  -- V) Codes from scattered polynomials (`k = 2`)
  (∃ r : ℕ, k = 2 ∧
    params = (p ^ (2 * n * s * e), p ^ (n * s * e), r, p ^ (s * e), p ^ (s * e)))

private lemma not_isKnownTable1_sheekey_zero {p n s e k : ℕ} (hp : p.Prime) (he : 0 < e)
    (hs2 : 2 ≤ s) (hgcd : ¬ Nat.gcd n s ∣ e) :
    ¬ IsKnownTable1NuclearParams p n s e k
      (p ^ (n * s * k * e), p ^ (n * e), p ^ (n * e), p ^ (s * e), p ^ e) := by
  have hp1 : 1 < p := hp.one_lt
  have hse_ne : p ^ e ≠ p ^ (s * e) :=
    (Nat.pow_lt_pow_right hp1 (by nlinarith)).ne
  rintro (h | ⟨h', h⟩ | ⟨_, h⟩ | ⟨r, _, h⟩)
  · exact hse_ne (congrArg (fun x ↦ x.2.2.2.2) h)
  · have hL : Int.gcd (n * s * e) h' = n * e :=
      Nat.pow_right_injective hp1 (congrArg (fun x ↦ x.2.1) h).symm
    have hZ : Int.gcd (s * e) h' = e :=
      Nat.pow_right_injective hp1 (congrArg (fun x ↦ x.2.2.2.2) h).symm
    have hne_dvd : ((n * e : ℕ) : ℤ) ∣ h' := by
      rw [← hL]; exact Int.gcd_dvd_right (n * s * e) h'
    have hg_dvd_h' : ((Nat.gcd n s * e : ℕ) : ℤ) ∣ h' :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left n s) e)) hne_dvd
    have hg_dvd_se : ((Nat.gcd n s * e : ℕ) : ℤ) ∣ ((s * e : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right n s) e)
    have hg_dvd_e : Nat.gcd n s * e ∣ e := by
      have hg_dvd_gcd : Nat.gcd n s * e ∣ Int.gcd (s * e) h' := Int.dvd_gcd hg_dvd_se hg_dvd_h'
      rwa [hZ] at hg_dvd_gcd
    have hle : Nat.gcd n s * e ≤ e := Nat.le_of_dvd he hg_dvd_e
    have hg_le1 : Nat.gcd n s ≤ 1 := by nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg_le1 with h0 | h1
    · have : s = 0 := zero_dvd_iff.mp (h0 ▸ Nat.gcd_dvd_right n s)
      omega
    · exact hgcd (h1 ▸ one_dvd e)
  · exact hse_ne (congrArg (fun x ↦ x.2.2.2.2) h)
  · exact hse_ne (congrArg (fun x ↦ x.2.2.2.2) h)

private lemma not_isKnownTable1_lss {p n s e k : ℕ} (hp : p.Prime) (he : 0 < e)
    (hn_pos : 0 < n) (hn_even : Even n) (hs3 : 3 ≤ s) (hndvd : ¬ n ∣ s * k) :
    ¬ IsKnownTable1NuclearParams p n s e k
      (p ^ (n * s * k * e), p ^ (n / 2 * e), p ^ (n / 2 * e), p ^ (s * e), p ^ e) := by
  rcases hn_even with ⟨t, rfl⟩
  have ht_pos : 0 < t := by omega
  have hhalf : (t + t) / 2 = t := by omega
  rw [hhalf]
  have hp1 : 1 < p := hp.one_lt
  have hse_ne : p ^ e ≠ p ^ (s * e) :=
    (Nat.pow_lt_pow_right hp1 (by nlinarith)).ne
  rintro (h | ⟨h', h⟩ | ⟨_, h⟩ | ⟨r, _, h⟩)
  · exact hse_ne (congrArg (fun x ↦ x.2.2.2.2) h)
  · have hL : Int.gcd ((t + t) * s * e) h' = t * e :=
      Nat.pow_right_injective hp1 (congrArg (fun x ↦ x.2.1) h).symm
    have hR : Int.gcd ((t + t) * s * e) (((k * s * e : ℕ) : ℤ) - h') = t * e :=
      Nat.pow_right_injective hp1 (congrArg (fun x ↦ x.2.2.1) h).symm
    have hte_dvd_h' : ((t * e : ℕ) : ℤ) ∣ h' := by
      rw [← hL]; exact Int.gcd_dvd_right _ _
    have hte_dvd_diff : ((t * e : ℕ) : ℤ) ∣ ((k * s * e : ℕ) : ℤ) - h' := by
      rw [← hR]; exact Int.gcd_dvd_right _ _
    have hte_dvd_kse : ((t * e : ℕ) : ℤ) ∣ ((k * s * e : ℕ) : ℤ) := by
      simpa using dvd_add hte_dvd_diff hte_dvd_h'
    have ht_dvd_ks : t ∣ k * s := by
      have h1 : t * e ∣ k * s * e := Int.ofNat_dvd.mp hte_dvd_kse
      exact Nat.dvd_of_mul_dvd_mul_right he h1
    rcases hte_dvd_h' with ⟨u, hu⟩
    rcases ht_dvd_ks with ⟨m, hm⟩
    have hm_odd : ¬ (2 : ℤ) ∣ (m : ℤ) := fun ⟨q, hq⟩ ↦ hndvd (by
      refine ⟨q.toNat, ?_⟩
      have hq_nat : m = 2 * q.toNat := by omega
      rw [mul_comm s k, hm, hq_nat]; ring)
    have hu_odd : ¬ (2 : ℤ) ∣ u := fun ⟨q, hq⟩ ↦ by
      have h2te_dvd_h' : ((2 * t * e : ℕ) : ℤ) ∣ h' := ⟨q, by
        rw [hu, hq]; push_cast; ring⟩
      have h2te_dvd_nse : ((2 * t * e : ℕ) : ℤ) ∣ (((t + t) * s * e : ℕ) : ℤ) :=
        ⟨(s : ℤ), by push_cast; ring⟩
      have h2te_dvd_gcd : 2 * t * e ∣ Int.gcd ((t + t) * s * e) h' :=
        Int.dvd_gcd h2te_dvd_nse h2te_dvd_h'
      rw [hL] at h2te_dvd_gcd
      have hle : 2 * t * e ≤ t * e := Nat.le_of_dvd (Nat.mul_pos ht_pos he) h2te_dvd_gcd
      nlinarith
    have hdiff_even : (2 : ℤ) ∣ ((m : ℤ) - u) := by omega
    rcases hdiff_even with ⟨q, hq⟩
    have h2te_dvd_R : ((2 * t * e : ℕ) : ℤ) ∣ ((k * s * e : ℕ) : ℤ) - h' := ⟨q, by
      have hm_z : ((k * s * e : ℕ) : ℤ) = ((t * e : ℕ) : ℤ) * (m : ℤ) := by
        push_cast [hm]; ring
      rw [hm_z, hu, ← mul_sub, hq]; push_cast; ring⟩
    have h2te_dvd_nse : ((2 * t * e : ℕ) : ℤ) ∣ (((t + t) * s * e : ℕ) : ℤ) :=
      ⟨(s : ℤ), by push_cast; ring⟩
    have h2te_dvd_gcd : 2 * t * e ∣
        Int.gcd ((t + t) * s * e) (((k * s * e : ℕ) : ℤ) - h') :=
      Int.dvd_gcd h2te_dvd_nse h2te_dvd_R
    rw [hR] at h2te_dvd_gcd
    have hle : 2 * t * e ≤ t * e := Nat.le_of_dvd (Nat.mul_pos ht_pos he) h2te_dvd_gcd
    nlinarith
  · exact hse_ne (congrArg (fun x ↦ x.2.2.2.2) h)
  · exact hse_ne (congrArg (fun x ↦ x.2.2.2.2) h)

end Table1Separation

/-! ### 2. Final Theorem, Parts 1 and 2 (with sharp odd-`q`, even-`n` hypothesis) -/

section FinalTheorem

/-- **Final Theorem (`newmain.tex:1087-1094`), Part 1**:
For `n / 2 < k ≤ n - 1` and `¬ Nat.gcd n s ∣ e` (where `|F| = p ^ e` and `s = deg F_poly`),
the code `M_RF '' S_{n,s,k}(0, ρ, F_poly)` is an MRD code containing `1` (of minimum distance
`n - k + 1 < n`) whose nuclear parameters do not occur in any of the previously known Families
I--V of Table 1. -/
theorem sheekeyCode_new_mrd_gt_half {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e) (hF_card : Fintype.card F = p ^ e)
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk_gt : Module.finrank F L / 2 < k) (hk_le : k ≤ Module.finrank F L - 1)
    (hgcd : ¬ Nat.gcd (Module.finrank F L) F_poly.natDegree ∣ e) (ρ : L ≃+* L)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ := finite_skewQuotRing hσ hF_monic
    have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
    let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
    let C := (sheekeyCode σ F_poly k 0 ρ).map M_RF.toAddMonoidHom
    IsMRDCode (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) ∧
      minRankDist (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) = n - k + 1 ∧
      minRankDist (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) < n ∧
      (1 : Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly)) ∈ C ∧
      ¬ IsKnownTable1NuclearParams p n s e k (nuclearParameters C) := by
  intro n s _ _ _ _ _ C
  have hs2 : 2 ≤ s := by
    by_contra! hs1
    have hgcd_le1 : Nat.gcd n s ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hs1) with h0 | h1
      · have hs0 : 0 < s := pos_natDeg hF_monic hF_irred
        omega
      · rw [h1, Nat.gcd_one_right]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgcd_le1 with h0 | h1
    · exact absurd (zero_dvd_iff.mp (h0 ▸ Nat.gcd_dvd_right n s))
        (pos_natDeg hF_monic hF_irred).ne'
    · exact hgcd (h1 ▸ one_dvd e)
  have hk0 : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hsnk : 1 < s * (n - k) := by nlinarith [show 1 ≤ n - k by omega]
  have hC_coe : (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) =
      M_RF '' (sheekeyCode σ F_poly k 0 ρ : Set (SkewQuotRing σ F_poly)) := by
    ext X; simp [C]
  have hnorm0 : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K (0 : L) * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1 := by
    intro K _; rw [Algebra.norm_zero, zero_mul]; exact zero_ne_one
  have hMRD := sheekeyCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 hk0 hk_lt 0 ρ hnorm0
  have hdist := sheekeyCode_minRankDist hσ hF_monic hF_irred M_RF hF0 hk0 hk_lt 0 ρ hnorm0
  have h1 : (1 : Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly)) ∈ C :=
    ⟨1, show (1 : SkewQuotRing σ F_poly) ∈ sheekeyCode σ F_poly k 0 ρ from by
      simpa only [map_one] using baseHom_mem_sheekeyCode_zero (σ := σ) F_poly k ρ 1, map_one M_RF⟩
  obtain ⟨hL, hR, hCen, hZ⟩ := sheekeyCode_zero_nuclearParameters_gt_half he hF_card hσ hF_monic
    hF_irred hF0 hk_gt hk_le hsnk ρ M_RF C (hC_coe ▸ isCodeEquiv_refl _) h1
  have hcardC : Nat.card C = p ^ (n * s * k * e) := by
    change Nat.card (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) = _
    rw [Nat.card_coe_set_eq, hC_coe, ncard_sheekeyCode_image hσ hF_monic hF_irred M_RF hk0 hk_lt
      0 ρ, hF_card, ← pow_mul]
    congr 1; ring
  have hparams : nuclearParameters C =
      (p ^ (n * s * k * e), p ^ (n * e), p ^ (n * e), p ^ (s * e), p ^ e) :=
    Prod.ext hcardC (Prod.ext hL.2.1 (Prod.ext hR.2.1 (Prod.ext hCen.2.1 hZ.2.1)))
  refine ⟨hC_coe.symm ▸ hMRD, hC_coe.symm ▸ hdist, by rw [hC_coe, hdist]; omega, h1, ?_⟩
  rw [hparams]
  exact not_isKnownTable1_sheekey_zero Fact.out he hs2 hgcd

/-- Over any odd finite field `F` and finite extension `L / F`, there exists `γ ∈ L` satisfying
the LSS non-square norm condition. -/
theorem exists_lssCode_nonSquare_param {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] (hF_odd : Odd (Fintype.card F)) (s k : ℕ) {c₀ : F} (hc₀ : c₀ ≠ 0) :
    ∃ γ : L, γ ≠ 0 ∧ ¬ IsSquare ((-1 : F) ^ (k * s) * c₀ ^ k * Algebra.norm F γ) := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  have hnsq : ∃ x : F, ¬ IsSquare x := by
    by_contra! h
    have hinj : Function.Injective (fun x : Fˣ ↦ x ^ 2) := by
      have hsurj : Function.Surjective (fun x : Fˣ ↦ x ^ 2) := fun y ↦ by
        obtain ⟨r, hr⟩ := h y.1
        have hr0 : r ≠ 0 := fun h0 ↦ y.ne_zero (by rw [hr, h0, mul_zero])
        exact ⟨Units.mk0 r hr0, Units.ext (by simp [sq, hr])⟩
      exact Finite.injective_iff_surjective.mpr hsurj
    have h1 := hinj (show (1 : Fˣ) ^ 2 = (-1 : Fˣ) ^ 2 by simp)
    have hne : (1 : F) ≠ (-1 : F) := by
      intro h1_eq
      have h2 : ((2 : ℕ) : F) = 0 := by
        simpa only [Nat.cast_ofNat] using (by linear_combination h1_eq : (2 : F) = 0)
      obtain ⟨q, _, m, hq, hcard⟩ := FiniteField.card' F
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff F q 2).mp h2)
      have : Even (Fintype.card F) := by
        rw [hcard, hq2]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 m.ne_zero)
      exact (Nat.not_even_iff_odd.mpr hF_odd) this
    exact hne (congrArg Units.val h1)
  obtain ⟨x, hx⟩ := hnsq
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ ⟨0, by simp⟩)
  let a : F := ((-1 : F) ^ (k * s) * c₀ ^ k)⁻¹ * x
  have ha0 : a ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
    (pow_ne_zero _ hc₀))) hx0
  obtain ⟨γ, hγ⟩ := FiniteField.norm_surjective F L a
  have hγ0 : γ ≠ 0 := fun h0 ↦ ha0 (by rw [← hγ, h0, Algebra.norm_zero])
  refine ⟨γ, hγ0, ?_⟩
  rw [hγ, show (-1 : F) ^ (k * s) * c₀ ^ k * (((-1 : F) ^ (k * s) * c₀ ^ k)⁻¹ * x) = x by
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hc₀)),
      one_mul]]
  exact hx

/-- **Final Theorem (`newmain.tex:1087-1094`), Part 2 (sharp odd-`q`, even-`n` repair)**:
Under the sharp conditions `Odd (Fintype.card F)` and `Even (Module.finrank F L)` (cf.
`counterexample_final_thm2_even_q` in `LSSCounterexamples.lean` showing Part 2 fails over
characteristic `2`), for `n / 2 < k ≤ n - 1` and `s ≥ 3` with `¬ n ∣ s * k`, and any `γ`
satisfying the non-square MRD condition, `M_RF '' D_{n,s,k}(γ, F_poly)` is an MRD code
containing `1` (of minimum distance `n - k + 1 < n`) whose nuclear parameters do not belong to
any of the previously known Families I--V in Table 1. -/
theorem lssCode_new_mrd_gt_half {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L]
    [Algebra F L] {p e : ℕ} [Fact p.Prime] (he : 0 < e) (hF_card : Fintype.card F = p ^ e)
    (_hF_odd : Odd (Fintype.card F)) {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk_gt : Module.finrank F L / 2 < k) (hk_le : k ≤ Module.finrank F L - 1)
    (hs3 : 3 ≤ F_poly.natDegree) (hndvd : ¬ Module.finrank F L ∣ F_poly.natDegree * k)
    (γ : L)
    (hnonsq : ¬ IsSquare ((-1 : F) ^ (k * F_poly.natDegree) * F_poly.coeff 0 ^ k *
      Algebra.norm F γ))
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    let n := Module.finrank F L; let s := F_poly.natDegree
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ := finite_skewQuotRing hσ hF_monic
    have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
    let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
    let C := (lssCode σ F_poly k γ).map M_RF.toAddMonoidHom
    IsMRDCode (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) ∧
      minRankDist (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) = n - k + 1 ∧
      minRankDist (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) < n ∧
      (1 : Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly)) ∈ C ∧
      ¬ IsKnownTable1NuclearParams p n s e k (nuclearParameters C) := by
  intro n s _ _ _ _ _ C
  have hγ : γ ≠ 0 := fun h ↦ hnonsq (by rw [h, Algebra.norm_zero, mul_zero]; exact ⟨0, by simp⟩)
  have hk0 : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hsk : 3 ≤ s * k := by nlinarith
  have hC_coe : (C : Set (Matrix (Fin n) (Fin n) (CenterSubalgebra σ F_poly))) =
      M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly)) := by ext X; simp [C]
  have hMRD := lssCode_isMRDCode hσ hF_monic hF_irred M_RF hF0 hn_even hk0 hk_lt γ hnonsq
  have hdist := lssCode_minRankDist hσ hF_monic hF_irred M_RF hF0 hn_even hk0 hk_lt γ hnonsq
  have h1 := one_mem_map_lssCode hσ hF_monic hF_irred k γ M_RF
  have hpow1 : (p ^ e) ^ (n * s * k) = p ^ (n * s * k * e) := by rw [← pow_mul]; ring_nf
  have hpow2 : (p ^ e) ^ (n / 2) = p ^ (n / 2 * e) := by rw [← pow_mul]; ring_nf
  have hpow3 : (p ^ e) ^ s = p ^ (s * e) := by rw [← pow_mul]; ring_nf
  have hnp' : nuclearParameters C =
      (p ^ (n * s * k * e), p ^ (n / 2 * e), p ^ (n / 2 * e), p ^ (s * e), p ^ e) := by
    calc nuclearParameters C
        = (Fintype.card F ^ (n * s * k), Fintype.card F ^ (n / 2), Fintype.card F ^ (n / 2),
            Fintype.card F ^ s, Fintype.card F) :=
          nuclearParameters_lssCode hσ hF_monic hF_irred hF0 hn_even hk0 hk_lt hsk hγ M_RF C
            (hC_coe ▸ isCodeEquiv_refl _) h1
      _ = (p ^ (n * s * k * e), p ^ (n / 2 * e), p ^ (n / 2 * e), p ^ (s * e), p ^ e) := by
          rw [hF_card, hpow1, hpow2, hpow3]
  refine ⟨hC_coe.symm ▸ hMRD, hC_coe.symm ▸ hdist, by rw [hC_coe, hdist]; omega, h1, ?_⟩
  rw [hnp']
  exact not_isKnownTable1_lss Fact.out he Module.finrank_pos hn_even hs3 hndvd

end FinalTheorem

end Papers.arxiv_2511_05084
