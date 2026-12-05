module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.Ring

/-!
# Quasi-Cyclic Block Independence and Solomon–Stiffler Griesmer Arithmetic

Algebraic block-independence criteria for $1$-generator quasi-cyclic codes and strict block
Griesmer-bound inequalities for punctured Simplex (Solomon–Stiffler) parameters
(`arXiv:2511.15207v1`):

* **Quasi-cyclic block linear independence**: `linearIndependent_qc_blocks` and
  `forall_irred_dvd_linearIndependent_of_strictMono_deg`.
* **Solomon–Stiffler block-Griesmer strict inequality**: `solomonStiffler_blockGriesmerBound_strict`
  and `solomonStiffler_griesmerBound_strict`.

## Source correspondence

* Section V.A (`\label{cor_SS-deduce}`, lines 1630–1709) and Section V.B
  (`\label{The_lowerbound_QC}`, lines 1732–1760) of `arXiv:2511.15207v1`.

## Formalization Notes

None in this module (supports the sharp hypotheses of Theorems 8 and 9).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

private lemma exists_irreducible_dvd_of_natDegree_pos {F : Type*} [Field F] :
    ∀ d : ℕ, ∀ f : F[X], f.natDegree = d → 0 < d → ∃ p : F[X], Irreducible p ∧ p ∣ f
  | d, f, hd, hpos => by
    by_cases hirr : Irreducible f
    · exact ⟨f, hirr, dvd_rfl⟩
    · have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hd; omega
      have hnu : ¬ IsUnit f := fun hu ↦ by
        have := natDegree_eq_zero_of_isUnit hu
        omega
      rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, rfl, hna, hnb⟩ := hirr hnu
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hf0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hf0
      have ha_pos : 0 < a.natDegree := by
        by_contra ha_le
        have ha_deg : a.natDegree = 0 := by omega
        have haC := eq_C_of_natDegree_eq_zero ha_deg
        have ha_c0 : a.coeff 0 ≠ 0 := fun hc ↦ ha0 (by rw [haC, hc, map_zero])
        exact hna (haC ▸ isUnit_C.mpr ha_c0.isUnit)
      have hb_pos : 0 < b.natDegree := by
        by_contra hb_le
        have hb_deg : b.natDegree = 0 := by omega
        have hbC := eq_C_of_natDegree_eq_zero hb_deg
        have hb_c0 : b.coeff 0 ≠ 0 := fun hc ↦ hb0 (by rw [hbC, hc, map_zero])
        exact hnb (hbC ▸ isUnit_C.mpr hb_c0.isUnit)
      have hmul_deg : a.natDegree + b.natDegree = d := by
        rw [← natDegree_mul ha0 hb0, hd]
      obtain ⟨p, hp_irr, hp_dvd⟩ :=
        exists_irreducible_dvd_of_natDegree_pos a.natDegree a rfl ha_pos
      exact ⟨p, hp_irr, dvd_mul_of_dvd_left hp_dvd b⟩

/-! ### 3. Quasi-cyclic block linear independence helpers -/

section QuasiCyclicHelpers

private lemma sum_smul_mk_eq_zero_iff_dvd {F : Type*} [Field F] (p : F[X]) {m : ℕ}
    (f : Fin m → F[X]) (α : Fin m → F) :
    (∑ i : Fin m, α i • Ideal.Quotient.mk (Ideal.span {p}) (f i)) = 0 ↔
      p ∣ ∑ i : Fin m, C (α i) * f i := by
  have hmk : (∑ i : Fin m, α i • Ideal.Quotient.mk (Ideal.span {p}) (f i)) =
      Ideal.Quotient.mk (Ideal.span {p}) (∑ i : Fin m, C (α i) * f i) := by
    change (∑ i : Fin m, α i • Ideal.Quotient.mkₐ F (Ideal.span {p}) (f i)) =
      Ideal.Quotient.mkₐ F (Ideal.span {p}) (∑ i : Fin m, C (α i) * f i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, smul_eq_C_mul]
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma exists_irred_dvd_of_dvd_mul_of_not_dvd {F : Type*} [Field F] {h a S : F[X]}
    (hh0 : h ≠ 0) (hdvd : h ∣ a * S) (hndvd : ¬ (h ∣ a)) :
    ∃ p : F[X], Irreducible p ∧ p ∣ h ∧ p ∣ S := by
  classical
  set d : F[X] := EuclideanDomain.gcd h a
  have hd0 : d ≠ 0 := fun h0 ↦ hh0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left h a))
  set h₁ : F[X] := h / d
  set a₁ : F[X] := a / d
  have hh_eq : d * h₁ = h :=
    EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left h a)
  have ha_eq : d * a₁ = a :=
    EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_right h a)
  have hh₁0 : h₁ ≠ 0 := fun h0 ↦ hh0 (by rw [← hh_eq, h0, mul_zero])
  have hh₁_pos : 0 < h₁.natDegree := by
    by_contra hle
    have hdeg : h₁.natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero hdeg
    have hc0 : h₁.coeff 0 ≠ 0 := fun h0 ↦ hh₁0 (by rw [hC, h0, map_zero])
    have hunit : IsUnit h₁ := hC ▸ isUnit_C.mpr hc0.isUnit
    obtain ⟨u, hu⟩ := hunit.exists_left_inv
    have hh_dvd_d : h ∣ d := ⟨u, by rw [← hh_eq, mul_assoc, mul_comm h₁ u, hu, mul_one]⟩
    exact hndvd (dvd_trans hh_dvd_d (EuclideanDomain.gcd_dvd_right h a))
  obtain ⟨p, hp_irr, hp_dvd_h₁⟩ :=
    exists_irreducible_dvd_of_natDegree_pos h₁.natDegree h₁ rfl hh₁_pos
  have hp_dvd_h : p ∣ h := dvd_trans hp_dvd_h₁ ⟨d, by rw [← hh_eq, mul_comm]⟩
  have hh₁_dvd : h₁ ∣ a₁ * S := by
    rw [← hh_eq, ← ha_eq, mul_assoc] at hdvd
    exact (mul_dvd_mul_iff_left hd0).mp hdvd
  have hp_mul : p ∣ a₁ * S := dvd_trans hp_dvd_h₁ hh₁_dvd
  have hp_ndvd_a₁ : ¬ (p ∣ a₁) := by
    intro hp_a₁
    have hdp_a : d * p ∣ a := ha_eq ▸ mul_dvd_mul_left d hp_a₁
    have hdp_h : d * p ∣ h := hh_eq ▸ mul_dvd_mul_left d hp_dvd_h₁
    have hdp_d : d * p ∣ d := EuclideanDomain.dvd_gcd hdp_h hdp_a
    obtain ⟨w, hw⟩ := hdp_d
    have hpw : p * w = 1 := mul_left_cancel₀ hd0 (by rw [mul_one, ← mul_assoc, ← hw])
    exact hp_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w, hpw⟩)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  rcases hp_prime.dvd_or_dvd hp_mul with hpa | hpS
  · exact absurd hpa hp_ndvd_a₁
  · exact ⟨p, hp_irr, hp_dvd_h, hpS⟩

/-- Quasi-cyclic block linear independence: if `g * h = X ^ n - 1` (`n ≠ 0`), `¬ (h ∣ a)`, and
`f : Fin m → F[X]` is `F`-linearly independent modulo `⟨p⟩` for every irreducible divisor `p ∣ h`,
then the `m` cyclic codewords `polyToCodeword n ((a * f i * g) % (X ^ n - 1))` are `F`-linearly
independent. -/
theorem linearIndependent_qc_blocks {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) {m : ℕ} (f : Fin m → F[X])
    (hlin : ∀ p : F[X], Irreducible p → p ∣ h →
      LinearIndependent F (fun i : Fin m ↦ Ideal.Quotient.mk (Ideal.span {p}) (f i)))
    {a : F[X]} (ha : ¬ (h ∣ a)) :
    LinearIndependent F
      (fun i : Fin m ↦ TauCeti.polyToCodeword n ((a * f i * g) % (X ^ n - 1))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  set M : F[X] := X ^ n - 1
  set R : F[X] := ∑ i : Fin m, C (α i) * ((a * f i * g) % M)
  have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  have hh0 : h ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one (n := n)
    ⟨g, by dsimp [M] at hgh; rw [← hgh, mul_comm]⟩
  have hM_deg : M.degree = (n : WithBot ℕ) := by
    dsimp [M]
    simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : F)
  have hR_deg : R.degree < (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_)
    calc
      (C (α i) * ((a * f i * g) % M)).degree
          ≤ (C (α i)).degree + ((a * f i * g) % M).degree := degree_mul_le _ _
      _ ≤ 0 + ((a * f i * g) % M).degree := add_le_add degree_C_le le_rfl
      _ = ((a * f i * g) % M).degree := zero_add _
      _ < M.degree := Polynomial.degree_mod_lt _ hM0
      _ = (n : WithBot ℕ) := hM_deg
  have hR_poly0 : TauCeti.polyToCodeword n R = 0 := by
    dsimp [R]
    rw [map_sum]
    trans ∑ i : Fin m, α i • TauCeti.polyToCodeword n (a * f i * g % M)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_smul, smul_eq_C_mul]
    · exact hsum
  have hR0 : R = 0 := by
    rw [← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hR_deg, hR_poly0, map_zero]
  have hM_dvd : M ∣ a * (∑ i : Fin m, C (α i) * f i) * g := by
    have hdiff : a * (∑ i : Fin m, C (α i) * f i) * g - R =
        ∑ i : Fin m, C (α i) * (a * f i * g - (a * f i * g) % M) := by
      dsimp [R]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hR0, sub_zero] at hdiff
    rw [hdiff]
    refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
    refine ⟨(a * f i * g) / M, ?_⟩
    have hdiv := EuclideanDomain.div_add_mod (a * f i * g) M
    exact (eq_sub_of_add_eq hdiv).symm
  have hh_dvd : h ∣ a * ∑ i : Fin m, C (α i) * f i := by
    have hgh_dvd : g * h ∣ g * (a * ∑ i : Fin m, C (α i) * f i) := by
      calc
        g * h = M := hgh
        _ ∣ a * (∑ i : Fin m, C (α i) * f i) * g := hM_dvd
        _ = g * (a * ∑ i : Fin m, C (α i) * f i) := by ring
    exact (mul_dvd_mul_iff_left hg0).mp hgh_dvd
  obtain ⟨p, hp_irr, hp_dvd_h, hp_dvd_sum⟩ :=
    exists_irred_dvd_of_dvd_mul_of_not_dvd hh0 hh_dvd ha
  have hmk_zero : (∑ i : Fin m, α i • Ideal.Quotient.mk (Ideal.span {p}) (f i)) = 0 :=
    (sum_smul_mk_eq_zero_iff_dvd p f α).mpr hp_dvd_sum
  exact Fintype.linearIndependent_iff.mp (hlin p hp_irr hp_dvd_h) α hmk_zero

/-- Sufficient degree condition for `linearIndependent_qc_blocks`: if each `f i` is nonzero,
`i ↦ (f i).natDegree` is strictly monotone, and `(f i).natDegree < p.natDegree` for every
irreducible divisor `p ∣ h`, then `f` is `F`-linearly independent modulo `⟨p⟩` for all such `p`.
-/
theorem forall_irred_dvd_linearIndependent_of_strictMono_deg {F : Type*} [Field F] {h : F[X]}
    {m : ℕ} {f : Fin m → F[X]} (hf0 : ∀ i : Fin m, f i ≠ 0)
    (hf_mono : StrictMono fun i : Fin m ↦ (f i).natDegree)
    (hf_lt : ∀ p : F[X], Irreducible p → p ∣ h → ∀ i : Fin m, (f i).natDegree < p.natDegree) :
    ∀ p : F[X], Irreducible p → p ∣ h →
      LinearIndependent F (fun i : Fin m ↦ Ideal.Quotient.mk (Ideal.span {p}) (f i)) := by
  classical
  intro p hp_irr hp_dvd_h
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  have hpS : p ∣ ∑ i : Fin m, C (α i) * f i := (sum_smul_mk_eq_zero_iff_dvd p f α).mp hsum
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ α i ≠ 0
  have hs_ne : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  set i_max : Fin m := s.max' hs_ne
  have hi_max_mem : i_max ∈ s := Finset.max'_mem s hs_ne
  have hα_max : α i_max ≠ 0 := (Finset.mem_filter.mp hi_max_mem).2
  set d : ℕ := (f i_max).natDegree
  set S : F[X] := ∑ i : Fin m, C (α i) * f i
  have hS_coeff : S.coeff d = α i_max * (f i_max).leadingCoeff := by
    dsimp [S]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul]
    rw [Finset.sum_eq_single i_max]
    · rfl
    · intro j _ hj
      by_cases hαj : α j = 0
      · simp [hαj]
      · have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαj⟩
        have hj_lt : j < i_max := lt_of_le_of_ne (Finset.le_max' s j hjs) hj
        have hdeg_lt : (f j).natDegree < d := hf_mono hj_lt
        rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hS_ne0 : S ≠ 0 := by
    intro hS0
    rw [hS0, coeff_zero] at hS_coeff
    exact mul_ne_zero hα_max (leadingCoeff_ne_zero.mpr (hf0 i_max)) hS_coeff.symm
  have hp_le_S : p.natDegree ≤ S.natDegree := natDegree_le_of_dvd hpS hS_ne0
  have hS_le_d : S.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    by_cases hαi : α i = 0
    · simp [hαi]
    · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαi⟩
      have hi_le : i ≤ i_max := Finset.le_max' s i his
      calc
        (C (α i) * f i).natDegree
            ≤ (C (α i)).natDegree + (f i).natDegree := natDegree_mul_le
        _ = (f i).natDegree := by simp
        _ ≤ d := hf_mono.monotone hi_le
  have hlt_p := hf_lt p hp_irr hp_dvd_h i_max
  omega

end QuasiCyclicHelpers

/-! ### 4. Griesmer-optimality arithmetic inequality -/

section GriesmerOptimalityHelpers

private lemma geomSum_mul_sub_one (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (∑ i ∈ Finset.range r, q ^ i) + 1 = q ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add,
      add_right_comm ((q - 1) * ∑ x ∈ Finset.range r, q ^ x) ((q - 1) * q ^ r) 1,
      ih, pow_succ']
    calc
      q ^ r + (q - 1) * q ^ r = (1 + (q - 1)) * q ^ r := by ring
      _ = q * q ^ r := by rw [Nat.add_sub_cancel' hq]

private lemma geomSum_lt_pow {q r : ℕ} (hq : 2 ≤ q) :
    (∑ i ∈ Finset.range r, q ^ i) < q ^ r := by
  have h := geomSum_mul_sub_one q r (by omega)
  have h1 : 1 ≤ q - 1 := by omega
  have hle : (∑ i ∈ Finset.range r, q ^ i) ≤ (q - 1) * (∑ i ∈ Finset.range r, q ^ i) :=
    Nat.le_mul_of_pos_left _ h1
  omega

private lemma geomSum_pos {q r : ℕ} (hr : 1 ≤ r) :
    1 ≤ ∑ i ∈ Finset.range r, q ^ i := by
  have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
  simpa using Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0

private lemma geomSum_split (q a b : ℕ) :
    (∑ i ∈ Finset.range (a + b), q ^ i) =
      (∑ i ∈ Finset.range a, q ^ i) + q ^ a * (∑ i ∈ Finset.range b, q ^ i) := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ pow_add q a i

private lemma geomSum_div_pow {q : ℕ} (hq : 2 ≤ q) (m s : ℕ) :
    (∑ i ∈ Finset.range m, q ^ i) / q ^ s = ∑ i ∈ Finset.range (m - s), q ^ i := by
  by_cases hs : s ≤ m
  · have hm : m = s + (m - s) := (Nat.add_sub_cancel' hs).symm
    conv_lhs => rw [hm, geomSum_split]
    rw [add_comm, Nat.mul_add_div (pow_pos (by omega) s),
      Nat.div_eq_of_lt (geomSum_lt_pow hq), add_zero]
  · have hms : m - s = 0 := by omega
    rw [hms, Finset.range_zero, Finset.sum_empty]
    have hlt : (∑ i ∈ Finset.range m, q ^ i) < q ^ s :=
      lt_of_lt_of_le (geomSum_lt_pow hq) (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.div_eq_of_lt hlt

private lemma sum_range_geomSum_lt {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    (∑ s ∈ Finset.range r, ∑ i ∈ Finset.range (r - s), q ^ i) <
      ∑ i ∈ Finset.range (r + 1), q ^ i := by
  cases r with
  | zero => simp
  | succ r' =>
    have hne : (Finset.range (r' + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r')⟩
    have hlt1 : (∑ s ∈ Finset.range (r' + 1), ∑ i ∈ Finset.range (r' + 1 - s), q ^ i) <
        ∑ s ∈ Finset.range (r' + 1), q ^ (r' + 1 - s) :=
      Finset.sum_lt_sum_of_nonempty hne fun s _ ↦ geomSum_lt_pow hq
    have href : (∑ s ∈ Finset.range (r' + 1), q ^ (r' + 1 - s)) =
        ∑ j ∈ Finset.range (r' + 1), q ^ (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j ↦ q ^ (j + 1)) (r' + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' := Finset.mem_range.mp hs
      congr 1
      omega
    rw [href] at hlt1
    have hle2 : (∑ j ∈ Finset.range (r' + 1), q ^ (j + 1)) ≤
        ∑ i ∈ Finset.range (r' + 1 + 1), q ^ i := by
      simp only [Finset.sum_range_succ', pow_zero]
      exact Nat.le_add_right _ 1
    exact lt_of_lt_of_le hlt1 hle2

private lemma ceilDiv_mul_sub {M Q B : ℕ} (hM : 0 < M) (hB : B ≤ M * Q) :
    (M * Q - B + M - 1) / M = Q - B / M := by
  have hdiv := Nat.div_add_mod B M
  have hmod : B % M < M := Nat.mod_lt B hM
  by_cases h0 : B % M = 0
  · have hB_eq : B = M * (B / M) := by omega
    have hq_le : B / M ≤ Q := Nat.le_of_mul_le_mul_left (hB_eq ▸ hB) hM
    have hmul_sub : M * Q - B = M * (Q - B / M) := by
      nth_rw 1 [hB_eq]
      exact (Nat.mul_sub_left_distrib M Q (B / M)).symm
    rw [hmul_sub, show M * (Q - B / M) + M - 1 = M * (Q - B / M) + (M - 1) by omega,
      Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega : M - 1 < M), add_zero]
  · have hmod_pos : 0 < B % M := Nat.pos_of_ne_zero h0
    have hq_lt : B / M < Q := by
      by_contra hge
      have hle : M * Q ≤ M * (B / M) := Nat.mul_le_mul_left M (by omega)
      omega
    have hmul_sub : M * Q - M * (B / M) = M * (Q - B / M) :=
      (Nat.mul_sub_left_distrib M Q (B / M)).symm
    have hM_le : M ≤ M * (Q - B / M) := Nat.le_mul_of_pos_right M (by omega)
    have hnum : M * Q - B + M - 1 = M * (Q - B / M) + (M - 1 - B % M) := by omega
    rw [hnum, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega : M - 1 - B % M < M), add_zero]

private lemma floorDiv_mul_sub {M Q B : ℕ} (hM : 0 < M) (hB : B ≤ M * Q) :
    (M * Q - B) / M = Q - (B + M - 1) / M := by
  cases B with
  | zero =>
    simp [Nat.mul_div_right Q hM, Nat.div_eq_of_lt (by omega : M - 1 < M)]
  | succ B' =>
    have hdiv := Nat.div_add_mod B' M
    have hmod : B' % M < M := Nat.mod_lt B' hM
    have hq_lt : B' / M < Q := by
      by_contra hge
      have hle : M * Q ≤ M * (B' / M) := Nat.mul_le_mul_left M (by omega)
      omega
    have hmul_sub : M * Q - M * (B' / M) = M * (Q - B' / M) :=
      (Nat.mul_sub_left_distrib M Q (B' / M)).symm
    have hM_le : M ≤ M * (Q - B' / M) := Nat.le_mul_of_pos_right M (by omega)
    have hnum1 : M * Q - (B' + 1) = M * (Q - B' / M - 1) + (M - 1 - B' % M) := by
      rw [Nat.mul_sub_left_distrib M (Q - B' / M) 1, mul_one]
      omega
    have hnum2 : B' + 1 + M - 1 = B' + M := by omega
    rw [hnum1, hnum2, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega : M - 1 - B' % M < M),
      add_zero, Nat.add_div_right B' hM]
    omega

private lemma ceilDiv_mul_cancel {M X : ℕ} (hM : 0 < M) :
    (M * X + M - 1) / M = X := by
  have h := ceilDiv_mul_sub (M := M) (Q := X) (B := 0) hM (Nat.zero_le _)
  simpa using h

private lemma ceilDiv_mul_pow_cancel {M A B : ℕ} (hM : 0 < M) (hB : 0 < B) :
    (M * A + M * B - 1) / (M * B) = (A + B - 1) / B := by
  set Q := (A + B - 1) / B
  set R := (A + B - 1) % B
  have hdiv : B * Q + R = A + B - 1 := Nat.div_add_mod (A + B - 1) B
  have hR_lt : R < B := Nat.mod_lt (A + B - 1) hB
  have hAB : 1 ≤ A + B := by omega
  have hnum : M * A + M * B - 1 = (M * B) * Q + (M * R + M - 1) := by
    have hMA : M ≤ M * (A + B) := Nat.le_mul_of_pos_right M hAB
    have hMR : M ≤ M * R + M := Nat.le_add_left M (M * R)
    calc
      M * A + M * B - 1 = M * (A + B) - 1 := by rw [Nat.mul_add]
      _ = M * ((A + B - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hAB]
      _ = M * (A + B - 1) + (M - 1) := by rw [Nat.mul_add, mul_one]; omega
      _ = M * (B * Q + R) + (M - 1) := by rw [hdiv]
      _ = (M * B) * Q + (M * R + M - 1) := by rw [Nat.mul_add, ← mul_assoc]; omega
  have hrem_lt : M * R + M - 1 < M * B := by
    have h1 : M * R + M = M * (R + 1) := by rw [Nat.mul_add, mul_one]
    have h2 : M * (R + 1) ≤ M * B := Nat.mul_le_mul_left M hR_lt
    have h3 : 1 ≤ M * (R + 1) := Nat.mul_pos hM (Nat.succ_pos R)
    omega
  rw [hnum, Nat.mul_add_div (Nat.mul_pos hM hB), Nat.div_eq_of_lt hrem_lt, add_zero]

private lemma ceilDiv_sub_one_of_pos {X Q : ℕ} (hX : 1 ≤ X) (hQ : 0 < Q) :
    (X + Q - 1) / Q = (X - 1) / Q + 1 := by
  rw [show X + Q - 1 = (X - 1) + Q by omega, Nat.add_div_right (X - 1) hQ]

private lemma sum_range_sub_eq_of_le (r : ℕ) (f g : ℕ → ℕ)
    (hle : ∀ j, j < r → g j ≤ f j) :
    (∑ j ∈ Finset.range r, (f j - g j)) + (∑ j ∈ Finset.range r, g j) =
      ∑ j ∈ Finset.range r, f j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hle j (Finset.mem_range.mp hj))

private lemma sum_range_reflect_pow (q r : ℕ) :
    (∑ j ∈ Finset.range r, q ^ (r - 1 - j)) = ∑ j ∈ Finset.range r, q ^ j :=
  Finset.sum_range_reflect (fun j ↦ q ^ j) r

private lemma sum_range_shift_pow (q a b : ℕ) (hb : b ≤ a) :
    (∑ j ∈ Finset.range b, q ^ (a - 1 - j)) = q ^ (a - b) * (∑ j ∈ Finset.range b, q ^ j) := by
  rw [← sum_range_reflect_pow q b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [← pow_add]
  congr 1
  omega

/-- Strict Griesmer-optimality arithmetic inequality for Solomon–Stiffler punctured Simplex
parameters: for integers `q ≥ 2`, `1 ≤ k₁ < k`, `Δ ≤ q - 1` with `¬ (k₁ = 1 ∧ Δ = q - 1)`,
and `1 ≤ m ≤ k`, letting `n = (q ^ k - q ^ k₁) / (q - 1) - Δ`,
`d = q ^ (k - 1) - q ^ (k₁ - 1) - Δ`, and `D = g_q(m, d)`, we have
`n * N_m < g_{q, m}(k, D + 1)`. -/
theorem solomonStiffler_blockGriesmerBound_strict {q k k₁ Δ m : ℕ}
    (hq : 2 ≤ q) (hk₁_lt : k₁ < k) (hk₁_pos : 1 ≤ k₁) (hΔ : Δ ≤ q - 1)
    (hne : ¬ (k₁ = 1 ∧ Δ = q - 1)) (hm_pos : 1 ≤ m) (hm_le : m ≤ k) :
    ((q ^ k - q ^ k₁) / (q - 1) - Δ) * (∑ i ∈ Finset.range m, q ^ i) <
      ∑ i ∈ Finset.range k,
        (q ^ (m - 1) *
          ((∑ j ∈ Finset.range m,
            ((q ^ (k - 1) - q ^ (k₁ - 1) - Δ) + q ^ j - 1) / q ^ j) + 1) +
          q ^ i - 1) / q ^ i := by
  have hqpos : 0 < q := by omega
  set N : ℕ → ℕ := fun r ↦ ∑ i ∈ Finset.range r, q ^ i
  set d : ℕ := q ^ (k - 1) - q ^ (k₁ - 1) - Δ
  set D : ℕ := ∑ j ∈ Finset.range m, (d + q ^ j - 1) / q ^ j
  let f : ℕ → ℕ := fun j ↦
    if j = 0 then q ^ (k₁ - 1) + Δ else if j < k₁ then q ^ (k₁ - 1 - j) else 0
  have hB_lt : q ^ (k₁ - 1) + Δ < q ^ k₁ := by
    by_cases hk₁1 : k₁ = 1
    · have hΔ' : Δ ≤ q - 2 := by omega
      subst hk₁1
      simp only [Nat.sub_self, pow_zero, pow_one]
      omega
    · have hk₁2 : 2 ≤ k₁ := by omega
      have hq_le : q ≤ q ^ (k₁ - 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hqpos (by omega : 1 ≤ k₁ - 1)
      have hpow : q ^ k₁ = q * q ^ (k₁ - 1) := by
        conv_lhs => rw [show k₁ = (k₁ - 1) + 1 by omega, pow_succ']
      have h2le : 2 * q ^ (k₁ - 1) ≤ q * q ^ (k₁ - 1) := Nat.mul_le_mul_right _ hq
      omega
  have hd_eq_sub : d = q ^ (k - 1) - (q ^ (k₁ - 1) + Δ) := by
    dsimp [d]
    omega
  have hB_le_pow : ∀ j : ℕ, j ≤ k - 1 →
      q ^ (k₁ - 1) + Δ ≤ q ^ j * q ^ (k - 1 - j) := by
    intro j hj
    rw [← pow_add, Nat.add_sub_cancel' hj]
    exact le_of_lt (lt_of_lt_of_le hB_lt (Nat.pow_le_pow_right hqpos (by omega)))
  have hterm_d : ∀ j : ℕ, j < k → (d + q ^ j - 1) / q ^ j = q ^ (k - 1 - j) - f j := by
    intro j hj
    have hj_le : j ≤ k - 1 := by omega
    have hpow_split : q ^ (k - 1) = q ^ j * q ^ (k - 1 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj_le]
    rw [hd_eq_sub, hpow_split, ceilDiv_mul_sub (pow_pos hqpos j) (hB_le_pow j hj_le)]
    congr 1
    dsimp [f]
    split_ifs with hj0 hjk₁
    · subst hj0; simp
    · have hk₁_split : q ^ (k₁ - 1) = q ^ j * q ^ (k₁ - 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hΔ_lt : Δ < q ^ j :=
        lt_of_le_of_lt hΔ (lt_of_lt_of_le (by omega : q - 1 < q)
          (by simpa only [pow_one] using Nat.pow_le_pow_right hqpos (by omega : 1 ≤ j)))
      rw [hk₁_split, Nat.mul_add_div (pow_pos hqpos j), Nat.div_eq_of_lt hΔ_lt, add_zero]
    · have hlt : q ^ (k₁ - 1) + Δ < q ^ j :=
        lt_of_lt_of_le hB_lt (Nat.pow_le_pow_right hqpos (by omega))
      exact Nat.div_eq_of_lt hlt
  have hf_le : ∀ j : ℕ, j < k → f j ≤ q ^ (k - 1 - j) := by
    intro j hj
    dsimp [f]
    split_ifs with hj0 hjk₁
    · subst hj0
      rw [Nat.sub_zero]
      exact le_of_lt (lt_of_lt_of_le hB_lt (Nat.pow_le_pow_right hqpos (by omega : k₁ ≤ k - 1)))
    · exact Nat.pow_le_pow_right hqpos (by omega)
    · exact Nat.zero_le _
  have hsum_f_k₁ : (∑ j ∈ Finset.range k₁, f j) = N k₁ + Δ := by
    have hk₁_eq : k₁ = (k₁ - 1) + 1 := (Nat.sub_add_cancel hk₁_pos).symm
    conv_lhs => rw [hk₁_eq, Finset.sum_range_succ']
    have hf0 : f 0 = q ^ (k₁ - 1) + Δ := rfl
    have htail : (∑ j ∈ Finset.range (k₁ - 1), f (j + 1)) = N (k₁ - 1) := by
      calc
        (∑ j ∈ Finset.range (k₁ - 1), f (j + 1))
          = ∑ j ∈ Finset.range (k₁ - 1), q ^ (k₁ - 1 - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            dsimp [f]
            split_ifs with h1
            · congr 1
              omega
            · omega
        _ = N (k₁ - 1) := sum_range_reflect_pow q (k₁ - 1)
    rw [htail, hf0]
    have hN : N (k₁ - 1) + q ^ (k₁ - 1) = N k₁ := by
      dsimp [N]
      rw [← Finset.sum_range_succ, Nat.sub_add_cancel hk₁_pos]
    omega
  have hsum_f_ge : ∀ r : ℕ, k₁ ≤ r → (∑ j ∈ Finset.range r, f j) = N k₁ + Δ := by
    intro r hr
    rw [show r = k₁ + (r - k₁) by omega, Finset.sum_range_add]
    have hzero : (∑ x ∈ Finset.range (r - k₁), f (k₁ + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      dsimp [f]
      split_ifs <;> omega
    rw [hzero, add_zero, hsum_f_k₁]
  have hdiv_qsub : (q ^ k - q ^ k₁) / (q - 1) = N k - N k₁ := by
    have h1 := geomSum_mul_sub_one q k (by omega)
    have h2 := geomSum_mul_sub_one q k₁ (by omega)
    have hN_le : N k₁ ≤ N k := Finset.sum_le_sum_of_subset (Finset.range_mono hk₁_lt.le)
    have hmul_le : (q - 1) * N k₁ ≤ (q - 1) * N k := Nat.mul_le_mul_left _ hN_le
    have hq1 : 1 ≤ q ^ k₁ := Nat.one_le_pow _ _ hqpos
    have hsub : q ^ k - q ^ k₁ = (q - 1) * (N k - N k₁) := by
      calc
        q ^ k - q ^ k₁ = ((q - 1) * N k + 1) - ((q - 1) * N k₁ + 1) := by rw [h1, h2]
        _ = (q - 1) * N k - (q - 1) * N k₁ := by omega
        _ = (q - 1) * (N k - N k₁) := (Nat.mul_sub_left_distrib _ _ _).symm
    rw [hsub, Nat.mul_div_right _ (by omega : 0 < q - 1)]
  have hn_eq : (q ^ k - q ^ k₁) / (q - 1) - Δ =
      ∑ j ∈ Finset.range k, (d + q ^ j - 1) / q ^ j := by
    have hsum_d : (∑ j ∈ Finset.range k, (d + q ^ j - 1) / q ^ j) +
        (∑ j ∈ Finset.range k, f j) = N k := by
      rw [Finset.sum_congr rfl fun j hj ↦ hterm_d j (Finset.mem_range.mp hj)]
      exact (sum_range_sub_eq_of_le k (fun j ↦ q ^ (k - 1 - j)) f hf_le).trans
        (sum_range_reflect_pow q k)
    rw [hsum_f_ge k hk₁_lt.le] at hsum_d
    rw [hdiv_qsub]
    omega
  set F_m : ℕ := ∑ j ∈ Finset.range m, f j
  have hDFm : D + F_m = q ^ (k - m) * N m := by
    dsimp [D, F_m]
    rw [Finset.sum_congr rfl fun j hj ↦ hterm_d j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm_le)]
    exact (sum_range_sub_eq_of_le m (fun j ↦ q ^ (k - 1 - j)) f
      (fun j hj ↦ hf_le j (lt_of_lt_of_le hj hm_le))).trans
      (sum_range_shift_pow q k m hm_le)
  have hFm_le : F_m ≤ q ^ (k - m) * N m := by omega
  have hFm_pos : 1 ≤ F_m := by
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm_pos
    have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) h0
    have hf0_val : f 0 = q ^ (k₁ - 1) + Δ := rfl
    have hf0 : 1 ≤ f 0 := by
      rw [hf0_val]
      exact Nat.le_add_right_of_le (Nat.one_le_pow _ _ hqpos)
    omega
  have hn_split : (q ^ k - q ^ k₁) / (q - 1) - Δ =
      D + ∑ r ∈ Finset.range (k - m), (d + q ^ (m + r) - 1) / q ^ (m + r) := by
    rw [hn_eq]
    conv_lhs => rw [show k = m + (k - m) by omega, Finset.sum_range_add]
  have hLHS_eq : ((q ^ k - q ^ k₁) / (q - 1) - Δ) * N m =
      D * N m + ∑ r ∈ Finset.range (k - m), N m * ((d + q ^ (m + r) - 1) / q ^ (m + r)) := by
    rw [hn_split, add_mul]
    congr 1
    rw [mul_comm _ (N m), Finset.mul_sum]
  have hRHS_eq : (∑ i ∈ Finset.range k,
      (q ^ (m - 1) * (D + 1) + q ^ i - 1) / q ^ i) =
      D * N m + N m + ∑ r ∈ Finset.range (k - m), (D / q ^ (r + 1) + 1) := by
    conv_lhs => rw [show k = m + (k - m) by omega, Finset.sum_range_add]
    have hpart1 : (∑ i ∈ Finset.range m, (q ^ (m - 1) * (D + 1) + q ^ i - 1) / q ^ i) =
        D * N m + N m := by
      have hterm1 : ∀ i ∈ Finset.range m,
          (q ^ (m - 1) * (D + 1) + q ^ i - 1) / q ^ i = q ^ (m - 1 - i) * (D + 1) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hpow_m : q ^ (m - 1) = q ^ i * q ^ (m - 1 - i) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow_m, mul_assoc, ceilDiv_mul_cancel (pow_pos hqpos i)]
      rw [Finset.sum_congr rfl hterm1, ← Finset.sum_mul, sum_range_reflect_pow q m]
      change N m * (D + 1) = D * N m + N m
      ring
    have hpart2 : (∑ r ∈ Finset.range (k - m),
        (q ^ (m - 1) * (D + 1) + q ^ (m + r) - 1) / q ^ (m + r)) =
        ∑ r ∈ Finset.range (k - m), (D / q ^ (r + 1) + 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpow_mr : q ^ (m + r) = q ^ (m - 1) * q ^ (r + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_mr, ceilDiv_mul_pow_cancel (pow_pos hqpos (m - 1)) (pow_pos hqpos (r + 1)),
        show D + 1 + q ^ (r + 1) - 1 = D + q ^ (r + 1) by omega,
        Nat.add_div_right D (pow_pos hqpos (r + 1))]
    rw [hpart1, hpart2, add_assoc]
  rw [hLHS_eq, hRHS_eq]
  set T : ℕ → ℕ := fun r ↦ N m * q ^ (k - 1 - m - r)
  have hsum_L : (∑ r ∈ Finset.range (k - m), N m * ((d + q ^ (m + r) - 1) / q ^ (m + r))) +
      (∑ r ∈ Finset.range (k - m), N m * f (m + r)) =
      ∑ r ∈ Finset.range (k - m), T r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [hterm_d (m + r) (by omega), show k - 1 - (m + r) = k - 1 - m - r by omega,
      ← mul_add, Nat.sub_add_cancel (by
        have := hf_le (m + r) (by omega)
        rwa [show k - 1 - (m + r) = k - 1 - m - r by omega] at this)]
  have hsum_R : (∑ r ∈ Finset.range (k - m), (D / q ^ (r + 1) + 1)) +
      (∑ r ∈ Finset.range (k - m), (F_m - 1) / q ^ (r + 1)) =
      ∑ r ∈ Finset.range (k - m), T r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    have hpow_km : q ^ (k - m) * N m = q ^ (r + 1) * T r := by
      dsimp [T]
      rw [← mul_assoc, mul_comm (q ^ (r + 1)) (N m), mul_assoc, ← pow_add,
        mul_comm (q ^ (k - m)) (N m)]
      congr 2
      omega
    have hD_eq : D = q ^ (r + 1) * T r - F_m := by
      rw [← hpow_km]
      omega
    have hFm_le' : F_m ≤ q ^ (r + 1) * T r := hpow_km ▸ hFm_le
    have hdiv_D : D / q ^ (r + 1) = T r - ((F_m - 1) / q ^ (r + 1) + 1) := by
      rw [hD_eq, floorDiv_mul_sub (pow_pos hqpos (r + 1)) hFm_le',
        ceilDiv_sub_one_of_pos hFm_pos (pow_pos hqpos (r + 1))]
    have hceil_le : (F_m - 1) / q ^ (r + 1) + 1 ≤ T r := by
      rw [← ceilDiv_sub_one_of_pos hFm_pos (pow_pos hqpos (r + 1))]
      exact (Nat.div_le_iff_le_mul_add_pred (pow_pos hqpos (r + 1))).mpr (by omega)
    rw [hdiv_D, add_assoc, add_comm 1 ((F_m - 1) / q ^ (r + 1))]
    exact Nat.sub_add_cancel hceil_le
  have hexcess : (∑ r ∈ Finset.range (k - m), (F_m - 1) / q ^ (r + 1)) <
      N m + ∑ r ∈ Finset.range (k - m), N m * f (m + r) := by
    by_cases hk₁_le : k₁ ≤ m
    · have hFm_val : F_m = N k₁ + Δ := hsum_f_ge m hk₁_le
      have hFm_sub : F_m - 1 = q * N (k₁ - 1) + Δ := by
        have hk₁_eq : k₁ = 1 + (k₁ - 1) := (Nat.add_sub_cancel' hk₁_pos).symm
        have hN_split : N k₁ = 1 + q * N (k₁ - 1) := by
          dsimp [N]
          rw [hk₁_eq, geomSum_split]
          simp
        omega
      have hterm_ex : ∀ r : ℕ, (F_m - 1) / q ^ (r + 1) = N (k₁ - 1 - r) := by
        intro r
        rw [hFm_sub, pow_succ', ← Nat.div_div_eq_div_mul (q * N (k₁ - 1) + Δ) q (q ^ r),
          Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega : Δ < q), add_zero,
          geomSum_div_pow hq (k₁ - 1) r]
      have hsum_le : (∑ r ∈ Finset.range (k - m), (F_m - 1) / q ^ (r + 1)) ≤
          ∑ r ∈ Finset.range (k₁ - 1), N (k₁ - 1 - r) := by
        rw [Finset.sum_congr rfl fun r _ ↦ hterm_ex r]
        by_cases hkm : k - m ≤ k₁ - 1
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono hkm)
        · rw [show k - m = (k₁ - 1) + ((k - m) - (k₁ - 1)) by omega, Finset.sum_range_add]
          have hzero : (∑ x ∈ Finset.range ((k - m) - (k₁ - 1)),
              N (k₁ - 1 - ((k₁ - 1) + x))) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            have h0 : k₁ - 1 - ((k₁ - 1) + x) = 0 := by omega
            rw [h0]
            simp [N]
          rw [hzero, add_zero]
      have hlt_Nk₁ : (∑ r ∈ Finset.range (k₁ - 1), N (k₁ - 1 - r)) < N k₁ := by
        have h := sum_range_geomSum_lt hq (k₁ - 1)
        rwa [Nat.sub_add_cancel hk₁_pos] at h
      have hNk₁_le : N k₁ ≤ N m := Finset.sum_le_sum_of_subset (Finset.range_mono hk₁_le)
      omega
    · have hm_lt : m < k₁ := by omega
      have hFm_val : F_m = q ^ (k₁ - m) * N m + Δ := by
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        dsimp [F_m]
        conv_lhs => rw [hm_eq, Finset.sum_range_succ']
        have hf0 : f 0 = q ^ (k₁ - 1) + Δ := rfl
        have htail : (∑ j ∈ Finset.range (m - 1), f (j + 1)) =
            q ^ (k₁ - m) * N (m - 1) := by
          have hcong : (∑ j ∈ Finset.range (m - 1), f (j + 1)) =
              ∑ j ∈ Finset.range (m - 1), q ^ (k₁ - 1 - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            dsimp [f]
            split_ifs with h1
            · congr 1
              omega
            · omega
          rw [hcong, sum_range_shift_pow q (k₁ - 1) (m - 1) (by omega),
            show (k₁ - 1) - (m - 1) = k₁ - m by omega]
        rw [htail, hf0]
        have hN_eq : N m = q ^ (m - 1) + N (m - 1) := by
          conv_lhs =>
            dsimp [N]
            rw [hm_eq, Finset.sum_range_succ, add_comm]
        have hpow_eq : q ^ (k₁ - m) * q ^ (m - 1) = q ^ (k₁ - 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          q ^ (k₁ - m) * N (m - 1) + (q ^ (k₁ - 1) + Δ)
            = q ^ (k₁ - m) * N (m - 1) + q ^ (k₁ - m) * q ^ (m - 1) + Δ := by
              rw [hpow_eq]; ring
          _ = q ^ (k₁ - m) * (q ^ (m - 1) + N (m - 1)) + Δ := by ring
          _ = q ^ (k₁ - m) * N m + Δ := by rw [← hN_eq]
      have hhead_le : ∀ r : ℕ, r < k₁ - m →
          (F_m - 1) / q ^ (r + 1) ≤ N m * f (m + r) := by
        intro r hr
        have hf_mr : f (m + r) = q ^ (k₁ - 1 - m - r) := by
          dsimp [f]
          split_ifs with h1 h2
          · omega
          · congr 1
            omega
          · omega
        have hpow_split : q ^ (k₁ - m) = q ^ (r + 1) * q ^ (k₁ - 1 - m - r) := by
          rw [← pow_add]
          congr 1
          omega
        have hlt_mul : F_m - 1 < q ^ (r + 1) * (N m * f (m + r) + 1) := by
          rw [hFm_val, hf_mr, mul_add, mul_one, ← mul_assoc,
            mul_comm (q ^ (r + 1)) (N m), mul_assoc, ← hpow_split,
            mul_comm (N m) (q ^ (k₁ - m))]
          have hΔ_lt : Δ < q ^ (r + 1) :=
            lt_of_le_of_lt hΔ (lt_of_lt_of_le (by omega : q - 1 < q)
              (by simpa only [pow_one] using Nat.pow_le_pow_right hqpos (by omega : 1 ≤ r + 1)))
          omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_mul)
      have htail_le : ∀ s : ℕ,
          (F_m - 1) / q ^ ((k₁ - m) + (s + 1)) ≤ N (m - 1 - s) := by
        intro s
        have hN_div : N (m - 1 - s) = N m / q ^ (s + 1) := by
          dsimp [N]
          rw [geomSum_div_pow hq m (s + 1)]
          congr 2
          omega
        rw [hN_div]
        set Q := N m / q ^ (s + 1)
        set R := N m % q ^ (s + 1)
        have hdiv : q ^ (s + 1) * Q + R = N m := Nat.div_add_mod (N m) (q ^ (s + 1))
        have hR_lt : R < q ^ (s + 1) := Nat.mod_lt (N m) (pow_pos hqpos (s + 1))
        have hlt_mul : F_m - 1 < q ^ ((k₁ - m) + (s + 1)) * (Q + 1) := by
          have hpow_add : q ^ ((k₁ - m) + (s + 1)) = q ^ (k₁ - m) * q ^ (s + 1) :=
            pow_add q (k₁ - m) (s + 1)
          have hΔ_lt : Δ < q ^ (k₁ - m) :=
            lt_of_le_of_lt hΔ (lt_of_lt_of_le (by omega : q - 1 < q)
              (by simpa only [pow_one] using Nat.pow_le_pow_right hqpos (by omega : 1 ≤ k₁ - m)))
          have hR_mul : q ^ (k₁ - m) * (R + 1) ≤ q ^ (k₁ - m) * q ^ (s + 1) :=
            Nat.mul_le_mul_left _ hR_lt
          rw [hFm_val, hpow_add]
          nth_rw 1 [← hdiv]
          calc
            q ^ (k₁ - m) * (q ^ (s + 1) * Q + R) + Δ - 1
              < q ^ (k₁ - m) * (q ^ (s + 1) * Q + R) + q ^ (k₁ - m) := by omega
            _ = q ^ (k₁ - m) * q ^ (s + 1) * Q + q ^ (k₁ - m) * (R + 1) := by ring
            _ ≤ q ^ (k₁ - m) * q ^ (s + 1) * Q + q ^ (k₁ - m) * q ^ (s + 1) :=
              Nat.add_le_add_left hR_mul _
            _ = q ^ (k₁ - m) * q ^ (s + 1) * (Q + 1) := by ring
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_mul)
      by_cases hkm : k - m ≤ k₁ - m
      · have hle1 : (∑ r ∈ Finset.range (k - m), (F_m - 1) / q ^ (r + 1)) ≤
            ∑ r ∈ Finset.range (k - m), N m * f (m + r) :=
          Finset.sum_le_sum fun r hr ↦ hhead_le r (lt_of_lt_of_le (Finset.mem_range.mp hr) hkm)
        have hNm_pos : 1 ≤ N m := geomSum_pos hm_pos
        omega
      · have hk₁m_lt : k₁ - m < k - m := by omega
        rw [show k - m = (k₁ - m) + (k - k₁) by omega, Finset.sum_range_add]
        have h1 : (∑ r ∈ Finset.range (k₁ - m), (F_m - 1) / q ^ (r + 1)) ≤
            ∑ r ∈ Finset.range (k₁ - m), N m * f (m + r) :=
          Finset.sum_le_sum fun r hr ↦ hhead_le r (Finset.mem_range.mp hr)
        have h2 : (∑ s ∈ Finset.range (k - k₁), (F_m - 1) / q ^ ((k₁ - m) + s + 1)) ≤
            ∑ s ∈ Finset.range (m - 1), N (m - 1 - s) := by
          have h2a : (∑ s ∈ Finset.range (k - k₁), (F_m - 1) / q ^ ((k₁ - m) + s + 1)) ≤
              ∑ s ∈ Finset.range (k - k₁), N (m - 1 - s) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [show (k₁ - m) + s + 1 = (k₁ - m) + (s + 1) by omega]
            exact htail_le s
          refine h2a.trans ?_
          by_cases hkk₁ : k - k₁ ≤ m - 1
          · exact Finset.sum_le_sum_of_subset (Finset.range_mono hkk₁)
          · rw [show k - k₁ = (m - 1) + ((k - k₁) - (m - 1)) by omega, Finset.sum_range_add]
            have hzero : (∑ x ∈ Finset.range ((k - k₁) - (m - 1)),
                N (m - 1 - ((m - 1) + x))) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              have h0 : m - 1 - ((m - 1) + x) = 0 := by omega
              rw [h0]
              simp [N]
            rw [hzero, add_zero]
        have h2_lt : (∑ s ∈ Finset.range (m - 1), N (m - 1 - s)) < N m := by
          have h := sum_range_geomSum_lt hq (m - 1)
          rwa [Nat.sub_add_cancel hm_pos] at h
        have h3 : (∑ r ∈ Finset.range (k₁ - m), N m * f (m + r)) ≤
            ∑ r ∈ Finset.range ((k₁ - m) + (k - k₁)), N m * f (m + r) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right _ _))
        omega
  omega

/-- Corollary of `solomonStiffler_blockGriesmerBound_strict` phrased directly in terms of
`TauCeti.griesmerBound`. -/
theorem solomonStiffler_griesmerBound_strict {q k k₁ Δ m : ℕ}
    (hq : 2 ≤ q) (hk₁_lt : k₁ < k) (hk₁_pos : 1 ≤ k₁) (hΔ : Δ ≤ q - 1)
    (hne : ¬ (k₁ = 1 ∧ Δ = q - 1)) (hm_pos : 1 ≤ m) (hm_le : m ≤ k) :
    ((q ^ k - q ^ k₁) / (q - 1) - Δ) * (∑ i ∈ Finset.range m, q ^ i) <
      TauCeti.griesmerBound q k
        (q ^ (m - 1) *
          (TauCeti.griesmerBound q m (q ^ (k - 1) - q ^ (k₁ - 1) - Δ) + 1)) := by
  rw [TauCeti.griesmerBound_def, TauCeti.griesmerBound_def]
  exact solomonStiffler_blockGriesmerBound_strict hq hk₁_lt hk₁_pos hΔ hne hm_pos hm_le

end GriesmerOptimalityHelpers

end Papers.arxiv_2511_15207
