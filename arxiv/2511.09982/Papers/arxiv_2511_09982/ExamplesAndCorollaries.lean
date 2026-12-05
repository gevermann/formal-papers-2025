module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "The Reidemeister
   spectrum of ZM-groups", arXiv:2511.09982, https://arxiv.org/abs/2511.09982, DOI:
   https://doi.org/10.1017/S0004972725100798. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2511_09982.Spectrum

/-!
# Examples, Corollaries, and Errata Counterexamples

This module formalizes Examples 1.2 and 1.4 and Corollary 1.3 of `arXiv:2511.09982` (dated
November 13, 2025; DOI `10.1017/S0004972725100798`), together with sharp conditions and explicit
counterexamples documenting the three errata in the paper.

## Main declarations

* `hpow_3_4_2`, `quaternionGroupThreeEquivZMGroup`, `reidemeisterSpectrum_zmGroup_3_4_2`,
  `reidemeisterSpectrum_quaternionGroup_three`: Example 1.2, showing
  $\mathrm{Dic}_3 \cong \mathrm{ZM}(3, 4, 2)$ and $\mathrm{Spec}_R(\mathrm{Dic}_3) = \{4, 6\}$.
* `reidemeisterNumber_zmAutOfParam_of_prime_of_reach`,
  `reidemeisterSpectrum_zmGroup_of_prime_of_orderOf_eq_totient`: repaired Corollary 1.3 for prime
  $n$ and $r \not\equiv 1 \pmod m$ when $x_1$ is a power of $r \bmod m$ (or $o_m(r) = \varphi(m)$).
* `hpow_7_3_2`, `reidemeisterSpectrum_zmGroup_7_3_2`, `hpow_1_3_1`,
  `reidemeisterSpectrum_zmGroup_1_3_1`: counterexamples $\mathrm{ZM}(7, 3, 2)$ (where
  $\mathrm{Spec}_R = \{3, 5\} \ne \{5\}$) and $\mathrm{ZM}(1, 3, 1)$ (where
  $\mathrm{Spec}_R = \{1, 3\} \ne \{3\}$) to the unamended Corollary 1.3.
* `dihedralGroupEquivZMGroup`, `mem_reidemeisterSpectrum_dihedralGroup_of_odd`,
  `reidemeisterSpectrum_dihedralGroup_three`, `reidemeisterSpectrum_dihedralGroup_five`:
  Example 1.4, showing $D_{2m} \cong \mathrm{ZM}(m, 2, m - 1)$ for odd $m \ge 3$,
  $(m + 3)/2 \in \mathrm{Spec}_R(D_{2m})$, $\mathrm{Spec}_R(D_6) = \{3\}$, and the
  counterexample $\mathrm{Spec}_R(D_{10}) = \{2, 4\} \ne \{4\}$.
* `hpow_5_6_4`, `natCard_mulAut_zmGroup_5_6_4`: counterexample
  $|\mathrm{Aut}(\mathrm{ZM}(5, 6, 4))| = 40 \ne 60$ to the unamended order formula in Theorem 2.1.

## Source correspondence

* `paper.tex` (`arXiv:2511.09982`, Sections 1–2):
  * Lines 87–92 (Example 1.2): `quaternionGroupThreeEquivZMGroup`,
    `reidemeisterSpectrum_zmGroup_3_4_2`, `reidemeisterSpectrum_quaternionGroup_three`.
  * Lines 96–104 and 188–203 (Corollary 1.3):
    `reidemeisterNumber_zmAutOfParam_of_prime_of_reach`,
    `reidemeisterSpectrum_zmGroup_of_prime_of_orderOf_eq_totient`,
    `reidemeisterSpectrum_zmGroup_7_3_2`, `reidemeisterSpectrum_zmGroup_1_3_1`.
  * Lines 106–111 (Example 1.4): `dihedralGroupEquivZMGroup`,
    `mem_reidemeisterSpectrum_dihedralGroup_of_odd`,
    `reidemeisterSpectrum_dihedralGroup_three`, `reidemeisterSpectrum_dihedralGroup_five`.
  * Lines 132–143 (Theorem 2.1 order formula): `natCard_mulAut_zmGroup_5_6_4`.

## Formalization Notes

* **Corollary 1.3 (`paper.tex:96-104`) and Example 1.4 (`paper.tex:106-111`)**: the singleton
  spectrum formula $\{n - 1 + S / n\}$ requires both $r \not\equiv 1 \pmod m$ (ruling out $m = 1$,
  refuted by $\mathrm{ZM}(1, 3, 1)$) and $o_m(r) = \varphi(m)$ (refuted by $\mathrm{ZM}(7, 3, 2)$
  and $D_{10} \cong \mathrm{ZM}(5, 2, 4)$).
* **Theorem 2.1 (`paper.tex:132-143`)**: the automorphism count $m \varphi(m) (n / d)$ omits
  $(y, n) = 1$ (refuted by $\mathrm{ZM}(5, 6, 4)$, where $|\mathrm{Aut}| = 40 \ne 60$). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_09982

/-! ### 0. Private Concrete `orderOf` Helpers -/

private lemma orderOf_zmod_eq_of_dvd {k r d : ℕ} (hd_pos : 0 < d)
    (hpow : (r : ZMod k) ^ d = 1)
    (hmin : ∀ e : ℕ, 0 < e → e < d → (r : ZMod k) ^ e ≠ 1) :
    orderOf (r : ZMod k) = d := by
  have hdvd : orderOf (r : ZMod k) ∣ d := orderOf_dvd_of_pow_eq_one hpow
  have hord_pos : 0 < orderOf (r : ZMod k) := Nat.pos_of_dvd_of_pos hdvd hd_pos
  have hle : orderOf (r : ZMod k) ≤ d := Nat.le_of_dvd hd_pos hdvd
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (hmin _ hord_pos hlt (pow_orderOf_eq_one _)).elim
  · exact heq

private lemma orderOf_two_zmod_three : orderOf ((2 : ℕ) : ZMod 3) = 2 :=
  orderOf_zmod_eq_of_dvd (by decide) (by decide) (by
    intro e he0 he2
    interval_cases e
    decide)

private lemma orderOf_two_zmod_seven : orderOf ((2 : ℕ) : ZMod 7) = 3 :=
  orderOf_zmod_eq_of_dvd (by decide) (by decide) (by
    intro e he0 he3
    interval_cases e <;> decide)

private lemma orderOf_four_zmod_five : orderOf ((4 : ℕ) : ZMod 5) = 2 :=
  orderOf_zmod_eq_of_dvd (by decide) (by decide) (by
    intro e he0 he2
    interval_cases e
    decide)

private lemma orderOf_one_zmod_one : orderOf ((1 : ℕ) : ZMod 1) = 1 := by
  have h1 : ((1 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h1, orderOf_one]

/-! ### 1. Example 1.2: Dicyclic Group `Dic_3 = ZM(3, 4, 2)` -/

section Example12

/-- Modular power witness $2^4 \equiv 1 \pmod 3$. -/
theorem hpow_3_4_2 : 2 ^ 4 ≡ 1 [MOD 3] := by decide

private lemma hcop_3_2 : Nat.Coprime 3 (2 - 1) := by decide

private abbrev dic3A : ZMGroup 3 4 2 (by decide) hpow_3_4_2 :=
  zmElem 3 4 2 (by decide) hpow_3_4_2 2 1

private abbrev dic3X : ZMGroup 3 4 2 (by decide) hpow_3_4_2 :=
  zmB 3 4 2 (by decide) hpow_3_4_2

private lemma dic3A_pow_one :
    dic3A ^ 1 = zmElem 3 4 2 (Nat.zero_lt_succ 3) hpow_3_4_2 2 1 :=
  pow_one _

private lemma dic3A_pow_two :
    dic3A ^ 2 = zmElem 3 4 2 (Nat.zero_lt_succ 3) hpow_3_4_2 0 2 := by
  rw [sq, dic3A, show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
  congr 1

private lemma dic3A_pow_three :
    dic3A ^ 3 = zmElem 3 4 2 (Nat.zero_lt_succ 3) hpow_3_4_2 2 0 := by
  rw [pow_succ, dic3A_pow_two, dic3A, show (0 : ZMod 4) = ((0 : ℕ) : ZMod 4) from rfl,
    show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
  congr 1

private lemma dic3A_pow_four :
    dic3A ^ 4 = zmElem 3 4 2 (Nat.zero_lt_succ 3) hpow_3_4_2 0 1 := by
  rw [pow_succ, dic3A_pow_three, dic3A, show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl,
    zmElem_mul_nat]
  congr 1

private lemma dic3A_pow_five :
    dic3A ^ 5 = zmElem 3 4 2 (Nat.zero_lt_succ 3) hpow_3_4_2 2 2 := by
  rw [pow_succ, dic3A_pow_four, dic3A, show (0 : ZMod 4) = ((0 : ℕ) : ZMod 4) from rfl,
    show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
  congr 1

private lemma dic3A_pow_six : dic3A ^ 6 = 1 := by
  rw [pow_succ, dic3A_pow_five, dic3A, show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl,
    zmElem_mul_nat]
  have h0 : zmElem 3 4 2 (by decide) hpow_3_4_2 ((2 + 2 : ℕ) : ZMod 4)
      (((2 : ℕ) : ZMod 3) ^ 2 * 2 + 1) = zmElem 3 4 2 (by decide) hpow_3_4_2 0 0 := by
    congr 1
  rw [h0]
  exact zmElem_zero_zero

private lemma dic3X_sq : dic3X ^ 2 = dic3A ^ 3 := by
  rw [sq, dic3X, ← zmElem_one_zero, show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
    zmElem_mul_nat, dic3A_pow_three]
  congr 1

private lemma dic3A_mul_dic3X : dic3A * dic3X = dic3X * dic3A ^ 5 := by
  rw [dic3A, dic3X, ← zmElem_one_zero, dic3A_pow_five,
    show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl,
    show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
    zmElem_mul_nat, zmElem_mul_nat]
  congr 1

private lemma dic3A_pow_mul_dic3X (k : ℕ) : dic3A ^ k * dic3X = dic3X * dic3A ^ (5 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      dic3A ^ (k + 1) * dic3X = dic3A ^ k * (dic3A * dic3X) := by rw [pow_succ, mul_assoc]
      _ = dic3A ^ k * (dic3X * dic3A ^ 5) := by rw [dic3A_mul_dic3X]
      _ = (dic3A ^ k * dic3X) * dic3A ^ 5 := by rw [mul_assoc]
      _ = dic3X * dic3A ^ (5 * (k + 1)) := by
        rw [ih, mul_assoc, ← pow_add]
        congr 2

private lemma dic3A_pow_modEq {u v : ℕ} (h : u ≡ v [MOD 6]) : dic3A ^ u = dic3A ^ v := by
  have hmod : ∀ w : ℕ, dic3A ^ w = dic3A ^ (w % 6) := by
    intro w
    conv_lhs => rw [← Nat.div_add_mod w 6]
    rw [pow_add, pow_mul, dic3A_pow_six, one_pow, one_mul]
  rw [hmod u, hmod v, h]

private lemma dic3X_mul_dic3A_pow_lt {k : ℕ} (hk : k < 6) :
    ∃ u : ZMod 4, ∃ v : ZMod 3, dic3X * dic3A ^ k =
      zmElem 3 4 2 (by decide) hpow_3_4_2 u v ∧ u ≠ 0 := by
  interval_cases k
  · refine ⟨1, 0, ?_, by decide⟩
    simp [dic3X]
  · refine ⟨3, 1, ?_, by decide⟩
    rw [dic3X, ← zmElem_one_zero, dic3A_pow_one,
      show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
    congr 1
  · refine ⟨1, 2, ?_, by decide⟩
    rw [dic3X, ← zmElem_one_zero, dic3A_pow_two,
      show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      show (0 : ZMod 4) = ((0 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
    congr 1
  · refine ⟨3, 0, ?_, by decide⟩
    rw [dic3X, ← zmElem_one_zero, dic3A_pow_three,
      show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
    congr 1
  · refine ⟨1, 1, ?_, by decide⟩
    rw [dic3X, ← zmElem_one_zero, dic3A_pow_four,
      show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      show (0 : ZMod 4) = ((0 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
    congr 1
  · refine ⟨3, 2, ?_, by decide⟩
    rw [dic3X, ← zmElem_one_zero, dic3A_pow_five,
      show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, zmElem_mul_nat]
    congr 1

private def dic3ToZMHom : QuaternionGroup 3 →* ZMGroup 3 4 2 (by decide) hpow_3_4_2 where
  toFun
    | QuaternionGroup.a i => dic3A ^ i.val
    | QuaternionGroup.xa i => dic3X * dic3A ^ i.val
  map_one' := by
    change dic3A ^ (0 : ZMod (2 * 3)).val = 1
    simp
  map_mul' := by
    rintro (i | i) (j | j)
    · simp only [QuaternionGroup.a_mul_a, ← pow_add]
      apply dic3A_pow_modEq
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · simp only [QuaternionGroup.a_mul_xa]
      rw [← mul_assoc, dic3A_pow_mul_dic3X, mul_assoc, ← pow_add]
      congr 1
      apply dic3A_pow_modEq
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      fin_cases i <;> fin_cases j <;> decide
    · simp only [QuaternionGroup.xa_mul_a, mul_assoc, ← pow_add]
      congr 1
      apply dic3A_pow_modEq
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · simp only [QuaternionGroup.xa_mul_xa]
      have hrearr : dic3X * dic3A ^ i.val * (dic3X * dic3A ^ j.val) =
          dic3X ^ 2 * dic3A ^ (5 * i.val + j.val) := by
        calc
          dic3X * dic3A ^ i.val * (dic3X * dic3A ^ j.val) =
              dic3X * (dic3A ^ i.val * dic3X) * dic3A ^ j.val := by group
          _ = dic3X ^ 2 * dic3A ^ (5 * i.val + j.val) := by
            rw [dic3A_pow_mul_dic3X, sq, pow_add]
            group
      rw [hrearr, dic3X_sq, ← pow_add]
      apply dic3A_pow_modEq
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      fin_cases i <;> fin_cases j <;> decide

/-- Explicit group isomorphism between the dicyclic group
$\mathrm{Dic}_3 = \mathrm{QuaternionGroup}\; 3$ of order $12$ and $\mathrm{ZM}(3, 4, 2)$, mapping
$a \mapsto b^2 a$ and $x \mapsto b$. -/
noncomputable def quaternionGroupThreeEquivZMGroup :
    QuaternionGroup 3 ≃* ZMGroup 3 4 2 (by decide) hpow_3_4_2 := by
  have : Finite (ZMGroup 3 4 2 (by decide) hpow_3_4_2) :=
    Finite.of_equiv (ZMod 4 × ZMod 3) (zmElemEquiv 3 4 2 (by decide) hpow_3_4_2)
  have : Fintype (ZMGroup 3 4 2 (by decide) hpow_3_4_2) := Fintype.ofFinite _
  refine MulEquiv.ofBijective dic3ToZMHom ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨(injective_iff_map_eq_one dic3ToZMHom).mpr ?_, ?_⟩
  · rintro (i | i) h
    · dsimp [dic3ToZMHom] at h
      have hi : i.val < 6 := ZMod.val_lt i
      interval_cases hv : i.val
      · have hi0 : i = 0 := by
          rw [← ZMod.natCast_zmod_val i, hv]
          rfl
        subst hi0
        rfl
      · exfalso
        rw [dic3A_pow_one, ← zmElem_zero_zero, zmElem_eq_iff] at h
        exact absurd h.1 (by decide)
      · exfalso
        rw [dic3A_pow_two, ← zmElem_zero_zero, zmElem_eq_iff] at h
        exact absurd h.2 (by decide)
      · exfalso
        rw [dic3A_pow_three, ← zmElem_zero_zero, zmElem_eq_iff] at h
        exact absurd h.1 (by decide)
      · exfalso
        rw [dic3A_pow_four, ← zmElem_zero_zero, zmElem_eq_iff] at h
        exact absurd h.2 (by decide)
      · exfalso
        rw [dic3A_pow_five, ← zmElem_zero_zero, zmElem_eq_iff] at h
        exact absurd h.1 (by decide)
    · exfalso
      dsimp [dic3ToZMHom] at h
      obtain ⟨u, v, heq, hu0⟩ := dic3X_mul_dic3A_pow_lt (ZMod.val_lt i)
      rw [heq, ← zmElem_zero_zero, zmElem_eq_iff] at h
      exact hu0 h.1
  · rw [QuaternionGroup.card, ← Nat.card_eq_fintype_card, natCard_zmGroup]

/-- The group $\mathrm{ZM}(3, 4, 2)$ has Reidemeister spectrum $\{4, 6\}$. -/
theorem reidemeisterSpectrum_zmGroup_3_4_2 :
    Group.reidemeisterSpectrum (ZMGroup 3 4 2 (by decide) hpow_3_4_2) = {4, 6} := by
  have htot : orderOf ((2 : ℕ) : ZMod 3) = Nat.totient 3 := by
    rw [orderOf_two_zmod_three]
    decide
  rw [reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient (by decide) hcop_3_2 htot]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr0 : rBracket 2 0 = 0 := rBracket_zero 2
  have hr1 : rBracket 2 1 = 1 := rBracket_one 2
  have hr2 : rBracket 2 2 = 3 := by rw [rBracket_def]; decide
  have hr3 : rBracket 2 3 = 7 := by rw [rBracket_def]; decide
  have hsum : ∀ d : ℕ,
      (∑ v ∈ Finset.range 3,
          ∑ u ∈ (Finset.range 4).filter (fun u ↦ d ∣ u),
            Nat.gcd 3 (rBracket 2 u) *
              (4 / orderOf ((2 : ℕ) : ZMod (zmModulus 3 2 u v)))) =
        ∑ v ∈ Finset.range 3,
          ∑ u ∈ (Finset.range 4).filter (fun u ↦ d ∣ u),
            Nat.gcd 3 (rBracket 2 u) *
              (4 / if zmModulus 3 2 u v = 1 then 1 else 2) := by
    intro d
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hk_cases : zmModulus 3 2 u v = 1 ∨ zmModulus 3 2 u v = 3 := by
      rw [zmModulus_def]
      have hdvd : Nat.gcd 3 (rBracket 2 u) ∣ 3 := Nat.gcd_dvd_left _ _
      have hk_dvd : Nat.gcd 3 (rBracket 2 u) / Nat.gcd (Nat.gcd 3 (rBracket 2 u)) v ∣ 3 :=
        dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hdvd
      rcases (Nat.dvd_prime Nat.prime_three).mp hk_dvd with h1 | h3
      · exact Or.inl h1
      · exact Or.inr h3
    rcases hk_cases with hk1 | hk3
    · have hzm := hk1
      generalize zmModulus 3 2 u v = k at hzm ⊢
      subst hzm
      have h2_1 : ((2 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h2_1]
      simp
    · have hzm := hk3
      generalize zmModulus 3 2 u v = k at hzm ⊢
      subst hzm
      rw [orderOf_two_zmod_three]
      simp
  constructor
  · rintro ⟨y, hy_lt, hy_cop, hy_mod, rfl⟩
    rw [orderOf_two_zmod_three] at hy_mod
    interval_cases y
    · exact absurd hy_cop (by decide)
    · right
      rw [hsum]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
        zmModulus_def, hr0, hr1, hr2, hr3]
      decide
    · exact absurd hy_cop (by decide)
    · left
      rw [hsum]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
        zmModulus_def, hr0, hr1, hr2, hr3]
      decide
  · rintro (rfl | rfl)
    · refine ⟨3, by decide, by decide, ?_, ?_⟩
      · rw [orderOf_two_zmod_three]
        decide
      · rw [hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2, hr3]
        decide
    · refine ⟨1, by decide, by decide, ?_, ?_⟩
      · rw [orderOf_two_zmod_three]
      · rw [hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2, hr3]
        decide

/-- The dicyclic group $\mathrm{Dic}_3 = \mathrm{QuaternionGroup}\; 3$ has Reidemeister spectrum
$\{4, 6\}$. -/
theorem reidemeisterSpectrum_quaternionGroup_three :
    Group.reidemeisterSpectrum (QuaternionGroup 3) = {4, 6} := by
  rw [Group.reidemeisterSpectrum_congr quaternionGroupThreeEquivZMGroup,
    reidemeisterSpectrum_zmGroup_3_4_2]

end Example12

/-! ### 2. Corollary 1.3 (Prime `n`) and Errata Counterexamples -/

section Corollary13

/-- For prime $n$ and $r \not\equiv 1 \pmod m$, every automorphism $f_{(x_1, x_2, y)}$ of
$\mathrm{ZM}(m, n, r)$ with $x_1 \equiv r^{\alpha_0} \pmod m$ (in particular $x_1 = 1$) satisfies
$y = 1$ and $R(f_{(x_1, x_2, y)}) = n - 1 + S / n$, where $S = \sum_{u=0}^{n-1} (m, [u]_r)$. -/
theorem reidemeisterNumber_zmAutOfParam_of_prime_of_reach {m n r : ℕ} {hn : 0 < n}
    {hpow : r ^ n ≡ 1 [MOD m]} (hm : 0 < m) (hr1 : m.Coprime (r - 1))
    (hprime : Nat.Prime n) (hr_ne : ¬ (r ≡ 1 [MOD m])) (p : ZMAutParam m n r)
    (hreach : ∃ α₀ : ℕ, r ^ α₀ ≡ p.x₁ [MOD m]) :
    MonoidHom.reidemeisterNumber
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom =
      (((n - 1 + (∑ u ∈ Finset.range n, m.gcd (rBracket r u)) / n : ℕ)) : ℕ∞) := by
  have hd_eq : orderOf (r : ZMod m) = n := by
    rcases hprime.eq_one_or_self_of_dvd _ (orderOf_r_dvd_n hn hpow) with h1 | hd
    · exfalso
      apply hr_ne
      have : NeZero m := ⟨hm.ne'⟩
      have hpow1 := pow_orderOf_eq_one (r : ZMod m)
      rw [h1, pow_one] at hpow1
      exact (ZMod.natCast_eq_natCast_iff r 1 m).mp (by simpa using hpow1)
    · exact hd
  have hy_eq : p.y = 1 := by
    have hy_mod : p.y ≡ 1 [MOD n] := hd_eq ▸ p.y_modEq
    have h1 : p.y % n = 1 % n := hy_mod
    rw [Nat.mod_eq_of_lt p.y_lt, Nat.mod_eq_of_lt hprime.one_lt] at h1
    exact h1
  rw [reidemeisterNumber_zmAutOfParam_of_pow_modEq hm hr1 p hreach]
  congr 1
  have hfilter : (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u) =
      Finset.range n := by
    ext u
    simp [hy_eq, Nat.div_self hn]
  rw [hfilter]
  have hinner : ∀ u ∈ Finset.range n,
      (∑ v ∈ Finset.range m,
          m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))) =
        m * (n - 1 + m.gcd (rBracket r u)) := by
    intro u _
    set g := m.gcd (rBracket r u)
    have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left _ _
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
    have hord_cases : ∀ v : ℕ,
        orderOf (r : ZMod (zmModulus m r u v)) = if g ∣ v then 1 else n := by
      intro v
      set k := zmModulus m r u v
      have hk_pos : 0 < k := zmModulus_pos hm r u v
      have hk_eq_div : k = g / g.gcd v := zmModulus_def m r u v
      have hk_dvd_g : k ∣ g := by
        rw [hk_eq_div]
        exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g v)
      have hk_dvd_m : k ∣ m := dvd_trans hk_dvd_g hg_dvd_m
      have hpow_k : r ^ n ≡ 1 [MOD k] := hpow.of_dvd hk_dvd_m
      have hord_dvd_n : orderOf (r : ZMod k) ∣ n := orderOf_r_dvd_n hn hpow_k
      have hk_eq_one_iff : k = 1 ↔ g ∣ v := by
        constructor
        · intro hk1
          have hg_eq : g = g.gcd v := by
            have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left g v)
            rw [← hk_eq_div, hk1, one_mul] at hmul
            exact hmul.symm
          exact hg_eq ▸ Nat.gcd_dvd_right g v
        · intro hgv
          have hgcd_eq : g.gcd v = g := Nat.gcd_eq_left hgv
          rw [hk_eq_div, hgcd_eq, Nat.div_self hg_pos]
      by_cases hgv : g ∣ v
      · simp only [hgv, ↓reduceIte]
        have hk1 : k = 1 := hk_eq_one_iff.mpr hgv
        rw [hk1]
        have hsub : Subsingleton (ZMod 1) := inferInstance
        rw [Subsingleton.elim (r : ZMod 1) 1, orderOf_one]
      · simp only [hgv, ↓reduceIte]
        rcases hprime.eq_one_or_self_of_dvd _ hord_dvd_n with h1 | hself
        · exfalso
          apply hgv
          apply hk_eq_one_iff.mp
          have : NeZero k := ⟨hk_pos.ne'⟩
          have hpow1 := pow_orderOf_eq_one (r : ZMod k)
          rw [h1, pow_one] at hpow1
          have hmod1 : r ≡ 1 [MOD k] :=
            (ZMod.natCast_eq_natCast_iff r 1 k).mp (by simpa using hpow1)
          have hk_dvd_r1 : k ∣ r - 1 := by
            rcases eq_or_ne k 1 with hk1 | hk_ne1
            · rw [hk1]
              exact one_dvd _
            · have hk_gt1 : 1 < k := by omega
              have hr1_le : 1 ≤ r := one_le_of_pow_modEq_one hk_gt1 hn hpow_k
              exact (Nat.modEq_iff_dvd' hr1_le).mp hmod1.symm
          have hk_dvd_gcd : k ∣ m.gcd (r - 1) := Nat.dvd_gcd hk_dvd_m hk_dvd_r1
          rw [Nat.coprime_iff_gcd_eq_one.mp hr1] at hk_dvd_gcd
          exact Nat.dvd_one.mp hk_dvd_gcd
        · exact hself
    have hsplit : (∑ v ∈ Finset.range m,
          g * (n / orderOf (r : ZMod (zmModulus m r u v)))) =
        ∑ v ∈ Finset.range m, if g ∣ v then g * n else g := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hord_cases v]
      split_ifs
      · simp
      · simp [Nat.div_self hn]
    rw [hsplit]
    have hcount_dvd : ((Finset.range m).filter (fun v ↦ g ∣ v)).card = m / g := by
      have hbij : (Finset.range (m / g)).image (fun q ↦ g * q) =
          (Finset.range m).filter (fun v ↦ g ∣ v) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨?_, dvd_mul_right g q⟩
          calc
            g * q < g * (m / g) := Nat.mul_lt_mul_of_pos_left hq hg_pos
            _ = m := Nat.mul_div_cancel' hg_dvd_m
        · rintro ⟨hv, ⟨q, rfl⟩⟩
          refine ⟨q, ?_, rfl⟩
          apply Nat.lt_of_mul_lt_mul_left (a := g)
          rwa [Nat.mul_div_cancel' hg_dvd_m]
      rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hg_pos.ne'),
        Finset.card_range]
    have hcount_not_dvd : ((Finset.range m).filter (fun v ↦ ¬ g ∣ v)).card = m - m / g := by
      have hsum_cards :=
        Finset.card_filter_add_card_filter_not (fun v ↦ g ∣ v) (s := Finset.range m)
      rw [hcount_dvd, Finset.card_range] at hsum_cards
      omega
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun v ↦ g ∣ v)]
    have hs1 : ∑ v ∈ (Finset.range m).filter (fun v ↦ g ∣ v), (if g ∣ v then g * n else g) =
        (m / g) * (g * n) := by
      have hcongr : ∑ v ∈ (Finset.range m).filter (fun v ↦ g ∣ v), (if g ∣ v then g * n else g) =
          ∑ _v ∈ (Finset.range m).filter (fun v ↦ g ∣ v), g * n := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hgv : g ∣ v := (Finset.mem_filter.mp hv).2
        simp [hgv]
      rw [hcongr, Finset.sum_const, hcount_dvd, smul_eq_mul]
    have hs2 : ∑ v ∈ (Finset.range m).filter (fun v ↦ ¬ g ∣ v), (if g ∣ v then g * n else g) =
        (m - m / g) * g := by
      have hcongr : ∑ v ∈ (Finset.range m).filter (fun v ↦ ¬ g ∣ v), (if g ∣ v then g * n else g) =
          ∑ _v ∈ (Finset.range m).filter (fun v ↦ ¬ g ∣ v), g := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hgv : ¬ g ∣ v := (Finset.mem_filter.mp hv).2
        simp [hgv]
      rw [hcongr, Finset.sum_const, hcount_not_dvd, smul_eq_mul]
    rw [hs1, hs2]
    have hmg : (m / g) * g = m := Nat.div_mul_cancel hg_dvd_m
    have h1n : 1 ≤ n := hprime.one_le
    have hle : m ≤ m * n := Nat.le_mul_of_pos_right m hn
    zify [hle, hg_dvd_m, show m / g ≤ m from Nat.div_le_self m g, h1n] at hmg ⊢
    linear_combination ((n : ℤ) - 1) * hmg
  rw [Finset.sum_comm, Finset.sum_congr rfl hinner]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_div_mul_left _ _ hm, Nat.mul_add_div hn]

/-- When $n$ is prime, $r \not\equiv 1 \pmod m$, and $o_m(r) = \varphi(m)$, the Reidemeister
spectrum of $\mathrm{ZM}(m, n, r)$ is the singleton $\{n - 1 + S / n\}$, where
$S = \sum_{u=0}^{n-1} (m, [u]_r)$. -/
theorem reidemeisterSpectrum_zmGroup_of_prime_of_orderOf_eq_totient {m n r : ℕ} {hn : 0 < n}
    {hpow : r ^ n ≡ 1 [MOD m]} (hm : 0 < m) (hr1 : m.Coprime (r - 1))
    (hprime : Nat.Prime n) (hr_ne : ¬ (r ≡ 1 [MOD m]))
    (htot : orderOf (r : ZMod m) = Nat.totient m) :
    Group.reidemeisterSpectrum (ZMGroup m n r hn hpow) =
      {(((n - 1 + (∑ u ∈ Finset.range n, m.gcd (rBracket r u)) / n : ℕ)) : ℕ∞)} := by
  rw [reidemeisterSpectrum_zmGroup hm hr1]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hreach : ∃ α₀ : ℕ, r ^ α₀ ≡ p.x₁ [MOD m] := by
      let u₁ : (ZMod m)ˣ := ZMod.unitOfCoprime p.x₁ p.x₁_coprime.symm
      have htop : Subgroup.zpowers (rUnit m n r hn hpow) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, orderOf_rUnit_eq, htot, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient]
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top u₁)
      have hord_pos : 0 < orderOf (rUnit m n r hn hpow) := by
        rw [orderOf_rUnit_eq]
        exact orderOf_r_pos hn hpow
      have : NeZero (orderOf (rUnit m n r hn hpow)) := ⟨hord_pos.ne'⟩
      obtain ⟨β, hβ⟩ := ZMod.natCast_zmod_surjective (z : ZMod (orderOf (rUnit m n r hn hpow)))
      refine ⟨β, ?_⟩
      have hz_eq : (rUnit m n r hn hpow) ^ z = (rUnit m n r hn hpow) ^ β := by
        rw [← zpow_natCast, zpow_eq_zpow_iff_modEq]
        exact (ZMod.intCast_eq_intCast_iff z (β : ℤ) (orderOf (rUnit m n r hn hpow))).mp
          (by simpa using hβ.symm)
      rw [hz_eq] at hz
      have hval := congrArg (fun w : (ZMod m)ˣ ↦ (w : ZMod m)) hz
      simp only [Units.val_pow_eq_pow_val, coe_rUnit, ZMod.unitOfCoprime, u₁] at hval
      exact (ZMod.natCast_eq_natCast_iff (r ^ β) p.x₁ m).mp (by simpa using hval)
    have h1 := reidemeisterNumber_zmAutOfParam_of_prime_of_reach (hn := hn) (hpow := hpow)
      hm hr1 hprime hr_ne p hreach
    rw [reidemeisterNumber_zmAutOfParam hm hr1 p] at h1
    exact h1
  · rintro rfl
    let p : ZMAutParam m n r :=
      { x₁ := 1 % m, x₂ := 0, y := 1 % n,
        x₁_lt := Nat.mod_lt 1 hm,
        x₁_coprime := by
          rcases eq_or_ne m 1 with rfl | hm1
          · exact Nat.coprime_one_left _
          · rw [Nat.mod_eq_of_lt (by omega)]
            exact Nat.coprime_one_right _,
        x₂_lt := hm,
        y_lt := Nat.mod_lt 1 hn,
        y_coprime := by
          rw [Nat.mod_eq_of_lt hprime.one_lt]
          exact Nat.coprime_one_right _,
        y_modEq := by
          rw [Nat.mod_eq_of_lt hprime.one_lt] }
    refine ⟨p, ?_⟩
    have h1 := reidemeisterNumber_zmAutOfParam_of_prime_of_reach (hn := hn) (hpow := hpow)
      hm hr1 hprime hr_ne p ⟨0, by dsimp [p]; simp [Nat.ModEq]⟩
    rw [reidemeisterNumber_zmAutOfParam hm hr1 p] at h1
    exact h1.symm

/-- Modular power witness $2^3 \equiv 1 \pmod 7$. -/
theorem hpow_7_3_2 : 2 ^ 3 ≡ 1 [MOD 7] := by decide

private lemma hcop_7_2 : Nat.Coprime 7 (2 - 1) := by decide

/-- For $(m, n, r) = (7, 3, 2)$ (with prime $n = 3$ and $m = 7 > 1$), the Reidemeister spectrum
is $\mathrm{Spec}_R(\mathrm{ZM}(7, 3, 2)) = \{3, 5\} \ne \{5\}$ because $o_7(2) = 3 < \varphi(7)
= 6$. -/
theorem reidemeisterSpectrum_zmGroup_7_3_2 :
    Group.reidemeisterSpectrum (ZMGroup 7 3 2 (by decide) hpow_7_3_2) = {3, 5} := by
  classical
  rw [reidemeisterSpectrum_zmGroup (by decide) hcop_7_2]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr0 : rBracket 2 0 = 0 := rBracket_zero 2
  have hr1 : rBracket 2 1 = 1 := rBracket_one 2
  have hr2 : rBracket 2 2 = 3 := by rw [rBracket_def]; decide
  have hsum : ∀ x₁ : ℕ,
      (∑ v ∈ Finset.range 7,
          ∑ u ∈ (Finset.range 3).filter (fun u ↦ (3 / Nat.gcd 3 (1 - 1)) ∣ u),
            if ∃ α₀ : ℕ, (zmModulus 7 2 u v : ℤ) ∣ (((2 : ℕ) : ℤ) ^ α₀ - (x₁ : ℤ)) then
              Nat.gcd 7 (rBracket 2 u) *
                (3 / orderOf ((2 : ℕ) : ZMod (zmModulus 7 2 u v)))
            else 0) =
        ∑ v ∈ Finset.range 7,
          ∑ u ∈ (Finset.range 3).filter (fun u ↦ (3 / Nat.gcd 3 (1 - 1)) ∣ u),
            if zmModulus 7 2 u v = 1 ∨ (x₁ % 7 = 1 ∨ x₁ % 7 = 2 ∨ x₁ % 7 = 4) then
              Nat.gcd 7 (rBracket 2 u) *
                (3 / if zmModulus 7 2 u v = 1 then 1 else 3)
            else 0 := by
    intro x₁
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hk_cases : zmModulus 7 2 u v = 1 ∨ zmModulus 7 2 u v = 7 := by
      rw [zmModulus_def]
      have hdvd : Nat.gcd 7 (rBracket 2 u) ∣ 7 := Nat.gcd_dvd_left 7 (rBracket 2 u)
      have hk_dvd : Nat.gcd 7 (rBracket 2 u) / Nat.gcd (Nat.gcd 7 (rBracket 2 u)) v ∣ 7 :=
        dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Nat.gcd 7 (rBracket 2 u)) v)) hdvd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hk_dvd with h1 | h7
      · exact Or.inl h1
      · exact Or.inr h7
    rcases hk_cases with hk1 | hk7
    · have hzm := hk1
      generalize zmModulus 7 2 u v = k at hzm ⊢
      subst hzm
      have h2_1 : ((2 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h2_1]
      simp
    · have hzm := hk7
      generalize zmModulus 7 2 u v = k at hzm ⊢
      subst hzm
      simp only [orderOf_two_zmod_seven]
      have hex_iff : (∃ α₀ : ℕ, ((7 : ℕ) : ℤ) ∣ (((2 : ℕ) : ℤ) ^ α₀ - (x₁ : ℤ))) ↔
          (x₁ % 7 = 1 ∨ x₁ % 7 = 2 ∨ x₁ % 7 = 4) := by
        constructor
        · rintro ⟨α₀, hα₀⟩
          have hmod : (2 : ZMod 7) ^ α₀ = (x₁ : ZMod 7) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hα₀
            push_cast at hα₀
            exact sub_eq_zero.mp hα₀
          have hpow3 : (2 : ZMod 7) ^ α₀ = (2 : ZMod 7) ^ (α₀ % 3) := by
            conv_lhs => rw [← Nat.div_add_mod α₀ 3]
            rw [pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
          rw [hpow3] at hmod
          have hval : ((2 : ZMod 7) ^ (α₀ % 3)).val = x₁ % 7 := by
            rw [hmod, ZMod.val_natCast]
          have hlt : α₀ % 3 < 3 := Nat.mod_lt α₀ (by decide)
          interval_cases r₀ : α₀ % 3
          · rw [pow_zero] at hval
            exact Or.inl hval.symm
          · rw [pow_one] at hval
            exact Or.inr (Or.inl hval.symm)
          · exact Or.inr (Or.inr hval.symm)
        · rintro (h | h | h)
          · refine ⟨0, ?_⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [← ZMod.natCast_mod, h]
            decide
          · refine ⟨1, ?_⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [← ZMod.natCast_mod, h]
            decide
          · refine ⟨2, ?_⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [← ZMod.natCast_mod, h]
            decide
      by_cases hex : ∃ α₀ : ℕ, ((7 : ℕ) : ℤ) ∣ (((2 : ℕ) : ℤ) ^ α₀ - (x₁ : ℤ))
      · have hx := hex_iff.mp hex
        simp only [hex, hx, ↓reduceIte]
        simp
      · have hx : ¬ (x₁ % 7 = 1 ∨ x₁ % 7 = 2 ∨ x₁ % 7 = 4) := fun h ↦ hex (hex_iff.mpr h)
        simp only [hex, hx, ↓reduceIte]
        simp
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x₁, x₂, y, hx1_lt, hx1_cop, hx2_lt, hy_lt, hy_cop, hy_mod⟩ := p
    rw [orderOf_two_zmod_seven] at hy_mod
    interval_cases y
    · exact absurd hy_cop (by decide)
    · interval_cases x₁
      · exact absurd hx1_cop (by decide)
      · right
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2]
        decide
      · right
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2]
        decide
      · left
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2]
        decide
      · right
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2]
        decide
      · left
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2]
        decide
      · left
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1, hr2]
        decide
    · exact absurd hy_mod (by decide)
  · rintro (rfl | rfl)
    · refine ⟨ZMAutParam.mk 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [orderOf_two_zmod_seven]), ?_⟩
      rw [zmAutReidemeisterNat_def, hsum]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
        zmModulus_def, hr0, hr1, hr2]
      decide
    · refine ⟨ZMAutParam.mk 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [orderOf_two_zmod_seven]), ?_⟩
      rw [zmAutReidemeisterNat_def, hsum]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
        zmModulus_def, hr0, hr1, hr2]
      decide

/-- Modular power witness $1^3 \equiv 1 \pmod 1$. -/
theorem hpow_1_3_1 : 1 ^ 3 ≡ 1 [MOD 1] := by decide

private lemma hcop_1_1 : Nat.Coprime 1 (1 - 1) := by decide

/-- For $(m, n, r) = (1, 3, 1)$ (with prime $n = 3$ and $\mathrm{ZM}(1, 3, 1) \cong C_3$), the
Reidemeister spectrum is $\mathrm{Spec}_R(\mathrm{ZM}(1, 3, 1)) = \{1, 3\} \ne \{3\}$ because
$d = o_1(1) = 1 \ne n$. -/
theorem reidemeisterSpectrum_zmGroup_1_3_1 :
    Group.reidemeisterSpectrum (ZMGroup 1 3 1 (by decide) hpow_1_3_1) = {1, 3} := by
  classical
  rw [reidemeisterSpectrum_zmGroup (by decide) hcop_1_1]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr0 : rBracket 1 0 = 0 := rBracket_zero 1
  have hr1 : rBracket 1 1 = 1 := rBracket_one 1
  have hr2 : rBracket 1 2 = 2 := by rw [rBracket_def]; decide
  have hk_one : ∀ u v : ℕ, zmModulus 1 1 u v = 1 := by
    intro u v
    rw [zmModulus_def]
    simp
  have hterm : ∀ u v : ℕ,
      (if ∃ α₀ : ℕ, (zmModulus 1 1 u v : ℤ) ∣ (((1 : ℕ) : ℤ) ^ α₀ - ((0 : ℕ) : ℤ)) then
        Nat.gcd 1 (rBracket 1 u) * (3 / orderOf ((1 : ℕ) : ZMod (zmModulus 1 1 u v)))
      else 0) = 3 := by
    intro u v
    have hzm := hk_one u v
    generalize zmModulus 1 1 u v = m₀ at hzm ⊢
    subst hzm
    have h1_1 : ((1 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [h1_1]
    simp
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x₁, x₂, y, hx1_lt, hx1_cop, hx2_lt, hy_lt, hy_cop, hy_mod⟩ := p
    interval_cases x₁
    interval_cases y
    · exact absurd hy_cop (by decide)
    · right
      rw [zmAutReidemeisterNat_def]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, hterm]
      decide
    · left
      rw [zmAutReidemeisterNat_def]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, hterm]
      decide
  · rintro (rfl | rfl)
    · refine ⟨ZMAutParam.mk 0 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [orderOf_one_zmod_one]; decide), ?_⟩
      rw [zmAutReidemeisterNat_def]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, hterm]
      decide
    · refine ⟨ZMAutParam.mk 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [orderOf_one_zmod_one]), ?_⟩
      rw [zmAutReidemeisterNat_def]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, hterm]
      decide

end Corollary13

/-! ### 3. Example 1.4: Dihedral Groups `D_{2m} ≅ ZM(m, 2, m - 1)` -/

section Example14

/-- For $m \ge 1$, $(m - 1)^2 \equiv 1 \pmod m$. -/
theorem dihedral_pow_modEq {m : ℕ} (hm : 1 ≤ m) : (m - 1) ^ 2 ≡ 1 [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  have hcast : (((m - 1 : ℕ) : ZMod m) ^ 2) = 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one, ZMod.natCast_self, zero_sub]
    ring
  exact (ZMod.natCast_eq_natCast_iff ((m - 1) ^ 2) 1 m).mp (by simpa using hcast)

/-- For odd $m \ge 1$, $\gcd(m, (m - 1) - 1) = 1$. -/
theorem dihedral_coprime_sub_one {m : ℕ} (hodd : Odd m) : m.Coprime ((m - 1) - 1) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · decide
  · obtain ⟨k, rfl⟩ := hodd
    have hk : 1 ≤ k := by omega
    have hsub : 2 * k + 1 - 1 - 1 = 2 * k - 1 := by omega
    rw [hsub, Nat.coprime_iff_gcd_eq_one]
    have hd1 : (2 * k + 1).gcd (2 * k - 1) ∣ (2 * k + 1) - (2 * k - 1) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hdiff : (2 * k + 1) - (2 * k - 1) = 2 := by omega
    rw [hdiff] at hd1
    rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h1 | h2
    · exact h1
    · exfalso
      have hd := Nat.gcd_dvd_left (2 * k + 1) (2 * k - 1)
      rw [h2] at hd
      omega

private def dihedralToZMHom {m : ℕ} (hm : 1 ≤ m) :
    DihedralGroup m →* ZMGroup m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) where
  toFun
    | DihedralGroup.r i => (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ i.val
    | DihedralGroup.sr i =>
        zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ i.val
  map_one' := by
    change (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ (0 : ZMod m).val = 1
    simp
  map_mul' := by
    have : NeZero m := ⟨by omega⟩
    have ha_mod : ∀ u v : ℕ, u ≡ v [MOD m] →
        (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ u =
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ v := by
      intro u v huv
      simp only [zmA_pow]
      congr 2
      exact (ZMod.natCast_eq_natCast_iff u v m).mpr huv
    have ha_mul_b : zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
        zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) =
        zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ (m - 1) := by
      have hconj := zmB_inv_mul_zmA_mul_zmB (m := m) (n := 2) (r := m - 1)
        (hn := Nat.zero_lt_two) (hpow := dihedral_pow_modEq hm)
      calc
        zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
            zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) =
            zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
              ((zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm))⁻¹ *
                zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
                zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) := by
          group
        _ = zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
              (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ (m - 1) := by
          rw [hconj]
    have ha_pow_mul_b : ∀ k : ℕ,
        (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ k *
          zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) =
        zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ ((m - 1) * k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ (k + 1) *
              zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) =
              (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ k *
                (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
                  zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) := by
            rw [pow_succ, mul_assoc]
          _ = (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ k *
                (zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
                  (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ (m - 1)) := by
            rw [ha_mul_b]
          _ = ((zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ k *
                zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) *
                (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ (m - 1) := by
            rw [mul_assoc]
          _ = zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
                (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^
                  ((m - 1) * (k + 1)) := by
            rw [ih, mul_assoc, ← pow_add, Nat.mul_add, Nat.mul_one]
    have hb_sq : (zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ 2 = 1 :=
      zmB_pow_n
    rintro (i | i) (j | j)
    · simp only [DihedralGroup.r_mul_r, ← pow_add]
      apply ha_mod
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · simp only [DihedralGroup.r_mul_sr]
      rw [← mul_assoc, ha_pow_mul_b, mul_assoc, ← pow_add]
      congr 1
      apply ha_mod
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm,
        Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_sub]
      ring
    · simp only [DihedralGroup.sr_mul_r, mul_assoc, ← pow_add]
      congr 1
      apply ha_mod
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · simp only [DihedralGroup.sr_mul_sr]
      have hrearr : zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ i.val *
          (zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
            (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ j.val) =
          (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^
            ((m - 1) * i.val + j.val) := by
        calc
          zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
              (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ i.val *
              (zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
                (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ j.val) =
              zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) *
                ((zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^
                  i.val *
                  zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) *
                (zmA m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ j.val := by
            group
          _ = (zmB m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) ^ 2 *
                (zmA m 2 (m - 1) Nat.zero_lt_two
                  (dihedral_pow_modEq hm)) ^ ((m - 1) * i.val + j.val) := by
            rw [ha_pow_mul_b, sq, pow_add]
            group
          _ = (zmA m 2 (m - 1) Nat.zero_lt_two
                (dihedral_pow_modEq hm)) ^ ((m - 1) * i.val + j.val) := by
            rw [hb_sq, one_mul]
      rw [hrearr]
      apply ha_mod
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm,
        Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_sub]
      ring

/-- Explicit group isomorphism $D_{2m} \cong \mathrm{ZM}(m, 2, m - 1)$ for every $m \ge 1$. -/
noncomputable def dihedralGroupEquivZMGroup {m : ℕ} (hm : 1 ≤ m) :
    DihedralGroup m ≃* ZMGroup m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm) := by
  have : NeZero m := ⟨by omega⟩
  have : Finite (ZMGroup m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) :=
    Finite.of_equiv (ZMod 2 × ZMod m)
      (zmElemEquiv m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm))
  have : Fintype (ZMGroup m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) :=
    Fintype.ofFinite _
  refine MulEquiv.ofBijective (dihedralToZMHom hm) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨(injective_iff_map_eq_one (dihedralToZMHom hm)).mpr ?_, ?_⟩
  · rintro (i | i) h
    · dsimp [dihedralToZMHom] at h
      rw [zmA_pow] at h
      have h0 : (1 : ZMGroup m 2 (m - 1) Nat.zero_lt_two (dihedral_pow_modEq hm)) =
          SemidirectProduct.inl (Multiplicative.ofAdd (0 : ZMod m)) := by
        simp
      rw [h0] at h
      have hi : i = 0 := by
        have h1 : (i.val : ZMod m) = 0 :=
          Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
        rwa [ZMod.natCast_zmod_val] at h1
      subst hi
      rfl
    · exfalso
      dsimp [dihedralToZMHom] at h
      rw [zmB_def, SplitMetacyclicGroup.s_def, zmA_pow] at h
      have hright := congrArg SemidirectProduct.right h
      simp at hright
  · rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, natCard_zmGroup, mul_comm]

/-- For every odd integer $m \ge 3$, $(m + 3) / 2 \in \mathrm{Spec}_R(D_{2m})$. -/
theorem mem_reidemeisterSpectrum_dihedralGroup_of_odd {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) :
    (((m + 3) / 2 : ℕ) : ℕ∞) ∈ Group.reidemeisterSpectrum (DihedralGroup m) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hr1 : m.Coprime ((m - 1) - 1) := dihedral_coprime_sub_one hodd
  have hr_ne : ¬ (m - 1 ≡ 1 [MOD m]) := by
    intro hmod
    have h1 : (m - 1) % m = 1 % m := hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  let p : ZMAutParam m 2 (m - 1) :=
    { x₁ := 1, x₂ := 0, y := 1,
      x₁_lt := by omega, x₁_coprime := Nat.coprime_one_right m,
      x₂_lt := hm0, y_lt := by decide, y_coprime := by decide, y_modEq := Nat.ModEq.refl 1 }
  have hR := reidemeisterNumber_zmAutOfParam_of_prime_of_reach (hn := Nat.zero_lt_two)
    (hpow := dihedral_pow_modEq hm1) hm0 hr1 Nat.prime_two hr_ne p ⟨0, by simp [p, Nat.ModEq]⟩
  have hS : (∑ u ∈ Finset.range 2, m.gcd (rBracket (m - 1) u)) = m + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hS, show 2 - 1 + (m + 1) / 2 = (m + 3) / 2 by omega,
    reidemeisterNumber_zmAutOfParam hm0 hr1 p] at hR
  rw [Group.reidemeisterSpectrum_congr (dihedralGroupEquivZMGroup hm1),
    reidemeisterSpectrum_zmGroup hm0 hr1]
  exact ⟨p, hR.symm⟩

/-- For $m = 3$, $o_3(2) = 2 = \varphi(3)$ and $\mathrm{Spec}_R(D_6) = \{3\}$. -/
theorem reidemeisterSpectrum_dihedralGroup_three :
    Group.reidemeisterSpectrum (DihedralGroup 3) = {3} := by
  have hm1 : 1 ≤ 3 := by decide
  rw [Group.reidemeisterSpectrum_congr (dihedralGroupEquivZMGroup hm1)]
  have htot : orderOf ((3 - 1 : ℕ) : ZMod 3) = Nat.totient 3 := by
    change orderOf ((2 : ℕ) : ZMod 3) = Nat.totient 3
    rw [orderOf_two_zmod_three]
    decide
  rw [reidemeisterSpectrum_zmGroup_of_prime_of_orderOf_eq_totient (by decide)
    (dihedral_coprime_sub_one (by decide)) Nat.prime_two (by decide) htot]
  congr 1
  have hr0 : rBracket 2 0 = 0 := rBracket_zero 2
  have hr1 : rBracket 2 1 = 1 := rBracket_one 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1]
  decide

/-- For odd $m = 5 \ge 3$, the dihedral group $D_{10} \cong \mathrm{ZM}(5, 2, 4)$ has
$\mathrm{Spec}_R(D_{10}) = \{2, 4\} \ne \{4\}$ because $o_5(4) = 2 < \varphi(5) = 4$. -/
theorem reidemeisterSpectrum_dihedralGroup_five :
    Group.reidemeisterSpectrum (DihedralGroup 5) = {2, 4} := by
  classical
  have hm1 : 1 ≤ 5 := by decide
  rw [Group.reidemeisterSpectrum_congr (dihedralGroupEquivZMGroup hm1),
    reidemeisterSpectrum_zmGroup (by decide) (dihedral_coprime_sub_one (by decide))]
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr0 : rBracket 4 0 = 0 := rBracket_zero 4
  have hr1 : rBracket 4 1 = 1 := rBracket_one 4
  have hsum : ∀ x₁ : ℕ,
      (∑ v ∈ Finset.range 5,
          ∑ u ∈ (Finset.range 2).filter (fun u ↦ (2 / Nat.gcd 2 (1 - 1)) ∣ u),
            if ∃ α₀ : ℕ, (zmModulus 5 4 u v : ℤ) ∣ (((4 : ℕ) : ℤ) ^ α₀ - (x₁ : ℤ)) then
              Nat.gcd 5 (rBracket 4 u) *
                (2 / orderOf ((4 : ℕ) : ZMod (zmModulus 5 4 u v)))
            else 0) =
        ∑ v ∈ Finset.range 5,
          ∑ u ∈ (Finset.range 2).filter (fun u ↦ (2 / Nat.gcd 2 (1 - 1)) ∣ u),
            if zmModulus 5 4 u v = 1 ∨ (x₁ % 5 = 1 ∨ x₁ % 5 = 4) then
              Nat.gcd 5 (rBracket 4 u) *
                (2 / if zmModulus 5 4 u v = 1 then 1 else 2)
            else 0 := by
    intro x₁
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hk_cases : zmModulus 5 4 u v = 1 ∨ zmModulus 5 4 u v = 5 := by
      rw [zmModulus_def]
      have hdvd : Nat.gcd 5 (rBracket 4 u) ∣ 5 := Nat.gcd_dvd_left 5 (rBracket 4 u)
      have hk_dvd : Nat.gcd 5 (rBracket 4 u) / Nat.gcd (Nat.gcd 5 (rBracket 4 u)) v ∣ 5 :=
        dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Nat.gcd 5 (rBracket 4 u)) v)) hdvd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hk_dvd with h1 | h5
      · exact Or.inl h1
      · exact Or.inr h5
    rcases hk_cases with hk1 | hk5
    · have hzm := hk1
      generalize zmModulus 5 4 u v = k at hzm ⊢
      subst hzm
      have h4_1 : ((4 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h4_1]
      simp
    · have hzm := hk5
      generalize zmModulus 5 4 u v = k at hzm ⊢
      subst hzm
      simp only [orderOf_four_zmod_five]
      have hex_iff : (∃ α₀ : ℕ, ((5 : ℕ) : ℤ) ∣ (((4 : ℕ) : ℤ) ^ α₀ - (x₁ : ℤ))) ↔
          (x₁ % 5 = 1 ∨ x₁ % 5 = 4) := by
        constructor
        · rintro ⟨α₀, hα₀⟩
          have hmod : (4 : ZMod 5) ^ α₀ = (x₁ : ZMod 5) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hα₀
            push_cast at hα₀
            exact sub_eq_zero.mp hα₀
          have hpow2 : (4 : ZMod 5) ^ α₀ = (4 : ZMod 5) ^ (α₀ % 2) := by
            conv_lhs => rw [← Nat.div_add_mod α₀ 2]
            rw [pow_add, pow_mul, show (4 : ZMod 5) ^ 2 = 1 by decide, one_pow, one_mul]
          rw [hpow2] at hmod
          have hval : ((4 : ZMod 5) ^ (α₀ % 2)).val = x₁ % 5 := by
            rw [hmod, ZMod.val_natCast]
          have hlt : α₀ % 2 < 2 := Nat.mod_lt α₀ (by decide)
          interval_cases r₀ : α₀ % 2
          · rw [pow_zero] at hval
            exact Or.inl hval.symm
          · rw [pow_one] at hval
            exact Or.inr hval.symm
        · rintro (h | h)
          · refine ⟨0, ?_⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [← ZMod.natCast_mod, h]
            decide
          · refine ⟨1, ?_⟩
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [← ZMod.natCast_mod, h]
            decide
      by_cases hex : ∃ α₀ : ℕ, ((5 : ℕ) : ℤ) ∣ (((4 : ℕ) : ℤ) ^ α₀ - (x₁ : ℤ))
      · have hx := hex_iff.mp hex
        simp only [hex, hx, ↓reduceIte]
        simp
      · have hx : ¬ (x₁ % 5 = 1 ∨ x₁ % 5 = 4) := fun h ↦ hex (hex_iff.mpr h)
        simp only [hex, hx, ↓reduceIte]
        simp
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x₁, x₂, y, hx1_lt, hx1_cop, hx2_lt, hy_lt, hy_cop, hy_mod⟩ := p
    rw [orderOf_four_zmod_five] at hy_mod
    interval_cases y
    · exact absurd hy_cop (by decide)
    · interval_cases x₁
      · exact absurd hx1_cop (by decide)
      · right
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1]
        decide
      · left
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1]
        decide
      · left
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1]
        decide
      · right
        rw [zmAutReidemeisterNat_def, hsum]
        simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
          zmModulus_def, hr0, hr1]
        decide
  · rintro (rfl | rfl)
    · refine ⟨ZMAutParam.mk 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (Nat.ModEq.refl 1), ?_⟩
      rw [zmAutReidemeisterNat_def, hsum]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
        zmModulus_def, hr0, hr1]
      decide
    · refine ⟨ZMAutParam.mk 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (Nat.ModEq.refl 1), ?_⟩
      rw [zmAutReidemeisterNat_def, hsum]
      simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
        zmModulus_def, hr0, hr1]
      decide

end Example14

/-! ### 4. Theorem 2.1 Automorphism Count Counterexample `ZM(5, 6, 4)` -/

section Theorem21Counterexample

/-- Modular power witness $4^6 \equiv 1 \pmod 5$. -/
theorem hpow_5_6_4 : 4 ^ 6 ≡ 1 [MOD 5] := by decide

private lemma hcop_5_4 : Nat.Coprime 5 (4 - 1) := by decide

/-- For $(m, n, r) = (5, 6, 4)$, $|\mathrm{Aut}(\mathrm{ZM}(5, 6, 4))| = 5 \varphi(5)
\varphi(6) / \varphi(2) = 40$, strictly smaller than $5 \varphi(5) (6 / 2) = 60$ because
$y = 3$ satisfies $y \equiv 1 \pmod 2$ without being coprime to $6$. -/
theorem natCard_mulAut_zmGroup_5_6_4 :
    Nat.card (MulAut (ZMGroup 5 6 4 (by decide) hpow_5_6_4)) = 40 := by
  rw [natCard_mulAut_zmGroup (by decide) hcop_5_4, orderOf_four_zmod_five]
  decide

end Theorem21Counterexample

end Papers.arxiv_2511_09982
