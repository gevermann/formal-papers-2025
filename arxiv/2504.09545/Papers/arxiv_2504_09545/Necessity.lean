module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Note on a problem of Sárközy
   on multiplicative representation functions", arXiv:2504.09545 (v2),
   https://arxiv.org/abs/2504.09545. Original paper copyright (c) 2025 Yuchen Ding, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2504_09545.Defs

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Necessity of the Linear Divisor-Difference Classification

Proves the necessity direction of the classification of integer tuples $(b, c, e, f)$ for which
$\limsup_{n \to \infty} |d(\mathcal{A}, b n + c) - d(\mathcal{A}, e n + f)| = \infty$ holds for
every infinite $\mathcal{A} \subseteq \mathbb{N}$. The argument splits into Case 1 ($b = e = 0$),
Case 2 (exactly one of $b, e$ is zero), and Case 3 ($b e \neq 0$).

## Main declarations

- **Case 1 ($b = e = 0$)**:
  `Papers.arxiv_2504_09545.case1_necessity`.
- **Case 2 (one linear coefficient zero)**:
  `Papers.arxiv_2504_09545.case2_necessity_left`,
  `Papers.arxiv_2504_09545.case2_necessity_right`.
- **Case 3 ($b e \neq 0$)**:
  `Papers.arxiv_2504_09545.case3_nonzero_const`,
  `Papers.arxiv_2504_09545.case3_dvd_const`,
  `Papers.arxiv_2504_09545.case3_cross_ne`,
  `Papers.arxiv_2504_09545.case3_necessity`.
- **Full necessity theorem**:
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_imp_isClassification`.

## Source correspondence

Corresponds to `Sarkozy-Problem-v2.tex` (`arXiv:2504.09545v2`),
necessity proof of Theorem 1 (lines 159–215):

- Case 1 (lines 162–168): `Papers.arxiv_2504_09545.case1_necessity`.
- Case 2 (lines 170–184): `Papers.arxiv_2504_09545.case2_necessity_left`,
  `Papers.arxiv_2504_09545.case2_necessity_right`.
- Case 3 (lines 186–214): `Papers.arxiv_2504_09545.case3_nonzero_const`,
  `Papers.arxiv_2504_09545.case3_dvd_const`, `Papers.arxiv_2504_09545.case3_cross_ne`,
  `Papers.arxiv_2504_09545.case3_necessity`.
- Combined necessity of Theorem 1 (lines 159–215):
  `Papers.arxiv_2504_09545.hasUnboundedLinearDiff_imp_isClassification`.
-/

public section

namespace Papers.arxiv_2504_09545

/-! ### Private arithmetic and test-set helpers -/

private lemma infinite_pow_set {a : ℕ} (ha : 1 < a) :
    {k : ℕ | ∃ r ≥ 1, k = a ^ r}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ a ^ (m + 1)) ?_ ?_
  · intro m₁ m₂ h
    have h' := Nat.pow_right_injective ha h
    omega
  · intro m
    exact ⟨m + 1, by omega, rfl⟩

private lemma infinite_mul_set {d : ℕ} (hd : 0 < d) :
    {k : ℕ | ∃ m ≥ 1, k = d * m}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ d * (m + 1)) ?_ ?_
  · intro m₁ m₂ h
    have h' := mul_left_cancel₀ hd.ne' h
    omega
  · intro m
    exact ⟨m + 1, by omega, rfl⟩

private lemma not_hasUnboundedLinearDiff_of_common_shift {b e : ℤ} (hb : b ≠ 0) (he : e ≠ 0)
    (g : ℤ) : ¬ HasUnboundedLinearDiff b (b * g) e (e * g) := by
  intro h
  obtain ⟨p₀, hp₀_ge, hp₀⟩ := Nat.exists_infinite_primes (max b.natAbs e.natAbs + 1)
  have hbp₀ : b.natAbs < p₀ := by omega
  have hep₀ : e.natAbs < p₀ := by omega
  have hpb : ¬ ((p₀ : ℤ) ∣ b) := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hb) hbp₀
  have hpe : ¬ ((p₀ : ℤ) ∣ e) := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr he) hep₀
  let A₀ : Set ℕ := {k | ∃ r ≥ 1, k = p₀ ^ r}
  have hA₀ : A₀.Infinite := infinite_pow_set hp₀.one_lt
  have hlim := (hasUnboundedLinearDiff_def b (b * g) e (e * g)).mp h A₀ hA₀
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      enatAbsDiff (divisorCount A₀ (b * (n : ℤ) + b * g))
        (divisorCount A₀ (e * (n : ℤ) + e * g)) = 0 := by
    refine Filter.eventually_atTop.mpr ⟨g.natAbs + 1, fun n hn ↦ ?_⟩
    have hng : (n : ℤ) + g ≠ 0 := by omega
    have hb_eq : b * (n : ℤ) + b * g = b * ((n : ℤ) + g) := by rw [mul_add]
    have he_eq : e * (n : ℤ) + e * g = e * ((n : ℤ) + g) := by rw [mul_add]
    rw [hb_eq, he_eq, divisorCount_primePow_mul_eq hp₀ hpb hng,
      divisorCount_primePow_mul_eq hp₀ hpe hng, enatAbsDiff_self]
  have hzero := limsup_enat_eq_zero_of_eventually_zero hev
  rw [hlim] at hzero
  exact ENat.top_ne_zero hzero

private lemma one_lt_natAbs_div_gcd {b c : ℤ} (hb : b ≠ 0) (hbc : ¬ (b ∣ c)) :
    1 < b.natAbs / Int.gcd b c := by
  set x := Int.gcd b c
  have hx_dvd_b : x ∣ b.natAbs := Nat.gcd_dvd_left b.natAbs c.natAbs
  have hmul : x * (b.natAbs / x) = b.natAbs := Nat.mul_div_cancel' hx_dvd_b
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hdiv_pos : 0 < b.natAbs / x := by
    rcases eq_or_ne (b.natAbs / x) 0 with h0 | hne
    · rw [h0, mul_zero] at hmul
      omega
    · exact Nat.pos_of_ne_zero hne
  have hdiv_ne_one : b.natAbs / x ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hmul
    have hx_dvd_c : x ∣ c.natAbs := Nat.gcd_dvd_right b.natAbs c.natAbs
    rw [hmul] at hx_dvd_c
    exact hbc (Int.natAbs_dvd_natAbs.mp hx_dvd_c)
  omega

private lemma not_pow_dvd_linear_of_gt_gcd {b c : ℤ} {K m : ℕ} (hb : b ≠ 0) (hbc : ¬ (b ∣ c))
    (hK : b.natAbs / Int.gcd b c ∣ K) (hm : Int.gcd b c + 1 ≤ m) (n : ℕ) :
    ¬ (((K ^ m : ℕ) : ℤ) ∣ b * (n : ℤ) + c) := by
  intro hdvd
  set x := Int.gcd b c
  set b₁ := b.natAbs / x
  have hx_pos : 0 < x := Int.gcd_pos_of_ne_zero_left c hb
  have hb₁_gt_one : 1 < b₁ := one_lt_natAbs_div_gcd hb hbc
  obtain ⟨p, hp, hpb₁⟩ := Nat.exists_prime_and_dvd hb₁_gt_one.ne'
  have hpK : p ∣ K := dvd_trans hpb₁ hK
  have hpm : ((p ^ (x + 1) : ℕ) : ℤ) ∣ b * (n : ℤ) + c := by
    refine dvd_trans ?_ hdvd
    exact Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.pow_dvd_pow p hm) (pow_dvd_pow_of_dvd hpK m))
  set b' : ℤ := b / (x : ℤ)
  set c' : ℤ := c / (x : ℤ)
  have hb_eq : b = (x : ℤ) * b' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left b c)).symm
  have hc_eq : c = (x : ℤ) * c' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right b c)).symm
  have hb'_abs : b'.natAbs = b₁ := by
    have h1 : b.natAbs = x * b'.natAbs := by
      calc
        b.natAbs = ((x : ℤ) * b').natAbs := congrArg Int.natAbs hb_eq
        _ = x * b'.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : b.natAbs = x * b₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b.natAbs c.natAbs)).symm
    exact Nat.eq_of_mul_eq_mul_left hx_pos (h1.symm.trans h2)
  have hcop : Nat.Coprime b₁ c'.natAbs := by
    have hc_abs : c.natAbs = x * c'.natAbs := by
      calc
        c.natAbs = ((x : ℤ) * c').natAbs := congrArg Int.natAbs hc_eq
        _ = x * c'.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd : x * 1 = x * Nat.gcd b₁ c'.natAbs := by
      calc
        x * 1 = x := mul_one x
        _ = Nat.gcd b.natAbs c.natAbs := rfl
        _ = Nat.gcd (x * b₁) (x * c'.natAbs) := by
          rw [← hb'_abs, ← hc_abs,
            ← (show b.natAbs = x * b'.natAbs from by
              rw [congrArg Int.natAbs hb_eq, Int.natAbs_mul, Int.natAbs_natCast])]
        _ = x * Nat.gcd b₁ c'.natAbs := Nat.gcd_mul_left x b₁ c'.natAbs
    exact (Nat.eq_of_mul_eq_mul_left hx_pos hgcd).symm
  have hlin_eq : b * (n : ℤ) + c = (x : ℤ) * (b' * (n : ℤ) + c') := by
    rw [hb_eq, hc_eq, mul_assoc, ← mul_add]
  have hp_nat : p ^ (x + 1) ∣ (b' * (n : ℤ) + c').natAbs * x := by
    rw [mul_comm]
    have hpm' : ((p ^ (x + 1) : ℕ) : ℤ) ∣ (x : ℤ) * (b' * (n : ℤ) + c') := hlin_eq ▸ hpm
    have hpm_abs := Int.natCast_dvd.mp hpm'
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at hpm_abs
  have hp_dvd_z : p ∣ (b' * (n : ℤ) + c').natAbs := by
    by_contra hnot
    have hcop_pz : (p ^ (x + 1)).Coprime (b' * (n : ℤ) + c').natAbs :=
      (hp.coprime_iff_not_dvd.mpr hnot).pow_left (x + 1)
    have hp_dvd_x : p ^ (x + 1) ∣ x := hcop_pz.dvd_of_dvd_mul_left hp_nat
    have hle : p ^ (x + 1) ≤ x := Nat.le_of_dvd hx_pos hp_dvd_x
    have hlt : x < p ^ (x + 1) :=
      calc
        x < x + 1 := Nat.lt_succ_self x
        _ < 2 ^ (x + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ (x + 1) := Nat.pow_le_pow_left hp.two_le (x + 1)
    omega
  have hp_dvd_z_int : (p : ℤ) ∣ b' * (n : ℤ) + c' := Int.natCast_dvd.mpr hp_dvd_z
  have hp_dvd_b' : (p : ℤ) ∣ b' := Int.natCast_dvd.mpr (hb'_abs.symm ▸ hpb₁)
  have hp_dvd_c' : (p : ℤ) ∣ c' :=
    (dvd_add_right (dvd_mul_of_dvd_left hp_dvd_b' (n : ℤ))).mp hp_dvd_z_int
  have hp_dvd_c'_abs : p ∣ c'.natAbs := Int.natCast_dvd.mp hp_dvd_c'
  have hp_dvd_one : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpb₁ hp_dvd_c'_abs
  exact hp.not_dvd_one hp_dvd_one

private lemma divisorCount_pow_le_gcd {b c : ℤ} {K : ℕ} (hb : b ≠ 0) (hbc : ¬ (b ∣ c))
    (hK : b.natAbs / Int.gcd b c ∣ K) (n : ℕ) :
    divisorCount {k : ℕ | ∃ m ≥ 1, k = K ^ m} (b * (n : ℤ) + c) ≤ (Int.gcd b c : ℕ∞) := by
  set x := Int.gcd b c
  rw [divisorCount_def]
  have hsub :
      {a ∈ {k : ℕ | ∃ m ≥ 1, k = K ^ m} | (a : ℤ) ∣ b * (n : ℤ) + c} ⊆
        ↑((Finset.range x).image (fun i ↦ K ^ (i + 1))) := by
    rintro a ⟨⟨m, hm1, rfl⟩, hdvd⟩
    have hmx : m ≤ x := by
      by_contra hgt
      exact not_pow_dvd_linear_of_gt_gcd hb hbc hK (by omega) n hdvd
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
  calc
    {a ∈ {k : ℕ | ∃ m ≥ 1, k = K ^ m} | (a : ℤ) ∣ b * (n : ℤ) + c}.encard
      ≤ (((Finset.range x).image (fun i ↦ K ^ (i + 1)) : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard hsub
    _ = (((Finset.range x).image (fun i ↦ K ^ (i + 1))).card : ℕ∞) :=
        Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((Finset.range x).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (x : ℕ∞) := by rw [Finset.card_range]

/-! ### Case 1: `b = 0` and `e = 0` -/

/-- When both linear coefficients `b` and `e` vanish, `HasUnboundedLinearDiff b c e f` implies
`IsCaseI b c e f` (exactly one of `c, f` is zero). -/
theorem case1_necessity {b c e f : ℤ} (hb : b = 0) (he : e = 0)
    (h : HasUnboundedLinearDiff b c e f) : IsCaseI b c e f := by
  let A : Set ℕ := {k | ∃ r ≥ 1, k = 2 ^ r}
  have hA : A.Infinite := infinite_pow_set (by omega : 1 < 2)
  have hlim := (hasUnboundedLinearDiff_def b c e f).mp h A hA
  simp only [hb, he, zero_mul, zero_add] at hlim
  rw [isCaseI_iff]
  rcases eq_or_ne c 0 with hc | hc <;> rcases eq_or_ne f 0 with hf | hf
  · exfalso
    rw [hc, hf, enatAbsDiff_self] at hlim
    have hzero := limsup_enat_eq_zero_of_eventually_zero (u := fun _ : ℕ ↦ (0 : ℕ∞))
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hlim] at hzero
    exact ENat.top_ne_zero hzero
  · exact Or.inl ⟨hb, hc, he, hf⟩
  · exact Or.inr ⟨hb, he, hf, hc⟩
  · exfalso
    refine limsup_enat_ne_top_of_eventually_le_nat ⟨0, c.natAbs + f.natAbs, fun _ _ ↦ ?_⟩ hlim
    calc
      enatAbsDiff (divisorCount A c) (divisorCount A f)
        ≤ divisorCount A c + divisorCount A f := enatAbsDiff_le_add _ _
      _ ≤ (c.natAbs : ℕ∞) + (f.natAbs : ℕ∞) :=
          add_le_add (divisorCount_le_natAbs A hc) (divisorCount_le_natAbs A hf)
      _ = ((c.natAbs + f.natAbs : ℕ) : ℕ∞) := by push_cast; rfl

/-! ### Case 2: exactly one of `b, e` is zero -/

/-- When `b = 0` and `e ≠ 0`, `HasUnboundedLinearDiff 0 c e f` implies either `c = 0` (`IsCaseII`)
or `c ≠ 0` and `e ∣ f` (`IsCaseIII`). -/
theorem case2_necessity_left {c e f : ℤ} (he : e ≠ 0)
    (h : HasUnboundedLinearDiff 0 c e f) : IsCaseII 0 c e f ∨ IsCaseIII 0 c e f := by
  rcases eq_or_ne c 0 with hc | hc
  · exact Or.inl (isCaseII_iff.mpr (Or.inl ⟨rfl, he, hc⟩))
  · refine Or.inr (isCaseIII_iff.mpr (Or.inl ⟨rfl, he, hc, ?_⟩))
    by_contra hef
    let A_e : Set ℕ := {k | ∃ m ≥ 1, k = e.natAbs * m}
    have hAe : A_e.Infinite := infinite_mul_set (Int.natAbs_pos.mpr he)
    have hlim := (hasUnboundedLinearDiff_def 0 c e f).mp h A_e hAe
    refine limsup_enat_ne_top_of_eventually_le_nat ⟨0, c.natAbs, fun n _ ↦ ?_⟩ hlim
    have hdiv0 : divisorCount A_e (e * (n : ℤ) + f) = 0 := by
      rw [divisorCount_def]
      have hemp : {a ∈ A_e | (a : ℤ) ∣ e * (n : ℤ) + f} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun a ⟨⟨m, _, ha⟩, hdvd⟩ ↦ hef ?_
        have he_dvd_a : e ∣ (a : ℤ) := by
          rw [ha, Nat.cast_mul]
          exact dvd_mul_of_dvd_left (Int.dvd_natAbs.mpr dvd_rfl) (m : ℤ)
        exact (dvd_add_right (dvd_mul_right e (n : ℤ))).mp (dvd_trans he_dvd_a hdvd)
      rw [hemp, Set.encard_empty]
    rw [zero_mul, zero_add, hdiv0]
    exact enatAbsDiff_le_of_le (divisorCount_le_natAbs A_e hc) zero_le

/-- When `b ≠ 0` and `e = 0`, `HasUnboundedLinearDiff b c 0 f` implies either `f = 0` (`IsCaseII`)
or `f ≠ 0` and `b ∣ c` (`IsCaseIII`). -/
theorem case2_necessity_right {b c f : ℤ} (hb : b ≠ 0)
    (h : HasUnboundedLinearDiff b c 0 f) : IsCaseII b c 0 f ∨ IsCaseIII b c 0 f := by
  have hswap := (hasUnboundedLinearDiff_swap b c 0 f).mp h
  rcases case2_necessity_left hb hswap with hII | hIII
  · refine Or.inl (isCaseII_iff.mpr ?_)
    rw [isCaseII_iff] at hII
    rcases hII with ⟨_, _, hf⟩ | ⟨h0, _, _⟩
    · exact Or.inr ⟨hb, rfl, hf⟩
    · exact (h0 rfl).elim
  · refine Or.inr (isCaseIII_iff.mpr ?_)
    rw [isCaseIII_iff] at hIII
    rcases hIII with ⟨_, _, hf, hbc⟩ | ⟨h0, _, _, _⟩
    · exact Or.inr ⟨hb, rfl, hf, hbc⟩
    · exact (h0 rfl).elim

/-! ### Case 3: `b * e ≠ 0` -/

/-- When `b * e ≠ 0`, `HasUnboundedLinearDiff b c e f` forces at least one of the constant terms
`c, f` to be nonzero. -/
theorem case3_nonzero_const {b c e f : ℤ} (hbe : b * e ≠ 0)
    (h : HasUnboundedLinearDiff b c e f) : c ≠ 0 ∨ f ≠ 0 := by
  by_contra hcf
  push Not at hcf
  rcases hcf with ⟨rfl, rfl⟩
  have hb : b ≠ 0 := left_ne_zero_of_mul hbe
  have he : e ≠ 0 := right_ne_zero_of_mul hbe
  have h0 : HasUnboundedLinearDiff b (b * 0) e (e * 0) := by
    simpa only [mul_zero] using h
  exact not_hasUnboundedLinearDiff_of_common_shift hb he 0 h0

/-- When `b * e ≠ 0`, `HasUnboundedLinearDiff b c e f` forces `b ∣ c` or `e ∣ f`. -/
theorem case3_dvd_const {b c e f : ℤ} (hbe : b * e ≠ 0)
    (h : HasUnboundedLinearDiff b c e f) : b ∣ c ∨ e ∣ f := by
  by_contra hndvd
  push Not at hndvd
  rcases hndvd with ⟨hbc, hef⟩
  have hb : b ≠ 0 := left_ne_zero_of_mul hbe
  have he : e ≠ 0 := right_ne_zero_of_mul hbe
  let b₁ := b.natAbs / Int.gcd b c
  let e₁ := e.natAbs / Int.gcd e f
  have hb₁ : 1 < b₁ := one_lt_natAbs_div_gcd hb hbc
  have he₁ : 1 < e₁ := one_lt_natAbs_div_gcd he hef
  have hK : 1 < b₁ * e₁ :=
    calc
      1 < b₁ := hb₁
      _ ≤ b₁ * e₁ := Nat.le_mul_of_pos_right b₁ (by omega)
  let A : Set ℕ := {k | ∃ m ≥ 1, k = (b₁ * e₁) ^ m}
  have hA : A.Infinite := infinite_pow_set hK
  have hlim := (hasUnboundedLinearDiff_def b c e f).mp h A hA
  refine limsup_enat_ne_top_of_eventually_le_nat
    ⟨0, max (Int.gcd b c) (Int.gcd e f), fun n _ ↦ ?_⟩ hlim
  have hle_b : divisorCount A (b * (n : ℤ) + c) ≤ ((max (Int.gcd b c) (Int.gcd e f) : ℕ) : ℕ∞) :=
    (divisorCount_pow_le_gcd hb hbc (dvd_mul_right b₁ e₁) n).trans
      (Nat.cast_le.mpr (le_max_left _ _))
  have hle_e : divisorCount A (e * (n : ℤ) + f) ≤ ((max (Int.gcd b c) (Int.gcd e f) : ℕ) : ℕ∞) :=
    (divisorCount_pow_le_gcd he hef (dvd_mul_left e₁ b₁) n).trans
      (Nat.cast_le.mpr (le_max_right _ _))
  exact enatAbsDiff_le_of_le hle_b hle_e

/-- When `b * e ≠ 0`, `HasUnboundedLinearDiff b c e f` forces `b * f ≠ e * c`. -/
theorem case3_cross_ne {b c e f : ℤ} (hbe : b * e ≠ 0)
    (h : HasUnboundedLinearDiff b c e f) : b * f ≠ e * c := by
  intro hbf
  have hb : b ≠ 0 := left_ne_zero_of_mul hbe
  have he : e ≠ 0 := right_ne_zero_of_mul hbe
  rcases case3_dvd_const hbe h with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · have hf_eq : f = e * g := by
      refine mul_left_cancel₀ hb ?_
      calc
        b * f = e * (b * g) := hbf
        _ = b * (e * g) := by rw [← mul_assoc, mul_comm e b, mul_assoc]
    rw [hf_eq] at h
    exact not_hasUnboundedLinearDiff_of_common_shift hb he g h
  · have hc_eq : c = b * g := by
      refine mul_left_cancel₀ he ?_
      calc
        e * c = b * (e * g) := hbf.symm
        _ = e * (b * g) := by rw [← mul_assoc, mul_comm b e, mul_assoc]
    rw [hc_eq] at h
    exact not_hasUnboundedLinearDiff_of_common_shift hb he g h

/-- When `b * e ≠ 0`, `HasUnboundedLinearDiff b c e f` implies `IsCaseIV b c e f`. -/
theorem case3_necessity {b c e f : ℤ} (hbe : b * e ≠ 0)
    (h : HasUnboundedLinearDiff b c e f) : IsCaseIV b c e f := by
  have hcross := case3_cross_ne hbe h
  rcases case3_dvd_const hbe h with hbc | hef
  · exact isCaseIV_iff.mpr (Or.inl ⟨hbe, hcross, hbc⟩)
  · exact isCaseIV_iff.mpr (Or.inr ⟨hbe, hcross, hef⟩)

/-! ### Combined necessity theorem -/

/-- Necessity direction of the linear divisor-difference classification: if
`HasUnboundedLinearDiff b c e f` holds, then `(b, c, e, f)` satisfies `IsClassification b c e f`. -/
theorem hasUnboundedLinearDiff_imp_isClassification {b c e f : ℤ}
    (h : HasUnboundedLinearDiff b c e f) : IsClassification b c e f := by
  rw [isClassification_iff]
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne e 0 with he | he
  · exact Or.inl (case1_necessity hb he h)
  · subst hb
    rcases case2_necessity_left he h with hII | hIII
    · exact Or.inr (Or.inl hII)
    · exact Or.inr (Or.inr (Or.inl hIII))
  · subst he
    rcases case2_necessity_right hb h with hII | hIII
    · exact Or.inr (Or.inl hII)
    · exact Or.inr (Or.inr (Or.inl hIII))
  · exact Or.inr (Or.inr (Or.inr (case3_necessity (mul_ne_zero hb he) h)))

end Papers.arxiv_2504_09545
