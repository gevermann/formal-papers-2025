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

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Sufficiency Direction for the Linear Divisor-Difference Classification

Proves the sufficiency direction of the linear divisor-difference classification: whenever integer
coefficients `b, c, e, f` satisfy any of Cases I–IV (or the literal source classification
predicate), every infinite set `A ⊆ ℕ` has unbounded divisor-count differences
`Filter.limsup (fun n ↦ enatAbsDiff (divisorCount A (b * n + c))`
`  (divisorCount A (e * n + f))) Filter.atTop = ⊤`.

## Main declarations

- `Papers.arxiv_2504_09545.caseI_sufficiency`: sufficiency of Case I (`IsCaseI`).
- `Papers.arxiv_2504_09545.caseII_sufficiency`: sufficiency of Case II (`IsCaseII`).
- `Papers.arxiv_2504_09545.caseIII_sufficiency`: sufficiency of Case III (`IsCaseIII`).
- `Papers.arxiv_2504_09545.caseIV_sufficiency`: sufficiency of Case IV (`IsCaseIV`).
- `Papers.arxiv_2504_09545.isClassification_imp_hasUnboundedLinearDiff`: full sufficiency direction
  `IsClassification b c e f → HasUnboundedLinearDiff b c e f`.
- `Papers.arxiv_2504_09545.isSourceClassification_imp_hasUnboundedLinearDiff`: sufficiency direction
  from the literal source classification `IsSourceClassification`.

## Source correspondence

Corresponds to `Sarkozy-Problem-v2.tex`:

- Theorem 1 and the Sufficiencies section (lines 216–312):
  - Case I (line 218): `Papers.arxiv_2504_09545.caseI_sufficiency`.
  - Case II (line 220): `Papers.arxiv_2504_09545.caseII_sufficiency`.
  - Case III (lines 222–239): `Papers.arxiv_2504_09545.caseIII_sufficiency`.
  - Case IV (lines 241–312): `Papers.arxiv_2504_09545.caseIV_sufficiency`.
  - Combined sufficiency of Theorem 1:
    `Papers.arxiv_2504_09545.isClassification_imp_hasUnboundedLinearDiff`,
    `Papers.arxiv_2504_09545.isSourceClassification_imp_hasUnboundedLinearDiff`.
-/

public section

namespace Papers.arxiv_2504_09545

/-! ### Auxiliary enumeration and prefix-product lemmas for infinite positive sets -/

private noncomputable def enumPos (A : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ A) i

private noncomputable def prefixProd (A : Set ℕ) (t : ℕ) : ℕ :=
  ∏ i ∈ Finset.range t, enumPos A i

private lemma setOfPred_mem (A : Set ℕ) : Set.ofPred (· ∈ A) = A := by
  ext x
  simp

private lemma enumPos_strictMono {A : Set ℕ} (hA : A.Infinite) : StrictMono (enumPos A) :=
  Nat.nth_strictMono (setOfPred_mem A ▸ hA)

private lemma enumPos_mem {A : Set ℕ} (hA : A.Infinite) (i : ℕ) : enumPos A i ∈ A :=
  Nat.nth_mem_of_infinite (setOfPred_mem A ▸ hA) i

private lemma enumPos_pos {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) (hA : A.Infinite) (i : ℕ) :
    0 < enumPos A i :=
  hpos _ (enumPos_mem hA i)

private lemma add_one_le_enumPos {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) (hA : A.Infinite)
    (i : ℕ) : i + 1 ≤ enumPos A i := by
  induction i with
  | zero => exact enumPos_pos hpos hA 0
  | succ i ih =>
    have hlt : enumPos A i < enumPos A (i + 1) := (enumPos_strictMono hA) (Nat.lt_succ_self i)
    omega

private lemma prefixProd_pos {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) (hA : A.Infinite) (t : ℕ) :
    0 < prefixProd A t :=
  Finset.prod_pos fun i _ ↦ enumPos_pos hpos hA i

private lemma le_prefixProd {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) (hA : A.Infinite) (t : ℕ) :
    t ≤ prefixProd A t := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [prefixProd, Finset.prod_range_succ]
    have hk : k + 1 ≤ enumPos A k := add_one_le_enumPos hpos hA k
    have hp : 0 < ∏ i ∈ Finset.range k, enumPos A i := prefixProd_pos hpos hA k
    exact hk.trans (Nat.le_mul_of_pos_left _ hp)

private lemma prefixProd_dvd_prefixProd (A : Set ℕ) {t t' : ℕ} (htt' : t ≤ t') :
    prefixProd A t ∣ prefixProd A t' :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono htt')

private lemma le_divisorCount_of_prefixProd_dvd {A : Set ℕ} (hA : A.Infinite) {t : ℕ} {m : ℤ}
    (hm : ((prefixProd A t : ℕ) : ℤ) ∣ m) : (t : ℕ∞) ≤ divisorCount A m := by
  classical
  let s : Finset ℕ := (Finset.range t).image (enumPos A)
  have hcard : s.card = t := by
    rw [Finset.card_image_of_injective _ (enumPos_strictMono hA).injective, Finset.card_range]
  have hsA : ↑s ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    exact enumPos_mem hA i
  have hsm : ∀ x ∈ s, (x : ℤ) ∣ m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hi)) hm
  simpa only [hcard] using divisorCount_ge_of_finset_subset s hsA hsm

/-! ### Case I and Case II sufficiency -/

private lemma caseI_left_sufficiency {b c e f : ℤ} (hb : b = 0) (hc : c = 0) (he : e = 0)
    (hf : f ≠ 0) : HasUnboundedLinearDiff b c e f := by
  rw [hasUnboundedLinearDiff_def]
  intro A hA
  subst hb hc he
  refine limsup_enat_eq_top_of_eventually_top (Filter.Eventually.of_forall fun n ↦ ?_)
  have htop : divisorCount A (0 * (n : ℤ) + 0) = ⊤ := by
    simpa using divisorCount_zero_of_infinite hA
  have hfin : divisorCount A (0 * (n : ℤ) + f) ≠ ⊤ := by
    simpa using (divisorCount_lt_top A hf).ne
  rw [htop]
  exact enatAbsDiff_top_of_ne_top hfin

/-- Case I sufficiency: when `b = e = 0` and exactly one of `c, f` vanishes, the divisor-count
difference is `⊤` everywhere and hence has `Filter.limsup = ⊤` for every infinite `A ⊆ ℕ`. -/
theorem caseI_sufficiency {b c e f : ℤ} (h : IsCaseI b c e f) :
    HasUnboundedLinearDiff b c e f := by
  rw [isCaseI_iff] at h
  rcases h with ⟨hb, hc, he, hf⟩ | ⟨hb, he, hf, hc⟩
  · exact caseI_left_sufficiency hb hc he hf
  · exact (hasUnboundedLinearDiff_swap b c e f).mpr (caseI_left_sufficiency he hf hb hc)

private lemma caseII_left_sufficiency {b c e f : ℤ} (hb : b = 0) (he : e ≠ 0) (hc : c = 0) :
    HasUnboundedLinearDiff b c e f := by
  rw [hasUnboundedLinearDiff_def]
  intro A hA
  subst hb hc
  refine limsup_enat_eq_top_of_eventually_top (Filter.eventually_atTop.mpr ⟨f.natAbs + 1, ?_⟩)
  intro n hn
  have hne : e * (n : ℤ) + f ≠ 0 := by
    intro hzero
    have hnat : (e * (n : ℤ)).natAbs = (-f).natAbs :=
      congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hzero)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at hnat
    have he1 : 0 < e.natAbs := Int.natAbs_pos.mpr he
    have hle : n ≤ e.natAbs * n := Nat.le_mul_of_pos_left n he1
    omega
  have htop : divisorCount A (0 * (n : ℤ) + 0) = ⊤ := by
    simpa using divisorCount_zero_of_infinite hA
  have hfin : divisorCount A (e * (n : ℤ) + f) ≠ ⊤ := (divisorCount_lt_top A hne).ne
  rw [htop]
  exact enatAbsDiff_top_of_ne_top hfin

/-- Case II sufficiency: when one polynomial is identically `0` and the other is nonconstant, the
nonconstant linear form is eventually nonzero, so the divisor-count difference is eventually `⊤`
for every infinite `A ⊆ ℕ`. -/
theorem caseII_sufficiency {b c e f : ℤ} (h : IsCaseII b c e f) :
    HasUnboundedLinearDiff b c e f := by
  rw [isCaseII_iff] at h
  rcases h with ⟨hb, he, hc⟩ | ⟨hb, he, hf⟩
  · exact caseII_left_sufficiency hb he hc
  · exact (hasUnboundedLinearDiff_swap b c e f).mpr (caseII_left_sufficiency he hb hf)

/-! ### Case III sufficiency -/

private lemma caseIII_left_sufficiency {b c e f : ℤ} (hb : b = 0) (hc : c ≠ 0)
    (hef : e ∣ f) : HasUnboundedLinearDiff b c e f := by
  obtain ⟨h, rfl⟩ := hef
  rw [hasUnboundedLinearDiff_iff_pos, hasUnboundedLinearDiffPos_def]
  intro A hpos hA
  rw [limsup_enat_eq_top_iff]
  intro M N
  subst hb
  let t : ℕ := M + c.natAbs
  let k : ℕ := N + h.natAbs + 1
  let nInt : ℤ := (k : ℤ) * (prefixProd A t : ℤ) - h
  have hP1 : (1 : ℤ) ≤ (prefixProd A t : ℤ) := by
    exact_mod_cast prefixProd_pos hpos hA t
  have hk_le : (k : ℤ) ≤ (k : ℤ) * (prefixProd A t : ℤ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg k) hP1
  have hh_le : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
  have hn_ge : (N : ℤ) ≤ nInt := by
    dsimp [nInt, k] at hk_le ⊢
    omega
  let n : ℕ := nInt.toNat
  have hn_cast : (n : ℤ) = nInt :=
    Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg N) hn_ge)
  have hnN : N ≤ n := by omega
  refine ⟨n, hnN, ?_⟩
  have hdvd : ((prefixProd A t : ℕ) : ℤ) ∣ e * (n : ℤ) + e * h := by
    refine ⟨e * (k : ℤ), ?_⟩
    rw [hn_cast]
    dsimp [nInt]
    ring
  have ht_le : (t : ℕ∞) ≤ divisorCount A (e * (n : ℤ) + e * h) :=
    le_divisorCount_of_prefixProd_dvd hA hdvd
  have hc_le : divisorCount A (0 * (n : ℤ) + c) ≤ (c.natAbs : ℕ∞) := by
    simpa using divisorCount_le_natAbs A hc
  have hdiff := natCast_sub_le_enatAbsDiff ht_le hc_le
  rw [enatAbsDiff_comm] at hdiff
  simpa [t] using hdiff

/-- Case III sufficiency: when one polynomial is a nonzero constant and the other has the form
`a * n + a * h` (`a ≠ 0`), choosing `n` congruent to `-h` modulo a sufficiently long prefix
product of `A` makes `divisorCount A (a * n + a * h)` arbitrarily large while the constant term
has bounded divisor count. -/
theorem caseIII_sufficiency {b c e f : ℤ} (h : IsCaseIII b c e f) :
    HasUnboundedLinearDiff b c e f := by
  rw [isCaseIII_iff] at h
  rcases h with ⟨hb, _, hc, hef⟩ | ⟨_, he, hf, hbc⟩
  · exact caseIII_left_sufficiency hb hc hef
  · exact (hasUnboundedLinearDiff_swap b c e f).mpr (caseIII_left_sufficiency he hf hbc)

/-! ### Case IV sufficiency -/

private lemma caseIV_gcd_stabilizes {e d : ℤ} (hd : d ≠ 0) (A : Set ℕ) :
    ∃ t₀ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ d.natAbs ∧ ℓ ∣ d.natAbs ∧
      ∀ t : ℕ, t₀ ≤ t → Nat.gcd (e.natAbs * prefixProd A t) d.natAbs = ℓ := by
  have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  let g : ℕ → ℕ := fun t ↦ Nat.gcd (e.natAbs * prefixProd A t) d.natAbs
  have hg_le : ∀ t, g t ≤ d.natAbs := fun t ↦ Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right _ _)
  have hmax : ∃ t₀ : ℕ, ∀ t : ℕ, g t ≤ g t₀ := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k : ℕ, ∃ t : ℕ, k ≤ g t := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨t', ht'⟩ := hno t
        exact ⟨t', Nat.lt_of_le_of_lt ht ht'⟩
    obtain ⟨t, ht⟩ := hgrow (d.natAbs + 1)
    exact Nat.not_lt_of_ge (hg_le t) ht
  have hg_pos : ∀ t, 0 < g t := fun t ↦
    Nat.pos_of_ne_zero fun h0 ↦ Nat.ne_of_gt hd_pos <|
      zero_dvd_iff.mp (h0 ▸ Nat.gcd_dvd_right (e.natAbs * prefixProd A t) d.natAbs)
  obtain ⟨t₀, ht₀⟩ := hmax
  refine ⟨t₀, g t₀, hg_pos t₀, hg_le t₀, Nat.gcd_dvd_right _ _, fun t htt ↦ ?_⟩
  refine le_antisymm (ht₀ t) ?_
  refine Nat.le_of_dvd (hg_pos t) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  exact dvd_trans (Nat.gcd_dvd_left _ _)
    (mul_dvd_mul_left e.natAbs (prefixProd_dvd_prefixProd A htt))

private lemma caseIV_left_sufficiency {b c e f : ℤ} (hbe : b * e ≠ 0) (hbf : b * f ≠ e * c)
    (hbc : b ∣ c) : HasUnboundedLinearDiff b c e f := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbe
  have he : e ≠ 0 := right_ne_zero_of_mul hbe
  obtain ⟨h, rfl⟩ := hbc
  let d : ℤ := f - e * h
  have hd : d ≠ 0 := by
    intro h0
    have hfe : f = e * h := sub_eq_zero.mp h0
    apply hbf
    rw [hfe]
    ring
  rw [hasUnboundedLinearDiff_iff_pos, hasUnboundedLinearDiffPos_def]
  intro A hpos hA
  rw [limsup_enat_eq_top_iff]
  intro M N
  obtain ⟨t₀₀, ℓ, hℓ_pos, hℓ_le, hℓ_dvd_d, hstab⟩ := caseIV_gcd_stabilizes (e := e) hd A
  let t₀ : ℕ := max t₀₀ (h.natAbs + 1)
  let m : ℕ := M + 2 * d.natAbs + N
  let t : ℕ := t₀ + m
  have hg_eq : Nat.gcd (e.natAbs * prefixProd A t) d.natAbs = ℓ :=
    hstab t (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  have hℓ_ne : ℓ ≠ 0 := hℓ_pos.ne'
  have hℓ_dvd_eP : ℓ ∣ e.natAbs * prefixProd A t := by
    rw [← hg_eq]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨r, hr⟩ := Int.natCast_dvd.mpr hℓ_dvd_d
  have hr_abs : r.natAbs = d.natAbs / ℓ := by
    have hnat : d.natAbs = ℓ * r.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hr
    rw [hnat, Nat.mul_div_cancel_left _ hℓ_pos]
  let q : ℕ := e.natAbs * prefixProd A t / ℓ
  have hq_mul : q * ℓ = e.natAbs * prefixProd A t := Nat.div_mul_cancel hℓ_dvd_eP
  have hq_ne : q ≠ 0 := by
    have heP_ne : e.natAbs * prefixProd A t ≠ 0 :=
      mul_ne_zero (Int.natAbs_ne_zero.mpr he) (prefixProd_pos hpos hA t).ne'
    intro hq0
    rw [hq0, zero_mul] at hq_mul
    exact heP_ne hq_mul.symm
  have hcop_nat : Nat.Coprime q r.natAbs := by
    rw [hr_abs]
    simpa [q, hg_eq] using Nat.coprime_div_gcd_div_gcd (m := e.natAbs * prefixProd A t)
      (n := d.natAbs) (hg_eq.symm ▸ hℓ_pos)
  let s : ℤ := if 0 < e then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    split_ifs <;> simp
  have he_abs : s * e = (e.natAbs : ℤ) := by
    dsimp [s]
    split_ifs with he_pos
    · rw [one_mul, Int.natAbs_of_nonneg he_pos.le]
    · have he_neg : e < 0 := lt_of_le_of_ne (not_lt.mp he_pos) he
      rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos he_neg.le]
  have hsr_abs : (s * r).natAbs = r.natAbs := by
    rcases hs with hs1 | hs1 <;> simp [hs1]
  have hcop_int : IsCoprime (s * r) (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, hsr_abs, Int.natAbs_natCast]
    exact hcop_nat.symm
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max r.natAbs ℓ) hq_ne hcop_int
  have hrp : r.natAbs < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hℓp : ℓ < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  rw [Int.modEq_iff_dvd] at hp_mod
  obtain ⟨qm, hqm⟩ := dvd_sub_comm.mp hp_mod
  have hsr_lt : s * r < (p : ℤ) := by
    have hle1 : s * r ≤ ((s * r).natAbs : ℤ) := Int.le_natAbs
    have hle2 : (r.natAbs : ℤ) < (p : ℤ) := Nat.cast_lt.mpr hrp
    rw [hsr_abs] at hle1
    exact lt_of_le_of_lt hle1 hle2
  have hmul : (ℓ : ℤ) * (p : ℤ) - s * d = (e.natAbs : ℤ) * (prefixProd A t : ℤ) * qm := by
    calc
      (ℓ : ℤ) * (p : ℤ) - s * d = (ℓ : ℤ) * ((p : ℤ) - s * r) := by
        rw [hr]
        ring
      _ = (ℓ : ℤ) * ((q : ℤ) * qm) := by rw [hqm]
      _ = ((q * ℓ : ℕ) : ℤ) * qm := by push_cast; ring
      _ = (e.natAbs : ℤ) * (prefixProd A t : ℤ) * qm := by
        rw [hq_mul]
        push_cast
        ring
  have hqm_pos : 0 < qm := by
    have hlhs_pos : 0 < (ℓ : ℤ) * ((p : ℤ) - s * r) :=
      mul_pos (Nat.cast_pos.mpr hℓ_pos) (sub_pos.mpr hsr_lt)
    have hrhs_pos : 0 < (e.natAbs : ℤ) * (prefixProd A t : ℤ) * qm := by
      have heq : (ℓ : ℤ) * ((p : ℤ) - s * r) = (e.natAbs : ℤ) * (prefixProd A t : ℤ) * qm := by
        calc
          (ℓ : ℤ) * ((p : ℤ) - s * r) = (ℓ : ℤ) * (p : ℤ) - s * d := by rw [hr]; ring
          _ = (e.natAbs : ℤ) * (prefixProd A t : ℤ) * qm := hmul
      exact heq ▸ hlhs_pos
    have hcoeff_pos : 0 < (e.natAbs : ℤ) * (prefixProd A t : ℤ) :=
      mul_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr he))
        (Nat.cast_pos.mpr (prefixProd_pos hpos hA t))
    exact pos_of_mul_pos_right hrhs_pos hcoeff_pos.le
  have he_id : s * ((ℓ * p : ℕ) : ℤ) - d = e * (prefixProd A t : ℤ) * qm := by
    have hsmul := congrArg (fun x ↦ s * x) hmul
    have hlhs : s * ((ℓ : ℤ) * (p : ℤ) - s * d) = s * ((ℓ * p : ℕ) : ℤ) - d := by
      rcases hs with hs1 | hs1 <;> rw [hs1] <;> push_cast <;> ring
    have hrhs : s * ((e.natAbs : ℤ) * (prefixProd A t : ℤ) * qm) =
        e * (prefixProd A t : ℤ) * qm := by
      rw [← mul_assoc, ← mul_assoc, ← he_abs]
      rcases hs with hs1 | hs1 <;> rw [hs1] <;> ring
    exact hlhs.symm.trans (hsmul.trans hrhs)
  let nInt : ℤ := (prefixProd A t : ℤ) * qm - h
  have hPt_le_mul : (prefixProd A t : ℤ) ≤ (prefixProd A t : ℤ) * qm :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hqm_pos
  have ht_le_Pt : (t : ℤ) ≤ (prefixProd A t : ℤ) := by
    exact_mod_cast le_prefixProd hpos hA t
  have hh_le : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
  have ht0_ge : h.natAbs + 1 ≤ t₀ := le_max_right _ _
  have hn_ge : (N : ℤ) ≤ nInt := by
    dsimp [nInt]
    have ht_def : t = t₀ + (M + 2 * d.natAbs + N) := rfl
    omega
  let n : ℕ := nInt.toNat
  have hn_cast : (n : ℤ) = nInt :=
    Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg N) hn_ge)
  have hnN : N ≤ n := by omega
  refine ⟨n, hnN, ?_⟩
  have hbdvd : ((prefixProd A t : ℕ) : ℤ) ∣ b * (n : ℤ) + b * h := by
    refine ⟨b * qm, ?_⟩
    rw [hn_cast]
    dsimp [nInt]
    ring
  have hleft_ge : (t : ℕ∞) ≤ divisorCount A (b * (n : ℤ) + b * h) :=
    le_divisorCount_of_prefixProd_dvd hA hbdvd
  have he_eval : e * (n : ℤ) + f = s * ((ℓ * p : ℕ) : ℤ) := by
    calc
      e * (n : ℤ) + f = e * (prefixProd A t : ℤ) * qm + d := by
        rw [hn_cast]
        dsimp [nInt, d]
        ring
      _ = (s * ((ℓ * p : ℕ) : ℤ) - d) + d := by rw [he_id]
      _ = s * ((ℓ * p : ℕ) : ℤ) := sub_add_cancel _ _
  have hright_le : divisorCount A (e * (n : ℤ) + f) ≤ (2 * d.natAbs : ℕ∞) := by
    rw [he_eval]
    have hsign : divisorCount A (s * ((ℓ * p : ℕ) : ℤ)) = divisorCount A ((ℓ * p : ℕ) : ℤ) := by
      rcases hs with hs1 | hs1
      · rw [hs1, one_mul]
      · rw [hs1, neg_one_mul, divisorCount_neg]
    rw [hsign]
    refine (divisorCount_mul_prime_le A hℓ_ne hp_prime hℓp).trans ?_
    have hle_cast : 2 * (ℓ : ℕ∞) ≤ 2 * (d.natAbs : ℕ∞) :=
      mul_le_mul_right (Nat.cast_le.mpr hℓ_le) 2
    simpa [Nat.cast_mul] using hle_cast
  have hdiff := natCast_sub_le_enatAbsDiff hleft_ge hright_le
  have hM_le : M ≤ t - 2 * d.natAbs := by
    dsimp [t, m]
    omega
  exact (Nat.cast_le.mpr hM_le).trans hdiff

/-- Case IV sufficiency: when `b * e ≠ 0`, `b * f ≠ e * c`, and at least one linear coefficient
divides its constant term, the divisor-count difference has `Filter.limsup = ⊤` for every
infinite `A ⊆ ℕ`. -/
theorem caseIV_sufficiency {b c e f : ℤ} (h : IsCaseIV b c e f) :
    HasUnboundedLinearDiff b c e f := by
  rw [isCaseIV_iff] at h
  rcases h with ⟨hbe, hbf, hbc⟩ | ⟨hbe, hbf, hef⟩
  · exact caseIV_left_sufficiency hbe hbf hbc
  · refine (hasUnboundedLinearDiff_swap b c e f).mpr ?_
    exact caseIV_left_sufficiency (mul_comm e b ▸ hbe)
      (fun heq ↦ hbf (by linarith)) hef

/-! ### Combined sufficiency theorems -/

/-- Full sufficiency direction of the linear divisor-difference classification: any tuple
satisfying `IsClassification` satisfies `HasUnboundedLinearDiff`. -/
theorem isClassification_imp_hasUnboundedLinearDiff {b c e f : ℤ}
    (h : IsClassification b c e f) : HasUnboundedLinearDiff b c e f := by
  rw [isClassification_iff] at h
  rcases h with hI | hII | hIII | hIV
  · exact caseI_sufficiency hI
  · exact caseII_sufficiency hII
  · exact caseIII_sufficiency hIII
  · exact caseIV_sufficiency hIV

/-- Sufficiency direction from the literal source classification predicate: any tuple satisfying
`IsSourceClassification` satisfies `HasUnboundedLinearDiff`. -/
theorem isSourceClassification_imp_hasUnboundedLinearDiff {b c e f : ℤ}
    (h : IsSourceClassification b c e f) : HasUnboundedLinearDiff b c e f :=
  isClassification_imp_hasUnboundedLinearDiff (isSourceClassification_imp_isClassification h)

end Papers.arxiv_2504_09545
