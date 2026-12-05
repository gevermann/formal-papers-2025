module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of Erd\H{o}s'
   problems about unimodularity", arXiv:2501.10333, https://arxiv.org/abs/2501.10333. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2501_10333.Unimodality

/-!
# Periodic Asymptotic Density, CRT Lifting, and Divisor-in-Interval Densities

This module formalizes periodic natural density, Chinese Remainder Theorem coprime residue-lift
counting, the divisor-in-interval density $\delta_r(n, m)$ from Section 1 of Stijn Cambie's
*Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`), the prime-extension
recursions for $\delta_r(n, m)$, and the $n = 3$ non-unimodality witness:

- **Periodic asymptotic density**: `hasAsymptoticDensity_of_periodic_pos` and
  `setAsymptoticDensity_of_periodic_pos` (with `Finset.filter` variants).
- **Coprime CRT residue lifting**: `card_filter_Icc_mul_mod_dvd`,
  `card_filter_Icc_mul_mod_not_dvd`, `card_filter_Icc_mul_periodic_dvd`, and
  `card_filter_Icc_mul_periodic_not_dvd`.
- **Divisor-in-interval density $\delta_r(n, m)$**: `divisorIooCount`, `divisorIooSet`,
  `divisorIooDensity`, `hasAsymptoticDensity_divisorIooSet`,
  `divisorIooDensity_eq_card_div_of_dvd_all`, `divisorIooDensity_zero_prime_succ`, and
  `divisorIooDensity_succ_prime_succ`.
- **Section 1 disproof at $n = 3$**: exact evaluations $\delta_1(3, 6) = 7/20$,
  $\delta_1(3, 7) = 1/3$, $\delta_0(3, 7) = 8/15$, and $\delta_1(3, 8) = 38/105$, yielding
  `not_isSeqUnimodal_divisorIooDensity_three`.

## Main declarations

- `Papers.arxiv_2501_10333.hasAsymptoticDensity_of_periodic_pos`,
  `Papers.arxiv_2501_10333.setAsymptoticDensity_of_periodic_pos`
- `Papers.arxiv_2501_10333.card_filter_Icc_mul_periodic_dvd`,
  `Papers.arxiv_2501_10333.card_filter_Icc_mul_periodic_not_dvd`
- `Papers.arxiv_2501_10333.divisorIooCount`, `Papers.arxiv_2501_10333.divisorIooSet`,
  `Papers.arxiv_2501_10333.divisorIooDensity`,
  `Papers.arxiv_2501_10333.hasAsymptoticDensity_divisorIooSet`,
  `Papers.arxiv_2501_10333.divisorIooDensity_eq_card_div_of_dvd_all`
- `Papers.arxiv_2501_10333.divisorIooDensity_zero_prime_succ`,
  `Papers.arxiv_2501_10333.divisorIooDensity_succ_prime_succ`
- `Papers.arxiv_2501_10333.divisorIooDensity_one_three_six`,
  `Papers.arxiv_2501_10333.divisorIooDensity_one_three_seven`,
  `Papers.arxiv_2501_10333.divisorIooDensity_zero_three_seven`,
  `Papers.arxiv_2501_10333.divisorIooDensity_one_three_eight`,
  `Papers.arxiv_2501_10333.not_isSeqUnimodal_divisorIooDensity_three`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{sec:intro}`, lines 90–102): definition of $\delta_r(n, m)$ and hand-verified
  non-unimodality of $(\delta_1(3, m))_{m \ge 5}$ via $\delta_1(3, 6) = 7/20$,
  $\delta_1(3, 7) = 1/3$, $\delta_0(3, 7) = 8/15$, and $\delta_1(3, 8) = 38/105$.
- Section 2 (`\label{sec:main}`, lines 130, 141–146, 210): periodic evaluation over
  $\{1, \dots, L\}$, coprime CRT lifting, and prime-extension recursions for $\delta_r(n, p + 1)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_10333

open ProbabilityTheory

section PeriodicDensity

private lemma hasAsymptoticDensity_congr_pos {A B : Set ℕ} {d : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n ∈ A ↔ n ∈ B)) (hA : HasAsymptoticDensity A d) :
    HasAsymptoticDensity B d := by
  let M : Set ℕ := A \ {0}
  have hMB : M = B \ {0} := by
    ext n
    simp only [M, Set.mem_sdiff, Set.mem_singleton_iff]
    refine and_congr_left fun hn ↦ h n (Nat.pos_of_ne_zero hn)
  have hM : HasAsymptoticDensity M d := by
    by_cases h0 : (0 : ℕ) ∈ A
    · have hMc : Mᶜ = Aᶜ ∪ {0} := by
        ext n
        simp only [M, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
        tauto
      have hdisj : Disjoint Aᶜ ({0} : Set ℕ) :=
        Set.disjoint_singleton_right.mpr (fun hmem ↦ hmem h0)
      have hc : HasAsymptoticDensity Mᶜ (1 - d + 0) := by
        rw [hMc]
        exact hA.compl.union_disjoint hdisj (hasAsymptoticDensity_singleton 0)
      simpa using hc.compl
    · have hMA : M = A := by
        ext n
        simp only [M, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun hn ↦ hn.1, fun hn ↦ ⟨hn, fun heq ↦ h0 (heq ▸ hn)⟩⟩
      exact hMA ▸ hA
  by_cases h0B : (0 : ℕ) ∈ B
  · have hBM : B = M ∪ {0} := by
      rw [hMB]
      ext n
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
    have hdisj : Disjoint M ({0} : Set ℕ) :=
      Set.disjoint_singleton_right.mpr (fun hmem ↦ hmem.2 rfl)
    rw [hBM]
    simpa using hM.union_disjoint hdisj (hasAsymptoticDensity_singleton 0)
  · have hBM : B = M := by
      rw [hMB]
      ext n
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hn ↦ ⟨hn, fun heq ↦ h0B (heq ▸ hn)⟩, fun hn ↦ hn.1⟩
    exact hBM ▸ hM

/-- A set $S \subseteq \mathbb{N}$ whose membership on positive integers is periodic modulo $L > 0$
has asymptotic natural density equal to `|Finset.filter (· ∈ S) (Finset.Icc 1 L)| / L`. -/
theorem hasAsymptoticDensity_of_periodic_pos_filter {S : Set ℕ} [DecidablePred (· ∈ S)]
    {L : ℕ} (hL : 0 < L)
    (hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L → (x ∈ S ↔ y ∈ S)) :
    HasAsymptoticDensity S ((((Finset.Icc 1 L).filter (· ∈ S)).card : ℝ) / (L : ℝ)) := by
  let F : Finset ℕ := (Finset.Icc 1 L).filter (· ∈ S)
  have hmod_inj : ∀ r₁ ∈ Finset.Icc 1 L, ∀ r₂ ∈ Finset.Icc 1 L,
      r₁ % L = r₂ % L → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hmod
    rw [Finset.mem_Icc] at hr₁ hr₂
    rcases lt_or_eq_of_le hr₁.2 with h1lt | rfl
    · rcases lt_or_eq_of_le hr₂.2 with h2lt | rfl
      · rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_self] at hmod
        omega
    · rcases lt_or_eq_of_le hr₂.2 with h2lt | rfl
      · rw [Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod
        omega
      · rfl
  have hdisj : (F : Set ℕ).PairwiseDisjoint fun r ↦ {k : ℕ | k % L = r % L} := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro k hk₁ hk₂
    simp only [Set.mem_ofPred_eq] at hk₁ hk₂
    exact hne (hmod_inj r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1
      (hk₁.symm.trans hk₂))
  have hU := hasAsymptoticDensity_biUnion_disjoint F hdisj
    fun r _ ↦ hasAsymptoticDensity_mod hL.ne' r
  have hsum : ∑ _r ∈ F, (1 : ℝ) / (L : ℝ) = (F.card : ℝ) / (L : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum] at hU
  refine hasAsymptoticDensity_congr_pos (fun n hn ↦ ?_) hU
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨r, hrF, hmod⟩
    have hr := Finset.mem_filter.mp hrF
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hr.1).1
    exact (hper hn hr_pos hmod).mpr hr.2
  · intro hnS
    let r : ℕ := if n % L = 0 then L else n % L
    have hrIcc : r ∈ Finset.Icc 1 L := by
      dsimp only [r]
      split_ifs with h0
      · exact Finset.mem_Icc.mpr ⟨hL, le_rfl⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt n hL).le⟩
    have hrmod : n % L = r % L := by
      dsimp only [r]
      split_ifs with h0
      · rw [h0, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (Nat.mod_lt n hL)]
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hrIcc).1
    exact ⟨r, Finset.mem_filter.mpr ⟨hrIcc, (hper hn hr_pos hrmod).mp hnS⟩, hrmod⟩

/-- Totalized asymptotic density of a positive-integer $L$-periodic set in `Finset.filter` form. -/
theorem setAsymptoticDensity_of_periodic_pos_filter {S : Set ℕ} [DecidablePred (· ∈ S)]
    {L : ℕ} (hL : 0 < L)
    (hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L → (x ∈ S ↔ y ∈ S)) :
    setAsymptoticDensity S = (((Finset.Icc 1 L).filter (· ∈ S)).card : ℝ) / (L : ℝ) :=
  (hasAsymptoticDensity_of_periodic_pos_filter hL hper).setAsymptoticDensity_eq

/-- A set $S \subseteq \mathbb{N}$ whose membership on positive integers is periodic modulo $L > 0$
has asymptotic natural density `|(S ∩ Set.Icc 1 L).ncard| / L`. -/
theorem hasAsymptoticDensity_of_periodic_pos {S : Set ℕ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L → (x ∈ S ↔ y ∈ S)) :
    HasAsymptoticDensity S (((S ∩ Set.Icc 1 L).ncard : ℝ) / (L : ℝ)) := by
  classical
  have heq : ((Finset.Icc 1 L).filter (· ∈ S) : Set ℕ) = S ∩ Set.Icc 1 L := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
    tauto
  have hcard : ((Finset.Icc 1 L).filter (· ∈ S)).card = (S ∩ Set.Icc 1 L).ncard := by
    rw [← Set.ncard_coe_finset, heq]
  simpa only [hcard] using hasAsymptoticDensity_of_periodic_pos_filter hL hper

/-- Totalized asymptotic density of a positive-integer $L$-periodic set via `Set.ncard`. -/
theorem setAsymptoticDensity_of_periodic_pos {S : Set ℕ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L → (x ∈ S ↔ y ∈ S)) :
    setAsymptoticDensity S = ((S ∩ Set.Icc 1 L).ncard : ℝ) / (L : ℝ) :=
  (hasAsymptoticDensity_of_periodic_pos hL hper).setAsymptoticDensity_eq

end PeriodicDensity

section CRTLifting

private lemma filter_Icc_mul_mod_eq_image_range {L p : ℕ} (hL : 0 < L) (y : ℕ) :
    (Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L) =
      (Finset.range p).image (fun k ↦ k * L + if y % L = 0 then L else y % L) := by
  set r : ℕ := if y % L = 0 then L else y % L
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    split_ifs with h0
    · exact hL
    · exact Nat.pos_of_ne_zero h0
  have hrL : r ≤ L := by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact (Nat.mod_lt y hL).le
  have hrmod : r % L = y % L := by
    dsimp only [r]
    split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt y hL)
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx1, hxLp⟩, hxmod⟩
    by_cases hy0 : y % L = 0
    · have hr_eq : r = L := by simp [r, hy0]
      have hdiv : (x / L) * L = x := by
        have hdm := Nat.div_add_mod x L
        have hx0 : x % L = 0 := hxmod.trans hy0
        rw [hx0, add_zero, mul_comm] at hdm
        exact hdm
      have hq_pos : 0 < x / L := by
        by_contra! hq0
        have hq : x / L = 0 := Nat.eq_zero_of_le_zero hq0
        rw [hq, zero_mul] at hdiv
        omega
      refine ⟨x / L - 1, ?_, ?_⟩
      · have hq_le : x / L ≤ p := by
          by_contra! hgt
          have h1 : (p + 1) * L ≤ (x / L) * L := Nat.mul_le_mul_right L hgt
          have h2 : L * p < (p + 1) * L := by
            rw [Nat.add_mul, one_mul, mul_comm L p]
            exact Nat.lt_add_of_pos_right hL
          omega
        omega
      · rw [hr_eq, Nat.sub_mul, one_mul, Nat.sub_add_cancel, hdiv]
        exact Nat.le_mul_of_pos_left L hq_pos
    · have hr_eq : r = y % L := by simp [r, hy0]
      have hdiv : (x / L) * L + r = x := by
        have hdm := Nat.div_add_mod x L
        rw [mul_comm, hxmod, ← hr_eq] at hdm
        exact hdm
      refine ⟨x / L, ?_, hdiv⟩
      by_contra! hle
      have h1 : p * L ≤ (x / L) * L := Nat.mul_le_mul_right L hle
      rw [mul_comm p L] at h1
      omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (k + 1) * L ≤ p * L := Nat.mul_le_mul_right L hk
      rw [Nat.add_mul, one_mul, mul_comm p L] at h1
      omega
    · rw [Nat.mul_add_mod', hrmod]

private lemma exists_unique_dvd_Icc_mul_lift {L p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime L p)
    (r : ℕ) :
    ∃ k₀ ∈ Finset.range p, ∀ k ∈ Finset.range p, p ∣ k * L + r ↔ k = k₀ := by
  have : NeZero p := ⟨hp.ne'⟩
  let u : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime L p).mpr hcop).unit
  let z₀ : ZMod p := -(u⁻¹ : (ZMod p)ˣ) * (r : ZMod p)
  let k₀ : ℕ := z₀.val
  refine ⟨k₀, Finset.mem_range.mpr (ZMod.val_lt z₀), fun k hk ↦ ?_⟩
  rw [Finset.mem_range] at hk
  have hk₀ : k₀ < p := ZMod.val_lt z₀
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hu : (u : ZMod p) = (L : ZMod p) := rfl
  have hz₀ : (k₀ : ZMod p) = z₀ := ZMod.natCast_zmod_val z₀
  constructor
  · intro h0
    have hmul : ((k : ZMod p) * (L : ZMod p) + (r : ZMod p) - (r : ZMod p)) *
        ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = (0 - (r : ZMod p)) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      rw [h0]
    have hzk : (k : ZMod p) = z₀ := by
      calc (k : ZMod p) = (k : ZMod p) * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
            rw [Units.mul_inv, mul_one]
        _ = ((k : ZMod p) * (L : ZMod p) + (r : ZMod p) - (r : ZMod p)) *
            ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
            rw [hu, add_sub_cancel_right, mul_assoc]
        _ = (0 - (r : ZMod p)) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := hmul
        _ = z₀ := by dsimp only [z₀]; ring
    have hval := congrArg ZMod.val (hzk.trans hz₀.symm)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk₀] using hval
  · rintro rfl
    rw [hz₀]
    calc z₀ * (L : ZMod p) + (r : ZMod p)
        = (-(r : ZMod p)) * (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p)) + (r : ZMod p) := by
          dsimp only [z₀]; rw [hu]; ring
      _ = -(r : ZMod p) + (r : ZMod p) := by rw [Units.inv_mul, mul_one]
      _ = 0 := neg_add_cancel _

/-- By the Chinese Remainder Theorem, for $\gcd(L, p) = 1$ with $L, p > 0$, each residue modulo
$L$ lifts to exactly one multiple of $p$ in $\{1, \dots, L p\}$. -/
theorem card_filter_Icc_mul_mod_dvd {L p : ℕ} (hL : 0 < L) (hp : 0 < p)
    (hcop : Nat.Coprime L p) (y : ℕ) :
    ((Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L ∧ p ∣ x)).card = 1 := by
  let r : ℕ := if y % L = 0 then L else y % L
  have hfilt : (Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L ∧ p ∣ x) =
      ((Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L)).filter (p ∣ ·) := by
    ext x
    simp only [Finset.mem_filter, and_assoc]
  rw [hfilt, filter_Icc_mul_mod_eq_image_range hL y, Finset.filter_image]
  obtain ⟨k₀, hk₀, huniq⟩ := exists_unique_dvd_Icc_mul_lift hp hcop r
  have hrange : (Finset.range p).filter (fun k ↦ p ∣ k * L + r) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hk, hdvd⟩ ↦ (huniq k hk).mp hdvd,
      fun heq ↦ heq ▸ ⟨hk₀, (huniq k₀ hk₀).mpr rfl⟩⟩
  rw [hrange, Finset.image_singleton, Finset.card_singleton]

/-- By the Chinese Remainder Theorem, for $\gcd(L, p) = 1$ with $L, p > 0$, each residue modulo
$L$ lifts to exactly $p - 1$ non-multiples of $p$ in $\{1, \dots, L p\}$. -/
theorem card_filter_Icc_mul_mod_not_dvd {L p : ℕ} (hL : 0 < L) (hp : 0 < p)
    (hcop : Nat.Coprime L p) (y : ℕ) :
    ((Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L ∧ ¬ p ∣ x)).card = p - 1 := by
  let r : ℕ := if y % L = 0 then L else y % L
  have hfilt : (Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L ∧ ¬ p ∣ x) =
      ((Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L)).filter (fun x ↦ ¬ p ∣ x) := by
    ext x
    simp only [Finset.mem_filter, and_assoc]
  rw [hfilt, filter_Icc_mul_mod_eq_image_range hL y, Finset.filter_image]
  obtain ⟨k₀, hk₀, huniq⟩ := exists_unique_dvd_Icc_mul_lift hp hcop r
  have hrange : (Finset.range p).filter (fun k ↦ ¬ p ∣ k * L + r) = (Finset.range p).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨hk, hnd⟩ ↦ ⟨fun heq ↦ hnd ((huniq k hk).mpr heq), hk⟩,
      fun ⟨hne, hk⟩ ↦ ⟨hk, fun hdvd ↦ hne ((huniq k hk).mp hdvd)⟩⟩
  have hinj : Set.InjOn (fun k ↦ k * L + r) ((Finset.range p).erase k₀ : Set ℕ) :=
    fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right hL (Nat.add_right_cancel heq)
  rw [hrange, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hk₀, Finset.card_range]

private lemma card_filter_Icc_mul_periodic_aux {L p : ℕ} (hL : 0 < L)
    {P : ℕ → Prop} [DecidablePred P] (hP : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L → (P x₁ ↔ P x₂))
    (Q : ℕ → Prop) [DecidablePred Q] (c : ℕ)
    (hc : ∀ y ∈ Finset.Icc 1 L,
      ((Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L ∧ Q x)).card = c) :
    ((Finset.Icc 1 (L * p)).filter (fun x ↦ P x ∧ Q x)).card =
      c * ((Finset.Icc 1 L).filter P).card := by
  let g : ℕ → ℕ := fun x ↦ if x % L = 0 then L else x % L
  let A : Finset ℕ := (Finset.Icc 1 (L * p)).filter (fun x ↦ P x ∧ Q x)
  let B : Finset ℕ := (Finset.Icc 1 L).filter P
  have hg_mem : ∀ x ∈ A, g x ∈ B := fun x hx ↦ by
    have hxP : P x := (Finset.mem_filter.mp hx).2.1
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · dsimp only [g]
      split_ifs with h0
      · exact Finset.mem_Icc.mpr ⟨hL, le_rfl⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt x hL).le⟩
    · refine (hP x (g x) ?_).mp hxP
      dsimp only [g]
      split_ifs with h0
      · rw [h0, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (Nat.mod_lt x hL)]
  have hfib : ∀ y ∈ B,
      (A.filter (fun x ↦ g x = y)) =
        (Finset.Icc 1 (L * p)).filter (fun x ↦ x % L = y % L ∧ Q x) := by
    intro y hy
    have hyIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    have hyP := (Finset.mem_filter.mp hy).2
    have hgy : ∀ x : ℕ, g x = y ↔ x % L = y % L := fun x ↦ by
      dsimp only [g]
      split_ifs with h0
      · constructor
        · rintro rfl; rw [h0, Nat.mod_self]
        · intro hmod
          rcases lt_or_eq_of_le hyIcc.2 with hlt | rfl
          · rw [h0, Nat.mod_eq_of_lt hlt] at hmod; omega
          · rfl
      · constructor
        · rintro rfl; rw [Nat.mod_eq_of_lt (Nat.mod_lt x hL)]
        · intro hmod
          rcases lt_or_eq_of_le hyIcc.2 with hlt | rfl
          · rwa [Nat.mod_eq_of_lt hlt] at hmod
          · rw [Nat.mod_self] at hmod; exact absurd hmod h0
    ext x
    simp only [A, Finset.mem_filter, hgy]
    constructor
    · rintro ⟨⟨hxIcc, _, hxQ⟩, hmod⟩
      exact ⟨hxIcc, hmod, hxQ⟩
    · rintro ⟨hxIcc, hmod, hxQ⟩
      exact ⟨⟨hxIcc, (hP x y hmod).mpr hyP, hxQ⟩, hmod⟩
  rw [Finset.card_eq_sum_card_fiberwise hg_mem]
  have hsum : ∑ y ∈ B, (A.filter (fun x ↦ g x = y)).card = ∑ _y ∈ B, c :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [hfib y hy]
      exact hc y (Finset.mem_filter.mp hy).1
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting $L$-periodic predicates together with $p \mid x$ over $\{1, \dots, L p\}$ when
$\gcd(L, p) = 1$ ($L, p > 0$). -/
theorem card_filter_Icc_mul_periodic_dvd {L p : ℕ} (hL : 0 < L) (hp : 0 < p)
    (hcop : Nat.Coprime L p) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L → (P x₁ ↔ P x₂)) :
    ((Finset.Icc 1 (L * p)).filter (fun x ↦ P x ∧ p ∣ x)).card =
      ((Finset.Icc 1 L).filter P).card := by
  simpa using card_filter_Icc_mul_periodic_aux (p := p) hL hP (fun x ↦ p ∣ x) 1
    fun y _ ↦ card_filter_Icc_mul_mod_dvd hL hp hcop y

/-- Counting $L$-periodic predicates together with $p \nmid x$ over $\{1, \dots, L p\}$ when
$\gcd(L, p) = 1$ ($L, p > 0$). -/
theorem card_filter_Icc_mul_periodic_not_dvd {L p : ℕ} (hL : 0 < L) (hp : 0 < p)
    (hcop : Nat.Coprime L p) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L → (P x₁ ↔ P x₂)) :
    ((Finset.Icc 1 (L * p)).filter (fun x ↦ P x ∧ ¬ p ∣ x)).card =
      (p - 1) * ((Finset.Icc 1 L).filter P).card :=
  card_filter_Icc_mul_periodic_aux (p := p) hL hP (fun x ↦ ¬ p ∣ x) (p - 1)
    fun y _ ↦ card_filter_Icc_mul_mod_not_dvd hL hp hcop y

end CRTLifting

section DivisorIoo

/-- The number of divisors of $x \in \mathbb{N}$ lying strictly in the open interval
$(n, m) = \{n + 1, \dots, m - 1\}$. -/
def divisorIooCount (n m x : ℕ) : ℕ :=
  ((Finset.Ioo n m).filter (· ∣ x)).card

/-- Definitional unfolding for `divisorIooCount`. -/
lemma divisorIooCount_def (n m x : ℕ) :
    divisorIooCount n m x = ((Finset.Ioo n m).filter (· ∣ x)).card :=
  rfl

/-- When $m \le n + 1$, the open interval $(n, m)$ contains no integers, so `divisorIooCount` is
$0$. -/
@[simp, grind =]
lemma divisorIooCount_of_le {n m : ℕ} (hm : m ≤ n + 1) (x : ℕ) :
    divisorIooCount n m x = 0 := by
  have hIoo : Finset.Ioo n m = ∅ := by
    ext d
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  rw [divisorIooCount_def, hIoo, Finset.filter_empty, Finset.card_empty]

/-- Step recurrence for `divisorIooCount` when extending $(n, m)$ to $(n, m + 1)$ for $n < m$. -/
theorem divisorIooCount_succ_right {n m : ℕ} (hnm : n < m) (x : ℕ) :
    divisorIooCount n (m + 1) x = divisorIooCount n m x + if m ∣ x then 1 else 0 := by
  have hIoo : Finset.Ioo n (m + 1) = insert m (Finset.Ioo n m) := by
    ext d
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  have hm_not : m ∉ (Finset.Ioo n m).filter (· ∣ x) := by
    simp only [Finset.mem_filter, Finset.mem_Ioo, not_and]
    intro h
    omega
  rw [divisorIooCount_def, divisorIooCount_def, hIoo, Finset.filter_insert]
  split_ifs with hdvd
  · rw [Finset.card_insert_of_notMem hm_not]
  · simp

/-- `divisorIooCount n m x` depends only on $x \bmod L$ whenever $L$ is a common multiple of
$(n, m)$. -/
theorem divisorIooCount_eq_of_mod_eq {n m L x y : ℕ}
    (hdvd : ∀ d ∈ Finset.Ioo n m, d ∣ L) (hmod : x % L = y % L) :
    divisorIooCount n m x = divisorIooCount n m y := by
  have hcongr : (Finset.Ioo n m).filter (· ∣ x) = (Finset.Ioo n m).filter (· ∣ y) := by
    refine Finset.filter_congr fun d hd ↦ ?_
    have hdL : d ∣ L := hdvd d hd
    have hx : d ∣ x ↔ d ∣ x % L := by
      conv_lhs => rw [← Nat.div_add_mod x L]
      exact Nat.dvd_add_right (dvd_mul_of_dvd_left hdL (x / L))
    have hy : d ∣ y ↔ d ∣ y % L := by
      conv_lhs => rw [← Nat.div_add_mod y L]
      exact Nat.dvd_add_right (dvd_mul_of_dvd_left hdL (y / L))
    rw [hx, hy, hmod]
  simp only [divisorIooCount_def, hcongr]

/-- The set of positive integers with exactly $r$ divisors in $(n, m)$. -/
def divisorIooSet (r n m : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ divisorIooCount n m x = r}

/-- Definitional unfolding for `divisorIooSet`. -/
lemma divisorIooSet_def (r n m : ℕ) :
    divisorIooSet r n m = {x : ℕ | 0 < x ∧ divisorIooCount n m x = r} :=
  rfl

/-- Membership characterization for `divisorIooSet`. -/
@[simp, grind =]
lemma mem_divisorIooSet_iff {r n m x : ℕ} :
    x ∈ divisorIooSet r n m ↔ 0 < x ∧ divisorIooCount n m x = r :=
  Iff.rfl

/-- The asymptotic natural density $\delta_r(n, m)$ of positive integers with exactly $r$ divisors
in $(n, m)$. -/
noncomputable def divisorIooDensity (r n m : ℕ) : ℝ :=
  setAsymptoticDensity (divisorIooSet r n m)

/-- Definitional unfolding for `divisorIooDensity`. -/
lemma divisorIooDensity_def (r n m : ℕ) :
    divisorIooDensity r n m = setAsymptoticDensity (divisorIooSet r n m) :=
  rfl

/-- Every `divisorIooSet r n m` admits `divisorIooDensity r n m` as its exact asymptotic
natural density. -/
theorem hasAsymptoticDensity_divisorIooSet (r n m : ℕ) :
    HasAsymptoticDensity (divisorIooSet r n m) (divisorIooDensity r n m) := by
  let L : ℕ := (Finset.Ioo n m).lcm id
  have hL : 0 < L := by
    refine Nat.pos_of_ne_zero ((Finset.lcm_ne_zero_iff).mpr fun d hd ↦ ?_)
    have hdIoo := (Finset.mem_Ioo.mp hd).1
    dsimp only [id]
    omega
  have hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L →
      (x ∈ divisorIooSet r n m ↔ y ∈ divisorIooSet r n m) := by
    intro x y hx hy hmod
    simp only [mem_divisorIooSet_iff]
    rw [divisorIooCount_eq_of_mod_eq (fun d hd ↦ Finset.dvd_lcm hd) hmod]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ hy, fun _ ↦ hx⟩
  have hdens := hasAsymptoticDensity_of_periodic_pos hL hper
  rwa [← hdens.setAsymptoticDensity_eq, ← divisorIooDensity_def] at hdens

/-- Evaluation of $\delta_r(n, m)$ over $\{1, \dots, L\}$ for any positive common multiple $L$
of $(n, m)$. -/
theorem divisorIooDensity_eq_card_div_of_dvd_all {n m L : ℕ} (hL : 0 < L)
    (hdvd : ∀ d ∈ Finset.Ioo n m, d ∣ L) (r : ℕ) :
    divisorIooDensity r n m =
      (((Finset.Icc 1 L).filter (fun x ↦ divisorIooCount n m x = r)).card : ℝ) / (L : ℝ) := by
  have hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L →
      (x ∈ divisorIooSet r n m ↔ y ∈ divisorIooSet r n m) := by
    intro x y hx hy hmod
    simp only [mem_divisorIooSet_iff]
    rw [divisorIooCount_eq_of_mod_eq hdvd hmod]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ hy, fun _ ↦ hx⟩
  classical
  have hcard : ((Finset.Icc 1 L).filter (· ∈ divisorIooSet r n m)).card =
      ((Finset.Icc 1 L).filter (fun x ↦ divisorIooCount n m x = r)).card := by
    refine congrArg Finset.card (Finset.filter_congr fun x hx ↦ ?_)
    have hx0 : 0 < x := (Finset.mem_Icc.mp hx).1
    simp [mem_divisorIooSet_iff, hx0]
  rw [divisorIooDensity_def, setAsymptoticDensity_of_periodic_pos_filter hL hper, hcard]

/-- Nonnegativity of `divisorIooDensity`: $0 \le \delta_r(n, m)$. -/
theorem divisorIooDensity_nonneg (r n m : ℕ) : 0 ≤ divisorIooDensity r n m :=
  setAsymptoticDensity_nonneg _

/-- Upper bound on `divisorIooDensity`: $\delta_r(n, m) \le 1$. -/
theorem divisorIooDensity_le_one (r n m : ℕ) : divisorIooDensity r n m ≤ 1 :=
  setAsymptoticDensity_le_one _

/-- When $m \le n + 1$, every positive integer has $0$ divisors in $(n, m)$, so
$\delta_0(n, m) = 1$. -/
@[simp]
theorem divisorIooDensity_zero_of_le {n m : ℕ} (hm : m ≤ n + 1) :
    divisorIooDensity 0 n m = 1 := by
  have hdvd : ∀ d ∈ Finset.Ioo n m, d ∣ 1 := fun d hd ↦ by
    exfalso
    rw [Finset.mem_Ioo] at hd
    omega
  rw [divisorIooDensity_eq_card_div_of_dvd_all (by decide : 0 < 1) hdvd 0]
  have hfilt : (Finset.Icc 1 1).filter (fun x ↦ divisorIooCount n m x = 0) = Finset.Icc 1 1 :=
    Finset.filter_true_of_mem fun x _ ↦ divisorIooCount_of_le hm x
  rw [hfilt]
  norm_num

/-- When $m \le n + 1$, no integer has $r + 1$ divisors in $(n, m)$, so
$\delta_{r+1}(n, m) = 0$. -/
@[simp]
theorem divisorIooDensity_succ_of_le (r : ℕ) {n m : ℕ} (hm : m ≤ n + 1) :
    divisorIooDensity (r + 1) n m = 0 := by
  have hdvd : ∀ d ∈ Finset.Ioo n m, d ∣ 1 := fun d hd ↦ by
    exfalso
    rw [Finset.mem_Ioo] at hd
    omega
  rw [divisorIooDensity_eq_card_div_of_dvd_all (by decide : 0 < 1) hdvd (r + 1)]
  have hfilt : (Finset.Icc 1 1).filter (fun x ↦ divisorIooCount n m x = r + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    rw [divisorIooCount_of_le hm x]
    exact Nat.zero_ne_add_one r
  rw [hfilt]
  norm_num

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ s.lcm id ↔ ∃ d ∈ s, p ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.ne_one]
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    constructor
    · intro h
      have hmul : p ∣ a * s.lcm id := dvd_trans h (Nat.lcm_dvd_mul a (s.lcm id))
      rcases hp.dvd_mul.mp hmul with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨d, hds, hdvd⟩ := ih.mp hs
        exact ⟨d, Finset.mem_insert_of_mem hds, hdvd⟩
    · rintro ⟨d, hd, hdvd⟩
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact dvd_trans hdvd (Nat.dvd_lcm_left d (s.lcm id))
      · exact dvd_trans (ih.mpr ⟨d, hds, hdvd⟩) (Nat.dvd_lcm_right a (s.lcm id))

private lemma lcm_Ioo_pos (n m : ℕ) : 0 < (Finset.Ioo n m).lcm id := by
  refine Nat.pos_of_ne_zero ((Finset.lcm_ne_zero_iff).mpr fun d hd ↦ ?_)
  have hdIoo := (Finset.mem_Ioo.mp hd).1
  dsimp only [id]
  omega

private lemma lcm_Ioo_coprime_prime {n p : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime ((Finset.Ioo n p).lcm id) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdiv
  obtain ⟨d, hd, hdvd⟩ := (prime_dvd_finset_lcm_iff hp (Finset.Ioo n p)).mp hdiv
  have hdIoo := Finset.mem_Ioo.mp hd
  exact Nat.not_dvd_of_pos_of_lt (by omega) hdIoo.2 hdvd

private lemma dvd_lcm_Ioo_mul_of_mem_succ {n p d : ℕ} (hd : d ∈ Finset.Ioo n (p + 1)) :
    d ∣ (Finset.Ioo n p).lcm id * p := by
  rw [Finset.mem_Ioo] at hd
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd.2) with hlt | rfl
  · exact dvd_mul_of_dvd_left (Finset.dvd_lcm (Finset.mem_Ioo.mpr ⟨hd.1, hlt⟩)) p
  · exact dvd_mul_left d _

/-- Prime-extension recursion for $r = 0$: for any prime $p > n$,
$\delta_0(n, p + 1) = \frac{p - 1}{p} \delta_0(n, p)$. -/
theorem divisorIooDensity_zero_prime_succ {n p : ℕ} (hp : Nat.Prime p) (hnp : n < p) :
    divisorIooDensity 0 n (p + 1) = ((p - 1 : ℝ) / (p : ℝ)) * divisorIooDensity 0 n p := by
  let L : ℕ := (Finset.Ioo n p).lcm id
  have hL : 0 < L := lcm_Ioo_pos n p
  have hcop : Nat.Coprime L p := lcm_Ioo_coprime_prime hp
  have hdvdL : ∀ d ∈ Finset.Ioo n p, d ∣ L := fun _ hd ↦ Finset.dvd_lcm hd
  have hdvdLp : ∀ d ∈ Finset.Ioo n (p + 1), d ∣ L * p := fun _ hd ↦ dvd_lcm_Ioo_mul_of_mem_succ hd
  have hper : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L →
      (divisorIooCount n p x₁ = 0 ↔ divisorIooCount n p x₂ = 0) :=
    fun x₁ x₂ hmod ↦ by rw [divisorIooCount_eq_of_mod_eq hdvdL hmod]
  have hcount : ∀ x : ℕ, divisorIooCount n (p + 1) x = 0 ↔
      divisorIooCount n p x = 0 ∧ ¬ p ∣ x := fun x ↦ by
    rw [divisorIooCount_succ_right hnp x]
    by_cases hdiv : p ∣ x <;> simp [hdiv]
  have hfilt : (Finset.Icc 1 (L * p)).filter (fun x ↦ divisorIooCount n (p + 1) x = 0) =
      (Finset.Icc 1 (L * p)).filter (fun x ↦ divisorIooCount n p x = 0 ∧ ¬ p ∣ x) :=
    Finset.filter_congr fun x _ ↦ hcount x
  rw [divisorIooDensity_eq_card_div_of_dvd_all (Nat.mul_pos hL hp.pos) hdvdLp 0,
    divisorIooDensity_eq_card_div_of_dvd_all hL hdvdL 0, hfilt,
    card_filter_Icc_mul_periodic_not_dvd hL hp.pos hcop hper]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  push_cast [hp.pos]
  field_simp

/-- Prime-extension recursion for $r + 1$: for any prime $p > n$,
$\delta_{r+1}(n, p + 1) = \frac{p - 1}{p} \delta_{r+1}(n, p) + \frac{1}{p} \delta_r(n, p)$. -/
theorem divisorIooDensity_succ_prime_succ (r : ℕ) {n p : ℕ} (hp : Nat.Prime p) (hnp : n < p) :
    divisorIooDensity (r + 1) n (p + 1) =
      ((p - 1 : ℝ) / (p : ℝ)) * divisorIooDensity (r + 1) n p +
        (1 / (p : ℝ)) * divisorIooDensity r n p := by
  let L : ℕ := (Finset.Ioo n p).lcm id
  have hL : 0 < L := lcm_Ioo_pos n p
  have hcop : Nat.Coprime L p := lcm_Ioo_coprime_prime hp
  have hdvdL : ∀ d ∈ Finset.Ioo n p, d ∣ L := fun _ hd ↦ Finset.dvd_lcm hd
  have hdvdLp : ∀ d ∈ Finset.Ioo n (p + 1), d ∣ L * p := fun _ hd ↦ dvd_lcm_Ioo_mul_of_mem_succ hd
  have hper_r1 : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L →
      (divisorIooCount n p x₁ = r + 1 ↔ divisorIooCount n p x₂ = r + 1) :=
    fun x₁ x₂ hmod ↦ by rw [divisorIooCount_eq_of_mod_eq hdvdL hmod]
  have hper_r : ∀ x₁ x₂ : ℕ, x₁ % L = x₂ % L →
      (divisorIooCount n p x₁ = r ↔ divisorIooCount n p x₂ = r) :=
    fun x₁ x₂ hmod ↦ by rw [divisorIooCount_eq_of_mod_eq hdvdL hmod]
  have hcount : ∀ x : ℕ, divisorIooCount n (p + 1) x = r + 1 ↔
      (divisorIooCount n p x = r + 1 ∧ ¬ p ∣ x) ∨ (divisorIooCount n p x = r ∧ p ∣ x) := by
    intro x
    rw [divisorIooCount_succ_right hnp x]
    by_cases hdiv : p ∣ x <;> simp [hdiv]
  let A : Finset ℕ :=
    (Finset.Icc 1 (L * p)).filter (fun x ↦ divisorIooCount n p x = r + 1 ∧ ¬ p ∣ x)
  let B : Finset ℕ := (Finset.Icc 1 (L * p)).filter (fun x ↦ divisorIooCount n p x = r ∧ p ∣ x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_filter.mp hxA).2.2 (Finset.mem_filter.mp hxB).2.2
  have hfilt : (Finset.Icc 1 (L * p)).filter (fun x ↦ divisorIooCount n (p + 1) x = r + 1) =
      A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_filter, Finset.mem_union]
    rw [hcount x]
    tauto
  rw [divisorIooDensity_eq_card_div_of_dvd_all (Nat.mul_pos hL hp.pos) hdvdLp (r + 1),
    divisorIooDensity_eq_card_div_of_dvd_all hL hdvdL (r + 1),
    divisorIooDensity_eq_card_div_of_dvd_all hL hdvdL r,
    hfilt, Finset.card_union_of_disjoint hdisj,
    card_filter_Icc_mul_periodic_not_dvd hL hp.pos hcop hper_r1,
    card_filter_Icc_mul_periodic_dvd hL hp.pos hcop hper_r]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  push_cast [hp.pos]
  field_simp

/-- Exact value $\delta_1(3, 6) = 7 / 20$. -/
theorem divisorIooDensity_one_three_six : divisorIooDensity 1 3 6 = 7 / 20 := by
  have hdvd : ∀ d ∈ Finset.Ioo 3 6, d ∣ 20 := by decide
  rw [divisorIooDensity_eq_card_div_of_dvd_all (by decide : 0 < 20) hdvd 1]
  have hcard : ((Finset.Icc 1 20).filter (fun x ↦ divisorIooCount 3 6 x = 1)).card = 7 := by
    decide
  rw [hcard]
  norm_num

/-- Exact value $\delta_1(3, 7) = 1 / 3$. -/
theorem divisorIooDensity_one_three_seven : divisorIooDensity 1 3 7 = 1 / 3 := by
  have hdvd : ∀ d ∈ Finset.Ioo 3 7, d ∣ 60 := by decide
  rw [divisorIooDensity_eq_card_div_of_dvd_all (by decide : 0 < 60) hdvd 1]
  have hcard : ((Finset.Icc 1 60).filter (fun x ↦ divisorIooCount 3 7 x = 1)).card = 20 := by
    decide
  rw [hcard]
  norm_num

/-- Exact value $\delta_0(3, 7) = 8 / 15$. -/
theorem divisorIooDensity_zero_three_seven : divisorIooDensity 0 3 7 = 8 / 15 := by
  have hdvd : ∀ d ∈ Finset.Ioo 3 7, d ∣ 60 := by decide
  rw [divisorIooDensity_eq_card_div_of_dvd_all (by decide : 0 < 60) hdvd 0]
  have hcard : ((Finset.Icc 1 60).filter (fun x ↦ divisorIooCount 3 7 x = 0)).card = 32 := by
    decide
  rw [hcard]
  norm_num

/-- Exact value $\delta_1(3, 8) = 38 / 105$. -/
theorem divisorIooDensity_one_three_eight : divisorIooDensity 1 3 8 = 38 / 105 := by
  have hp7 : Nat.Prime 7 := by decide
  rw [divisorIooDensity_succ_prime_succ 0 hp7 (by decide : 3 < 7),
    divisorIooDensity_one_three_seven, divisorIooDensity_zero_three_seven]
  norm_num

/-- Disproof of unimodality for $(\delta_1(3, m))_{m \ge 5}$ via the valley
$\delta_1(3, 7) < \min(\delta_1(3, 6), \delta_1(3, 8))$. -/
theorem not_isSeqUnimodal_divisorIooDensity_three :
    ¬ IsSeqUnimodal (fun k : ℕ ↦ divisorIooDensity 1 3 (k + 5)) := by
  refine not_isSeqUnimodal_of_valley (i := 1) (j := 2) (k := 3)
    (by decide) (by decide) ?_ ?_
  · rw [show (1 + 5 : ℕ) = 6 from rfl, show (2 + 5 : ℕ) = 7 from rfl,
      divisorIooDensity_one_three_six, divisorIooDensity_one_three_seven]
    norm_num
  · rw [show (2 + 5 : ℕ) = 7 from rfl, show (3 + 5 : ℕ) = 8 from rfl,
      divisorIooDensity_one_three_seven, divisorIooDensity_one_three_eight]
    norm_num

end DivisorIoo

end Papers.arxiv_2501_10333
