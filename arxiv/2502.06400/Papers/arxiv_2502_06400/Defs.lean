module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Wenjing Liu, "A note on
   Frobenius quotient for prime-power divisor of the exponent of finite groups",
   arXiv:2502.06400, https://arxiv.org/abs/2502.06400. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType

import PaperLib.GroupTheory.ElementOrderSum.Basic

/-!
# Prime-Power Frobenius Quotients and Spectra

This module introduces the core definitions and structural API for the prime-power Frobenius
spectrum of finite groups (`main.tex`, `arXiv:2502.06400`):

1. **Core Frobenius quotient and prime-power spectrum**:
   `frobeniusQuotient` ($f_n(G) = |\{g \in G \mid g^n = 1\}| / n$),
   `primePowerFrobeniusSpectrum` ($\mathcal{F}_{pp}(G)$ over all prime-power divisors $n$ of
   $\mathrm{exp}(G)$, including $n = 1 = p^0$), and `maxPrimePowerFrobeniusQuotient`
   ($\mathrm{mf}_{pp}(G) = \sup \mathcal{F}_{pp}(G)$), together with isomorphism invariance,
   Frobenius divisibility/positivity bounds, finiteness/boundedness/nonemptiness, universal
   upper-bound characterizations, and exact evaluation $\{1\}$ / $1$ on finite cyclic groups.
2. **Coprime cyclic direct-product preservation**:
   taking the direct product with a finite cyclic group of coprime order — or decomposing along
   coprime normal complements via `Subgroup.mulEquivProdOfNormalIsComplement` — preserves both
   `primePowerFrobeniusSpectrum` and `maxPrimePowerFrobeniusQuotient`.

## Main declarations

* `Papers.arxiv_2502_06400.frobeniusQuotient`,
  `Papers.arxiv_2502_06400.frobeniusQuotient_def`,
  `Papers.arxiv_2502_06400.frobeniusQuotient_one`,
  `Papers.arxiv_2502_06400.frobeniusQuotient_zero`,
  `Papers.arxiv_2502_06400.mulEquiv_frobeniusQuotient_eq`,
  `Papers.arxiv_2502_06400.frobeniusQuotient_mul_eq_exponentType`,
  `Papers.arxiv_2502_06400.one_le_frobeniusQuotient`.
* `Papers.arxiv_2502_06400.one_or_isPrimePow_and_dvd_exponent_iff`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_def`,
  `Papers.arxiv_2502_06400.mem_primePowerFrobeniusSpectrum_iff`,
  `Papers.arxiv_2502_06400.mulEquiv_primePowerFrobeniusSpectrum_eq`,
  `Papers.arxiv_2502_06400.one_mem_primePowerFrobeniusSpectrum`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_finite`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_bddAbove`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_nonempty`.
* `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_def`,
  `Papers.arxiv_2502_06400.mulEquiv_maxPrimePowerFrobeniusQuotient_eq`,
  `Papers.arxiv_2502_06400.frobeniusQuotient_le_maxPrimePowerFrobeniusQuotient`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_le_iff`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_le_iff'`,
  `Papers.arxiv_2502_06400.one_le_maxPrimePowerFrobeniusQuotient`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_mem`.
* `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_of_isCyclic`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_of_isCyclic`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_prod_of_coprime_isCyclic`,
  `Papers.arxiv_2502_06400.primePowerFrobeniusSpectrum_of_normal_isComplement_isCyclic`,
  `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_of_normal_isComplement_isCyclic`.

## Source correspondence

Citing `main.tex` (`arXiv:2502.06400`):

* `\label{s1}` (Introduction): `frobeniusQuotient`, `primePowerFrobeniusSpectrum`,
  `maxPrimePowerFrobeniusQuotient`, and their basic properties.
* `\label{s3}` (Section 3): cyclic reduction and coprime cyclic direct-product preservation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06400

/-! ### 1. Core Frobenius Quotient and Prime-Power Spectrum Definitions -/

section CoreDefs

/-- The Frobenius quotient $f_n(G) = |\{g \in G \mid g^n = 1\}| / n$ of a group $G$ at
$n \in \mathbb{N}$. -/
noncomputable def frobeniusQuotient (G : Type*) [Group G] (n : ℕ) : ℕ :=
  Monoid.exponentType G n / n

/-- Definitional expansion of `frobeniusQuotient`. -/
theorem frobeniusQuotient_def (G : Type*) [Group G] (n : ℕ) :
    frobeniusQuotient G n = Monoid.exponentType G n / n := by rfl

/-- At $n = 1$, the Frobenius quotient of any group $G$ equals $1$. -/
@[simp, grind =]
theorem frobeniusQuotient_one (G : Type*) [Group G] : frobeniusQuotient G 1 = 1 := by
  rw [frobeniusQuotient_def, Monoid.exponentType_one, Nat.div_one]

/-- At $n = 0$, the Frobenius quotient of any group $G$ equals $0$ by natural-number division. -/
@[simp, grind =]
theorem frobeniusQuotient_zero (G : Type*) [Group G] : frobeniusQuotient G 0 = 0 := by
  rw [frobeniusQuotient_def, Nat.div_zero]

/-- In a finite group $G$, for every divisor $n \mid |G|$, $f_n(G) \cdot n = e_G(n)$ by
Frobenius's theorem. -/
theorem frobeniusQuotient_mul_eq_exponentType {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : n ∣ Nat.card G) : frobeniusQuotient G n * n = Monoid.exponentType G n := by
  rw [frobeniusQuotient_def, Monoid.exponentType_def]
  exact Nat.div_mul_cancel (Group.dvd_natCard_powSolSet hn)

/-- In a finite group $G$, for every divisor $n \mid |G|$, $1 \le f_n(G)$. -/
theorem one_le_frobeniusQuotient {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : n ∣ Nat.card G) : 1 ≤ frobeniusQuotient G n := by
  rw [frobeniusQuotient_def, Monoid.exponentType_def]
  exact Nat.div_pos (Group.le_natCard_powSolSet hn) (Nat.pos_of_dvd_of_pos hn Nat.card_pos)

/-- Prime-power divisors of `Monoid.exponent G` (including $1 = p^0$) are precisely the numbers of
the form $p^k$ with $p$ prime dividing `Monoid.exponent G`. -/
theorem one_or_isPrimePow_and_dvd_exponent_iff {G : Type*} [Group G] (n : ℕ) :
    ((n = 1 ∨ IsPrimePow n) ∧ n ∣ Monoid.exponent G) ↔
      ∃ p k : ℕ, p.Prime ∧ n = p ^ k ∧ n ∣ Monoid.exponent G := by
  constructor
  · rintro ⟨rfl | hn, hdvd⟩
    · exact ⟨2, 0, Nat.prime_two, by simp, hdvd⟩
    · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      exact ⟨p, k, hp, rfl, hdvd⟩
  · rintro ⟨p, k, hp, rfl, hdvd⟩
    refine ⟨?_, hdvd⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inl (pow_zero p)
    · exact Or.inr ((isPrimePow_nat_iff (p ^ k)).mpr ⟨p, k, hp, hk, rfl⟩)

/-- The prime-power Frobenius spectrum $\mathcal{F}_{pp}(G)$ of a group $G$, consisting of all
Frobenius quotients $f_n(G)$ as $n$ ranges over all prime-power divisors of $\mathrm{exp}(G)$
(including $n = 1 = p^0$). -/
def primePowerFrobeniusSpectrum (G : Type*) [Group G] : Set ℕ :=
  {f : ℕ | ∃ n : ℕ, (n = 1 ∨ IsPrimePow n) ∧ n ∣ Monoid.exponent G ∧ frobeniusQuotient G n = f}

/-- Definitional expansion of `primePowerFrobeniusSpectrum`. -/
theorem primePowerFrobeniusSpectrum_def (G : Type*) [Group G] :
    primePowerFrobeniusSpectrum G =
      {f : ℕ | ∃ n : ℕ, (n = 1 ∨ IsPrimePow n) ∧ n ∣ Monoid.exponent G ∧
        frobeniusQuotient G n = f} := by rfl

/-- Membership characterization for `primePowerFrobeniusSpectrum`. -/
@[simp, grind =]
theorem mem_primePowerFrobeniusSpectrum_iff {G : Type*} [Group G] {f : ℕ} :
    f ∈ primePowerFrobeniusSpectrum G ↔
      ∃ n : ℕ, (n = 1 ∨ IsPrimePow n) ∧ n ∣ Monoid.exponent G ∧ frobeniusQuotient G n = f := by
  rfl

/-- For every group $G$, $1 \in \mathcal{F}_{pp}(G)$ (witnessed at $n = 1$). -/
theorem one_mem_primePowerFrobeniusSpectrum (G : Type*) [Group G] :
    1 ∈ primePowerFrobeniusSpectrum G :=
  ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one G⟩

/-- For every finite group $G$, `primePowerFrobeniusSpectrum G` is bounded above by $|G|$. -/
theorem primePowerFrobeniusSpectrum_bddAbove (G : Type*) [Group G] [Finite G] :
    BddAbove (primePowerFrobeniusSpectrum G) := by
  refine ⟨Nat.card G, fun f hf ↦ ?_⟩
  obtain ⟨n, _, _, rfl⟩ := (mem_primePowerFrobeniusSpectrum_iff).mp hf
  rw [frobeniusQuotient_def, Monoid.exponentType_def]
  exact (Nat.div_le_self _ _).trans
    (Nat.card_le_card_of_injective (Subtype.val : Monoid.powSolSet n G → G) Subtype.val_injective)

/-- For every finite group $G$, `primePowerFrobeniusSpectrum G` is finite. -/
theorem primePowerFrobeniusSpectrum_finite (G : Type*) [Group G] [Finite G] :
    (primePowerFrobeniusSpectrum G).Finite :=
  (Set.finite_le_nat (Nat.card G)).subset fun _ hf ↦
    (mem_primePowerFrobeniusSpectrum_iff).mp hf |> fun ⟨_, _, _, h⟩ ↦
      h ▸ (Nat.div_le_self _ _).trans
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- For every group $G$, `primePowerFrobeniusSpectrum G` is nonempty (containing $1$). -/
theorem primePowerFrobeniusSpectrum_nonempty (G : Type*) [Group G] :
    (primePowerFrobeniusSpectrum G).Nonempty :=
  ⟨1, one_mem_primePowerFrobeniusSpectrum G⟩

/-- The maximum prime-power Frobenius quotient $\mathrm{mf}_{pp}(G) = \sup \mathcal{F}_{pp}(G)$
of a group $G$. -/
noncomputable def maxPrimePowerFrobeniusQuotient (G : Type*) [Group G] : ℕ :=
  sSup (primePowerFrobeniusSpectrum G)

/-- Definitional expansion of `maxPrimePowerFrobeniusQuotient`. -/
theorem maxPrimePowerFrobeniusQuotient_def (G : Type*) [Group G] :
    maxPrimePowerFrobeniusQuotient G = sSup (primePowerFrobeniusSpectrum G) := by rfl

end CoreDefs

section MulEquivInvariance

/-- Multiplicative group isomorphisms preserve `frobeniusQuotient`. -/
theorem mulEquiv_frobeniusQuotient_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    frobeniusQuotient G n = frobeniusQuotient H n := by
  rw [frobeniusQuotient_def, frobeniusQuotient_def, e.exponentType_eq n]

/-- Multiplicative group isomorphisms preserve `primePowerFrobeniusSpectrum`. -/
theorem mulEquiv_primePowerFrobeniusSpectrum_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    primePowerFrobeniusSpectrum G = primePowerFrobeniusSpectrum H := by
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff, Monoid.exponent_eq_of_mulEquiv e,
    mulEquiv_frobeniusQuotient_eq e]

/-- Multiplicative group isomorphisms preserve `maxPrimePowerFrobeniusQuotient`. -/
theorem mulEquiv_maxPrimePowerFrobeniusQuotient_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    maxPrimePowerFrobeniusQuotient G = maxPrimePowerFrobeniusQuotient H := by
  rw [maxPrimePowerFrobeniusQuotient_def, maxPrimePowerFrobeniusQuotient_def,
    mulEquiv_primePowerFrobeniusSpectrum_eq e]

end MulEquivInvariance

section MaxAndCyclic

variable {G : Type*} [Group G]

/-- In a finite group $G$, every prime-power Frobenius quotient is at most
`maxPrimePowerFrobeniusQuotient G`. -/
theorem frobeniusQuotient_le_maxPrimePowerFrobeniusQuotient [Finite G] {n : ℕ}
    (hn : n = 1 ∨ IsPrimePow n) (hdvd : n ∣ Monoid.exponent G) :
    frobeniusQuotient G n ≤ maxPrimePowerFrobeniusQuotient G := by
  rw [maxPrimePowerFrobeniusQuotient_def]
  exact le_csSup (primePowerFrobeniusSpectrum_bddAbove G) ⟨n, hn, hdvd, rfl⟩

/-- Upper-bound characterization of `maxPrimePowerFrobeniusQuotient G` over all prime-power
divisors of `Monoid.exponent G` (including $1$). -/
theorem maxPrimePowerFrobeniusQuotient_le_iff' [Finite G] {k : ℕ} :
    maxPrimePowerFrobeniusQuotient G ≤ k ↔
      ∀ n, (n = 1 ∨ IsPrimePow n) → n ∣ Monoid.exponent G → frobeniusQuotient G n ≤ k := by
  rw [maxPrimePowerFrobeniusQuotient_def,
    csSup_le_iff (primePowerFrobeniusSpectrum_bddAbove G) (primePowerFrobeniusSpectrum_nonempty G)]
  constructor
  · intro h n hn hdvd
    exact h (frobeniusQuotient G n) ⟨n, hn, hdvd, rfl⟩
  · rintro h f ⟨n, hn, hdvd, rfl⟩
    exact h n hn hdvd

/-- Upper-bound characterization of `maxPrimePowerFrobeniusQuotient G` separated into
$1 \le k$ and nontrivial prime-power divisors of `Monoid.exponent G`. -/
theorem maxPrimePowerFrobeniusQuotient_le_iff [Finite G] {k : ℕ} :
    maxPrimePowerFrobeniusQuotient G ≤ k ↔
      1 ≤ k ∧ ∀ n, IsPrimePow n → n ∣ Monoid.exponent G → frobeniusQuotient G n ≤ k := by
  rw [maxPrimePowerFrobeniusQuotient_le_iff']
  constructor
  · intro h
    refine ⟨?_, fun n hn hdvd ↦ h n (Or.inr hn) hdvd⟩
    simpa only [frobeniusQuotient_one] using h 1 (Or.inl rfl) (one_dvd _)
  · rintro ⟨hk1, h⟩ n (rfl | hn) hdvd
    · simpa only [frobeniusQuotient_one] using hk1
    · exact h n hn hdvd

variable (G) in
/-- Every finite group $G$ satisfies $1 \le \mathrm{mf}_{pp}(G)$. -/
theorem one_le_maxPrimePowerFrobeniusQuotient [Finite G] :
    1 ≤ maxPrimePowerFrobeniusQuotient G := by
  rw [maxPrimePowerFrobeniusQuotient_def]
  exact le_csSup (primePowerFrobeniusSpectrum_bddAbove G) (one_mem_primePowerFrobeniusSpectrum G)

variable (G) in
/-- In every finite group $G$, `maxPrimePowerFrobeniusQuotient G` is attained inside
`primePowerFrobeniusSpectrum G`. -/
theorem maxPrimePowerFrobeniusQuotient_mem [Finite G] :
    maxPrimePowerFrobeniusQuotient G ∈ primePowerFrobeniusSpectrum G := by
  rw [maxPrimePowerFrobeniusQuotient_def]
  exact Nat.sSup_mem (primePowerFrobeniusSpectrum_nonempty G)
    (primePowerFrobeniusSpectrum_bddAbove G)

variable (G) in
/-- Every finite cyclic group has prime-power Frobenius spectrum $\{1\}$. -/
theorem primePowerFrobeniusSpectrum_of_isCyclic [Finite G] [IsCyclic G] :
    primePowerFrobeniusSpectrum G = {1} := by
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, _, hdvd, rfl⟩
    rw [IsCyclic.exponent_eq_card] at hdvd
    have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hdvd Nat.card_pos
    have hcard : Monoid.exponentType G n = n := by
      rw [Monoid.exponentType_def]
      exact (Group.isCyclic_iff_forall_dvd_natCard_powSolSet.mp inferInstance) n hdvd
    rw [frobeniusQuotient_def, hcard, Nat.div_self hn_pos]
  · rintro rfl
    exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one G⟩

variable (G) in
/-- Every finite cyclic group has maximum prime-power Frobenius quotient $1$. -/
theorem maxPrimePowerFrobeniusQuotient_of_isCyclic [Finite G] [IsCyclic G] :
    maxPrimePowerFrobeniusQuotient G = 1 := by
  rw [maxPrimePowerFrobeniusQuotient_def, primePowerFrobeniusSpectrum_of_isCyclic G,
    csSup_singleton]

end MaxAndCyclic

/-! ### 2. Coprime Cyclic Direct-Product Preservation -/

section CoprimeCyclicProduct

private lemma powSolSet_prod_right_eq_one_of_coprime {C : Type*} [Group C]
    {n : ℕ} (hcop : Nat.Coprime n (Monoid.exponent C)) :
    Monoid.exponentType C n = 1 := by
  rw [Monoid.exponentType_eq_gcd_exponent C n, hcop.gcd_eq_one, Monoid.exponentType_one]

/-- Taking the direct product with a finite cyclic group $C$ of order coprime to $|H|$ preserves
the prime-power Frobenius spectrum: $\mathcal{F}_{pp}(H \times C) = \mathcal{F}_{pp}(H)$. -/
theorem primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic {H C : Type*} [Group H] [Group C]
    [Finite C] [IsCyclic C] (hcop : Nat.Coprime (Nat.card H) (Nat.card C)) :
    primePowerFrobeniusSpectrum (H × C) = primePowerFrobeniusSpectrum H := by
  have hcop_exp : Nat.Coprime (Monoid.exponent H) (Monoid.exponent C) :=
    (hcop.coprime_dvd_left Group.exponent_dvd_nat_card).coprime_dvd_right
      Group.exponent_dvd_nat_card
  have hexp_prod : Monoid.exponent (H × C) = Monoid.exponent H * Monoid.exponent C := by
    rw [Monoid.exponent_prod, lcm_eq_nat_lcm, hcop_exp.lcm_eq_mul]
  ext f
  simp only [mem_primePowerFrobeniusSpectrum_iff]
  constructor
  · rintro ⟨n, hn, hdvd, rfl⟩
    rw [hexp_prod] at hdvd
    rcases hn with rfl | hn
    · rw [frobeniusQuotient_one]
      exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one H⟩
    · obtain ⟨p, k, hp, hpk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      have hp_dvd : p ∣ Monoid.exponent H * Monoid.exponent C :=
        (dvd_pow_self p hpk.ne').trans hdvd
      rcases hp.dvd_mul.mp hp_dvd with hpH | hpC
      · have hp_not_C : ¬ p ∣ Monoid.exponent C := fun hC ↦
          hp.not_dvd_one (hcop_exp.gcd_eq_one ▸ Nat.dvd_gcd hpH hC)
        have hcop_nC : Nat.Coprime (p ^ k) (Monoid.exponent C) :=
          (hp.coprime_iff_not_dvd.mpr hp_not_C).pow_left k
        have hnH : p ^ k ∣ Monoid.exponent H := hcop_nC.dvd_of_dvd_mul_right hdvd
        have hC_one : Monoid.exponentType C (p ^ k) = 1 :=
          powSolSet_prod_right_eq_one_of_coprime hcop_nC
        refine ⟨p ^ k, Or.inr hn, hnH, ?_⟩
        rw [frobeniusQuotient_def, frobeniusQuotient_def, Monoid.exponentType_prod, hC_one, mul_one]
      · have hp_not_H : ¬ p ∣ Monoid.exponent H := fun hH ↦
          hp.not_dvd_one (hcop_exp.gcd_eq_one ▸ Nat.dvd_gcd hH hpC)
        have hcop_nH : Nat.Coprime (p ^ k) (Monoid.exponent H) :=
          (hp.coprime_iff_not_dvd.mpr hp_not_H).pow_left k
        have hnC : p ^ k ∣ Monoid.exponent C := hcop_nH.dvd_of_dvd_mul_left hdvd
        have hH_one : Monoid.exponentType H (p ^ k) = 1 :=
          powSolSet_prod_right_eq_one_of_coprime hcop_nH
        have hC_card : Monoid.exponentType C (p ^ k) = p ^ k := by
          rw [Monoid.exponentType_def]
          exact (Group.isCyclic_iff_forall_dvd_natCard_powSolSet.mp inferInstance) (p ^ k)
            (IsCyclic.exponent_eq_card (α := C) ▸ hnC)
        have hfq_one : frobeniusQuotient (H × C) (p ^ k) = 1 := by
          rw [frobeniusQuotient_def, Monoid.exponentType_prod, hH_one, hC_card, one_mul,
            Nat.div_self (pow_pos hp.pos k)]
        rw [hfq_one]
        exact ⟨1, Or.inl rfl, one_dvd _, frobeniusQuotient_one H⟩
  · rintro ⟨n, hn, hdvd, rfl⟩
    have hcop_nC : Nat.Coprime n (Monoid.exponent C) := hcop_exp.coprime_dvd_left hdvd
    have hC_one : Monoid.exponentType C n = 1 := powSolSet_prod_right_eq_one_of_coprime hcop_nC
    refine ⟨n, hn, hexp_prod ▸ hdvd.trans (dvd_mul_right _ _), ?_⟩
    rw [frobeniusQuotient_def, frobeniusQuotient_def, Monoid.exponentType_prod, hC_one, mul_one]

/-- Taking the direct product with a finite cyclic group $C$ of order coprime to $|H|$ preserves
the maximum prime-power Frobenius quotient: $\mathrm{mf}_{pp}(H \times C) = \mathrm{mf}_{pp}(H)$. -/
theorem maxPrimePowerFrobeniusQuotient_prod_of_coprime_isCyclic {H C : Type*} [Group H] [Group C]
    [Finite C] [IsCyclic C] (hcop : Nat.Coprime (Nat.card H) (Nat.card C)) :
    maxPrimePowerFrobeniusQuotient (H × C) = maxPrimePowerFrobeniusQuotient H := by
  rw [maxPrimePowerFrobeniusQuotient_def, maxPrimePowerFrobeniusQuotient_def,
    primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic hcop]

/-- Internal normal-complement invariance of `primePowerFrobeniusSpectrum` when the second
normal factor is cyclic of coprime cardinality. -/
theorem primePowerFrobeniusSpectrum_of_normal_isComplement_isCyclic {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B) [IsCyclic B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    primePowerFrobeniusSpectrum G = primePowerFrobeniusSpectrum A := by
  rw [← mulEquiv_primePowerFrobeniusSpectrum_eq (Subgroup.mulEquivProdOfNormalIsComplement hcompl)]
  exact primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic hcop

/-- Internal normal-complement invariance of `maxPrimePowerFrobeniusQuotient` when the second
normal factor is cyclic of coprime cardinality. -/
theorem maxPrimePowerFrobeniusQuotient_of_normal_isComplement_isCyclic {G : Type*} [Group G]
    [Finite G] {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B) [IsCyclic B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    maxPrimePowerFrobeniusQuotient G = maxPrimePowerFrobeniusQuotient A := by
  rw [maxPrimePowerFrobeniusQuotient_def, maxPrimePowerFrobeniusQuotient_def,
    primePowerFrobeniusSpectrum_of_normal_isComplement_isCyclic hcompl hcop]

end CoprimeCyclicProduct

end Papers.arxiv_2502_06400

end
