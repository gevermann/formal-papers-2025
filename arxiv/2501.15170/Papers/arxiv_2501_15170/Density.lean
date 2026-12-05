module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarosh Adenwalla, "A Question of Erdős and
   Graham on Covering Systems", arXiv:2501.15170, https://arxiv.org/abs/2501.15170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15170.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Asymptotic Density, Inclusion-Exclusion Formula, and Divisor Reciprocal Sum

Formalizes the density of a congruence set, the inclusion-exclusion and Chinese Remainder Theorem
formula for coprime-disjoint (CD) congruence sets, the reciprocal-sum lower bound for covering
systems, and the Euler-product identity for reciprocals of divisors.

## Main declarations

* `Papers.arxiv_2501_15170.lcmModuli`: least common multiple `D` of the moduli in `A`.
* `Papers.arxiv_2501_15170.coveredCount`: number `A(N)` of positive integers `≤ N` covered by `A`.
* `Papers.arxiv_2501_15170.density`: exact rational density `δ(A) = m / D` of `A`.
* `Papers.arxiv_2501_15170.cdDensityFormula`: alternating sum over pairwise coprime modulus
  subsets.
* `Papers.arxiv_2501_15170.asymptotic_density_eq`: `lim_{N → ∞} A(N) / N = δ(A)`.
* `Papers.arxiv_2501_15170.density_eq_one_iff_isCoveringSystem`: `δ(A) = 1 ↔ IsCoveringSystem A`.
* `Papers.arxiv_2501_15170.coveringSystem_sum_inv_ge_one`: `∑ 1 / d_i ≥ 1` for covering systems.
* `Papers.arxiv_2501_15170.cd_density_eq_alternating_sum`: inclusion-exclusion density formula for
  CD congruence sets.
* `Papers.arxiv_2501_15170.sum_inv_divisors_gt_one_eq_euler_prod`: Euler-product formula for
  `∑_{d ∣ n, d > 1} 1 / d`.

## Source correspondence

* Section 2 (`main.tex`, lines 77–80): asymptotic density `δ(A)` and
  characterization `δ(A) = m / D` and `δ(A) = 1 ↔ A` is a covering system.
* Lemma `good` (`main.tex`, lines 83–103, Equation `1`): alternating
  reciprocal-product formula for the density of a CD congruence set.
* Lemma `P1` (`main.tex`, lines 109–115): `∑_{i=1}^t 1 / d_i ≥ 1`
  for any covering system.
* Proposition (Folklore) (`main.tex`, lines 120–126, Equation
  `EulerProd`): Euler-product identity for `∑_{d ∣ n, d > 1} 1 / d`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15170

/-- Least common multiple of all moduli occurring in a finite congruence set `A`. -/
def lcmModuli (A : Finset (ℤ × ℕ)) : ℕ :=
  Finset.lcm A Prod.snd

theorem lcmModuli_def (A : Finset (ℤ × ℕ)) :
    lcmModuli A = Finset.lcm A Prod.snd :=
  rfl

theorem lcmModuli_pos {A : Finset (ℤ × ℕ)} (hA : IsValidCongruenceSet A) :
    0 < lcmModuli A := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [lcmModuli, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨c, hc, hc0⟩ := h0
  exact Nat.ne_of_gt (hA c hc) hc0

/-- The finset of residues `r ∈ {0, ..., D - 1}` covered by `A`. -/
def coveredResidueSet (A : Finset (ℤ × ℕ)) (D : ℕ) : Finset ℕ :=
  (Finset.range D).filter (fun r : ℕ => CoveredBy A (r : ℤ))

/-- The number `m` of residue classes modulo `D` covered by `A`. -/
def coveredModCard (A : Finset (ℤ × ℕ)) (D : ℕ) : ℕ :=
  (coveredResidueSet A D).card

/-- The counting function `A(N)` of positive integers `k ∈ {1, ..., N}` covered by `A`. -/
def coveredCount (A : Finset (ℤ × ℕ)) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun k : ℕ => CoveredBy A (k : ℤ))).card

/-- The density `δ(A) = m / D` of integers covered by `A`, where `D = lcmModuli A` and `m` is the
number of covered residue classes modulo `D`. -/
def density (A : Finset (ℤ × ℕ)) : ℚ :=
  (coveredModCard A (lcmModuli A) : ℚ) / (lcmModuli A : ℚ)

theorem density_def (A : Finset (ℤ × ℕ)) :
    density A = (coveredModCard A (lcmModuli A) : ℚ) / (lcmModuli A : ℚ) :=
  rfl

/-- The alternating sum `∑_{∅ ≠ I ⊆ M, pairwise coprime} (-1)^{|I| - 1} ∏_{d ∈ I} 1 / d` over
nonempty pairwise coprime subsets of a finite modulus set `M`. -/
def cdDensityFormula (M : Finset ℕ) : ℚ :=
  ∑ I ∈ M.powerset.filter (fun I : Finset ℕ =>
      I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂),
    (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ)

theorem cdDensityFormula_def (M : Finset ℕ) :
    cdDensityFormula M =
      ∑ I ∈ M.powerset.filter (fun I : Finset ℕ =>
          I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂),
        (-1 : ℚ) ^ (I.card - 1) * ∏ d ∈ I, (1 : ℚ) / (d : ℚ) :=
  rfl

/-- The alternating sum grouped by subset cardinality `s ∈ {1, ..., |M|}`. -/
def cdDensityFormulaBySize (M : Finset ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 M.card, (-1 : ℚ) ^ (s - 1) *
    ∑ I ∈ (M.powersetCard s).filter (fun I : Finset ℕ =>
        ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂),
      ∏ d ∈ I, (1 : ℚ) / (d : ℚ)

theorem cdDensityFormulaBySize_eq_cdDensityFormula (M : Finset ℕ) :
    cdDensityFormulaBySize M = cdDensityFormula M := by
  dsimp [cdDensityFormulaBySize, cdDensityFormula]
  have hpart :
      (M.powerset.filter (fun I : Finset ℕ =>
          I.Nonempty ∧ ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂)) =
        (Finset.Icc 1 M.card).biUnion (fun s =>
          (M.powersetCard s).filter (fun I : Finset ℕ =>
            ∀ d₁ ∈ I, ∀ d₂ ∈ I, d₁ ≠ d₂ → Nat.Coprime d₁ d₂)) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hne, hcop⟩
      refine ⟨I.card, ⟨Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr hne),
        Finset.card_le_card hsub⟩, ⟨hsub, rfl⟩, hcop⟩
    · rintro ⟨s, ⟨hs1, _⟩, ⟨hsub, rfl⟩, hcop⟩
      exact ⟨hsub, Finset.card_ne_zero.mp (Nat.ne_of_gt hs1), hcop⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2]
  · intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun I hI₁ hI₂ => hne ?_
    have hc₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₁).1).2
    have hc₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₂).1).2
    exact hc₁.symm.trans hc₂

private theorem covers_of_modEq {c : ℤ × ℕ} {x y : ℤ}
    (hxy : x ≡ y [ZMOD (c.2 : ℤ)]) (hy : Covers c y) : Covers c x :=
  ⟨hy.1, hxy.trans hy.2⟩

private theorem coveredBy_of_modEq_lcm {A : Finset (ℤ × ℕ)} {x y : ℤ}
    (hxy : x ≡ y [ZMOD (lcmModuli A : ℤ)]) (hy : CoveredBy A y) : CoveredBy A x := by
  obtain ⟨c, hcA, hcy⟩ := hy
  have hdvd : (c.2 : ℤ) ∣ (lcmModuli A : ℤ) :=
    Int.ofNat_dvd.mpr (Finset.dvd_lcm hcA)
  exact ⟨c, hcA, covers_of_modEq (hxy.of_dvd hdvd) hcy⟩

/-- Covering by `A` is periodic modulo `lcmModuli A`. -/
theorem coveredBy_add_mul_lcmModuli (A : Finset (ℤ × ℕ)) (x q : ℤ) :
    CoveredBy A (x + q * (lcmModuli A : ℤ)) ↔ CoveredBy A x := by
  have hmod : x + q * (lcmModuli A : ℤ) ≡ x [ZMOD (lcmModuli A : ℤ)] := by
    simp [Int.ModEq, Int.add_mul_emod_self_right]
  exact ⟨fun h => coveredBy_of_modEq_lcm hmod.symm h, fun h => coveredBy_of_modEq_lcm hmod h⟩

private theorem card_range_filter_modEq {D d : ℕ} (hd : 0 < d) (hdD : d ∣ D) (a : ℤ) :
    ((Finset.range D).filter (fun r : ℕ => (r : ℤ) ≡ a [ZMOD (d : ℤ)])).card = D / d := by
  have hdposZ : (0 : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr hd
  let r₀ : ℕ := (a % (d : ℤ)).toNat
  have hr₀_lt : r₀ < d := by
    have hlt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a hdposZ
    exact Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg a hdposZ.ne')]
      exact hlt)
  have hr₀_mod : (r₀ : ℤ) ≡ a [ZMOD (d : ℤ)] := by
    dsimp [r₀]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg a hdposZ.ne')]
    simp [Int.ModEq]
  have hD_eq : (D / d) * d = D := Nat.div_mul_cancel hdD
  symm
  rw [← Finset.card_range (D / d)]
  refine Finset.card_bij (fun k _ => r₀ + k * d) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hk1 : k + 1 ≤ D / d := hk
      calc
        r₀ + k * d < d + k * d := Nat.add_lt_add_right hr₀_lt _
        _ = (k + 1) * d := by ring
        _ ≤ (D / d) * d := Nat.mul_le_mul_right d hk1
        _ = D := hD_eq
    · have hmul : ((r₀ + k * d : ℕ) : ℤ) ≡ (r₀ : ℤ) [ZMOD (d : ℤ)] := by
        push_cast
        simp [Int.ModEq, Int.add_mul_emod_self_right]
      exact hmul.trans hr₀_mod
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hrD, hrmod⟩
    have hrr₀ : (r : ℤ) ≡ (r₀ : ℤ) [ZMOD (d : ℤ)] := hrmod.trans hr₀_mod.symm
    have hmod_nat : r % d = r₀ % d := Int.natCast_modEq_iff.mp hrr₀
    rw [Nat.mod_eq_of_lt hr₀_lt] at hmod_nat
    refine ⟨r / d, Finset.mem_range.mpr ?_, ?_⟩
    · apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc
        (r / d) * d ≤ r % d + (r / d) * d := Nat.le_add_left _ _
        _ = r := Nat.mod_add_div' r d
        _ < D := hrD
        _ = (D / d) * d := hD_eq.symm
    · rw [← hmod_nat, Nat.mod_add_div' r d]

private theorem card_Icc_block_covered (A : Finset (ℤ × ℕ)) {D : ℕ} (hD : D = lcmModuli A)
    (hDpos : 0 < D) (q : ℕ) :
    ((Finset.Icc (q * D + 1) ((q + 1) * D)).filter (fun k : ℕ => CoveredBy A (k : ℤ))).card =
      coveredModCard A D := by
  dsimp [coveredModCard, coveredResidueSet]
  refine Finset.card_bij (fun k _ => k % D) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt k hDpos, ?_⟩
    have hmod : ((k % D : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD (lcmModuli A : ℤ)] := by
      rw [← hD]
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq k D)
    exact coveredBy_of_modEq_lcm hmod hk.2
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hmul : (q + 1) * D = q * D + D := by ring
    have hdiv1 : (k₁ - 1) / D = q := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [hmul]; omega
    have hdiv2 : (k₂ - 1) / D = q := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [hmul]; omega
    have hmod1 : (k₁ - 1) % D = (k₂ - 1) % D := by
      have h1 : k₁ = (k₁ - 1) + 1 := by omega
      have h2 : k₂ = (k₂ - 1) + 1 := by omega
      have h3 : ((k₁ - 1) + 1) % D = ((k₂ - 1) + 1) % D := by simpa [← h1, ← h2] using heq
      have hsub : ∀ u v : ℕ, (u + 1) % D = (v + 1) % D → u % D = v % D := by
        intro u v huv
        have hmodu : u + 1 ≡ v + 1 [MOD D] := huv
        have hmodu' : ((u + 1 : ℕ) : ℤ) ≡ ((v + 1 : ℕ) : ℤ) [ZMOD (D : ℤ)] :=
          Int.natCast_modEq_iff.mpr hmodu
        have hcancel : (u : ℤ) ≡ (v : ℤ) [ZMOD (D : ℤ)] := by
          push_cast at hmodu'
          exact Int.ModEq.add_right_cancel' 1 hmodu'
        exact Int.natCast_modEq_iff.mp hcancel
      exact hsub (k₁ - 1) (k₂ - 1) h3
    have hkm1 : k₁ - 1 = k₂ - 1 := by
      calc
        k₁ - 1 = (k₁ - 1) % D + ((k₁ - 1) / D) * D := (Nat.mod_add_div' (k₁ - 1) D).symm
        _ = (k₂ - 1) % D + ((k₂ - 1) / D) * D := by rw [hmod1, hdiv1, hdiv2]
        _ = k₂ - 1 := Nat.mod_add_div' (k₂ - 1) D
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨(q + 1) * D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, ?_⟩,
        Nat.mul_mod_left (q + 1) D⟩
      · calc
          q * D + 1 ≤ q * D + D := Nat.add_le_add_left hDpos _
          _ = (q + 1) * D := by ring
      · have hmod : (((q + 1) * D : ℕ) : ℤ) ≡ (0 : ℤ) [ZMOD (lcmModuli A : ℤ)] := by
          rw [← hD]
          exact Int.natCast_modEq_iff.mpr (Nat.mul_mod_left (q + 1) D)
        exact coveredBy_of_modEq_lcm hmod hr.2
    · refine ⟨q * D + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr hr0) _
      · calc
          q * D + r ≤ q * D + D := Nat.add_le_add_left (Nat.le_of_lt hr.1) _
          _ = (q + 1) * D := by ring
      · have hmod : ((q * D + r : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (lcmModuli A : ℤ)] := by
          rw [← hD]
          push_cast
          simp [Int.ModEq]
        exact coveredBy_of_modEq_lcm hmod hr.2
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]

private theorem coveredCount_bounds {A : Finset (ℤ × ℕ)} (hA : IsValidCongruenceSet A) (N : ℕ) :
    (N / lcmModuli A) * coveredModCard A (lcmModuli A) ≤ coveredCount A N ∧
      coveredCount A N ≤ (N / lcmModuli A) * coveredModCard A (lcmModuli A) + lcmModuli A := by
  let D := lcmModuli A
  have hDpos : 0 < D := lcmModuli_pos hA
  let Q := N / D
  have hQD_le : Q * D ≤ N := Nat.div_mul_le_self N D
  have hdecomp :
      Finset.Icc 1 (Q * D) =
        (Finset.range Q).biUnion (fun q => Finset.Icc (q * D + 1) ((q + 1) * D)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hkQD⟩
      refine ⟨(k - 1) / D, ?_, ?_, ?_⟩
      · apply Nat.lt_of_mul_lt_mul_right (a := D)
        calc
          ((k - 1) / D) * D ≤ k - 1 := Nat.div_mul_le_self (k - 1) D
          _ < k := Nat.sub_lt (Nat.pos_of_ne_zero (Nat.ne_of_gt hk1)) Nat.one_pos
          _ ≤ Q * D := hkQD
      · have hle := Nat.div_mul_le_self (k - 1) D
        omega
      · have hlt : k - 1 < ((k - 1) / D + 1) * D := by
          rw [mul_comm]
          exact Nat.lt_mul_div_succ (k - 1) hDpos
        omega
    · rintro ⟨q, hqQ, hk1, hk2⟩
      refine ⟨by omega, ?_⟩
      calc
        k ≤ (q + 1) * D := hk2
        _ ≤ Q * D := Nat.mul_le_mul_right D hqQ
  have hblocks :
      coveredCount A (Q * D) = Q * coveredModCard A D := by
    dsimp [coveredCount]
    rw [hdecomp, Finset.filter_biUnion, Finset.card_biUnion]
    · simp only [card_Icc_block_covered A (rfl : D = lcmModuli A) hDpos, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
    · intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => hne ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have h1 : q₁ * D < k ∧ k ≤ (q₁ + 1) * D := ⟨by omega, hk₁.1.2⟩
      have h2 : q₂ * D < k ∧ k ≤ (q₂ + 1) * D := ⟨by omega, hk₂.1.2⟩
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : (q₁ + 1) * D ≤ q₂ * D := Nat.mul_le_mul_right D hlt
        omega
      · have : (q₂ + 1) * D ≤ q₁ * D := Nat.mul_le_mul_right D hgt
        omega
  refine ⟨?_, ?_⟩
  · rw [← hblocks]
    refine Finset.card_le_card fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, le_trans hk.1.2 hQD_le⟩, hk.2⟩
  · have hsub :
        (Finset.Icc 1 N).filter (fun k : ℕ => CoveredBy A (k : ℤ)) ⊆
          (Finset.Icc 1 (Q * D)).filter (fun k : ℕ => CoveredBy A (k : ℤ)) ∪
            Finset.Icc (Q * D + 1) N := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hle : k ≤ Q * D
      · exact Or.inl ⟨⟨hk.1.1, hle⟩, hk.2⟩
      · exact Or.inr ⟨by omega, hk.1.2⟩
    have hcard_un :
        coveredCount A N ≤ coveredCount A (Q * D) + (Finset.Icc (Q * D + 1) N).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have htail : (Finset.Icc (Q * D + 1) N).card ≤ D := by
      rw [Nat.card_Icc]
      have hN_lt : N < (Q + 1) * D := by
        rw [mul_comm]
        exact Nat.lt_mul_div_succ N hDpos
      have hmul : (Q + 1) * D = Q * D + D := by ring
      omega
    rw [hblocks] at hcard_un
    exact le_trans hcard_un (Nat.add_le_add_left htail _)

/-- The natural density `lim_{N → ∞} A(N) / N` of integers covered by a valid congruence set `A`
equals `δ(A) = m / D`. -/
theorem asymptotic_density_eq {A : Finset (ℤ × ℕ)} (hA : IsValidCongruenceSet A) :
    Filter.Tendsto (fun N : ℕ => (coveredCount A N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (density A : ℝ)) := by
  let D := lcmModuli A
  let m := coveredModCard A D
  have hDpos : 0 < D := lcmModuli_pos hA
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hDne : (D : ℝ) ≠ 0 := hDposR.ne'
  have hcast : (density A : ℝ) = (m : ℝ) / (D : ℝ) := by
    dsimp [density, D, m]
    push_cast
    rfl
  rw [hcast]
  have hlow : Filter.Tendsto
      (fun N : ℕ => (((N / D) * m : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((m : ℝ) / (D : ℝ))) := by
    have hrew : ∀ᶠ N : ℕ in Filter.atTop,
        (((N / D) * m : ℕ) : ℝ) / (N : ℝ) =
          (m : ℝ) / (D : ℝ) - ((N % D : ℕ) : ℝ) * (m : ℝ) / ((D : ℝ) * (N : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : ((N / D : ℕ) : ℝ) * (D : ℝ) = (N : ℝ) - ((N % D : ℕ) : ℝ) := by
        have hnat : (N / D) * D + N % D = N := Nat.div_add_mod' N D
        have hreal : ((N / D : ℕ) : ℝ) * (D : ℝ) + ((N % D : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast hnat
        linarith
      push_cast
      field_simp [hNne, hDne]
      calc
        ((N / D : ℕ) : ℝ) * (m : ℝ) * (D : ℝ) =
            (((N / D : ℕ) : ℝ) * (D : ℝ)) * (m : ℝ) := by ring
        _ = ((N : ℝ) - ((N % D : ℕ) : ℝ)) * (m : ℝ) := by rw [hdiv]
        _ = (m : ℝ) * ((N : ℝ) - ((N % D : ℕ) : ℝ)) := by ring
    rw [Filter.tendsto_congr' hrew]
    have hrem : Filter.Tendsto
        (fun N : ℕ => ((N % D : ℕ) : ℝ) * (m : ℝ) / ((D : ℝ) * (N : ℝ)))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Filter.Tendsto (fun N : ℕ => (m : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)) ?_ ?_
      · filter_upwards with N
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmod_le : ((N % D : ℕ) : ℝ) ≤ (D : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_lt (Nat.mod_lt N hDpos))
        calc
          ((N % D : ℕ) : ℝ) * (m : ℝ) / ((D : ℝ) * (N : ℝ)) ≤
              (D : ℝ) * (m : ℝ) / ((D : ℝ) * (N : ℝ)) := by gcongr
          _ = (m : ℝ) / (N : ℝ) := by field_simp [hDne, hNpos.ne']
    simpa using tendsto_const_nhds.sub hrem
  have hhigh : Filter.Tendsto
      (fun N : ℕ => (((N / D) * m + D : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((m : ℝ) / (D : ℝ))) := by
    have hrew : ∀ᶠ N : ℕ in Filter.atTop,
        (((N / D) * m + D : ℕ) : ℝ) / (N : ℝ) =
          (((N / D) * m : ℕ) : ℝ) / (N : ℝ) + (D : ℝ) / (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hNne]
    rw [Filter.tendsto_congr' hrew]
    simpa using hlow.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (coveredCount_bounds hA N).1) hNpos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (coveredCount_bounds hA N).2) hNpos.le

/-- A valid congruence set `A` is a covering system if and only if its density `δ(A)` equals
`1`. -/
theorem density_eq_one_iff_isCoveringSystem {A : Finset (ℤ × ℕ)} (hA : IsValidCongruenceSet A) :
    density A = 1 ↔ IsCoveringSystem A := by
  let D := lcmModuli A
  have hDpos : 0 < D := lcmModuli_pos hA
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  rw [density_def, div_eq_one_iff_eq hDne, Nat.cast_inj]
  change (coveredResidueSet A D).card = D ↔ IsCoveringSystem A
  rw [coveredResidueSet]
  conv_lhs => arg 2; rw [← Finset.card_range D]
  rw [Finset.card_filter_eq_iff]
  constructor
  · intro hall
    refine ⟨hA, fun x => ?_⟩
    let r : ℕ := (x % (D : ℤ)).toNat
    have hr_lt : r < D := by
      have hlt : x % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos x (Int.ofNat_lt.mpr hDpos)
      exact Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ofNat_lt.mpr hDpos).ne')]
        exact hlt)
    have hmod : x ≡ (r : ℤ) [ZMOD (lcmModuli A : ℤ)] := by
      change x ≡ (r : ℤ) [ZMOD (D : ℤ)]
      dsimp [r]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ofNat_lt.mpr hDpos).ne')]
      simp [Int.ModEq]
    exact coveredBy_of_modEq_lcm hmod (hall r (Finset.mem_range.mpr hr_lt))
  · intro hcov r _
    exact hcov.2 (r : ℤ)

private theorem coveredResidueSet_eq_biUnion {A : Finset (ℤ × ℕ)} (hA : IsValidCongruenceSet A)
    (D : ℕ) :
    coveredResidueSet A D =
      A.biUnion (fun c =>
        (Finset.range D).filter (fun r : ℕ => (r : ℤ) ≡ c.1 [ZMOD (c.2 : ℤ)])) := by
  ext r
  rw [coveredResidueSet, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, coveredBy_def]
  constructor
  · rintro ⟨hrD, c, hcA, _, hmod⟩
    exact ⟨c, hcA, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrD, hmod⟩⟩
  · rintro ⟨c, hcA, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hrD, hmod⟩
    exact ⟨Finset.mem_range.mp hrD, c, hcA, hA c hcA, hmod⟩

/-- Union bound on density: `δ(A) ≤ ∑ c ∈ A, 1 / c.2` for any valid congruence set `A`. -/
theorem density_le_sum_inv {A : Finset (ℤ × ℕ)} (hA : IsValidCongruenceSet A) :
    density A ≤ ∑ c ∈ A, (1 : ℚ) / (c.2 : ℚ) := by
  let D := lcmModuli A
  have hDpos : 0 < D := lcmModuli_pos hA
  have hDposQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hDpos
  have hDneQ : (D : ℚ) ≠ 0 := hDposQ.ne'
  have hcard_le : coveredModCard A D ≤ ∑ c ∈ A, D / c.2 := by
    rw [coveredModCard, coveredResidueSet_eq_biUnion hA D]
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c hcA => ?_)
    exact le_of_eq (card_range_filter_modEq (hA c hcA) (Finset.dvd_lcm hcA) c.1)
  rw [density_def]
  calc
    (coveredModCard A D : ℚ) / (D : ℚ) ≤
        ((∑ c ∈ A, D / c.2 : ℕ) : ℚ) / (D : ℚ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hDposQ.le
    _ = ∑ c ∈ A, ((D / c.2 : ℕ) : ℚ) / (D : ℚ) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ = ∑ c ∈ A, (1 : ℚ) / (c.2 : ℚ) := by
      refine Finset.sum_congr rfl fun c hcA => ?_
      have hcposQ : (0 : ℚ) < (c.2 : ℚ) := Nat.cast_pos.mpr (hA c hcA)
      have hdiv : ((D / c.2 : ℕ) : ℚ) * (c.2 : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_lcm hcA)
      field_simp [hDneQ, hcposQ.ne']
      linarith

/-- For any covering system `A = {a_1 mod d_1, ..., a_t mod d_t}`, `∑_{i=1}^t 1 / d_i ≥ 1`. -/
theorem coveringSystem_sum_inv_ge_one {A : Finset (ℤ × ℕ)} (hA : IsCoveringSystem A) :
    (1 : ℚ) ≤ ∑ c ∈ A, (1 : ℚ) / (c.2 : ℚ) := by
  have h1 : density A = 1 := (density_eq_one_iff_isCoveringSystem hA.1).mpr hA
  calc
    (1 : ℚ) = density A := h1.symm
    _ ≤ ∑ c ∈ A, (1 : ℚ) / (c.2 : ℚ) := density_le_sum_inv hA.1

private theorem card_inf_congruence_subset {A : Finset (ℤ × ℕ)} (hA : IsCoprimeDisjoint A)
    {I : Finset (ℤ × ℕ)} (hIA : I ⊆ A) (hne : I.Nonempty) :
    ((I.inf' hne (fun c =>
        (Finset.range (lcmModuli A)).filter
          (fun r : ℕ => (r : ℤ) ≡ c.1 [ZMOD (c.2 : ℤ)]))).card : ℚ) /
      (lcmModuli A : ℚ) =
      if ∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ → Nat.Coprime c₁.2 c₂.2 then
        ∏ c ∈ I, (1 : ℚ) / (c.2 : ℚ)
      else 0 := by
  let D := lcmModuli A
  have hDpos : 0 < D := lcmModuli_pos hA.1
  have hDneQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  let S : ℤ × ℕ → Finset ℕ := fun c =>
    (Finset.range D).filter (fun r : ℕ => (r : ℤ) ≡ c.1 [ZMOD (c.2 : ℤ)])
  change ((I.inf' hne S).card : ℚ) / (D : ℚ) = _
  split_ifs with hcop
  · let P : ℕ := ∏ c ∈ I, c.2
    have hPpos : 0 < P := Finset.prod_pos fun c hc => hA.1 c (hIA hc)
    have hPneQ : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
    have hPdvd : P ∣ D := by
      refine Int.ofNat_dvd.mp ?_
      dsimp [P]
      rw [Nat.cast_prod]
      exact Finset.prod_dvd_of_coprime
        (fun c₁ hc₁ c₂ hc₂ hne' => show IsCoprime (c₁.2 : ℤ) (c₂.2 : ℤ) from
          (hcop c₁ hc₁ c₂ hc₂ hne').isCoprime)
        (fun c hc => Int.ofNat_dvd.mpr (Finset.dvd_lcm (hIA hc)))
    let rem : ℤ × ℕ → ℕ := fun c => (c.1 % (c.2 : ℤ)).toNat
    have hrem_mod : ∀ c ∈ I, (rem c : ℤ) ≡ c.1 [ZMOD (c.2 : ℤ)] := by
      intro c hc
      have hcposZ : (0 : ℤ) < (c.2 : ℤ) := Int.ofNat_lt.mpr (hA.1 c (hIA hc))
      dsimp [rem]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg c.1 hcposZ.ne')]
      simp [Int.ModEq]
    let crt := Nat.chineseRemainderOfFinset rem Prod.snd I
      (fun c hc => (hA.1 c (hIA hc)).ne') hcop
    have hinf_eq :
        I.inf' hne S =
          (Finset.range D).filter (fun r : ℕ => (r : ℤ) ≡ (crt.1 : ℤ) [ZMOD (P : ℤ)]) := by
      ext r
      rw [Finset.mem_inf']
      simp only [S, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hall
        obtain ⟨c₀, hc₀⟩ := hne
        refine ⟨(hall c₀ hc₀).1, Int.natCast_modEq_iff.mpr ?_⟩
        rw [Nat.modEq_iff_dvd]
        have hdvd_all : ∀ c ∈ I, (c.2 : ℤ) ∣ ((crt.1 : ℤ) - (r : ℤ)) := by
          intro c hc
          rw [← Int.modEq_iff_dvd]
          have h1 : (crt.1 : ℤ) ≡ (rem c : ℤ) [ZMOD (c.2 : ℤ)] :=
            Int.natCast_modEq_iff.mpr (crt.2 c hc)
          exact ((hall c hc).2.trans (hrem_mod c hc).symm).trans h1.symm
        dsimp [P]
        rw [Nat.cast_prod]
        exact Finset.prod_dvd_of_coprime
          (fun c₁ hc₁ c₂ hc₂ hne' => show IsCoprime (c₁.2 : ℤ) (c₂.2 : ℤ) from
            Nat.isCoprime_iff_coprime.mpr (hcop c₁ hc₁ c₂ hc₂ hne'))
          hdvd_all
      · rintro ⟨hrD, hmodP⟩ c hc
        refine ⟨hrD, ?_⟩
        have hcdvdP : (c.2 : ℤ) ∣ (P : ℤ) := Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hc)
        have h1 : (r : ℤ) ≡ (crt.1 : ℤ) [ZMOD (c.2 : ℤ)] := hmodP.of_dvd hcdvdP
        have h2 : (crt.1 : ℤ) ≡ (rem c : ℤ) [ZMOD (c.2 : ℤ)] :=
          Int.natCast_modEq_iff.mpr (crt.2 c hc)
        exact (h1.trans h2).trans (hrem_mod c hc)
    rw [hinf_eq, card_range_filter_modEq hPpos hPdvd (crt.1 : ℤ)]
    have hdivP : ((D / P : ℕ) : ℚ) * (P : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hPdvd
    calc
      ((D / P : ℕ) : ℚ) / (D : ℚ) = (1 : ℚ) / (P : ℚ) := by
        field_simp [hDneQ, hPneQ]
        linarith
      _ = ∏ c ∈ I, (1 : ℚ) / (c.2 : ℚ) := by
        dsimp [P]
        simp only [Nat.cast_prod, one_div]
        exact (Finset.prod_inv_distrib (f := fun c : ℤ × ℕ => (c.2 : ℚ))).symm
  · have hemp : I.inf' hne S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [Finset.mem_inf'] at hr
      apply hcop
      intro c₁ hc₁ c₂ hc₂ hne'
      apply hA.2 c₁ (hIA hc₁) c₂ (hIA hc₂) hne'
      have h1 := Finset.mem_filter.mp (hr c₁ hc₁)
      have h2 := Finset.mem_filter.mp (hr c₂ hc₂)
      exact ⟨(r : ℤ), ⟨hA.1 c₁ (hIA hc₁), h1.2⟩, ⟨hA.1 c₂ (hIA hc₂), h2.2⟩⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- For any coprime-disjoint (CD) congruence set `A`, `δ(A)` equals the alternating sum over
nonempty pairwise coprime subsets of `A` of `(-1)^{|I| - 1} ∏_{c ∈ I} 1 / d_c`. -/
theorem cd_density_eq_alternating_sum {A : Finset (ℤ × ℕ)} (hA : IsCoprimeDisjoint A) :
    density A =
      ∑ I ∈ A.powerset.filter (fun I : Finset (ℤ × ℕ) =>
          I.Nonempty ∧ ∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ → Nat.Coprime c₁.2 c₂.2),
        (-1 : ℚ) ^ (I.card - 1) * ∏ c ∈ I, (1 : ℚ) / (c.2 : ℚ) := by
  let D := lcmModuli A
  let S : ℤ × ℕ → Finset ℕ := fun c =>
    (Finset.range D).filter (fun r : ℕ => (r : ℤ) ≡ c.1 [ZMOD (c.2 : ℤ)])
  have hie := Finset.inclusion_exclusion_card_biUnion A S
  rw [density_def, coveredModCard, coveredResidueSet_eq_biUnion hA.1 D]
  change ((A.biUnion S).card : ℚ) / (D : ℚ) = _
  have hieQ :
      ((A.biUnion S).card : ℚ) =
        ∑ I : A.powerset.filter (·.Nonempty),
          (-1 : ℚ) ^ (I.1.card - 1) *
            ((I.1.inf' (Finset.mem_filter.mp I.2).2 S).card : ℚ) := by
    have hie' :
        (((A.biUnion S).card : ℤ) : ℚ) =
          ((∑ I : A.powerset.filter (·.Nonempty),
            (-1 : ℤ) ^ (I.1.card + 1) *
              ((I.1.inf' (Finset.mem_filter.mp I.2).2 S).card : ℤ) : ℤ) : ℚ) :=
      congrArg Int.cast hie
    simpa only [Int.cast_natCast] using hie'.trans (by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hcard1 : 1 ≤ I.1.card :=
        Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.mem_filter.mp I.2).2)
      have hexp : I.1.card + 1 = (I.1.card - 1) + 2 := by omega
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        hexp, pow_add, neg_one_sq, mul_one])
  rw [hieQ, Finset.sum_div]
  have hterm :
      ∑ I : A.powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (I.1.card - 1) *
          ((I.1.inf' (Finset.mem_filter.mp I.2).2 S).card : ℚ) / (D : ℚ) =
      ∑ I ∈ A.powerset.filter (·.Nonempty),
        if ∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ → Nat.Coprime c₁.2 c₂.2 then
          (-1 : ℚ) ^ (I.card - 1) * ∏ c ∈ I, (1 : ℚ) / (c.2 : ℚ)
        else 0 := by
    rw [← Finset.sum_attach (A.powerset.filter (·.Nonempty))]
    refine Finset.sum_congr rfl fun I _ => ?_
    obtain ⟨hIA, hne⟩ := Finset.mem_filter.mp I.2
    rw [mul_div_assoc, card_inf_congruence_subset hA (Finset.mem_powerset.mp hIA) hne]
    split_ifs <;> ring
  rw [hterm, ← Finset.sum_filter, Finset.filter_filter]

/-- When a CD congruence set `A` has distinct moduli `M = A.image Prod.snd`,
`δ(A) = cdDensityFormula M`. -/
theorem cd_distinct_density_eq_formula {A : Finset (ℤ × ℕ)}
    (hDist : IsDistinctCongruenceSet A) (hCD : IsCoprimeDisjoint A) :
    density A = cdDensityFormula (A.image Prod.snd) := by
  rw [cd_density_eq_alternating_sum hCD, cdDensityFormula]
  refine Finset.sum_bij (fun I _ => I.image Prod.snd) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    obtain ⟨hIA, hne, hcop⟩ := hI
    refine ⟨Finset.image_subset_image hIA, hne.image _, ?_⟩
    rintro d₁ hd₁ d₂ hd₂ hne'
    rcases Finset.mem_image.mp hd₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨c₂, hc₂, rfl⟩
    exact hcop c₁ hc₁ c₂ hc₂ (fun h => hne' (congrArg Prod.snd h))
  · intro I₁ hI₁ I₂ hI₂ heq
    have hI₁A : I₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₁).1
    have hI₂A : I₂ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₂).1
    ext c
    constructor
    · intro hc
      have hmem : c.2 ∈ I₂.image Prod.snd := heq ▸ Finset.mem_image_of_mem Prod.snd hc
      rcases Finset.mem_image.mp hmem with ⟨c', hc', hsnd⟩
      have heq_c : c' = c := hDist.2 (hI₂A hc') (hI₁A hc) hsnd
      exact heq_c ▸ hc'
    · intro hc
      have hmem : c.2 ∈ I₁.image Prod.snd := heq.symm ▸ Finset.mem_image_of_mem Prod.snd hc
      rcases Finset.mem_image.mp hmem with ⟨c', hc', hsnd⟩
      have heq_c : c' = c := hDist.2 (hI₁A hc') (hI₂A hc) hsnd
      exact heq_c ▸ hc'
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    obtain ⟨hJM, hneJ, hcopJ⟩ := hJ
    let I := A.filter (fun c => c.2 ∈ J)
    have hI_img : I.image Prod.snd = J := by
      ext d
      simp only [I, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨c, ⟨_, hcJ⟩, rfl⟩; exact hcJ
      · intro hdJ
        rcases Finset.mem_image.mp (hJM hdJ) with ⟨c, hcA, rfl⟩
        exact ⟨c, ⟨hcA, hdJ⟩, rfl⟩
    refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      ?_, ?_⟩, hI_img⟩
    · rcases hneJ with ⟨d, hdJ⟩
      rcases Finset.mem_image.mp (hJM hdJ) with ⟨c, hcA, rfl⟩
      exact ⟨c, Finset.mem_filter.mpr ⟨hcA, hdJ⟩⟩
    · intro c₁ hc₁ c₂ hc₂ hne_c
      have hc₁A := (Finset.mem_filter.mp hc₁).1
      have hc₂A := (Finset.mem_filter.mp hc₂).1
      have hc₁J := (Finset.mem_filter.mp hc₁).2
      have hc₂J := (Finset.mem_filter.mp hc₂).2
      exact hcopJ c₁.2 hc₁J c₂.2 hc₂J (fun hsnd => hne_c (hDist.2 hc₁A hc₂A hsnd))
  · intro I hI
    have hIA : I ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
    have hinj : Set.InjOn Prod.snd (I : Set (ℤ × ℕ)) := hDist.2.mono hIA
    rw [Finset.card_image_of_injOn hinj, Finset.prod_image hinj]

/-- Every nonzero natural number equals the product of its prime-power factors. -/
theorem prod_primeFactors_pow_factorization_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  induction n using Nat.recOnPrimePow with
  | zero => exact absurd rfl hn
  | one => simp
  | prime_pow_mul m p k hp hndvd hk ih =>
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hm0 : m ≠ 0 := fun hm => hndvd (hm ▸ dvd_zero p)
    have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
    rw [Nat.factorization_mul hpk0 hm0, Nat.primeFactors_mul hpk0 hm0,
      Finset.prod_union hcop.disjoint_primeFactors]
    have h1 : ∏ x ∈ (p ^ k).primeFactors,
        x ^ ((p ^ k).factorization + m.factorization) x = p ^ k := by
      have hk0 : k ≠ 0 := Nat.ne_of_gt hk
      rw [Nat.primeFactors_prime_pow hk0 hp, Finset.prod_singleton, Finsupp.add_apply,
        Nat.factorization_pow, Nat.Prime.factorization hp,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    have h2 : ∏ x ∈ m.primeFactors,
        x ^ ((p ^ k).factorization + m.factorization) x = m := by
      calc
        ∏ x ∈ m.primeFactors, x ^ ((p ^ k).factorization + m.factorization) x =
            ∏ x ∈ m.primeFactors, x ^ m.factorization x := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
          rw [Finsupp.add_apply, Nat.factorization_pow, Nat.Prime.factorization hp,
            Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.single_eq_of_ne hqp, zero_add]
        _ = m := ih hm0
    rw [h1, h2]

/-- Euler-product identity for reciprocals of divisors: for every nonzero `n : ℕ`,
`∑_{d ∣ n, d > 1} 1 / d = -1 + ∑_{d ∣ n} 1 / d = -1 + ∏_{p ∣ n} ∑_{j=0}^{v_p(n)} 1 / p^j`. -/
theorem sum_inv_divisors_gt_one_eq_euler_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (1 < ·), (1 : ℚ) / (d : ℚ) =
        -1 + ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) ∧
      ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) =
        ∏ p ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization p + 1), (1 : ℚ) / (p : ℚ) ^ j := by
  constructor
  · have hfilt : n.divisors.filter (1 < ·) = n.divisors.erase 1 := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdn, hn0⟩, hd1⟩
        exact ⟨Nat.ne_of_gt hd1, hdn, hn0⟩
      · rintro ⟨hd1, hdn, hn0⟩
        have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd0 => hn0 (zero_dvd_iff.mp (hd0 ▸ hdn))
        exact ⟨⟨hdn, hn0⟩, by omega⟩
    rw [hfilt, ← Finset.add_sum_erase n.divisors (fun d : ℕ => (1 : ℚ) / (d : ℚ))
      (Nat.one_mem_divisors.mpr hn)]
    norm_num
  · have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 :
        ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) =
          (1 / (n : ℚ)) * ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
      have hmul : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdn
      field_simp [hnQ, hdQ]
      linarith
    have h2 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) = ∑ d ∈ n.divisors, (d : ℚ) := by
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1' := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁)
        have h2' := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)
        rw [heq] at h1'
        exact Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr
            ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd₂), hn⟩))
          (h1'.trans h2'.symm)
      · intro d hd
        refine ⟨n / d, Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn
      · intro _ _; rfl
    have h3 :
        ∑ d ∈ n.divisors, (d : ℚ) =
          ∏ p ∈ n.primeFactors,
            ∑ k ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ k := by
      have hnat : ((∑ d ∈ n.divisors, d : ℕ) : ℚ) =
          ((∏ p ∈ n.primeFactors, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k : ℕ) : ℚ) :=
        congrArg Nat.cast (Nat.sum_divisors hn)
      simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_pow] using hnat
    have h4 :
        (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) := by
      have hfac : (n : ℚ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) :=
        congrArg Nat.cast (prod_primeFactors_pow_factorization_eq hn).symm
      simpa only [Nat.cast_prod, Nat.cast_pow] using hfac
    rw [h1, h2, h3, h4, one_div_mul_eq_div, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [Finset.sum_div, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n.factorization p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : n.factorization p + 1 - 1 - j = n.factorization p - j := by omega
    rw [hexp, pow_sub₀ _ hpQ hj_le, mul_div_cancel_left₀ _ (pow_ne_zero _ hpQ), one_div]

end Papers.arxiv_2501_15170
