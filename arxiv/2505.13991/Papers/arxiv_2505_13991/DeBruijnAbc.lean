module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Duker Lichtman, "The $abc$ conjecture
   is true almost always", arXiv:2505.13991, https://arxiv.org/abs/2505.13991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.AbcExceptional
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2505_13991.DivisorRadical

/-!
# Exceptional $abc$ Bounds and Source Discrepancy Witnesses

This module establishes the equivalent exceptional-set formulations of the $abc$ conjecture,
de Bruijn's elementary $O_\varepsilon(N^{2/3})$ bound on $\mathcal{E}_\varepsilon(N)$ deduced
from the divisor and fixed-radical estimates, the conditional Browning--Lichtman--Teräväinen
power-saving bound $O_\varepsilon(N^{33/50})$ under `Nat.BrowningLichtmanTeravainenHypothesis`,
the concrete non-vacuity witness $(1, 8, 9)$, and compiling counterexamples for the two
arithmetic discrepancies in `main.tex`, all under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_13991.intro_abc_equiv`: pairwise equivalences between
  `TauCeti.AbcConjecture`, the strict lower bound $K_\varepsilon c^{1-\varepsilon} <
  \mathrm{rad}(abc)$, finiteness of exceptional triples, and uniform boundedness of
  `Nat.abcExceptionalSet ε N`
- `Papers.arxiv_2505_13991.thm_deBr_sharp`, `Papers.arxiv_2505_13991.thm_deBr`,
  `Papers.arxiv_2505_13991.thm_deBr_isBigO`: elementary de Bruijn bounds on
  $|\mathcal{E}_\varepsilon(N)|$
- `Papers.arxiv_2505_13991.thm_power`, `Papers.arxiv_2505_13991.thm_power_isBigO`,
  `Papers.arxiv_2505_13991.thm_power_isLittleO_two_thirds`: conditional
  Browning--Lichtman--Teräväinen $O_\varepsilon(N^{33/50})$ power-saving bounds assuming
  `Nat.BrowningLichtmanTeravainenHypothesis`
- `Papers.arxiv_2505_13991.one_eight_nine_mem_exceptionalSet`: concrete non-vacuity witness
  $(1, 8, 9) \in \mathcal{E}_{1/10}(9)$
- `Papers.arxiv_2505_13991.errata_line127_coprime_triples_upper_bound`,
  `Papers.arxiv_2505_13991.errata_line261_counterexample`: discrepancy witnesses

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.13991`, Sections 1 and 3):
- `\label{eq:abc}` and exceptional-set equivalence (line 137): `intro_abc_equiv`
- `\label{thm:deBr}` and Section 3 proof: `thm_deBr_sharp`, `thm_deBr`, `thm_deBr_isBigO`
- `\label{thm:power}`: `thm_power`, `thm_power_isBigO`, `thm_power_isLittleO_two_thirds`
- Line 127 coprime triple density note: `errata_line127_coprime_triples_upper_bound`
- Lines 261/266/271/273 pairwise radical exponent witness: `errata_line261_counterexample`

## Formalization Notes

Two arithmetic slips in `main.tex` are documented in
`README.md#formalization-notes` and witnessed by `errata_line127_coprime_triples_upper_bound`
and `errata_line261_counterexample`.
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2505_13991

/-! ### Equivalent Formulations of the $abc$ Conjecture -/

/-- Equivalence between the Masser--Oesterlé $abc$ conjecture (`TauCeti.AbcConjecture`), the strict
lower radical bound $\mathrm{rad}(abc) > K_\varepsilon c^{1-\varepsilon}$, finiteness of
exceptional coprime solutions to $a + b = c$ with $\mathrm{rad}(abc) < c^{1-\varepsilon}$, and
uniform boundedness $|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(1)$. -/
theorem intro_abc_equiv :
    (TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
          K * (c : ℝ) ^ (1 - ε) < ((radical (a * b * c) : ℕ) : ℝ)) ∧
    (TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
          ((radical (a * b * c) : ℕ) : ℝ) < (c : ℝ) ^ (1 - ε)}.Finite) ∧
    (TauCeti.AbcConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ((Nat.abcExceptionalSet ε N).card : ℝ) ≤ C) :=
  ⟨Nat.abcConjecture_iff_lt_radical_rpow,
    Nat.abcConjecture_iff_finite_abcExceptional,
    Nat.abcConjecture_iff_bdd_card_abcExceptionalSet⟩

/-! ### Elementary de Bruijn Estimate -/

/-- Sharp-exponent elementary de Bruijn bound: for every $\varepsilon > 0$ and $\delta > 0$, there
exists $C_{\varepsilon,\delta} > 0$ such that
$|\mathcal{E}_\varepsilon(N)| \le C_{\varepsilon,\delta} N^{2/3 - 2\varepsilon/3 + \delta}$
for all $N \in \mathbb{N}$. -/
theorem thm_deBr_sharp {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((Nat.abcExceptionalSet ε N).card : ℝ) ≤
        C * (N : ℝ) ^ ((2 / 3 : ℝ) - (2 / 3 : ℝ) * ε + δ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
    rw [Nat.abcExceptionalSet_eq_empty_of_one_le hε1 N, Finset.card_empty, Nat.cast_zero, one_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · let lam : ℝ := (2 / 3 : ℝ) - (2 / 3 : ℝ) * ε
    let η : ℝ := δ / 4
    have hη : 0 < η := by positivity
    obtain ⟨Cdiv, hCdiv_pos, hCdiv⟩ := lem_div_rpow hη
    obtain ⟨Crad, hCrad_pos, hCrad⟩ := lem_radical_rpow hη
    refine ⟨3 * Cdiv * Crad, by positivity, fun N ↦ ?_⟩
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.abcExceptionalSet_zero, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpair_bound : ∀ t ∈ Nat.abcExceptionalSet ε N,
        ((radical (t.1 * t.2.1) : ℕ) : ℝ) ≤ (N : ℝ) ^ lam ∨
        ((radical (t.1 * t.2.2) : ℕ) : ℝ) ≤ (N : ℝ) ^ lam ∨
        ((radical (t.2.1 * t.2.2) : ℕ) : ℝ) ≤ (N : ℝ) ^ lam := by
      rintro ⟨a, b, c⟩ ht
      rw [Nat.mem_abcExceptionalSet] at ht
      dsimp only at ht ⊢
      rcases ht with ⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, hcN⟩, hcop, hsum, hrad⟩
      have hcop_ac : a.Coprime c := by
        rw [← hsum]
        exact Nat.coprime_self_add_right.mpr hcop
      have hcop_bc : b.Coprime c := by
        rw [← hsum]
        exact Nat.coprime_add_self_right.mpr hcop.symm
      have hrad_ab : radical (a * b) = radical a * radical b :=
        UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop)
      have hrad_ac : radical (a * c) = radical a * radical c :=
        UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop_ac)
      have hrad_bc : radical (b * c) = radical b * radical c :=
        UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop_bc)
      have hrad_abc : radical (a * b * c) = radical a * radical b * radical c := by
        rw [UniqueFactorizationMonoid.radical_mul
          (Nat.coprime_iff_isRelPrime.mp (hcop_ac.mul_left hcop_bc)), hrad_ab]
      have hprod_eq : ((radical (a * b) : ℕ) : ℝ) * ((radical (a * c) : ℕ) : ℝ) *
          ((radical (b * c) : ℕ) : ℝ) = ((radical (a * b * c) : ℕ) : ℝ) ^ 2 := by
        rw [hrad_ab, hrad_ac, hrad_bc, hrad_abc]
        push_cast
        ring
      have hlt_c : ((radical (a * b * c) : ℕ) : ℝ) ^ 2 < ((c : ℝ) ^ (1 - ε)) ^ 2 :=
        pow_lt_pow_left₀ hrad (Nat.cast_nonneg _) (by decide)
      have hc_le : ((c : ℝ) ^ (1 - ε)) ^ 2 ≤ ((N : ℝ) ^ (1 - ε)) ^ 2 := by
        have hcr : (c : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg c) (by exact_mod_cast hcN) (by linarith)
        exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg c) _) hcr 2
      have hpow_eq : ((N : ℝ) ^ (1 - ε)) ^ 2 = ((N : ℝ) ^ lam) ^ 3 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - ε)), ← Real.rpow_mul hN_pos.le,
          ← Real.rpow_natCast ((N : ℝ) ^ lam), ← Real.rpow_mul hN_pos.le]
        congr 1
        dsimp [lam]
        ring
      have hprod_lt : ((radical (a * b) : ℕ) : ℝ) * ((radical (a * c) : ℕ) : ℝ) *
          ((radical (b * c) : ℕ) : ℝ) < ((N : ℝ) ^ lam) ^ 3 := by
        linarith [hprod_eq, hlt_c, hc_le, hpow_eq]
      by_contra! hnot
      rcases hnot with ⟨h1, h2, h3⟩
      have hnl : 0 ≤ (N : ℝ) ^ lam := Real.rpow_nonneg hN_pos.le lam
      have h12 : ((N : ℝ) ^ lam) ^ 2 <
          ((radical (a * b) : ℕ) : ℝ) * ((radical (a * c) : ℕ) : ℝ) := by
        nlinarith
      have hpow_ge : ((N : ℝ) ^ lam) ^ 3 <
          ((radical (a * b) : ℕ) : ℝ) * ((radical (a * c) : ℕ) : ℝ) *
            ((radical (b * c) : ℕ) : ℝ) := by
        calc
          ((N : ℝ) ^ lam) ^ 3 = ((N : ℝ) ^ lam) ^ 2 * (N : ℝ) ^ lam := by ring
          _ < (((radical (a * b) : ℕ) : ℝ) * ((radical (a * c) : ℕ) : ℝ)) *
              ((radical (b * c) : ℕ) : ℝ) := mul_lt_mul' h12.le h3 hnl (by positivity)
          _ = _ := by ring
      linarith
    let R : ℕ := ⌊(N : ℝ) ^ lam⌋₊
    let fib (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun t ↦ t.1 + t.2.1 = t.2.2 ∧
          (t.1 * t.2.1 = n ∨ t.1 * t.2.2 = n ∨ t.2.1 * t.2.2 = n))
    have hcover : Nat.abcExceptionalSet ε N ⊆
        ((Finset.Icc 1 R).biUnion (fun r ↦ Nat.fixedRadicalIcc r (N * N))).biUnion fib := by
      intro ⟨a, b, c⟩ ht
      have ht' := (Nat.mem_abcExceptionalSet).mp ht
      dsimp only at ht'
      rcases ht' with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩, ⟨hc1, hcN⟩, _, hsum, _⟩
      have hfib_mem (n : ℕ) (hn : a * b = n ∨ a * c = n ∨ b * c = n) :
          (a, b, c) ∈ fib n := by
        simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩, ⟨hc1, hcN⟩⟩, hsum, hn⟩
      rw [Finset.mem_biUnion]
      rcases hpair_bound (a, b, c) ht with hrad | hrad | hrad
      · refine ⟨a * b, Finset.mem_biUnion.mpr ⟨radical (a * b), Finset.mem_Icc.mpr
          ⟨Nat.radical_pos _, (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le lam)).mpr
            (by exact_mod_cast hrad)⟩,
          Nat.mem_fixedRadicalIcc.mpr ⟨⟨Nat.mul_pos ha1 hb1, Nat.mul_le_mul haN hbN⟩, rfl⟩⟩,
          hfib_mem (a * b) (Or.inl rfl)⟩
      · refine ⟨a * c, Finset.mem_biUnion.mpr ⟨radical (a * c), Finset.mem_Icc.mpr
          ⟨Nat.radical_pos _, (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le lam)).mpr
            (by exact_mod_cast hrad)⟩,
          Nat.mem_fixedRadicalIcc.mpr ⟨⟨Nat.mul_pos ha1 hc1, Nat.mul_le_mul haN hcN⟩, rfl⟩⟩,
          hfib_mem (a * c) (Or.inr (Or.inl rfl))⟩
      · refine ⟨b * c, Finset.mem_biUnion.mpr ⟨radical (b * c), Finset.mem_Icc.mpr
          ⟨Nat.radical_pos _, (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le lam)).mpr
            (by exact_mod_cast hrad)⟩,
          Nat.mem_fixedRadicalIcc.mpr ⟨⟨Nat.mul_pos hb1 hc1, Nat.mul_le_mul hbN hcN⟩, rfl⟩⟩,
          hfib_mem (b * c) (Or.inr (Or.inr rfl))⟩
    have hfib_card : ∀ n ∈ Finset.Icc 1 (N * N), (fib n).card ≤ 3 * n.divisors.card := by
      intro n hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      let g₁ : ℕ → ℕ × ℕ × ℕ := fun x ↦ (x, n / x, x + n / x)
      let g₂ : ℕ → ℕ × ℕ × ℕ := fun x ↦ (x, n / x - x, n / x)
      let g₃ : ℕ → ℕ × ℕ × ℕ := fun y ↦ (n / y - y, y, n / y)
      have hfib_sub :
          fib n ⊆ n.divisors.image g₁ ∪ n.divisors.image g₂ ∪ n.divisors.image g₃ := by
        intro ⟨a, b, c⟩ ht
        simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        rcases ht with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, _⟩⟩, hsum, hab | hac | hbc⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨a, ?_, ?_⟩))
          · exact Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, hn_pos.ne'⟩
          · dsimp [g₁]; rw [← hab, Nat.mul_div_cancel_left b ha1, hsum]
        · refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, ?_, ?_⟩))
          · exact Nat.mem_divisors.mpr ⟨⟨c, hac.symm⟩, hn_pos.ne'⟩
          · dsimp [g₂]; rw [← hac, Nat.mul_div_cancel_left c ha1, ← hsum, Nat.add_sub_cancel_left]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, ?_, ?_⟩)
          · exact Nat.mem_divisors.mpr ⟨⟨c, hbc.symm⟩, hn_pos.ne'⟩
          · dsimp [g₃]; rw [← hbc, Nat.mul_div_cancel_left c hb1, ← hsum, Nat.add_sub_cancel]
      calc
        (fib n).card ≤ (n.divisors.image g₁ ∪ n.divisors.image g₂ ∪ n.divisors.image g₃).card :=
          Finset.card_le_card hfib_sub
        _ ≤ (n.divisors.image g₁).card + (n.divisors.image g₂).card +
              (n.divisors.image g₃).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ n.divisors.card + n.divisors.card + n.divisors.card :=
          Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            Finset.card_image_le
        _ = 3 * n.divisors.card := by ring
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 R : Set ℕ)
        (fun r ↦ Nat.fixedRadicalIcc r (N * N)) := by
      intro r₁ _ r₂ _ hr12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rw [Nat.mem_fixedRadicalIcc] at hn₁ hn₂
      exact hr12 (hn₁.2.symm.trans hn₂.2)
    have hcard1 : ((Nat.abcExceptionalSet ε N).card : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 R,
          ∑ n ∈ Nat.fixedRadicalIcc r (N * N), (3 * (n.divisors.card : ℝ)) := by
      have hnat : (Nat.abcExceptionalSet ε N).card ≤
          ∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Nat.fixedRadicalIcc r (N * N), 3 * n.divisors.card := by
        calc
          (Nat.abcExceptionalSet ε N).card
            ≤ (((Finset.Icc 1 R).biUnion
                (fun r ↦ Nat.fixedRadicalIcc r (N * N))).biUnion fib).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ n ∈ (Finset.Icc 1 R).biUnion
                (fun r ↦ Nat.fixedRadicalIcc r (N * N)), (fib n).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ n ∈ (Finset.Icc 1 R).biUnion (fun r ↦ Nat.fixedRadicalIcc r (N * N)),
                3 * n.divisors.card := by
              refine Finset.sum_le_sum fun n hn ↦ hfib_card n ?_
              rcases Finset.mem_biUnion.mp hn with ⟨r, _, hnr⟩
              exact Finset.mem_Icc.mpr (Nat.mem_fixedRadicalIcc.mp hnr).1
          _ = ∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Nat.fixedRadicalIcc r (N * N), 3 * n.divisors.card :=
              Finset.sum_biUnion hdisj
      exact_mod_cast hnat
    have hN2_rpow : ((N * N : ℕ) : ℝ) ^ η = (N : ℝ) ^ (2 * η) := by
      have hsq : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ (2 : ℕ) := by push_cast; ring
      rw [hsq, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat, mul_comm]
    have hdiv_bound : ∀ r : ℕ, ∀ n ∈ Nat.fixedRadicalIcc r (N * N),
        (3 : ℝ) * (n.divisors.card : ℝ) ≤ 3 * Cdiv * (N : ℝ) ^ (2 * η) := by
      intro r n hn
      rw [Nat.mem_fixedRadicalIcc] at hn
      have htau := hCdiv n hn.1.1
      have hn_le : (n : ℝ) ^ η ≤ ((N * N : ℕ) : ℝ) ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn.1.2) hη.le
      rw [hN2_rpow] at hn_le
      nlinarith [htau, hn_le]
    have hR_le : (R : ℝ) ≤ (N : ℝ) ^ lam := Nat.floor_le (Real.rpow_nonneg hN_pos.le lam)
    have hterm_nn : 0 ≤ 3 * Cdiv * (N : ℝ) ^ (2 * η) := by positivity
    calc
      ((Nat.abcExceptionalSet ε N).card : ℝ)
        ≤ ∑ r ∈ Finset.Icc 1 R,
            ∑ n ∈ Nat.fixedRadicalIcc r (N * N), (3 * (n.divisors.card : ℝ)) := hcard1
      _ ≤ ∑ r ∈ Finset.Icc 1 R,
            ∑ _n ∈ Nat.fixedRadicalIcc r (N * N), (3 * Cdiv * (N : ℝ) ^ (2 * η)) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun n hn ↦ hdiv_bound r n hn
      _ = ∑ r ∈ Finset.Icc 1 R,
            ((Nat.fixedRadicalIcc r (N * N)).card : ℝ) * (3 * Cdiv * (N : ℝ) ^ (2 * η)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _r ∈ Finset.Icc 1 R,
            (Crad * (N : ℝ) ^ (2 * η)) * (3 * Cdiv * (N : ℝ) ^ (2 * η)) := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ hterm_nn
          simpa only [hN2_rpow] using hCrad r (N * N)
      _ = (R : ℝ) * (3 * Cdiv * Crad * ((N : ℝ) ^ (2 * η) * (N : ℝ) ^ (2 * η))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ (N : ℝ) ^ lam * (3 * Cdiv * Crad * (N : ℝ) ^ δ) := by
          have h4η : (N : ℝ) ^ (2 * η) * (N : ℝ) ^ (2 * η) = (N : ℝ) ^ δ := by
            rw [← Real.rpow_add hN_pos]
            congr 1
            dsimp [η]
            ring
          rw [h4η]
          exact mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = 3 * Cdiv * Crad * ((N : ℝ) ^ lam * (N : ℝ) ^ δ) := by ring
      _ = 3 * Cdiv * Crad * (N : ℝ) ^ (lam + δ) := by rw [Real.rpow_add hN_pos]

/-- Elementary de Bruijn bound: for every $\varepsilon > 0$, there exists $C_\varepsilon > 0$
such that $|\mathcal{E}_\varepsilon(N)| \le C_\varepsilon N^{2/3}$ for all $N \in \mathbb{N}$. -/
theorem thm_deBr {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, ((Nat.abcExceptionalSet ε N).card : ℝ) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_deBr_sharp hε (by positivity : (0 : ℝ) < (2 / 3 : ℝ) * ε)
  refine ⟨C, hC_pos, fun N ↦ ?_⟩
  simpa only [sub_add_cancel] using hC N

/-- Asymptotic Big-$O$ form of the elementary de Bruijn bound:
$|\mathcal{E}_\varepsilon(N)| = O_\varepsilon(N^{2/3})$. -/
theorem thm_deBr_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ ((Nat.abcExceptionalSet ε N).card : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, _, hC⟩ := thm_deBr hε
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun N ↦ ?_⟩
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hC N

/-! ### Browning--Lichtman--Teräväinen Power-Saving Estimate -/

/-- Conditional Browning--Lichtman--Teräväinen power-saving bound: assuming
`Nat.BrowningLichtmanTeravainenHypothesis`, for every $\varepsilon > 0$ there exists
$C_\varepsilon > 0$ such that
$|\mathcal{E}_\varepsilon(N)| \le C_\varepsilon N^{33/50}$ for all $N \in \mathbb{N}$. -/
theorem thm_power (h : Nat.BrowningLichtmanTeravainenHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((Nat.abcExceptionalSet ε N).card : ℝ) ≤ C * (N : ℝ) ^ (33 / 50 : ℝ) :=
  Nat.browningLichtmanTeravainenHypothesis_iff.mp h hε

/-- Conditional asymptotic Big-$O$ form of the Browning--Lichtman--Teräväinen power-saving bound:
assuming `Nat.BrowningLichtmanTeravainenHypothesis`,
$|\mathcal{E}_\varepsilon(N)| = O_\varepsilon(N^{33/50})$. -/
theorem thm_power_isBigO (h : Nat.BrowningLichtmanTeravainenHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ ((Nat.abcExceptionalSet ε N).card : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (33 / 50 : ℝ) :=
  Nat.card_abcExceptionalSet_isBigO_of_blt h hε

/-- Conditional strict improvement over the $N^{2/3}$ exponent: assuming
`Nat.BrowningLichtmanTeravainenHypothesis`,
$|\mathcal{E}_\varepsilon(N)| = o_\varepsilon(N^{2/3})$. -/
theorem thm_power_isLittleO_two_thirds
    (h : Nat.BrowningLichtmanTeravainenHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ ((Nat.abcExceptionalSet ε N).card : ℝ)) =o[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (2 / 3 : ℝ) :=
  Nat.card_abcExceptionalSet_isLittleO_two_thirds_of_blt h hε

/-! ### Intended-Domain Witness and Compiled-Source Discrepancy Proofs -/

/-- Concrete intended-domain witness: $(1, 8, 9) \in \mathcal{E}_{1/10}(9)$, demonstrating
non-vacuity of `Nat.abcExceptionalSet` and connecting directly to
`Nat.one_eight_nine_mem_abcExceptionalSet`. -/
theorem one_eight_nine_mem_exceptionalSet :
    (1, 8, 9) ∈ Nat.abcExceptionalSet (1 / 10 : ℝ) 9 :=
  Nat.one_eight_nine_mem_abcExceptionalSet

/-- Discrepancy witness for the coprime triple density count in $\{1, \dots, N\}^3$: the number
of coprime triples $(a, b, c) \in \{1, \dots, N\}^3$ with $a + b = c$ is at most $N(N - 1)/2$
(hence strictly less than $\frac{1}{2} N^2$ for $N \ge 1$), whereas
$\frac{6}{\pi^2} - \frac{1}{2} > \frac{1}{10}$. Thus the asymptotic count is at most
$\frac{1}{2} N^2$ (in fact $\sim \frac{3}{\pi^2} N^2$), not $\frac{6}{\pi^2} N^2$. -/
theorem errata_line127_coprime_triples_upper_bound :
    (∀ N : ℕ,
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2)).card : ℝ) ≤
        ((N * (N - 1) / 2 : ℕ) : ℝ)) ∧
    (∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2)).card : ℝ) <
        (1 / 2 : ℝ) * (N : ℝ) ^ 2) ∧
    (1 / 10 : ℝ) < 6 / Real.pi ^ 2 - 1 / 2 := by
  have hsum_Icc : ∀ M : ℕ, ∑ a ∈ Finset.Icc 1 M, (M - a) = M * (M - 1) / 2 := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hcongr : ∑ a ∈ Finset.Icc 1 n, (n + 1 - a) =
          ∑ a ∈ Finset.Icc 1 n, ((n - a) + 1) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have han := (Finset.mem_Icc.mp ha).2
        omega
      rw [Nat.sub_self, zero_add, hcongr, Finset.sum_add_distrib, ih, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        have hdiv : 2 ∣ (m + 1) * m := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + k + 1) * k, by ring⟩
          · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        rw [show (m + 1) * m / 2 + (m + 1) = (m + 1) * m / 2 + 2 * (m + 1) / 2 by
          rw [Nat.mul_div_right _ (by decide)], ← Nat.add_div_of_dvd_right hdiv]
        congr 1
        ring
  have hcard : ∀ N : ℕ,
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2)).card ≤ N * (N - 1) / 2 := by
    intro N
    let S : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N)
    let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦ (p.1, p.2, p.1 + p.2)
    have hf_inj : Function.Injective f := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2) ⊆ S.image f := by
      rintro ⟨a, b, c⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩, ⟨_, hcN⟩⟩, _, hsum⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩,
          by omega⟩, by simp [f, hsum]⟩
    have hS_sub : S ⊆ (Finset.Icc 1 N).biUnion (fun a ↦ (Finset.Icc 1 (N - a)).image (a, ·)) := by
      rintro ⟨a, b⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_Icc.mpr hp.1.1,
        Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨hp.1.2.1, by omega⟩, rfl⟩⟩
    calc
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2)).card
        ≤ (S.image f).card := Finset.card_le_card hsub
      _ = S.card := Finset.card_image_of_injective S hf_inj
      _ ≤ ((Finset.Icc 1 N).biUnion (fun a ↦ (Finset.Icc 1 (N - a)).image (a, ·))).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 (N - a)).image (a, ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 N, (Finset.Icc 1 (N - a)).card :=
          Finset.sum_le_sum fun a _ ↦ Finset.card_image_le
      _ = ∑ a ∈ Finset.Icc 1 N, (N - a) := by simp [Nat.card_Icc]
      _ = N * (N - 1) / 2 := hsum_Icc N
  refine ⟨fun N ↦ by exact_mod_cast hcard N, fun N hN ↦ ?_, ?_⟩
  · have hnat_r :
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
            (fun t ↦ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2)).card : ℝ) ≤
          ((N * (N - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hcard N
    have h1 : ((N * (N - 1) / 2 : ℕ) : ℝ) ≤ (N * ((N : ℝ) - 1)) / 2 := by
      have hd : ((N * (N - 1) / 2 : ℕ) : ℝ) ≤ ((N * (N - 1) : ℕ) : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self (N * (N - 1)) 2
      have hsub : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
      linarith
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2 : (N : ℝ) * ((N : ℝ) - 1) / 2 < (1 / 2 : ℝ) * (N : ℝ) ^ 2 := by nlinarith
    exact hnat_r.trans_lt (h1.trans_lt h2)
  · have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq_lt : Real.pi ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ hpi_lt hpi_pos.le (by decide)
    have hsq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    rw [lt_sub_iff_add_lt, show (1 / 10 : ℝ) + 1 / 2 = 3 / 5 by norm_num,
      lt_div_iff₀ hsq_pos]
    nlinarith

/-- Discrepancy witness for the pairwise radical exponent: for $(a, b, c) = (3, 125, 128)$ and
$\varepsilon = 14 / 47 > 0$, the triple lies in `Nat.abcExceptionalSet (14 / 47) 128`, yet every
pairwise product radical satisfies $\mathrm{rad}(xy) > c^{2/3 - \varepsilon}$. This refutes
$\mathrm{rad}(xy) \le c^{2/3 - \varepsilon}$ in general; the valid bound is
$\mathrm{rad}(xy) \le c^{2/3 - (2/3)\varepsilon}$ (since
$\mathrm{rad}(abc)^2 < c^{2 - 2\varepsilon}$ has exponent $(2 - 2\varepsilon)/3$). -/
theorem errata_line261_counterexample :
    (3, 125, 128) ∈ Nat.abcExceptionalSet (14 / 47 : ℝ) 128 ∧
    (128 : ℝ) ^ ((2 / 3 : ℝ) - (14 / 47 : ℝ)) < ((radical (3 * 125) : ℕ) : ℝ) ∧
    (128 : ℝ) ^ ((2 / 3 : ℝ) - (14 / 47 : ℝ)) < ((radical (3 * 128) : ℕ) : ℝ) ∧
    (128 : ℝ) ^ ((2 / 3 : ℝ) - (14 / 47 : ℝ)) < ((radical (125 * 128) : ℕ) : ℝ) := by
  have hpf3_125_128 : (3 * 125 * 128 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (3 * 125 * 128 : ℕ) = 3 * 5 ^ 3 * 2 ^ 7 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      show (5 : ℕ).primeFactors = {5} from Nat.Prime.primeFactors (by decide)]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hrad_abc : radical (3 * 125 * 128) = 30 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf3_125_128,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    norm_num
  have hpf3_125 : (3 * 125 : ℕ).primeFactors = {3, 5} := by
    rw [show (125 : ℕ) = 5 ^ 3 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.prime_three.primeFactors,
      show (5 : ℕ).primeFactors = {5} from Nat.Prime.primeFactors (by decide)]
    rfl
  have hrad_ab : radical (3 * 125) = 15 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf3_125, Finset.prod_pair (by decide)]
    norm_num
  have hpf3_128 : (3 * 128 : ℕ).primeFactors = {2, 3} := by
    rw [show (128 : ℕ) = 2 ^ 7 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hrad_ac : radical (3 * 128) = 6 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf3_128, Finset.prod_pair (by decide)]
    norm_num
  have hpf125_128 : (125 * 128 : ℕ).primeFactors = {2, 5} := by
    rw [show (125 : ℕ) = 5 ^ 3 by decide, show (128 : ℕ) = 2 ^ 7 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors,
      show (5 : ℕ).primeFactors = {5} from Nat.Prime.primeFactors (by decide)]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hrad_bc : radical (125 * 128) = 10 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf125_128, Finset.prod_pair (by decide)]
    norm_num
  have h6 : (128 : ℝ) ^ ((2 / 3 : ℝ) - (14 / 47 : ℝ)) < (6 : ℝ) := by
    have hpow : ((128 : ℝ) ^ ((2 / 3 : ℝ) - (14 / 47 : ℝ))) ^ (141 : ℕ) < (6 : ℝ) ^ (141 : ℕ) := by
      rw [← Real.rpow_natCast ((128 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show ((2 / 3 : ℝ) - (14 / 47 : ℝ)) * (141 : ℕ) = (52 : ℕ) by norm_num,
        Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 141 (by positivity) hpow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mem_abcExceptionalSet]
    refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      by decide, rfl, ?_⟩
    dsimp only
    rw [hrad_abc]
    have hpow : (30 : ℝ) ^ (47 : ℕ) < ((128 : ℝ) ^ (1 - (14 / 47 : ℝ))) ^ (47 : ℕ) := by
      rw [← Real.rpow_natCast ((128 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (1 - (14 / 47 : ℝ)) * (47 : ℕ) = (33 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 47 (by positivity) hpow
  · rw [hrad_ab]
    exact h6.trans (by norm_num)
  · rw [hrad_ac]
    exact h6
  · rw [hrad_bc]
    exact h6.trans (by norm_num)

end Papers.arxiv_2505_13991
