module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2512_09940.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Step-by-Step Totality Constructions on Real Sets

This module formalizes Section 2 (the totality axioms and Definition 2, the two-step totality
process on `Set ℝ` separating the Cantor set from nonempty bounded intervals) of William Johnston,
*Totalities of Infinite Sets* (`arXiv:2512.09940v2`).

## Main declarations

- `Papers.arxiv_2512_09940.step1Totality`: Step 1 totality on `Set ℝ` (`Ω₀`, `Ω_{1/2}`, `Ω₁`).
- `Papers.arxiv_2512_09940.step2Totality`: Step 2 totality on `Set ℝ` (`Ω₀`, `Ω_{1/3}`,
  `Ω_{2/3}`, `Ω₁`).
- `Papers.arxiv_2512_09940.isTotality_step1Totality` and
  `Papers.arxiv_2512_09940.isTotality_step2Totality`: proofs that Step 1 and Step 2 satisfy
  `IsTotality` (imported from `Papers.arxiv_2512_09940.Defs`).
- `Papers.arxiv_2512_09940.step2Totality_cantorSet`: `step2Totality cantorSet = .omega (1 / 3)`.
- `Papers.arxiv_2512_09940.step2Totality_Ioo`, `Papers.arxiv_2512_09940.step2Totality_Ico`,
  `Papers.arxiv_2512_09940.step2Totality_Ioc`, and
  `Papers.arxiv_2512_09940.step2Totality_Icc`: for `a < b`, non-degenerate bounded intervals
  have Step 2 totality `Ω_{2/3}` (whereas `step2Totality_Icc_self` gives `.fin 1` for `[a, a]`).
- `Papers.arxiv_2512_09940.nonempty_equiv_cantorSet_Ioo`: existence of a bijection between
  `cantorSet` and `(0, 1)` despite their distinct Step 2 totalities.
- `Papers.arxiv_2512_09940.step1Totality_eq_imp_equiv`,
  `Papers.arxiv_2512_09940.not_step1Totality_imp_equiv_of_not_ch`, and
  `Papers.arxiv_2512_09940.step1Totality_eq_iff_equiv_iff_ch`: Cantor cardinality preservation
  for `step1Totality` under `Cardinal.ContinuumHypothesis`, failure under `¬ CH`, and exact
  equivalence with `Cardinal.ContinuumHypothesis`.
- `Papers.arxiv_2512_09940.step2Totality_eq_imp_equiv`,
  `Papers.arxiv_2512_09940.not_step2Totality_imp_equiv_of_not_ch`, and
  `Papers.arxiv_2512_09940.step2Totality_eq_iff_equiv_iff_ch`: Cantor cardinality preservation
  for `step2Totality` under `Cardinal.ContinuumHypothesis`, failure under `¬ CH`, and exact
  equivalence with `Cardinal.ContinuumHypothesis`.

## Source correspondence

- `TotalitiesOfInfiniteSetsArXiv.tex`, Section 2, Totality axioms (lines 181–189, including Cantor
  cardinality preservation at lines 187–189) and Definition 2 (lines 192–197).

## Formalization notes

- In Definition 2 (line 195), requiring a closed interval `B` that *contains* `A` with `B \ A`
  countable breaks monotonicity under `A ⊆ B` (e.g. `(0, 1) ⊆ (0, 1) ∪ {2}`); phrasing Step 2
  via co-countability inside some non-degenerate closed interval `[a, b]` (`a < b`) restores
  monotonicity while preserving `|C| = Ω_{1/3}` and `|I| = Ω_{2/3}`; see
  `Papers/arxiv_2512_09940/README.md`.
-/

public section

namespace Papers.arxiv_2512_09940

open Set Cardinal

private theorem not_countable_cantorSet : ¬ cantorSet.Countable := by
  intro hc
  have : Countable cantorSet := hc.to_subtype
  have : Countable (ℕ → Bool) :=
    Function.Injective.countable cantorSetEquivNatToBool.symm.injective
  have hle : (#(ℕ → Bool)) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hgt : Cardinal.aleph0 < (#(ℕ → Bool)) := by
    rw [Cardinal.mk_pi]
    simp only [Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
      Cardinal.mk_denumerable, Cardinal.lift_id]
    exact Cardinal.cantor Cardinal.aleph0
  exact not_lt_of_ge hle hgt

private theorem not_countable_real_Ioo_step {a b : ℝ} (hab : a < b) :
    ¬ (Set.Ioo a b).Countable := by
  intro hc
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcover : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, Set.Ioo (a - n) (b + n) := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt (max (a - x) (x - b))
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · have : a - x < (n : ℝ) := (le_max_left _ _).trans_lt hn
      linarith
    · have : x - b < (n : ℝ) := (le_max_right _ _).trans_lt hn
      linarith
  have huniv_count : (Set.univ : Set ℝ).Countable := by
    refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono hcover
    let f : ℝ → ℝ := fun x ↦ (a - n) + (x - a) * (((b + n) - (a - n)) / (b - a))
    have himg : f '' Set.Ioo a b = Set.Ioo (a - n) (b + n) := by
      ext y
      simp only [f, Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
        have hlen : 0 < (b + n) - (a - n) := by linarith
        have h1 : 0 < (x - a) * (((b + n) - (a - n)) / (b - a)) :=
          mul_pos (sub_pos.mpr hxa) (div_pos hlen hba)
        have h2 : (x - a) * (((b + n) - (a - n)) / (b - a)) < (b + n) - (a - n) := by
          have hfrac : (x - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
          calc
            (x - a) * (((b + n) - (a - n)) / (b - a))
              = ((x - a) / (b - a)) * ((b + n) - (a - n)) := by ring
            _ < 1 * ((b + n) - (a - n)) := mul_lt_mul_of_pos_right hfrac hlen
            _ = (b + n) - (a - n) := one_mul _
        exact ⟨by linarith, by linarith⟩
      · intro ⟨hya, hyb⟩
        refine ⟨a + (y - (a - n)) * ((b - a) / ((b + n) - (a - n))), ⟨?_, ?_⟩, ?_⟩
        · have hlen : 0 < (b + n) - (a - n) := by linarith
          have hpos : 0 < (y - (a - n)) * ((b - a) / ((b + n) - (a - n))) :=
            mul_pos (by linarith) (div_pos hba hlen)
          linarith
        · have hlen : 0 < (b + n) - (a - n) := by linarith
          have hfrac : (y - (a - n)) / ((b + n) - (a - n)) < 1 :=
            (div_lt_one hlen).mpr (by linarith)
          have hlt : (y - (a - n)) * ((b - a) / ((b + n) - (a - n))) < b - a := by
            calc
              (y - (a - n)) * ((b - a) / ((b + n) - (a - n)))
                = ((y - (a - n)) / ((b + n) - (a - n))) * (b - a) := by ring
              _ < 1 * (b - a) := mul_lt_mul_of_pos_right hfrac hba
              _ = b - a := one_mul _
          linarith
        · have hlen : ((b + n) - (a - n)) ≠ 0 := by linarith
          have hba_ne : b - a ≠ 0 := hba.ne'
          field_simp
          ring
    rw [← himg]
    exact hc.image f
  exact not_countable_cantorSet (huniv_count.mono (Set.subset_univ cantorSet))

/-- Step 1 of Definition 2 on `Set ℝ`:
- finite `A` maps to `A.ncard`;
- countably infinite `A` maps to `Ω_0`;
- uncountable `A` with uncountable complement maps to `Ω_{1/2}`;
- uncountable `A` with countable complement maps to `Ω_1`. -/
noncomputable def step1Totality (A : Set ℝ) : TotalityVal ℚ := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .omega 0
    else if Aᶜ.Countable then .omega 1
    else .omega (1 / 2)

@[simp]
theorem step1Totality_of_finite {A : Set ℝ} (hA : A.Finite) :
    step1Totality A = .fin A.ncard := by
  classical
  simp only [step1Totality, hA, ↓reduceIte]

@[simp]
theorem step1Totality_of_countable_infinite {A : Set ℝ} (hinf : A.Infinite) (hc : A.Countable) :
    step1Totality A = .omega 0 := by
  classical
  have hnf : ¬ A.Finite := hinf
  simp only [step1Totality, hnf, hc, ↓reduceIte]

@[simp]
theorem step1Totality_of_uncountable_compl_countable {A : Set ℝ} (hu : ¬ A.Countable)
    (hcc : Aᶜ.Countable) : step1Totality A = .omega 1 := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [step1Totality, hinf, hu, hcc, ↓reduceIte]

@[simp]
theorem step1Totality_of_uncountable_compl_uncountable {A : Set ℝ} (hu : ¬ A.Countable)
    (hcu : ¬ Aᶜ.Countable) : step1Totality A = .omega (1 / 2) := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [step1Totality, hinf, hu, hcu, ↓reduceIte]

/-- Step 1 of Definition 2 defines a valid totality on `Set ℝ`. -/
theorem isTotality_step1Totality : IsTotality step1Totality where
  finite_eq _ hA := step1Totality_of_finite hA
  monotone := by
    intro A B hAB
    by_cases hBf : B.Finite
    · have hAf : A.Finite := hBf.subset hAB
      rw [step1Totality_of_finite hAf, step1Totality_of_finite hBf]
      exact TotalityVal.fin_le_fin_iff.mpr (Set.ncard_le_ncard hAB hBf)
    · by_cases hAf : A.Finite
      · rw [step1Totality_of_finite hAf]
        by_cases hBc : B.Countable
        · rw [step1Totality_of_countable_infinite hBf hBc]
          exact (TotalityVal.fin_lt_omega _ _).le
        · by_cases hBcc : Bᶜ.Countable
          · rw [step1Totality_of_uncountable_compl_countable hBc hBcc]
            exact (TotalityVal.fin_lt_omega _ _).le
          · rw [step1Totality_of_uncountable_compl_uncountable hBc hBcc]
            exact (TotalityVal.fin_lt_omega _ _).le
      · by_cases hBc : B.Countable
        · have hAc : A.Countable := hBc.mono hAB
          rw [step1Totality_of_countable_infinite hAf hAc,
            step1Totality_of_countable_infinite hBf hBc]
        · by_cases hAc : A.Countable
          · rw [step1Totality_of_countable_infinite hAf hAc]
            by_cases hBcc : Bᶜ.Countable
            · rw [step1Totality_of_uncountable_compl_countable hBc hBcc]
              exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
            · rw [step1Totality_of_uncountable_compl_uncountable hBc hBcc]
              exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
          · by_cases hAcc : Aᶜ.Countable
            · have hBcc : Bᶜ.Countable := hAcc.mono (Set.compl_subset_compl.mpr hAB)
              rw [step1Totality_of_uncountable_compl_countable hAc hAcc,
                step1Totality_of_uncountable_compl_countable hBc hBcc]
            · rw [step1Totality_of_uncountable_compl_uncountable hAc hAcc]
              by_cases hBcc : Bᶜ.Countable
              · rw [step1Totality_of_uncountable_compl_countable hBc hBcc]
                exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
              · rw [step1Totality_of_uncountable_compl_uncountable hBc hBcc]

/-- Co-countability of `A : Set ℝ` inside some non-degenerate closed interval `[a, b]` (`a < b`),
which separates `Ω_{2/3}` from `Ω_{1/3}` in Step 2 of Definition 2 while preserving monotonicity
under set inclusion. -/
def IsCoCountableInSomeInterval (A : Set ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ (Set.Icc a b \ A).Countable

theorem IsCoCountableInSomeInterval.mono {A B : Set ℝ} (hAB : A ⊆ B)
    (hA : IsCoCountableInSomeInterval A) : IsCoCountableInSomeInterval B := by
  obtain ⟨a, b, hab, hcnt⟩ := hA
  exact ⟨a, b, hab, hcnt.mono (Set.sdiff_subset_sdiff_right hAB)⟩

/-- Step 2 of Definition 2 on `Set ℝ`:
- finite `A` maps to `A.ncard`;
- countably infinite `A` maps to `Ω_0`;
- uncountable `A` with uncountable complement maps to `Ω_{2/3}` if `IsCoCountableInSomeInterval A`,
  and `Ω_{1/3}` otherwise;
- uncountable `A` with countable complement maps to `Ω_1`. -/
noncomputable def step2Totality (A : Set ℝ) : TotalityVal ℚ := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .omega 0
    else if Aᶜ.Countable then .omega 1
    else if IsCoCountableInSomeInterval A then .omega (2 / 3)
    else .omega (1 / 3)

@[simp]
theorem step2Totality_of_finite {A : Set ℝ} (hA : A.Finite) :
    step2Totality A = .fin A.ncard := by
  classical
  simp only [step2Totality, hA, ↓reduceIte]

@[simp]
theorem step2Totality_of_countable_infinite {A : Set ℝ} (hinf : A.Infinite) (hc : A.Countable) :
    step2Totality A = .omega 0 := by
  classical
  have hnf : ¬ A.Finite := hinf
  simp only [step2Totality, hnf, hc, ↓reduceIte]

@[simp]
theorem step2Totality_of_uncountable_compl_countable {A : Set ℝ} (hu : ¬ A.Countable)
    (hcc : Aᶜ.Countable) : step2Totality A = .omega 1 := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [step2Totality, hinf, hu, hcc, ↓reduceIte]

@[simp]
theorem step2Totality_of_uncountable_compl_uncountable_coCountable {A : Set ℝ} (hu : ¬ A.Countable)
    (hcu : ¬ Aᶜ.Countable) (hco : IsCoCountableInSomeInterval A) :
    step2Totality A = .omega (2 / 3) := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [step2Totality, hinf, hu, hcu, hco, ↓reduceIte]

@[simp]
theorem step2Totality_of_uncountable_compl_uncountable_not_coCountable {A : Set ℝ}
    (hu : ¬ A.Countable) (hcu : ¬ Aᶜ.Countable) (hco : ¬ IsCoCountableInSomeInterval A) :
    step2Totality A = .omega (1 / 3) := by
  classical
  have hinf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [step2Totality, hinf, hu, hcu, hco, ↓reduceIte]

/-- Step 2 of Definition 2 defines a valid monotonic totality on `Set ℝ`. -/
theorem isTotality_step2Totality : IsTotality step2Totality where
  finite_eq _ hA := step2Totality_of_finite hA
  monotone := by
    intro A B hAB
    by_cases hBf : B.Finite
    · have hAf : A.Finite := hBf.subset hAB
      rw [step2Totality_of_finite hAf, step2Totality_of_finite hBf]
      exact TotalityVal.fin_le_fin_iff.mpr (Set.ncard_le_ncard hAB hBf)
    · by_cases hAf : A.Finite
      · rw [step2Totality_of_finite hAf]
        by_cases hBc : B.Countable
        · rw [step2Totality_of_countable_infinite hBf hBc]
          exact (TotalityVal.fin_lt_omega _ _).le
        · by_cases hBcc : Bᶜ.Countable
          · rw [step2Totality_of_uncountable_compl_countable hBc hBcc]
            exact (TotalityVal.fin_lt_omega _ _).le
          · by_cases hBco : IsCoCountableInSomeInterval B
            · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco]
              exact (TotalityVal.fin_lt_omega _ _).le
            · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hBc hBcc hBco]
              exact (TotalityVal.fin_lt_omega _ _).le
      · by_cases hBc : B.Countable
        · have hAc : A.Countable := hBc.mono hAB
          rw [step2Totality_of_countable_infinite hAf hAc,
            step2Totality_of_countable_infinite hBf hBc]
        · by_cases hAc : A.Countable
          · rw [step2Totality_of_countable_infinite hAf hAc]
            by_cases hBcc : Bᶜ.Countable
            · rw [step2Totality_of_uncountable_compl_countable hBc hBcc]
              exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
            · by_cases hBco : IsCoCountableInSomeInterval B
              · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco]
                exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
              · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hBc hBcc hBco]
                exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
          · by_cases hAcc : Aᶜ.Countable
            · have hBcc : Bᶜ.Countable := hAcc.mono (Set.compl_subset_compl.mpr hAB)
              rw [step2Totality_of_uncountable_compl_countable hAc hAcc,
                step2Totality_of_uncountable_compl_countable hBc hBcc]
            · by_cases hBcc : Bᶜ.Countable
              · rw [step2Totality_of_uncountable_compl_countable hBc hBcc]
                by_cases hAco : IsCoCountableInSomeInterval A
                · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hAc hAcc hAco]
                  exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
                · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hAc hAcc hAco]
                  exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
              · by_cases hAco : IsCoCountableInSomeInterval A
                · have hBco : IsCoCountableInSomeInterval B := hAco.mono hAB
                  rw [step2Totality_of_uncountable_compl_uncountable_coCountable hAc hAcc hAco,
                    step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco]
                · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hAc hAcc hAco]
                  by_cases hBco : IsCoCountableInSomeInterval B
                  · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco]
                    exact TotalityVal.omega_le_omega_iff.mpr (by norm_num)
                  · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable
                      hBc hBcc hBco]

/-- Step 2 refines Step 1: any two subsets of `ℝ` with equal Step 2 totality have equal Step 1
totality. -/
theorem step2Totality_refines_step1Totality {A B : Set ℝ}
    (h : step2Totality A = step2Totality B) : step1Totality A = step1Totality B := by
  by_cases hAf : A.Finite <;> by_cases hBf : B.Finite
  · rw [step2Totality_of_finite hAf, step2Totality_of_finite hBf] at h
    rw [step1Totality_of_finite hAf, step1Totality_of_finite hBf]
    exact h
  · rw [step2Totality_of_finite hAf] at h
    by_cases hBc : B.Countable
    · rw [step2Totality_of_countable_infinite hBf hBc] at h; cases h
    · by_cases hBcc : Bᶜ.Countable
      · rw [step2Totality_of_uncountable_compl_countable hBc hBcc] at h; cases h
      · by_cases hBco : IsCoCountableInSomeInterval B
        · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco] at h
          cases h
        · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hBc hBcc hBco] at h
          cases h
  · rw [step2Totality_of_finite hBf] at h
    by_cases hAc : A.Countable
    · rw [step2Totality_of_countable_infinite hAf hAc] at h; cases h
    · by_cases hAcc : Aᶜ.Countable
      · rw [step2Totality_of_uncountable_compl_countable hAc hAcc] at h; cases h
      · by_cases hAco : IsCoCountableInSomeInterval A
        · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hAc hAcc hAco] at h
          cases h
        · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hAc hAcc hAco] at h
          cases h
  · by_cases hAc : A.Countable <;> by_cases hBc : B.Countable
    · rw [step1Totality_of_countable_infinite hAf hAc, step1Totality_of_countable_infinite hBf hBc]
    · rw [step2Totality_of_countable_infinite hAf hAc] at h
      by_cases hBcc : Bᶜ.Countable
      · rw [step2Totality_of_uncountable_compl_countable hBc hBcc] at h; cases h
      · by_cases hBco : IsCoCountableInSomeInterval B
        · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco,
            TotalityVal.omega.injEq] at h
          norm_num at h
        · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hBc hBcc hBco,
            TotalityVal.omega.injEq] at h
          norm_num at h
    · rw [step2Totality_of_countable_infinite hBf hBc] at h
      by_cases hAcc : Aᶜ.Countable
      · rw [step2Totality_of_uncountable_compl_countable hAc hAcc] at h; cases h
      · by_cases hAco : IsCoCountableInSomeInterval A
        · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hAc hAcc hAco,
            TotalityVal.omega.injEq] at h
          norm_num at h
        · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hAc hAcc hAco,
            TotalityVal.omega.injEq] at h
          norm_num at h
    · by_cases hAcc : Aᶜ.Countable <;> by_cases hBcc : Bᶜ.Countable
      · rw [step1Totality_of_uncountable_compl_countable hAc hAcc,
          step1Totality_of_uncountable_compl_countable hBc hBcc]
      · rw [step2Totality_of_uncountable_compl_countable hAc hAcc] at h
        by_cases hBco : IsCoCountableInSomeInterval B
        · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hBc hBcc hBco,
            TotalityVal.omega.injEq] at h
          norm_num at h
        · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hBc hBcc hBco,
            TotalityVal.omega.injEq] at h
          norm_num at h
      · rw [step2Totality_of_uncountable_compl_countable hBc hBcc] at h
        by_cases hAco : IsCoCountableInSomeInterval A
        · rw [step2Totality_of_uncountable_compl_uncountable_coCountable hAc hAcc hAco,
            TotalityVal.omega.injEq] at h
          norm_num at h
        · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hAc hAcc hAco,
            TotalityVal.omega.injEq] at h
          norm_num at h
      · rw [step1Totality_of_uncountable_compl_uncountable hAc hAcc,
          step1Totality_of_uncountable_compl_uncountable hBc hBcc]

/-! ### Cantor Set and Bounded Intervals under Step 2 (Definition 2 Examples) -/

private theorem not_coCountableInSomeInterval_cantorSet :
    ¬ IsCoCountableInSomeInterval cantorSet := by
  rintro ⟨a, b, hab, hcnt⟩
  have hsub_cantor : Set.Ioo a b ⊆ cantorSet := by
    intro x hx
    rw [← isClosed_cantorSet.closure_eq, mem_closure_iff]
    intro U hU hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    let u := max a (x - ε)
    let v := min b (x + ε)
    have huv : u < v := by
      simp only [u, v, lt_min_iff, max_lt_iff]
      exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    have hdiff_uncount : ¬ (Set.Ioo u v \ (Set.Icc a b \ cantorSet)).Countable := by
      intro hsmall
      have hunion : Set.Ioo u v ⊆ (Set.Ioo u v \ (Set.Icc a b \ cantorSet)) ∪
          (Set.Icc a b \ cantorSet) := fun y hy ↦ by
        by_cases hmem : y ∈ Set.Icc a b \ cantorSet
        · exact Or.inr hmem
        · exact Or.inl ⟨hy, hmem⟩
      exact not_countable_real_Ioo_step huv ((hsmall.union hcnt).mono hunion)
    have hne_diff : (Set.Ioo u v \ (Set.Icc a b \ cantorSet)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      apply hdiff_uncount
      rw [hemp]
      exact Set.countable_empty
    obtain ⟨y, hy_ioo, hy_not_diff⟩ := hne_diff
    have hy_icc : y ∈ Set.Icc a b := by
      have ha : a ≤ u := le_max_left _ _
      have hb : v ≤ b := min_le_left _ _
      exact ⟨ha.trans hy_ioo.1.le, hy_ioo.2.le.trans hb⟩
    have hy_cantor : y ∈ cantorSet := by
      by_contra hnc
      exact hy_not_diff ⟨hy_icc, hnc⟩
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hx1 : x - ε ≤ u := le_max_right _ _
      have hx2 : v ≤ x + ε := min_le_right _ _
      constructor <;> linarith [hy_ioo.1, hy_ioo.2]
    exact ⟨y, hball hy_ball, hy_cantor⟩
  have htd : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  have hpre_sub : IsPreconnected (Subtype.val ⁻¹' Set.Ioo a b : Set cantorSet) := by
    let f : Set.Ioo a b → cantorSet := fun y ↦ ⟨y.1, hsub_cantor y.2⟩
    have hrange : Set.range f = (Subtype.val ⁻¹' Set.Ioo a b : Set cantorSet) := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hz
        exact ⟨⟨z.1, hz⟩, rfl⟩
    rw [← hrange, ← Set.image_univ]
    have : PreconnectedSpace (Set.Ioo a b) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    exact PreconnectedSpace.isPreconnected_univ.image f
      (continuous_subtype_val.subtype_mk _).continuousOn
  have hsubsing := isTotallyDisconnected_of_totallyDisconnectedSpace
    (Subtype.val ⁻¹' Set.Ioo a b) (Subtype.val ⁻¹' Set.Ioo a b) Subset.rfl hpre_sub
  let p1 : ℝ := (2 * a + b) / 3
  let p2 : ℝ := (a + 2 * b) / 3
  have hp1 : p1 ∈ Set.Ioo a b := ⟨by dsimp [p1]; linarith, by dsimp [p1]; linarith⟩
  have hp2 : p2 ∈ Set.Ioo a b := ⟨by dsimp [p2]; linarith, by dsimp [p2]; linarith⟩
  have heq : (⟨p1, hsub_cantor hp1⟩ : cantorSet) = ⟨p2, hsub_cantor hp2⟩ :=
    hsubsing hp1 hp2
  have hp12 : p1 = p2 := congrArg Subtype.val heq
  dsimp [p1, p2] at hp12
  linarith

/-- Definition 2 example: the ternary Cantor set `cantorSet` has Step 2 totality `Ω_{1/3}`. -/
theorem step2Totality_cantorSet : step2Totality cantorSet = .omega (1 / 3) := by
  have hcu : ¬ cantorSetᶜ.Countable := by
    intro hcc
    have hsub : Set.Ioo (1 / 3 : ℝ) (2 / 3) ⊆ cantorSetᶜ := by
      intro x hx hxc
      have hstep : x ∈ (· / 3) '' cantorSet ∪ (fun y ↦ (2 + y) / 3) '' cantorSet := by
        rwa [← cantorSet_eq_union_halves]
      rcases hstep with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
      · have hy01 := cantorSet_subset_unitInterval hy
        linarith [hx.1, hx.2, hy01.1, hy01.2]
      · have hy01 := cantorSet_subset_unitInterval hy
        linarith [hx.1, hx.2, hy01.1, hy01.2]
    exact not_countable_real_Ioo_step (by norm_num : (1 / 3 : ℝ) < 2 / 3) (hcc.mono hsub)
  exact step2Totality_of_uncountable_compl_uncountable_not_coCountable
    not_countable_cantorSet hcu not_coCountableInSomeInterval_cantorSet

/-- Definition 2 example: every nonempty bounded open interval `(a, b)` (`a < b`) has Step 2
totality `Ω_{2/3}`. -/
theorem step2Totality_Ioo {a b : ℝ} (hab : a < b) :
    step2Totality (Set.Ioo a b) = .omega (2 / 3) := by
  have hu : ¬ (Set.Ioo a b).Countable := not_countable_real_Ioo_step hab
  have hcu : ¬ (Set.Ioo a b)ᶜ.Countable := by
    intro hcc
    have hsub : Set.Ioo b (b + 1) ⊆ (Set.Ioo a b)ᶜ := fun x hx hmem ↦ by linarith [hx.1, hmem.2]
    exact not_countable_real_Ioo_step (by linarith) (hcc.mono hsub)
  have hco : IsCoCountableInSomeInterval (Set.Ioo a b) := by
    refine ⟨a, b, hab, ?_⟩
    have hdiff : Set.Icc a b \ Set.Ioo a b ⊆ ({a, b} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, not_and_or, not_lt] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hx.2 with h1 | h2
      · exact Or.inl (le_antisymm h1 hx.1.1)
      · exact Or.inr (le_antisymm hx.1.2 h2)
    exact (Set.toFinite ({a, b} : Set ℝ)).countable.mono hdiff
  exact step2Totality_of_uncountable_compl_uncountable_coCountable hu hcu hco

/-- Definition 2 example: every non-degenerate closed bounded interval `[a, b]` (`a < b`) has
Step 2 totality `Ω_{2/3}`. -/
theorem step2Totality_Icc {a b : ℝ} (hab : a < b) :
    step2Totality (Set.Icc a b) = .omega (2 / 3) := by
  have hu : ¬ (Set.Icc a b).Countable := fun hc ↦
    not_countable_real_Ioo_step hab (hc.mono Set.Ioo_subset_Icc_self)
  have hcu : ¬ (Set.Icc a b)ᶜ.Countable := by
    intro hcc
    have hsub : Set.Ioo b (b + 1) ⊆ (Set.Icc a b)ᶜ := fun x hx hmem ↦ by linarith [hx.1, hmem.2]
    exact not_countable_real_Ioo_step (by linarith) (hcc.mono hsub)
  have hco : IsCoCountableInSomeInterval (Set.Icc a b) :=
    ⟨a, b, hab, by simp⟩
  exact step2Totality_of_uncountable_compl_uncountable_coCountable hu hcu hco

/-- Definition 2 example: every non-degenerate half-open interval `[a, b)` (`a < b`) has
Step 2 totality `Ω_{2/3}`. -/
theorem step2Totality_Ico {a b : ℝ} (hab : a < b) :
    step2Totality (Set.Ico a b) = .omega (2 / 3) :=
  le_antisymm
    ((isTotality_step2Totality.monotone Set.Ico_subset_Icc_self).trans_eq (step2Totality_Icc hab))
    ((step2Totality_Ioo hab).symm.trans_le
      (isTotality_step2Totality.monotone Set.Ioo_subset_Ico_self))

/-- Definition 2 example: every non-degenerate half-open interval `(a, b]` (`a < b`) has
Step 2 totality `Ω_{2/3}`. -/
theorem step2Totality_Ioc {a b : ℝ} (hab : a < b) :
    step2Totality (Set.Ioc a b) = .omega (2 / 3) :=
  le_antisymm
    ((isTotality_step2Totality.monotone Set.Ioc_subset_Icc_self).trans_eq (step2Totality_Icc hab))
    ((step2Totality_Ioo hab).symm.trans_le
      (isTotality_step2Totality.monotone Set.Ioo_subset_Ioc_self))

/-- Degenerate singleton interval `[a, a] = {a}` has finite Step 2 totality `.fin 1`, explaining
why non-degeneracy `a < b` is required for `Ω_{2/3}` in `step2Totality_Icc`. -/
theorem step2Totality_Icc_self (a : ℝ) :
    step2Totality (Set.Icc a a) = .fin 1 := by
  rw [Set.Icc_self, step2Totality_of_finite (Set.finite_singleton a), Set.ncard_singleton]

/-- Both `cantorSet` and `(0, 1)` have cardinality `𝔠`, so there exists a bijection between them
even though Definition 2 assigns them distinct Step 2 totalities. -/
theorem nonempty_equiv_cantorSet_Ioo : Nonempty (cantorSet ≃ Set.Ioo (0 : ℝ) 1) := by
  rw [← Cardinal.eq]
  calc
    #cantorSet = #(ℕ → Bool) := Cardinal.mk_congr cantorSetEquivNatToBool
    _ = 2 ^ ℵ₀ := by
      rw [Cardinal.mk_pi]
      simp only [Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
        Cardinal.mk_denumerable, Cardinal.lift_id]
    _ = 𝔠 := Cardinal.two_power_aleph0
    _ = #(Set.Ioo (0 : ℝ) 1) := (Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)).symm

/-- Step 2 strictly separates the ternary Cantor set (`Ω_{1/3}`) from any non-degenerate bounded
interval (`Ω_{2/3}`), even though both have Step 1 totality `Ω_{1/2}`. -/
theorem step2Totality_cantorSet_lt_Ioo {a b : ℝ} (hab : a < b) :
    step2Totality cantorSet < step2Totality (Set.Ioo a b) := by
  rw [step2Totality_cantorSet, step2Totality_Ioo hab, TotalityVal.omega_lt_omega_iff]
  norm_num

/-! ### Cantor Cardinality Preservation and Continuum Hypothesis Equivalence -/

private theorem mk_eq_aleph_one_of_not_countable (hch : Cardinal.ContinuumHypothesis)
    {S : Set ℝ} (hSu : ¬ S.Countable) : (#S) = Cardinal.aleph 1 := by
  have hreal : (#ℝ) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_real, Cardinal.continuumHypothesis_iff.mp hch]
  refine le_antisymm ?_ ?_
  · rw [← hreal]
    exact Cardinal.mk_set_le S
  · rw [Cardinal.aleph_one_le_iff, Cardinal.aleph0_lt_mk_iff]
    exact ⟨fun hc ↦ hSu (Set.countable_coe_iff.mp hc)⟩

private theorem mk_eq_of_step1Totality (hch : Cardinal.ContinuumHypothesis) (S : Set ℝ) :
    (#S) = match step1Totality S with
      | .fin n => (n : Cardinal.{0})
      | .omega s => if s = 0 then Cardinal.aleph0 else Cardinal.aleph 1 := by
  by_cases hSf : S.Finite
  · have : Fintype S := hSf.fintype
    rw [step1Totality_of_finite hSf, Cardinal.mk_fintype, Set.ncard_eq_toFinset_card' S]
    simp
  · by_cases hSc : S.Countable
    · have : Infinite S := Set.infinite_coe_iff.mpr hSf
      have hmk : (#S) = Cardinal.aleph0 :=
        le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hSc) (Cardinal.aleph0_le_mk S)
      rw [step1Totality_of_countable_infinite hSf hSc]
      simp [hmk]
    · by_cases hScc : Sᶜ.Countable
      · rw [step1Totality_of_uncountable_compl_countable hSc hScc]
        simp [mk_eq_aleph_one_of_not_countable hch hSc]
      · rw [step1Totality_of_uncountable_compl_uncountable hSc hScc]
        simp [mk_eq_aleph_one_of_not_countable hch hSc]

private theorem mk_cantorSet : (#cantorSet) = Cardinal.continuum.{0} := by
  calc
    #cantorSet = #(ℕ → Bool) := Cardinal.mk_congr cantorSetEquivNatToBool
    _ = 2 ^ ℵ₀ := by
      rw [Cardinal.mk_pi]
      simp only [Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
        Cardinal.mk_denumerable, Cardinal.lift_id]
    _ = 𝔠 := Cardinal.two_power_aleph0

private theorem not_countable_cantorSet_compl : ¬ cantorSetᶜ.Countable := by
  intro hcc
  have hsub : Set.Ioo (1 / 3 : ℝ) (2 / 3) ⊆ cantorSetᶜ := by
    intro x hx hxc
    have hstep : x ∈ (· / 3) '' cantorSet ∪ (fun y ↦ (2 + y) / 3) '' cantorSet := by
      rwa [← cantorSet_eq_union_halves]
    rcases hstep with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
    · have hy01 := cantorSet_subset_unitInterval hy
      linarith [hx.1, hx.2, hy01.1, hy01.2]
    · have hy01 := cantorSet_subset_unitInterval hy
      linarith [hx.1, hx.2, hy01.1, hy01.2]
  exact not_countable_real_Ioo_step (by norm_num : (1 / 3 : ℝ) < 2 / 3) (hcc.mono hsub)

private theorem exists_subset_cantorSet_step2Totality_eq_of_not_ch
    (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A : Set ℝ, step2Totality A = step2Totality cantorSet ∧ IsEmpty (A ≃ cantorSet) := by
  have h1_lt : Cardinal.aleph 1 < Cardinal.continuum.{0} := by
    refine lt_of_le_of_ne (Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_continuum) ?_
    intro heq
    exact hnch (Cardinal.continuumHypothesis_iff.mpr heq.symm)
  have hle : #((Cardinal.aleph 1 : Cardinal.{0}).out) ≤ #cantorSet := by
    rw [Cardinal.mk_out, mk_cantorSet]
    exact h1_lt.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let g : (Cardinal.aleph 1 : Cardinal.{0}).out → ℝ := Subtype.val ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let A : Set ℝ := Set.range g
  have hA_sub : A ⊆ cantorSet := by
    rintro x ⟨y, rfl⟩
    exact (e y).2
  have hA_card : (#A) = Cardinal.aleph 1 := by
    dsimp only [A]
    rw [Cardinal.mk_range_eq g hg, Cardinal.mk_out]
  have hAu : ¬ A.Countable := by
    intro hc
    have hle0 : (#A) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [hA_card] at hle0
    exact not_lt_of_ge hle0 Cardinal.aleph0_lt_aleph_one
  have hAcu : ¬ Aᶜ.Countable := fun hc ↦
    not_countable_cantorSet_compl (hc.mono (Set.compl_subset_compl.mpr hA_sub))
  have hAnco : ¬ IsCoCountableInSomeInterval A := fun hco ↦
    not_coCountableInSomeInterval_cantorSet (hco.mono hA_sub)
  refine ⟨A, ?_, ?_⟩
  · rw [step2Totality_of_uncountable_compl_uncountable_not_coCountable hAu hAcu hAnco,
      step2Totality_cantorSet]
  · refine ⟨fun eqv ↦ h1_lt.ne ?_⟩
    rw [← hA_card, Cardinal.mk_congr eqv, mk_cantorSet]

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), every uncountable subset of `ℝ`
has cardinality `ℵ₁`, so subsets of `ℝ` with equal `step1Totality` admit a bijection between
them. -/
theorem step1Totality_eq_imp_equiv (hch : Cardinal.ContinuumHypothesis) {A B : Set ℝ}
    (h : step1Totality A = step1Totality B) : Nonempty (A ≃ B) := by
  rw [← Cardinal.eq, mk_eq_of_step1Totality hch A, mk_eq_of_step1Totality hch B, h]

/-- Under the negation of the Continuum Hypothesis, `step1Totality` does not preserve Cantor
cardinality: embedding `ℵ₁` into `cantorSet` yields a subset `A ⊆ cantorSet` with
`step1Totality A = step1Totality cantorSet` yet `IsEmpty (A ≃ cantorSet)`. -/
theorem not_step1Totality_imp_equiv_of_not_ch (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A B : Set ℝ, step1Totality A = step1Totality B ∧ IsEmpty (A ≃ B) := by
  obtain ⟨A, h2, hempty⟩ := exists_subset_cantorSet_step2Totality_eq_of_not_ch hnch
  exact ⟨A, cantorSet, step2Totality_refines_step1Totality h2, hempty⟩

/-- `step1Totality` preserves Cantor cardinality across all subsets of `ℝ` if and only if the
Continuum Hypothesis holds. -/
theorem step1Totality_eq_iff_equiv_iff_ch :
    (∀ A B : Set ℝ, step1Totality A = step1Totality B → Nonempty (A ≃ B)) ↔
      Cardinal.ContinuumHypothesis := by
  refine ⟨fun h ↦ ?_, fun hch _ _ h ↦ step1Totality_eq_imp_equiv hch h⟩
  by_contra hnch
  obtain ⟨A, B, hAB, hempty⟩ := not_step1Totality_imp_equiv_of_not_ch hnch
  obtain ⟨eqv⟩ := h A B hAB
  exact hempty.false eqv

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), subsets of `ℝ` with equal
`step2Totality` admit a bijection between them. -/
theorem step2Totality_eq_imp_equiv (hch : Cardinal.ContinuumHypothesis) {A B : Set ℝ}
    (h : step2Totality A = step2Totality B) : Nonempty (A ≃ B) :=
  step1Totality_eq_imp_equiv hch (step2Totality_refines_step1Totality h)

/-- Under the negation of the Continuum Hypothesis, `step2Totality` does not preserve Cantor
cardinality: embedding `ℵ₁` into `cantorSet` yields a subset `A ⊆ cantorSet` with
`step2Totality A = step2Totality cantorSet` yet `IsEmpty (A ≃ cantorSet)`. -/
theorem not_step2Totality_imp_equiv_of_not_ch (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A B : Set ℝ, step2Totality A = step2Totality B ∧ IsEmpty (A ≃ B) := by
  obtain ⟨A, h2, hempty⟩ := exists_subset_cantorSet_step2Totality_eq_of_not_ch hnch
  exact ⟨A, cantorSet, h2, hempty⟩

/-- `step2Totality` preserves Cantor cardinality across all subsets of `ℝ` if and only if the
Continuum Hypothesis holds. -/
theorem step2Totality_eq_iff_equiv_iff_ch :
    (∀ A B : Set ℝ, step2Totality A = step2Totality B → Nonempty (A ≃ B)) ↔
      Cardinal.ContinuumHypothesis := by
  refine ⟨fun h ↦ ?_, fun hch _ _ h ↦ step2Totality_eq_imp_equiv hch h⟩
  by_contra hnch
  obtain ⟨A, B, hAB, hempty⟩ := not_step2Totality_imp_equiv_of_not_ch hnch
  obtain ⟨eqv⟩ := h A B hAB
  exact hempty.false eqv

end Papers.arxiv_2512_09940
