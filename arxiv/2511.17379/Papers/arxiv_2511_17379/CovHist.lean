module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17379.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Recursive Covariate-History Product Spaces

Defines the recursive product spaces $\overline{\mathcal{L}}_m = (\cdots (\mathcal{L}_0 \times
\mathcal{L}_1) \times \cdots \times \mathcal{L}_m)$ (`CovHist ℒ m`), realized covariate-history
maps `covHist L m`, prefix projections `covHistPrefix`, and the exact pullback $\sigma$-algebra
identity `comap_covHist_eq_comap_histUpTo` linking `covHist L m` to `histUpTo L m` for Robins's
iterated Markov-kernel $g$-formula in `arXiv:2511.17379v1`.

## Main declarations

- `Papers.arxiv_2511_17379.CovHist`, `Papers.arxiv_2511_17379.covHist`
- `Papers.arxiv_2511_17379.comap_covHist_eq_comap_histUpTo`
- `Papers.arxiv_2511_17379.covHistPrefix`, `Papers.arxiv_2511_17379.measurable_covHistPrefix`

## Source correspondence

- `newmain.tex:146,615-617`: longitudinal covariate histories $\overline{\mathbf{L}}_m$ and
  $\overline{\mathbf{l}}_m$ in Markov-kernel disintegration.

## Formalization Notes

None.
-/

open MeasureTheory Set

namespace Papers.arxiv_2511_17379

public section

/-- Recursive product space $\overline{\mathcal{L}}_m = (\cdots (\mathcal{L}_0 \times \mathcal{L}_1)
\times \cdots \times \mathcal{L}_m)$ of covariate histories through interval `m`. -/
@[expose]
def CovHist (ℒ : ℕ → Type*) : ℕ → Type _
  | 0 => ℒ 0
  | m + 1 => CovHist ℒ m × ℒ (m + 1)

/-- Measurable space structure on `CovHist ℒ m` induced recursively from component spaces. -/
instance instMeasurableSpaceCovHist {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] :
    ∀ m, MeasurableSpace (CovHist ℒ m)
  | 0 => inferInstanceAs (MeasurableSpace (ℒ 0))
  | m + 1 => @Prod.instMeasurableSpace (CovHist ℒ m) (ℒ (m + 1))
      (instMeasurableSpaceCovHist m) inferInstance

/-- Standard Borel space instance on `CovHist ℒ m`. -/
instance instStandardBorelSpaceCovHist {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)]
    [∀ m, StandardBorelSpace (ℒ m)] : ∀ m, StandardBorelSpace (CovHist ℒ m)
  | 0 => inferInstanceAs (StandardBorelSpace (ℒ 0))
  | m + 1 =>
      let _ : MeasurableSpace (CovHist ℒ m) := instMeasurableSpaceCovHist m
      let _ : StandardBorelSpace (CovHist ℒ m) := instStandardBorelSpaceCovHist m
      inferInstanceAs (StandardBorelSpace (CovHist ℒ m × ℒ (m + 1)))

/-- Nonemptiness of `CovHist ℒ m` from nonemptiness of each `ℒ m`. -/
instance instNonemptyCovHist {ℒ : ℕ → Type*} [∀ m, Nonempty (ℒ m)] : ∀ m, Nonempty (CovHist ℒ m)
  | 0 => inferInstanceAs (Nonempty (ℒ 0))
  | m + 1 =>
      let _ : Nonempty (CovHist ℒ m) := instNonemptyCovHist m
      inferInstanceAs (Nonempty (CovHist ℒ m × ℒ (m + 1)))

/-- Countability of `CovHist ℒ m` from countability of each `ℒ m`. -/
instance instCountableCovHist {ℒ : ℕ → Type*} [∀ m, Countable (ℒ m)] :
    ∀ m, Countable (CovHist ℒ m)
  | 0 => inferInstanceAs (Countable (ℒ 0))
  | m + 1 =>
      let _ : Countable (CovHist ℒ m) := instCountableCovHist m
      inferInstanceAs (Countable (CovHist ℒ m × ℒ (m + 1)))

/-- Finite-type structure on `CovHist ℒ m` from `[∀ m, Fintype (ℒ m)]`. -/
noncomputable instance instFintypeCovHist {ℒ : ℕ → Type*} [∀ m, Fintype (ℒ m)] :
    ∀ m, Fintype (CovHist ℒ m)
  | 0 => inferInstanceAs (Fintype (ℒ 0))
  | m + 1 =>
      let _ : Fintype (CovHist ℒ m) := instFintypeCovHist m
      inferInstanceAs (Fintype (CovHist ℒ m × ℒ (m + 1)))

/-- Measurable-singleton instance on `CovHist ℒ m`. -/
instance instMeasurableSingletonClassCovHist {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)]
    [∀ m, MeasurableSingletonClass (ℒ m)] : ∀ m, MeasurableSingletonClass (CovHist ℒ m)
  | 0 => inferInstanceAs (MeasurableSingletonClass (ℒ 0))
  | m + 1 =>
      let _ : MeasurableSpace (CovHist ℒ m) := instMeasurableSpaceCovHist m
      let _ : MeasurableSingletonClass (CovHist ℒ m) := instMeasurableSingletonClassCovHist m
      inferInstanceAs (MeasurableSingletonClass (CovHist ℒ m × ℒ (m + 1)))

/-- Realized covariate history
$\overline{\mathbf{L}}_m(\omega) \in \mathrm{CovHist}\ \mathcal{L}\ m$ through interval `m`. -/
def covHist {Ω : Type*} {ℒ : ℕ → Type*} (L : (m : ℕ) → Ω → ℒ m) :
    (m : ℕ) → Ω → CovHist ℒ m
  | 0 => L 0
  | m + 1 => fun ω ↦ (covHist L m ω, L (m + 1) ω)

@[simp, grind =]
theorem covHist_zero {Ω : Type*} {ℒ : ℕ → Type*} (L : (m : ℕ) → Ω → ℒ m) (ω : Ω) :
    covHist L 0 ω = L 0 ω := by rfl

@[simp, grind =]
theorem covHist_succ {Ω : Type*} {ℒ : ℕ → Type*} (L : (m : ℕ) → Ω → ℒ m) (m : ℕ) (ω : Ω) :
    covHist L (m + 1) ω = (covHist L m ω, L (m + 1) ω) := by rfl

/-- Measurability of `covHist L m` from coordinatewise measurability of `L`. -/
theorem measurable_covHist {Ω : Type*} [MeasurableSpace Ω] {ℒ : ℕ → Type*}
    [∀ m, MeasurableSpace (ℒ m)] {L : (m : ℕ) → Ω → ℒ m} (hL : ∀ m, Measurable (L m)) :
    ∀ m, Measurable (covHist L m)
  | 0 => hL 0
  | m + 1 => (measurable_covHist hL m).prodMk (hL (m + 1))

private def covHistCoord {ℒ : ℕ → Type*} : (m : ℕ) → CovHist ℒ m → (i : Fin (m + 1)) → ℒ i.1
  | 0, l₀, ⟨0, _⟩ => l₀
  | m + 1, (lbar, l_last), i =>
      Fin.lastCases (motive := fun j : Fin (m + 2) ↦ ℒ j.1) l_last (covHistCoord m lbar) i

private def covHistOfFin {ℒ : ℕ → Type*} : (m : ℕ) → ((i : Fin (m + 1)) → ℒ i.1) → CovHist ℒ m
  | 0, f => f 0
  | m + 1, f => (covHistOfFin m (fun i ↦ f i.castSucc), f (Fin.last (m + 1)))

private lemma covHistOfFin_covHistCoord {ℒ : ℕ → Type*} :
    ∀ (m : ℕ) (lbar : CovHist ℒ m), covHistOfFin m (covHistCoord m lbar) = lbar
  | 0, _ => rfl
  | m + 1, (lbar, l_last) => by
      refine Prod.ext ?_ ?_
      · dsimp [covHistOfFin, covHistCoord]
        have h1 : (fun i : Fin (m + 1) ↦
            Fin.lastCases (motive := fun j : Fin (m + 2) ↦ ℒ j.1)
              l_last (covHistCoord m lbar) i.castSucc) = covHistCoord m lbar := by
          ext i
          exact Fin.lastCases_castSucc i
        rw [h1, covHistOfFin_covHistCoord m lbar]
      · dsimp [covHistOfFin, covHistCoord]
        exact Fin.lastCases_last

private lemma covHistCoord_covHistOfFin {ℒ : ℕ → Type*} :
    ∀ (m : ℕ) (f : (i : Fin (m + 1)) → ℒ i.1), covHistCoord m (covHistOfFin m f) = f
  | 0, f => by
      ext ⟨i, hi⟩
      obtain rfl : i = 0 := by omega
      rfl
  | m + 1, f => by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · dsimp [covHistOfFin, covHistCoord]
        exact Fin.lastCases_last
      · intro j
        dsimp [covHistOfFin, covHistCoord]
        rw [Fin.lastCases_castSucc]
        exact congr_fun (covHistCoord_covHistOfFin m (fun k ↦ f k.castSucc)) j

private lemma measurable_covHistCoord {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] :
    ∀ m, Measurable (covHistCoord (ℒ := ℒ) m)
  | 0 => Measurable.of_eval fun ⟨i, hi⟩ ↦ by
      obtain rfl : i = 0 := by omega
      exact measurable_id
  | m + 1 => Measurable.of_eval fun i ↦ by
      refine Fin.lastCases ?_ ?_ i
      · have hfn : (fun p : CovHist ℒ m × ℒ (m + 1) ↦
            covHistCoord (m + 1) p (Fin.last (m + 1))) = Prod.snd := by
          ext ⟨lbar, l_last⟩
          exact Fin.lastCases_last
        change Measurable (fun p : CovHist ℒ m × ℒ (m + 1) ↦
          covHistCoord (m + 1) p (Fin.last (m + 1)))
        rw [hfn]
        exact measurable_snd
      · intro j
        have hfn : (fun p : CovHist ℒ m × ℒ (m + 1) ↦
            covHistCoord (m + 1) p j.castSucc) = fun p ↦ covHistCoord m p.1 j := by
          ext ⟨lbar, l_last⟩
          exact Fin.lastCases_castSucc j
        change Measurable (fun p : CovHist ℒ m × ℒ (m + 1) ↦
          covHistCoord (m + 1) p j.castSucc)
        rw [hfn]
        exact ((measurable_pi_apply j).comp (measurable_covHistCoord m)).comp measurable_fst

private lemma measurable_covHistOfFin {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] :
    ∀ m, Measurable (covHistOfFin (ℒ := ℒ) m)
  | 0 => measurable_pi_apply 0
  | m + 1 => by
      refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last (m + 1)))
      exact (measurable_covHistOfFin m).comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)

private lemma covHistCoord_covHist {Ω : Type*} {ℒ : ℕ → Type*} (L : (m : ℕ) → Ω → ℒ m) :
    ∀ (m : ℕ) (ω : Ω), covHistCoord m (covHist L m ω) = histUpTo L m ω
  | 0, ω => by
      ext ⟨i, hi⟩
      obtain rfl : i = 0 := by omega
      rw [histUpTo_apply]
      rfl
  | m + 1, ω => by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · dsimp [covHist, covHistCoord]
        rw [Fin.lastCases_last, histUpTo_apply]
        rfl
      · intro j
        dsimp [covHist, covHistCoord]
        rw [Fin.lastCases_castSucc]
        have ih := congr_fun (covHistCoord_covHist L m ω) j
        rw [ih, histUpTo_apply, histUpTo_apply]
        rfl

/-- `covHist L m` and `histUpTo L m` induce the exact same pullback $\sigma$-algebra on `Ω`. -/
theorem comap_covHist_eq_comap_histUpTo {Ω : Type*} {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)]
    (L : (m : ℕ) → Ω → ℒ m) (m : ℕ) :
    MeasurableSpace.comap (covHist L m) inferInstance =
      MeasurableSpace.comap (histUpTo L m) inferInstance := by
  apply le_antisymm
  · have h1 : covHist L m = covHistOfFin m ∘ histUpTo L m := by
      ext ω : 1
      rw [Function.comp_apply, ← covHistCoord_covHist L m ω, covHistOfFin_covHistCoord]
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_covHistOfFin m).comap_le
  · have h2 : histUpTo L m = covHistCoord m ∘ covHist L m := by
      ext ω i
      exact (congr_fun (covHistCoord_covHist L m ω) i).symm
    rw [h2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_covHistCoord m).comap_le

/-- Preimage bridge from `covHist L m` measurable sets to `histUpTo L m` measurable sets. -/
theorem exists_measurableSet_histUpTo_preimage_eq {Ω : Type*} {ℒ : ℕ → Type*}
    [∀ m, MeasurableSpace (ℒ m)] (L : (m : ℕ) → Ω → ℒ m) (m : ℕ)
    {D : Set (CovHist ℒ m)} (hD : MeasurableSet D) :
    ∃ D' : Set ((i : Fin (m + 1)) → ℒ i.1), MeasurableSet D' ∧
      covHist L m ⁻¹' D = histUpTo L m ⁻¹' D' := by
  refine ⟨covHistOfFin m ⁻¹' D, measurable_covHistOfFin m hD, ?_⟩
  ext ω
  simp only [mem_preimage]
  rw [← covHistCoord_covHist L m ω, covHistOfFin_covHistCoord]

/-- Preimage bridge from `histUpTo L m` measurable sets to `covHist L m` measurable sets. -/
theorem exists_measurableSet_covHist_preimage_eq {Ω : Type*} {ℒ : ℕ → Type*}
    [∀ m, MeasurableSpace (ℒ m)] (L : (m : ℕ) → Ω → ℒ m) (m : ℕ)
    {D' : Set ((i : Fin (m + 1)) → ℒ i.1)} (hD' : MeasurableSet D') :
    ∃ D : Set (CovHist ℒ m), MeasurableSet D ∧
      histUpTo L m ⁻¹' D' = covHist L m ⁻¹' D := by
  refine ⟨covHistCoord m ⁻¹' D', measurable_covHistCoord m hD', ?_⟩
  ext ω
  simp only [mem_preimage]
  rw [covHistCoord_covHist L m ω]

/-- Prefix projection $\overline{\mathbf{l}}_n \mapsto \overline{\mathbf{l}}_m$ (`m ≤ n`) on
`CovHist ℒ`, defined directly by structural recursion on `n`. -/
def covHistPrefix {ℒ : ℕ → Type*} {m : ℕ} : ∀ {n : ℕ}, m ≤ n → CovHist ℒ n → CovHist ℒ m
  | 0, h, l₀ => by
      obtain rfl : m = 0 := by omega
      exact l₀
  | n + 1, h, (lbar, l_last) =>
      if hle : m ≤ n then covHistPrefix hle lbar
      else by
        have heq : m = n + 1 := by omega
        exact heq ▸ (lbar, l_last)

@[simp]
theorem covHistPrefix_rfl {ℒ : ℕ → Type*} : ∀ {m : ℕ} (lbar : CovHist ℒ m),
    covHistPrefix (le_refl m) lbar = lbar
  | 0, _ => rfl
  | m + 1, (lbar, l_last) => by simp [covHistPrefix]; rfl

@[simp]
theorem covHistPrefix_succ {ℒ : ℕ → Type*} {m n : ℕ} (hmn : m ≤ n)
    (lbar : CovHist ℒ n) (l_last : ℒ (n + 1)) :
    covHistPrefix (Nat.le_succ_of_le hmn) (lbar, l_last) = covHistPrefix hmn lbar := by
  simp [covHistPrefix, hmn]

@[simp]
theorem covHistPrefix_covHist {Ω : Type*} {ℒ : ℕ → Type*} (L : (m : ℕ) → Ω → ℒ m) {m : ℕ} :
    ∀ {n : ℕ} (hmn : m ≤ n) (ω : Ω), covHistPrefix hmn (covHist L n ω) = covHist L m ω
  | 0, hmn, ω => by
      obtain rfl : m = 0 := by omega
      rfl
  | n + 1, hmn, ω => by
      dsimp [covHist, covHistPrefix]
      split_ifs with hle
      · exact covHistPrefix_covHist L hle ω
      · obtain rfl : m = n + 1 := by omega
        rfl

/-- Measurability of `covHistPrefix hmn`. -/
theorem measurable_covHistPrefix {ℒ : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] {m : ℕ} :
    ∀ {n : ℕ} (hmn : m ≤ n), Measurable (covHistPrefix (ℒ := ℒ) hmn)
  | 0, hmn => by
      obtain rfl : m = 0 := by omega
      exact measurable_id
  | n + 1, hmn => by
      by_cases hle : m ≤ n
      · have hfn : covHistPrefix (ℒ := ℒ) hmn =
            fun p : CovHist ℒ n × ℒ (n + 1) ↦ covHistPrefix hle p.1 := by
          ext ⟨lbar, l_last⟩ : 1
          simp [covHistPrefix, hle]
        rw [hfn]
        exact (measurable_covHistPrefix hle).comp measurable_fst
      · obtain rfl : m = n + 1 := by omega
        have hfn : covHistPrefix (ℒ := ℒ) hmn = id := by
          ext ⟨lbar, l_last⟩ : 1
          simp [covHistPrefix]
          rfl
        rw [hfn]
        exact measurable_id

end

end Papers.arxiv_2511_17379
