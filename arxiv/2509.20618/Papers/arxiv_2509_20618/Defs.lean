module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.Linarith

/-!
# Non-Sequential Gapped Dimensions, Scale-Sensitive Dimensions, and Growth Predicates

Foundational non-sequential definitions and basic API lemmas for `arXiv:2509.20618v1`:

- **Non-sequential gapped dimensions and covering numbers** (`NonseqGappedShatters`,
  `nonseqGappedDim`, `IsNonseqCover`, `nonseqCoveringNumber`, `NonseqRealGappedShatters`,
  `nonseqRealGappedDim`, `IsNonseqRealCover`, `nonseqRealCoveringNumber`).
- **Classical and fixed-scale scale-sensitive dimensions** (`NonseqScaleShatters`,
  `scaleSensitiveDim`, `NonseqFixedScaleShatters`, `fixedScaleSensitiveDim`).
- **Polylogarithmic growth predicates** (`TildeOmegaScale`, `TildeOmegaEntropy`, `TildeOmegaNat`).

## Main declarations

- `Papers.arxiv_2509_20618.NonseqGappedShatters`,
  `Papers.arxiv_2509_20618.HasNonseqGappedDimGe`,
  `Papers.arxiv_2509_20618.nonseqGappedDim`
- `Papers.arxiv_2509_20618.IsNonseqCover`,
  `Papers.arxiv_2509_20618.nonseqCoveringNumber`
- `Papers.arxiv_2509_20618.NonseqRealGappedShatters`,
  `Papers.arxiv_2509_20618.HasNonseqRealGappedDimGe`,
  `Papers.arxiv_2509_20618.nonseqRealGappedDim`
- `Papers.arxiv_2509_20618.IsNonseqRealCover`,
  `Papers.arxiv_2509_20618.nonseqRealCoveringNumber`
- `Papers.arxiv_2509_20618.NonseqScaleShatters`,
  `Papers.arxiv_2509_20618.HasNonseqScaleDimGe`,
  `Papers.arxiv_2509_20618.scaleSensitiveDim`
- `Papers.arxiv_2509_20618.NonseqFixedScaleShatters`,
  `Papers.arxiv_2509_20618.HasNonseqFixedScaleDimGe`,
  `Papers.arxiv_2509_20618.fixedScaleSensitiveDim`,
  `Papers.arxiv_2509_20618.fixedScaleSensitiveDim_le_scaleSensitiveDim`
- `Papers.arxiv_2509_20618.TildeOmegaScale`,
  `Papers.arxiv_2509_20618.TildeOmegaEntropy`,
  `Papers.arxiv_2509_20618.TildeOmegaNat`

## Source correspondence

Sections 1–2 and Appendix A.4 of `arXiv:2509.20618v1`
(`natarajan.tex`):
- Notation (`natarajan.tex:102`): `TildeOmegaScale`, `TildeOmegaEntropy`, `TildeOmegaNat`.
- `\label{def: non-sequential-finite}` (`L114-121`): `NonseqGappedShatters`, `nonseqGappedDim`.
- Finite-alphabet non-sequential covering (`L126-130`): `IsNonseqCover`, `nonseqCoveringNumber`.
- `\label{def: non-sequential-real}` (`L144-151`): `NonseqRealGappedShatters`,
  `nonseqRealGappedDim`.
- `\label{sec: def-nonsequential-covering}` (`L163-167`): `IsNonseqRealCover`,
  `nonseqRealCoveringNumber`.
- `\label{def: nonsequential-fat}` (`L183-187`): `NonseqScaleShatters`, `scaleSensitiveDim`.
- `\label{def: fixed-scale dim}` (`L570-574`): `NonseqFixedScaleShatters`,
  `fixedScaleSensitiveDim`.

## Formalization Notes

- **Scale and packing repairs (`README.md#formalization-notes` items 2–3)**: Notation
  (`natarajan.tex:102`) defines
  `\tilde{\Omega}` for all `α > 0` with `log(n / α)`, which vanishes at `α = n` and collapses
  bounded classes `F ⊆ [-1, 1]^X` to `0` for `α > 2`; moreover, at `n = 1`, covering numbers
  satisfy `log N_∞ ≤ log(2 / α)`, making `TildeOmegaScale` uninhabited on bounded classes for
  `p > 0`. `TildeOmegaScale` restricts `α ∈ (0, α₀]` with `α₀ ∈ (0, 2]` and replaces
  `log(n / α)` by `log(2 e n / α) ≥ 1`, `TildeOmegaEntropy` adds the sample-consistent packing
  regime `α^(-p) ≤ n`, and `TildeOmegaNat` uses `log(e n) ≥ 1`.
- **Minor typos (`README.md#formalization-notes` item 6)**: `natarajan.tex:184` prints `t ∈ [n]`
  instead of `t ∈ [d]`
  in `\label{def: nonsequential-fat}` (and `L166` prints `"smallest sequential cover"` in
  `\label{sec: def-nonsequential-covering}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset Filter Real Set

/-! ### Internal Lattice Helpers -/

section Helpers

private lemma le_sSup_natDim {P : ℕ → Prop} {d : ℕ} (h : P d) :
    (d : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } := le_sSup ⟨d, rfl, h⟩

private lemma sSup_natDim_le_nat_iff {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) {d : ℕ} :
    sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ≤ (d : ℕ∞) ↔ ¬ P (d + 1) :=
  ⟨fun hle hsucc ↦ Nat.not_succ_le_self d (Nat.cast_le.mp ((le_sSup_natDim hsucc).trans hle)),
   fun hnot ↦ sSup_le fun _ ⟨_, hm, hPm⟩ ↦
     hm ▸ Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ hnot (hanti hlt hPm))⟩

private lemma succ_natCast_le_sSup_natDim_iff {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) {d : ℕ} :
    ((d + 1 : ℕ) : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ↔ P (d + 1) := by
  rw [← not_iff_not, not_le, Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff,
    sSup_natDim_le_nat_iff hanti]

private lemma natCast_le_sSup_natDim_iff {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ↔ P d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  exact succ_natCast_le_sSup_natDim_iff hanti

private lemma natCast_le_sSup_natDim_iff_of_zero {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) (h0 : P 0) (d : ℕ) :
    (d : ℕ∞) ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ↔ P d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using h0
  · exact natCast_le_sSup_natDim_iff hanti hd

private lemma sSup_natDim_mono {P Q : ℕ → Prop} (h : ∀ d, P d → Q d) :
    sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } ≤ sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ Q m } :=
  sSup_le_sSup fun _ ⟨d, hEq, hd⟩ ↦ ⟨d, hEq, h d hd⟩

private lemma sSup_natDim_eq_zero_of_not_one {P : ℕ → Prop}
    (hanti : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → P d₂ → P d₁) (h1 : ¬ P 1) :
    sSup { n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m } = 0 :=
  le_antisymm ((sSup_natDim_le_nat_iff hanti).mpr h1) bot_le

private def restrictBool {d d' : ℕ} (e : Fin d' ↪ Fin d) (ε' : Fin d' → Bool) : Fin d → Bool :=
  let _ := Classical.propDecidable; fun t ↦ if ht : ∃ t', e t' = t then ε' ht.choose else false

private lemma restrictBool_apply {d d' : ℕ} (e : Fin d' ↪ Fin d) (ε' : Fin d' → Bool)
    (t' : Fin d') : restrictBool e ε' (e t') = ε' t' := by
  let _ := Classical.propDecidable; dsimp only [restrictBool]
  split_ifs with h
  · rw [e.injective h.choose_spec]
  · exact False.elim (h ⟨t', rfl⟩)

end Helpers

/-! ### 1. Non-Sequential Gapped Dimensions and Covering Numbers -/

section NonseqDefs

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Non-sequential `α`-gapped shattering of `x : Fin d → X` by `F ⊆ (X → Y)`: `x` is injective
and there exists `s : Fin d → Y × Y` with `α ≤ dist (s t).2 (s t).1` such that every sign
pattern `ε : Fin d → Bool` is realized on `x` by some `f ∈ F`. -/
def NonseqGappedShatters (F : Set (X → Y)) (α : ℝ) (d : ℕ) (x : Fin d → X) : Prop :=
  Function.Injective x ∧ ∃ s : Fin d → Y × Y, (∀ t, α ≤ dist (s t).2 (s t).1) ∧
    ∀ ε : Fin d → Bool, ∃ f ∈ F, ∀ t, f (x t) = if ε t then (s t).2 else (s t).1

/-- Definitional unfolding of `NonseqGappedShatters`. -/
lemma nonseqGappedShatters_def (F : Set (X → Y)) (α : ℝ) (d : ℕ) (x : Fin d → X) :
    NonseqGappedShatters F α d x = (Function.Injective x ∧ ∃ s : Fin d → Y × Y,
      (∀ t, α ≤ dist (s t).2 (s t).1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F, ∀ t, f (x t) = if ε t then (s t).2 else (s t).1) := by rfl

/-- Equivalence characterization of `NonseqGappedShatters`. -/
@[simp, grind =]
theorem nonseqGappedShatters_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} {x : Fin d → X} :
    NonseqGappedShatters F α d x ↔ Function.Injective x ∧
      ∃ s : Fin d → Y × Y, (∀ t, α ≤ dist (s t).2 (s t).1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F, ∀ t, f (x t) = if ε t then (s t).2 else (s t).1 := by rfl

/-- Monotonicity of `NonseqGappedShatters` in `F`. -/
theorem NonseqGappedShatters.mono_set {F G : Set (X → Y)} (hsub : F ⊆ G) {α : ℝ} {d : ℕ}
    {x : Fin d → X} (h : NonseqGappedShatters F α d x) : NonseqGappedShatters G α d x :=
  ⟨h.1, let ⟨s, hs, hr⟩ := h.2; ⟨s, hs, fun ε ↦ let ⟨f, hf, he⟩ := hr ε; ⟨f, hsub hf, he⟩⟩⟩

/-- Antitonicity of `NonseqGappedShatters` in `α`. -/
theorem NonseqGappedShatters.anti_alpha {F : Set (X → Y)} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {d : ℕ}
    {x : Fin d → X} (h : NonseqGappedShatters F α₂ d x) : NonseqGappedShatters F α₁ d x :=
  ⟨h.1, let ⟨s, hs, hr⟩ := h.2; ⟨s, fun t ↦ hα.trans (hs t), hr⟩⟩

/-- Restriction of `NonseqGappedShatters` along `Fin d' ↪ Fin d`. -/
theorem NonseqGappedShatters.comp_embedding {F : Set (X → Y)} {α : ℝ} {d d' : ℕ}
    (e : Fin d' ↪ Fin d) {x : Fin d → X} (h : NonseqGappedShatters F α d x) :
    NonseqGappedShatters F α d' (x ∘ e) := by
  obtain ⟨hx, s, hs, hreal⟩ := h
  refine ⟨hx.comp e.injective, fun t' ↦ s (e t'), fun t' ↦ hs (e t'), fun ε' ↦ ?_⟩
  obtain ⟨f, hf, hEq⟩ := hreal (restrictBool e ε')
  exact ⟨f, hf, fun t' ↦ by simpa [restrictBool_apply] using hEq (e t')⟩

/-- Existence of an `α`-gapped shattered `d`-tuple in `F`. -/
def HasNonseqGappedDimGe (F : Set (X → Y)) (α : ℝ) (d : ℕ) : Prop :=
  ∃ x : Fin d → X, NonseqGappedShatters F α d x

/-- Definitional unfolding of `HasNonseqGappedDimGe`. -/
lemma hasNonseqGappedDimGe_def (F : Set (X → Y)) (α : ℝ) (d : ℕ) :
    HasNonseqGappedDimGe F α d = ∃ x : Fin d → X, NonseqGappedShatters F α d x := by rfl

/-- Equivalence characterization of `HasNonseqGappedDimGe`. -/
@[simp, grind =]
theorem hasNonseqGappedDimGe_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} :
    HasNonseqGappedDimGe F α d ↔ ∃ x : Fin d → X, NonseqGappedShatters F α d x := by rfl

/-- Monotonicity of `HasNonseqGappedDimGe` in `F`. -/
theorem HasNonseqGappedDimGe.mono_set {F G : Set (X → Y)} (hsub : F ⊆ G) {α : ℝ} {d : ℕ}
    (h : HasNonseqGappedDimGe F α d) : HasNonseqGappedDimGe G α d :=
  let ⟨x, hx⟩ := h; ⟨x, hx.mono_set hsub⟩

/-- Antitonicity of `HasNonseqGappedDimGe` in `α`. -/
theorem HasNonseqGappedDimGe.anti_alpha {F : Set (X → Y)} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {d : ℕ}
    (h : HasNonseqGappedDimGe F α₂ d) : HasNonseqGappedDimGe F α₁ d :=
  let ⟨x, hx⟩ := h; ⟨x, hx.anti_alpha hα⟩

/-- Downward closure of `HasNonseqGappedDimGe` in `d`. -/
theorem HasNonseqGappedDimGe.anti_dim {F : Set (X → Y)} {α : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasNonseqGappedDimGe F α d₂) : HasNonseqGappedDimGe F α d₁ :=
  let ⟨x, hx⟩ := h; ⟨x ∘ Fin.castLE hd, hx.comp_embedding (Fin.castLEEmb hd)⟩

/-- At `d = 0`, `HasNonseqGappedDimGe` holds iff `F` is nonempty. -/
theorem hasNonseqGappedDimGe_zero_iff {F : Set (X → Y)} {α : ℝ} :
    HasNonseqGappedDimGe F α 0 ↔ F.Nonempty :=
  ⟨fun ⟨_, _, _, _, hr⟩ ↦ let ⟨f, hf, _⟩ := hr Fin.elim0; ⟨f, hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, Fin.elim0, fun i ↦ Fin.elim0 i,
     fun _ ↦ ⟨f, hf, fun i ↦ Fin.elim0 i⟩⟩⟩

/-- Non-sequential `α`-gapped dimension `d_non(F, α) ∈ ℕ∞`, the supremum of `d` admitting an
`α`-gapped shattered `d`-tuple in `F`. -/
def nonseqGappedDim (F : Set (X → Y)) (α : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqGappedDimGe F α d }

/-- Definitional unfolding of `nonseqGappedDim`. -/
lemma nonseqGappedDim_def (F : Set (X → Y)) (α : ℝ) :
    nonseqGappedDim F α = sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqGappedDimGe F α d } := by rfl

/-- Shattering a `d`-tuple gives `(d : ℕ∞) ≤ nonseqGappedDim F α`. -/
theorem HasNonseqGappedDimGe.le_nonseqGappedDim {F : Set (X → Y)} {α : ℝ} {d : ℕ}
    (h : HasNonseqGappedDimGe F α d) : (d : ℕ∞) ≤ nonseqGappedDim F α := le_sSup_natDim h

/-- Upper bound `nonseqGappedDim F α ≤ d` iff no `(d + 1)`-tuple is shattered. -/
theorem nonseqGappedDim_le_nat_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} :
    nonseqGappedDim F α ≤ (d : ℕ∞) ↔ ¬ HasNonseqGappedDimGe F α (d + 1) :=
  sSup_natDim_le_nat_iff HasNonseqGappedDimGe.anti_dim

/-- Lower bound `(d : ℕ∞) ≤ nonseqGappedDim F α` for `1 ≤ d`. -/
theorem natCast_le_nonseqGappedDim_iff {F : Set (X → Y)} {α : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ nonseqGappedDim F α ↔ HasNonseqGappedDimGe F α d :=
  natCast_le_sSup_natDim_iff HasNonseqGappedDimGe.anti_dim hd

/-- Lower bound `(d : ℕ∞) ≤ nonseqGappedDim F α` for nonempty `F`. -/
theorem natCast_le_nonseqGappedDim_iff_of_nonempty {F : Set (X → Y)} (hF : F.Nonempty) (α : ℝ)
    (d : ℕ) : (d : ℕ∞) ≤ nonseqGappedDim F α ↔ HasNonseqGappedDimGe F α d :=
  natCast_le_sSup_natDim_iff_of_zero HasNonseqGappedDimGe.anti_dim
    (hasNonseqGappedDimGe_zero_iff.mpr hF) d

/-- Monotonicity of `nonseqGappedDim` in `F`. -/
theorem nonseqGappedDim_mono_set {F G : Set (X → Y)} (hsub : F ⊆ G) (α : ℝ) :
    nonseqGappedDim F α ≤ nonseqGappedDim G α := sSup_natDim_mono fun _ h ↦ h.mono_set hsub

/-- Antitonicity of `nonseqGappedDim` in `α`. -/
theorem nonseqGappedDim_anti_alpha (F : Set (X → Y)) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    nonseqGappedDim F α₂ ≤ nonseqGappedDim F α₁ := sSup_natDim_mono fun _ h ↦ h.anti_alpha hα

/-- The empty class has `nonseqGappedDim ∅ α = 0`. -/
@[simp, grind =]
theorem nonseqGappedDim_empty (α : ℝ) : nonseqGappedDim (∅ : Set (X → Y)) α = 0 :=
  sSup_natDim_eq_zero_of_not_one HasNonseqGappedDimGe.anti_dim
    fun ⟨_, _, _, _, hr⟩ ↦ notMem_empty _ (hr (fun _ ↦ false)).choose_spec.1

/-- Non-sequential `ℓ_∞` `α`-cover `V : Finset (Fin n → Y)` of `F` on `x : Fin n → X`: every
`f ∈ F` lies within `dist ≤ α` of some `v ∈ V` at every coordinate `t`. -/
def IsNonseqCover (F : Set (X → Y)) {n : ℕ} (x : Fin n → X) (α : ℝ)
    (V : Finset (Fin n → Y)) : Prop :=
  ∀ f ∈ F, ∃ v ∈ V, ∀ t : Fin n, dist (f (x t)) (v t) ≤ α

/-- Definitional unfolding of `IsNonseqCover`. -/
lemma isNonseqCover_def (F : Set (X → Y)) {n : ℕ} (x : Fin n → X) (α : ℝ)
    (V : Finset (Fin n → Y)) :
    IsNonseqCover F x α V = (∀ f ∈ F, ∃ v ∈ V, ∀ t : Fin n, dist (f (x t)) (v t) ≤ α) := by rfl

/-- Equivalence characterization of `IsNonseqCover`. -/
@[simp, grind =]
theorem isNonseqCover_iff {F : Set (X → Y)} {n : ℕ} {x : Fin n → X} {α : ℝ}
    {V : Finset (Fin n → Y)} :
    IsNonseqCover F x α V ↔ ∀ f ∈ F, ∃ v ∈ V, ∀ t : Fin n, dist (f (x t)) (v t) ≤ α := by rfl

/-- Non-sequential `ℓ_∞` covering number `N_∞(F, x, α) ∈ ℕ∞`, the minimum cardinality of a
finite `ℓ_∞` `α`-cover of `F` on `x`. -/
def nonseqCoveringNumber (F : Set (X → Y)) {n : ℕ} (x : Fin n → X) (α : ℝ) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ V : Finset (Fin n → Y), k = V.card ∧ IsNonseqCover F x α V }

/-- Definitional unfolding of `nonseqCoveringNumber`. -/
lemma nonseqCoveringNumber_def (F : Set (X → Y)) {n : ℕ} (x : Fin n → X) (α : ℝ) :
    nonseqCoveringNumber F x α =
      sInf { k : ℕ∞ | ∃ V : Finset (Fin n → Y), k = V.card ∧ IsNonseqCover F x α V } := by rfl

/-- Every finite cover bounds `nonseqCoveringNumber` above. -/
theorem nonseqCoveringNumber_le_card {F : Set (X → Y)} {n : ℕ} {x : Fin n → X} {α : ℝ}
    {V : Finset (Fin n → Y)} (hV : IsNonseqCover F x α V) :
    nonseqCoveringNumber F x α ≤ V.card := sInf_le ⟨V, rfl, hV⟩

/-- The empty class has `nonseqCoveringNumber ∅ x α = 0`. -/
@[simp, grind =]
theorem nonseqCoveringNumber_empty {n : ℕ} (x : Fin n → X) (α : ℝ) :
    nonseqCoveringNumber (∅ : Set (X → Y)) x α = 0 :=
  le_antisymm (sInf_le ⟨∅, rfl, fun _ hf ↦ False.elim (notMem_empty _ hf)⟩) bot_le

/-- Real-valued non-sequential `(α, β)`-gapped shattering of `x : Fin d → X` by `F` with
respect to an arbitrary cost `c : ℝ → ℝ → ℝ`: `x` is injective and there exists a witness
`s : Fin d → ℝ × ℝ` with entries in `[-1, 1]` and `α ≤ c (s t).2 (s t).1` such that every
`ε : Fin d → Bool` has some `f ∈ F` with `c (f (x t)) (if ε t then (s t).2 else (s t).1) ≤ β`.
-/
def NonseqRealGappedShatters (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) (d : ℕ)
    (x : Fin d → X) : Prop :=
  Function.Injective x ∧ ∃ s : Fin d → ℝ × ℝ,
    (∀ t, (s t).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (s t).2 ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ t, α ≤ c (s t).2 (s t).1) ∧
    ∀ ε : Fin d → Bool, ∃ f ∈ F, ∀ t, c (f (x t)) (if ε t then (s t).2 else (s t).1) ≤ β

/-- Definitional unfolding of `NonseqRealGappedShatters`. -/
lemma nonseqRealGappedShatters_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) (d : ℕ)
    (x : Fin d → X) :
    NonseqRealGappedShatters c F α β d x = (Function.Injective x ∧ ∃ s : Fin d → ℝ × ℝ,
      (∀ t, (s t).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (s t).2 ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t, α ≤ c (s t).2 (s t).1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F,
        ∀ t, c (f (x t)) (if ε t then (s t).2 else (s t).1) ≤ β) := by rfl

/-- Equivalence characterization of `NonseqRealGappedShatters`. -/
@[simp, grind =]
theorem nonseqRealGappedShatters_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ}
    {x : Fin d → X} : NonseqRealGappedShatters c F α β d x ↔
      Function.Injective x ∧ ∃ s : Fin d → ℝ × ℝ,
      (∀ t, (s t).1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (s t).2 ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t, α ≤ c (s t).2 (s t).1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F,
        ∀ t, c (f (x t)) (if ε t then (s t).2 else (s t).1) ≤ β := by rfl

/-- Restriction of `NonseqRealGappedShatters` along `Fin d' ↪ Fin d`. -/
theorem NonseqRealGappedShatters.comp_embedding {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)}
    {α β : ℝ} {d d' : ℕ} (e : Fin d' ↪ Fin d) {x : Fin d → X}
    (h : NonseqRealGappedShatters c F α β d x) : NonseqRealGappedShatters c F α β d' (x ∘ e) := by
  obtain ⟨hx, s, hsI, hsα, hreal⟩ := h
  refine ⟨hx.comp e.injective, fun t' ↦ s (e t'), fun t' ↦ hsI (e t'), fun t' ↦ hsα (e t'),
    fun ε' ↦ ?_⟩
  obtain ⟨f, hf, hle⟩ := hreal (restrictBool e ε')
  exact ⟨f, hf, fun t' ↦ by simpa [restrictBool_apply] using hle (e t')⟩

/-- Existence of an `(α, β)`-gapped shattered `d`-tuple in `F`. -/
def HasNonseqRealGappedDimGe (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) (d : ℕ) : Prop :=
  ∃ x : Fin d → X, NonseqRealGappedShatters c F α β d x

/-- Definitional unfolding of `HasNonseqRealGappedDimGe`. -/
lemma hasNonseqRealGappedDimGe_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) (d : ℕ) :
    HasNonseqRealGappedDimGe c F α β d =
      ∃ x : Fin d → X, NonseqRealGappedShatters c F α β d x := by rfl

/-- Equivalence characterization of `HasNonseqRealGappedDimGe`. -/
@[simp, grind =]
theorem hasNonseqRealGappedDimGe_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ} :
    HasNonseqRealGappedDimGe c F α β d ↔
      ∃ x : Fin d → X, NonseqRealGappedShatters c F α β d x := by rfl

/-- Downward closure of `HasNonseqRealGappedDimGe` in `d`. -/
theorem HasNonseqRealGappedDimGe.anti_dim {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)}
    {α β : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : HasNonseqRealGappedDimGe c F α β d₂) :
    HasNonseqRealGappedDimGe c F α β d₁ :=
  let ⟨x, hx⟩ := h; ⟨x ∘ Fin.castLE hd, hx.comp_embedding (Fin.castLEEmb hd)⟩

/-- Non-sequential `(α, β)`-gapped scale-sensitive dimension `d_non(F, α, β) ∈ ℕ∞` with respect
to cost `c : ℝ → ℝ → ℝ`, the supremum of `d` admitting an `(α, β)`-gapped shattered `d`-tuple.
-/
def nonseqRealGappedDim (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqRealGappedDimGe c F α β d }

/-- Definitional unfolding of `nonseqRealGappedDim`. -/
lemma nonseqRealGappedDim_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α β : ℝ) :
    nonseqRealGappedDim c F α β =
      sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqRealGappedDimGe c F α β d } := by rfl

/-- Shattering a `d`-tuple gives `(d : ℕ∞) ≤ nonseqRealGappedDim c F α β`. -/
theorem HasNonseqRealGappedDimGe.le_nonseqRealGappedDim {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)}
    {α β : ℝ} {d : ℕ} (h : HasNonseqRealGappedDimGe c F α β d) :
    (d : ℕ∞) ≤ nonseqRealGappedDim c F α β := le_sSup_natDim h

/-- Upper bound `nonseqRealGappedDim c F α β ≤ d` iff no `(d + 1)`-tuple is shattered. -/
theorem nonseqRealGappedDim_le_nat_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ} {d : ℕ} :
    nonseqRealGappedDim c F α β ≤ (d : ℕ∞) ↔ ¬ HasNonseqRealGappedDimGe c F α β (d + 1) :=
  sSup_natDim_le_nat_iff HasNonseqRealGappedDimGe.anti_dim

/-- Lower bound `(d : ℕ∞) ≤ nonseqRealGappedDim c F α β` for `1 ≤ d`. -/
theorem natCast_le_nonseqRealGappedDim_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {α β : ℝ}
    {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ nonseqRealGappedDim c F α β ↔ HasNonseqRealGappedDimGe c F α β d :=
  natCast_le_sSup_natDim_iff HasNonseqRealGappedDimGe.anti_dim hd

/-- Antitonicity of `nonseqRealGappedDim` in `α`. -/
theorem nonseqRealGappedDim_anti_alpha (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (β : ℝ) : nonseqRealGappedDim c F α₂ β ≤ nonseqRealGappedDim c F α₁ β :=
  sSup_natDim_mono fun _ ⟨x, hx, s, hI, hs, hr⟩ ↦
    ⟨x, hx, s, hI, fun t ↦ hα.trans (hs t), hr⟩

/-- Monotonicity of `nonseqRealGappedDim` in `β`. -/
theorem nonseqRealGappedDim_mono_beta (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) (α : ℝ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) : nonseqRealGappedDim c F α β₁ ≤ nonseqRealGappedDim c F α β₂ :=
  sSup_natDim_mono fun _ ⟨x, hx, s, hI, hs, hr⟩ ↦
    ⟨x, hx, s, hI, hs, fun ε ↦ let ⟨f, hf, hb⟩ := hr ε; ⟨f, hf, fun t ↦ (hb t).trans hβ⟩⟩

/-- Real-valued non-sequential `ℓ_∞` `α`-cover `V` in `[-1, 1]^n` of `F` on `x` with respect
to cost `c : ℝ → ℝ → ℝ`. -/
def IsNonseqRealCover (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : Fin n → X) (α : ℝ)
    (V : Finset (Fin n → ℝ)) : Prop :=
  (∀ v ∈ V, ∀ t : Fin n, v t ∈ Set.Icc (-1 : ℝ) 1) ∧
  ∀ f ∈ F, ∃ v ∈ V, ∀ t : Fin n, c (f (x t)) (v t) ≤ α

/-- Definitional unfolding of `IsNonseqRealCover`. -/
lemma isNonseqRealCover_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : Fin n → X)
    (α : ℝ) (V : Finset (Fin n → ℝ)) :
    IsNonseqRealCover c F x α V = ((∀ v ∈ V, ∀ t : Fin n, v t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ f ∈ F, ∃ v ∈ V, ∀ t : Fin n, c (f (x t)) (v t) ≤ α) := by rfl

/-- Equivalence characterization of `IsNonseqRealCover`. -/
@[simp, grind =]
theorem isNonseqRealCover_iff {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {n : ℕ} {x : Fin n → X} {α : ℝ}
    {V : Finset (Fin n → ℝ)} :
    IsNonseqRealCover c F x α V ↔ (∀ v ∈ V, ∀ t : Fin n, v t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ f ∈ F, ∃ v ∈ V, ∀ t : Fin n, c (f (x t)) (v t) ≤ α := by rfl

/-- Real-valued non-sequential `ℓ_∞` covering number `N_{c, ∞}(F, x, α) ∈ ℕ∞` with respect to
cost `c : ℝ → ℝ → ℝ`. -/
def nonseqRealCoveringNumber (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : Fin n → X)
    (α : ℝ) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ V : Finset (Fin n → ℝ), k = V.card ∧ IsNonseqRealCover c F x α V }

/-- Definitional unfolding of `nonseqRealCoveringNumber`. -/
lemma nonseqRealCoveringNumber_def (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ} (x : Fin n → X)
    (α : ℝ) :
    nonseqRealCoveringNumber c F x α =
      sInf { k : ℕ∞ | ∃ V : Finset (Fin n → ℝ), k = V.card ∧ IsNonseqRealCover c F x α V } := by
  rfl

/-- Every finite real cover bounds `nonseqRealCoveringNumber` above. -/
theorem nonseqRealCoveringNumber_le_card {c : ℝ → ℝ → ℝ} {F : Set (X → ℝ)} {n : ℕ}
    {x : Fin n → X} {α : ℝ} {V : Finset (Fin n → ℝ)} (hV : IsNonseqRealCover c F x α V) :
    nonseqRealCoveringNumber c F x α ≤ V.card := sInf_le ⟨V, rfl, hV⟩

/-- Antitonicity of `nonseqRealCoveringNumber` in `α`. -/
theorem nonseqRealCoveringNumber_anti_alpha (c : ℝ → ℝ → ℝ) (F : Set (X → ℝ)) {n : ℕ}
    (x : Fin n → X) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    nonseqRealCoveringNumber c F x α₂ ≤ nonseqRealCoveringNumber c F x α₁ :=
  le_sInf fun _ ⟨_, hV, hI, hc⟩ ↦ hV ▸ nonseqRealCoveringNumber_le_card
    ⟨hI, fun f hf ↦ let ⟨v, hv, ht⟩ := hc f hf; ⟨v, hv, fun t ↦ (ht t).trans hα⟩⟩

end NonseqDefs

/-! ### 2. Classical and Fixed-Scale Scale-Sensitive Dimensions -/

section ScaleSensitiveDefs

variable {X : Type*}

/-- Classical non-sequential `α`-fat shattering of `x : Fin d → X` by `F` via a witness
`s : Fin d → ℝ` with entries in `[-1, 1]`. -/
def NonseqScaleShatters (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) (x : Fin d → X) : Prop :=
  Function.Injective x ∧ ∃ s : Fin d → ℝ, (∀ t, s t ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ ε : Fin d → Bool, ∃ f ∈ F,
      ∀ t, (if ε t then (1 : ℝ) else -1) * (f (x t) - s t) ≥ α / 2

/-- Definitional unfolding of `NonseqScaleShatters`. -/
lemma nonseqScaleShatters_def (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) (x : Fin d → X) :
    NonseqScaleShatters F α d x = (Function.Injective x ∧ ∃ s : Fin d → ℝ,
      (∀ t, s t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F,
        ∀ t, (if ε t then (1 : ℝ) else -1) * (f (x t) - s t) ≥ α / 2) := by rfl

/-- Equivalence characterization of `NonseqScaleShatters`. -/
@[simp, grind =]
theorem nonseqScaleShatters_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} {x : Fin d → X} :
    NonseqScaleShatters F α d x ↔ Function.Injective x ∧ ∃ s : Fin d → ℝ,
      (∀ t, s t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F,
        ∀ t, (if ε t then (1 : ℝ) else -1) * (f (x t) - s t) ≥ α / 2 := by rfl

/-- Restriction of `NonseqScaleShatters` along `Fin d' ↪ Fin d`. -/
theorem NonseqScaleShatters.comp_embedding {F : Set (X → ℝ)} {α : ℝ} {d d' : ℕ}
    (e : Fin d' ↪ Fin d) {x : Fin d → X} (h : NonseqScaleShatters F α d x) :
    NonseqScaleShatters F α d' (x ∘ e) := by
  obtain ⟨hx, s, hs, hreal⟩ := h
  refine ⟨hx.comp e.injective, fun t' ↦ s (e t'), fun t' ↦ hs (e t'), fun ε' ↦ ?_⟩
  obtain ⟨f, hf, hge⟩ := hreal (restrictBool e ε')
  exact ⟨f, hf, fun t' ↦ by simpa [restrictBool_apply] using hge (e t')⟩

/-- Existence of an `α`-fat shattered `d`-tuple in `F`. -/
def HasNonseqScaleDimGe (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) : Prop :=
  ∃ x : Fin d → X, NonseqScaleShatters F α d x

/-- Definitional unfolding of `HasNonseqScaleDimGe`. -/
lemma hasNonseqScaleDimGe_def (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) :
    HasNonseqScaleDimGe F α d = ∃ x : Fin d → X, NonseqScaleShatters F α d x := by rfl

/-- Equivalence characterization of `HasNonseqScaleDimGe`. -/
@[simp, grind =]
theorem hasNonseqScaleDimGe_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    HasNonseqScaleDimGe F α d ↔ ∃ x : Fin d → X, NonseqScaleShatters F α d x := by rfl

/-- Downward closure of `HasNonseqScaleDimGe` in `d`. -/
theorem HasNonseqScaleDimGe.anti_dim {F : Set (X → ℝ)} {α : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasNonseqScaleDimGe F α d₂) : HasNonseqScaleDimGe F α d₁ :=
  let ⟨x, hx⟩ := h; ⟨x ∘ Fin.castLE hd, hx.comp_embedding (Fin.castLEEmb hd)⟩

/-- Classical non-sequential scale-sensitive (fat-shattering) dimension `vc(F, α) ∈ ℕ∞`. -/
def scaleSensitiveDim (F : Set (X → ℝ)) (α : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqScaleDimGe F α d }

/-- Definitional unfolding of `scaleSensitiveDim`. -/
lemma scaleSensitiveDim_def (F : Set (X → ℝ)) (α : ℝ) :
    scaleSensitiveDim F α = sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqScaleDimGe F α d } := by rfl

/-- Fat-shattering a `d`-tuple gives `(d : ℕ∞) ≤ scaleSensitiveDim F α`. -/
theorem HasNonseqScaleDimGe.le_scaleSensitiveDim {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (h : HasNonseqScaleDimGe F α d) : (d : ℕ∞) ≤ scaleSensitiveDim F α := le_sSup_natDim h

/-- Upper bound `scaleSensitiveDim F α ≤ d` iff no `(d + 1)`-tuple is fat-shattered. -/
theorem scaleSensitiveDim_le_nat_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    scaleSensitiveDim F α ≤ (d : ℕ∞) ↔ ¬ HasNonseqScaleDimGe F α (d + 1) :=
  sSup_natDim_le_nat_iff HasNonseqScaleDimGe.anti_dim

/-- Lower bound `(d : ℕ∞) ≤ scaleSensitiveDim F α` for `1 ≤ d`. -/
theorem natCast_le_scaleSensitiveDim_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ scaleSensitiveDim F α ↔ HasNonseqScaleDimGe F α d :=
  natCast_le_sSup_natDim_iff HasNonseqScaleDimGe.anti_dim hd

/-- Antitonicity of `scaleSensitiveDim` in `α`. -/
theorem scaleSensitiveDim_anti_alpha (F : Set (X → ℝ)) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    scaleSensitiveDim F α₂ ≤ scaleSensitiveDim F α₁ :=
  sSup_natDim_mono fun _ ⟨x, hx, s, hs, hr⟩ ↦
    ⟨x, hx, s, hs, fun ε ↦ let ⟨f, hf, hge⟩ := hr ε; ⟨f, hf, fun t ↦ by linarith [hge t]⟩⟩

/-- Fixed-scale `α`-shattering of `x : Fin d → X` by `F` via a `[-1, 1]`-valued witness
`s : Fin d → ℝ` achieving exact signed margin `α / 2`. -/
def NonseqFixedScaleShatters (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) (x : Fin d → X) : Prop :=
  Function.Injective x ∧ ∃ s : Fin d → ℝ, (∀ t, s t ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ ε : Fin d → Bool, ∃ f ∈ F,
      ∀ t, (if ε t then (1 : ℝ) else -1) * (f (x t) - s t) = α / 2

/-- Definitional unfolding of `NonseqFixedScaleShatters`. -/
lemma nonseqFixedScaleShatters_def (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) (x : Fin d → X) :
    NonseqFixedScaleShatters F α d x = (Function.Injective x ∧ ∃ s : Fin d → ℝ,
      (∀ t, s t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F,
        ∀ t, (if ε t then (1 : ℝ) else -1) * (f (x t) - s t) = α / 2) := by rfl

/-- Equivalence characterization of `NonseqFixedScaleShatters`. -/
@[simp, grind =]
theorem nonseqFixedScaleShatters_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} {x : Fin d → X} :
    NonseqFixedScaleShatters F α d x ↔ Function.Injective x ∧ ∃ s : Fin d → ℝ,
      (∀ t, s t ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ ε : Fin d → Bool, ∃ f ∈ F,
        ∀ t, (if ε t then (1 : ℝ) else -1) * (f (x t) - s t) = α / 2 := by rfl

/-- Fixed-scale shattering implies classical scale-sensitive shattering. -/
theorem NonseqFixedScaleShatters.to_nonseqScaleShatters {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    {x : Fin d → X} (h : NonseqFixedScaleShatters F α d x) : NonseqScaleShatters F α d x :=
  ⟨h.1, let ⟨s, hs, hr⟩ := h.2
    ⟨s, hs, fun ε ↦ let ⟨f, hf, he⟩ := hr ε; ⟨f, hf, fun t ↦ (he t).ge⟩⟩⟩

/-- Restriction of `NonseqFixedScaleShatters` along `Fin d' ↪ Fin d`. -/
theorem NonseqFixedScaleShatters.comp_embedding {F : Set (X → ℝ)} {α : ℝ} {d d' : ℕ}
    (e : Fin d' ↪ Fin d) {x : Fin d → X} (h : NonseqFixedScaleShatters F α d x) :
    NonseqFixedScaleShatters F α d' (x ∘ e) := by
  obtain ⟨hx, s, hs, hreal⟩ := h
  refine ⟨hx.comp e.injective, fun t' ↦ s (e t'), fun t' ↦ hs (e t'), fun ε' ↦ ?_⟩
  obtain ⟨f, hf, hEq⟩ := hreal (restrictBool e ε')
  exact ⟨f, hf, fun t' ↦ by simpa [restrictBool_apply] using hEq (e t')⟩

/-- Existence of a fixed-scale `α`-shattered `d`-tuple in `F`. -/
def HasNonseqFixedScaleDimGe (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) : Prop :=
  ∃ x : Fin d → X, NonseqFixedScaleShatters F α d x

/-- Definitional unfolding of `HasNonseqFixedScaleDimGe`. -/
lemma hasNonseqFixedScaleDimGe_def (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) :
    HasNonseqFixedScaleDimGe F α d = ∃ x : Fin d → X, NonseqFixedScaleShatters F α d x := by rfl

/-- Equivalence characterization of `HasNonseqFixedScaleDimGe`. -/
@[simp, grind =]
theorem hasNonseqFixedScaleDimGe_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    HasNonseqFixedScaleDimGe F α d ↔ ∃ x : Fin d → X, NonseqFixedScaleShatters F α d x := by rfl

/-- Downward closure of `HasNonseqFixedScaleDimGe` in `d`. -/
theorem HasNonseqFixedScaleDimGe.anti_dim {F : Set (X → ℝ)} {α : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasNonseqFixedScaleDimGe F α d₂) : HasNonseqFixedScaleDimGe F α d₁ :=
  let ⟨x, hx⟩ := h; ⟨x ∘ Fin.castLE hd, hx.comp_embedding (Fin.castLEEmb hd)⟩

/-- Fixed-scale non-sequential scale-sensitive dimension `vc_fix(F, α) ∈ ℕ∞`. -/
def fixedScaleSensitiveDim (F : Set (X → ℝ)) (α : ℝ) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqFixedScaleDimGe F α d }

/-- Definitional unfolding of `fixedScaleSensitiveDim`. -/
lemma fixedScaleSensitiveDim_def (F : Set (X → ℝ)) (α : ℝ) :
    fixedScaleSensitiveDim F α =
      sSup { n : ℕ∞ | ∃ d : ℕ, n = d ∧ HasNonseqFixedScaleDimGe F α d } := by rfl

/-- Fixed-scale shattering a `d`-tuple gives `(d : ℕ∞) ≤ fixedScaleSensitiveDim F α`. -/
theorem HasNonseqFixedScaleDimGe.le_fixedScaleSensitiveDim {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (h : HasNonseqFixedScaleDimGe F α d) : (d : ℕ∞) ≤ fixedScaleSensitiveDim F α :=
  le_sSup_natDim h

/-- Upper bound `fixedScaleSensitiveDim F α ≤ d` iff no `(d + 1)`-tuple is shattered. -/
theorem fixedScaleSensitiveDim_le_nat_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    fixedScaleSensitiveDim F α ≤ (d : ℕ∞) ↔ ¬ HasNonseqFixedScaleDimGe F α (d + 1) :=
  sSup_natDim_le_nat_iff HasNonseqFixedScaleDimGe.anti_dim

/-- Lower bound `(d : ℕ∞) ≤ fixedScaleSensitiveDim F α` for `1 ≤ d`. -/
theorem natCast_le_fixedScaleSensitiveDim_iff {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤ fixedScaleSensitiveDim F α ↔ HasNonseqFixedScaleDimGe F α d :=
  natCast_le_sSup_natDim_iff HasNonseqFixedScaleDimGe.anti_dim hd

/-- `fixedScaleSensitiveDim F α ≤ scaleSensitiveDim F α` always holds. -/
theorem fixedScaleSensitiveDim_le_scaleSensitiveDim (F : Set (X → ℝ)) (α : ℝ) :
    fixedScaleSensitiveDim F α ≤ scaleSensitiveDim F α :=
  sSup_natDim_mono fun _ ⟨x, hx⟩ ↦ ⟨x, hx.to_nonseqScaleShatters⟩

end ScaleSensitiveDefs

/-! ### 3. Polylogarithmic Growth Predicates -/

section GrowthPredicates

/-- Small-scale polylogarithmic lower bound `A(α, n) = \tilde{\Omega}(α^{-p})`:
there exist `α₀ ∈ (0, 2]`, `c > 0`, and `r > 0` such that
`c * α^(-p) / log^r(2 e n / α) ≤ A α n` for all `n ≥ 1` and `α ∈ (0, α₀]`. -/
def TildeOmegaScale (A : ℝ → ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
    ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ A α n

/-- Definitional unfolding of `TildeOmegaScale`. -/
lemma tildeOmegaScale_def (A : ℝ → ℕ → ℝ) (p : ℝ) :
    TildeOmegaScale A p = (∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
        c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ A α n) := by rfl

/-- Equivalence characterization of `TildeOmegaScale`. -/
@[simp, grind =]
theorem tildeOmegaScale_iff {A : ℝ → ℕ → ℝ} {p : ℝ} :
    TildeOmegaScale A p ↔ ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
        c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ A α n := by rfl

/-- Sample-consistent metric-entropy lower bound `A(α, n) = \tilde{\Omega}(α^{-p})` in the
packing regime `α^(-p) ≤ n`. -/
def TildeOmegaEntropy (A : ℝ → ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
    ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ^ (-p) ≤ n →
      c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ A α n

/-- Definitional unfolding of `TildeOmegaEntropy`. -/
lemma tildeOmegaEntropy_def (A : ℝ → ℕ → ℝ) (p : ℝ) :
    TildeOmegaEntropy A p = (∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ^ (-p) ≤ n →
        c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ A α n) := by rfl

/-- Equivalence characterization of `TildeOmegaEntropy`. -/
@[simp, grind =]
theorem tildeOmegaEntropy_iff {A : ℝ → ℕ → ℝ} {p : ℝ} :
    TildeOmegaEntropy A p ↔ ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ^ (-p) ≤ n →
        c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ A α n := by rfl

/-- Horizon polylogarithmic lower bound `G(n) = \tilde{\Omega}(n^q)`:
there exist `c > 0` and `r > 0` such that `c * n^q / log^r(e n) ≤ G n` for all `n ≥ 1`. -/
def TildeOmegaNat (G : ℕ → ℝ) (q : ℝ) : Prop :=
  ∃ c > 0, ∃ r > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ q / (Real.log (Real.exp 1 * n)) ^ r ≤ G n

/-- Definitional unfolding of `TildeOmegaNat`. -/
lemma tildeOmegaNat_def (G : ℕ → ℝ) (q : ℝ) :
    TildeOmegaNat G q = (∃ c > 0, ∃ r > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ q / (Real.log (Real.exp 1 * n)) ^ r ≤ G n) := by rfl

/-- Equivalence characterization of `TildeOmegaNat`. -/
@[simp, grind =]
theorem tildeOmegaNat_iff {G : ℕ → ℝ} {q : ℝ} :
    TildeOmegaNat G q ↔ ∃ c > 0, ∃ r > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ q / (Real.log (Real.exp 1 * n)) ^ r ≤ G n := by rfl

end GrowthPredicates

end Papers.arxiv_2509_20618
