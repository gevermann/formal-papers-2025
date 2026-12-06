module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.Activation
public import Papers.arxiv_2502_11016.Defs
public import Papers.arxiv_2502_11016.PermIrreducible
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Standing Hypotheses, Comparison Matrices, and Joint Non-Vacuity Witness

Coefficient suprema and superior limits (`aSup`, `bSup`, `cSup`, `aLimsup`, `bLimsup`, `cLimsup`),
standing hypotheses `(H1)`–`(H6*)` and `(H6†)`, system Z-matrices `mPlus` and `mHat` with
entrywise comparison `mPlus_le_mHat`, and a concrete `Fin 2` non-degenerate witness satisfying all
hypotheses jointly, corresponding to Section 3 of `arXiv:2502.11016v1`:

1. Coefficient bounds `aSup`, `bSup`, `cSup`, `aLimsup`, `bLimsup`, `cLimsup` and monotonicity /
   guardedness properties under `(H1)` and `(H3)`.
2. Standing hypotheses `SatisfiesH1`–`SatisfiesH5`, `SatisfiesH6`, `SatisfiesH6Star`,
   `SatisfiesBoundedH6Star`, and `SatisfiesH6Dagger`.
3. Diagonal leakage and comparison matrices `dPlus`, `mPlus`, `dHat`, `mHat`, Z-matrix proofs, and
   `mPlus_le_mHat`.
4. Non-degenerate `n = 2, P = 1` witness `exists_discreteHopfieldSystem_two_satisfying_all`.

## Main declarations

* `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.aSup`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.bSup`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.cSup`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.aLimsup`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.bLimsup`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.cLimsup`.
* `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH1`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH2`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH3`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH4`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH5`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH6`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH6Star`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesBoundedH6Star`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.SatisfiesH6Dagger`.
* `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.dPlus`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.mPlus`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.dHat`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.mHat`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.isZMatrix_mPlus`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.isZMatrix_mHat`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.mPlus_le_mHat`.
* `Papers.arxiv_2502_11016.exists_discreteHopfieldSystem_two_satisfying_all`.

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 3:
* Standing hypotheses `(H1)`–`(H6*)` (lines 224–265): `SatisfiesH1`–`SatisfiesH6Star` and
  `SatisfiesBoundedH6Star`.
* Equations (4)–(7) (lines 270–287): `aSup`, `bSup`, `cSup`, `aLimsup`,
  `bLimsup`,
  `cLimsup`, `dPlus`, `mPlus`, `dHat`, `mHat`, `mPlus_le_mHat`.
* Hypothesis `(H6†)` (lines 678–684): `SatisfiesH6Dagger`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix Topology

namespace DiscreteHopfieldSystem

section HypothesesAndMatrices

variable {n P : ℕ}

/-- Supremum `a_i^+ = ⨆ m : ℕ, |a_i(m)|` of the `i`-th leakage magnitude. -/
noncomputable def aSup (sys : DiscreteHopfieldSystem n P) (i : Fin n) : ℝ := ⨆ m : ℕ, |sys.a i m|

/-- Definitional expansion of `aSup`. -/
theorem aSup_def (sys : DiscreteHopfieldSystem n P) (i : Fin n) :
    sys.aSup i = ⨆ m : ℕ, |sys.a i m| := by rfl

/-- Supremum `b_{ijp}^+ = ⨆ m : ℕ, |b_{ijp}(m)|` of the `(i, j, p)` discrete-delay weight. -/
noncomputable def bSup (sys : DiscreteHopfieldSystem n P) (i j : Fin n) (p : Fin P) : ℝ :=
  ⨆ m : ℕ, |sys.b i j p m|

/-- Definitional expansion of `bSup`. -/
theorem bSup_def (sys : DiscreteHopfieldSystem n P) (i j : Fin n) (p : Fin P) :
    sys.bSup i j p = ⨆ m : ℕ, |sys.b i j p m| := by rfl

/-- Supremum `c_{ij}^+ = ⨆ m : ℕ, |c_{ij}(m)|` of the `(i, j)` distributed-delay weight. -/
noncomputable def cSup (sys : DiscreteHopfieldSystem n P) (i j : Fin n) : ℝ :=
  ⨆ m : ℕ, |sys.c i j m|

/-- Definitional expansion of `cSup`. -/
theorem cSup_def (sys : DiscreteHopfieldSystem n P) (i j : Fin n) :
    sys.cSup i j = ⨆ m : ℕ, |sys.c i j m| := by rfl

/-- Superior limit `â_i = limsup_{m → ∞} |a_i(m)|` of the `i`-th leakage magnitude. -/
noncomputable def aLimsup (sys : DiscreteHopfieldSystem n P) (i : Fin n) : ℝ :=
  Filter.limsup (fun m : ℕ ↦ |sys.a i m|) Filter.atTop

/-- Definitional expansion of `aLimsup`. -/
theorem aLimsup_def (sys : DiscreteHopfieldSystem n P) (i : Fin n) :
    sys.aLimsup i = Filter.limsup (fun m : ℕ ↦ |sys.a i m|) Filter.atTop := by rfl

/-- Superior limit `b̂_{ijp} = limsup_{m → ∞} |b_{ijp}(m)|`. -/
noncomputable def bLimsup (sys : DiscreteHopfieldSystem n P) (i j : Fin n) (p : Fin P) : ℝ :=
  Filter.limsup (fun m : ℕ ↦ |sys.b i j p m|) Filter.atTop

/-- Definitional expansion of `bLimsup`. -/
theorem bLimsup_def (sys : DiscreteHopfieldSystem n P) (i j : Fin n) (p : Fin P) :
    sys.bLimsup i j p = Filter.limsup (fun m : ℕ ↦ |sys.b i j p m|) Filter.atTop := by rfl

/-- Superior limit `ĉ_{ij} = limsup_{m → ∞} |c_{ij}(m)|`. -/
noncomputable def cLimsup (sys : DiscreteHopfieldSystem n P) (i j : Fin n) : ℝ :=
  Filter.limsup (fun m : ℕ ↦ |sys.c i j m|) Filter.atTop

/-- Definitional expansion of `cLimsup`. -/
theorem cLimsup_def (sys : DiscreteHopfieldSystem n P) (i j : Fin n) :
    sys.cLimsup i j = Filter.limsup (fun m : ℕ ↦ |sys.c i j m|) Filter.atTop := by rfl

/-- Standing hypothesis `(H1)`: `a_i^+ = sup_{m ∈ ℕ} |a_i(m)| < 1` for every `i`. -/
def SatisfiesH1 (sys : DiscreteHopfieldSystem n P) : Prop := ∀ i : Fin n, sys.aSup i < 1

/-- Definitional expansion of `SatisfiesH1`. -/
theorem satisfiesH1_def (sys : DiscreteHopfieldSystem n P) :
    sys.SatisfiesH1 ↔ ∀ i : Fin n, sys.aSup i < 1 := by rfl

@[simp, grind =]
theorem satisfiesH1_iff {sys : DiscreteHopfieldSystem n P} :
    sys.SatisfiesH1 ↔ ∀ i : Fin n, sys.aSup i < 1 := by rfl

/-- Standing hypothesis `(H2)`: `m - ν_i(m) → ∞` and `m - τ_{ijp}(m) → ∞` as `m → ∞`. -/
def SatisfiesH2 (sys : DiscreteHopfieldSystem n P) : Prop :=
  (∀ i : Fin n, Tendsto (fun m : ℕ ↦ (m : ℤ) - (sys.ν i m : ℤ)) atTop atTop) ∧
    (∀ i j : Fin n, ∀ p : Fin P,
      Tendsto (fun m : ℕ ↦ (m : ℤ) - (sys.τ i j p m : ℤ)) atTop atTop)

/-- Definitional expansion of `SatisfiesH2`. -/
theorem satisfiesH2_def (sys : DiscreteHopfieldSystem n P) :
    sys.SatisfiesH2 ↔
      (∀ i : Fin n, Tendsto (fun m : ℕ ↦ (m : ℤ) - (sys.ν i m : ℤ)) atTop atTop) ∧
        (∀ i j : Fin n, ∀ p : Fin P,
          Tendsto (fun m : ℕ ↦ (m : ℤ) - (sys.τ i j p m : ℤ)) atTop atTop) := by rfl

@[simp, grind =]
theorem satisfiesH2_iff {sys : DiscreteHopfieldSystem n P} :
    sys.SatisfiesH2 ↔
      (∀ i : Fin n, Tendsto (fun m : ℕ ↦ (m : ℤ) - (sys.ν i m : ℤ)) atTop atTop) ∧
        (∀ i j : Fin n, ∀ p : Fin P,
          Tendsto (fun m : ℕ ↦ (m : ℤ) - (sys.τ i j p m : ℤ)) atTop atTop) := by rfl

/-- Standing hypothesis `(H3)`: every weight sequence `b_{ijp}` and `c_{ij}` is bounded. -/
def SatisfiesH3 (sys : DiscreteHopfieldSystem n P) : Prop :=
  (∀ i j : Fin n, ∀ p : Fin P, ∃ B : ℝ, ∀ m : ℕ, |sys.b i j p m| ≤ B) ∧
    (∀ i j : Fin n, ∃ C : ℝ, ∀ m : ℕ, |sys.c i j m| ≤ C)

/-- Definitional expansion of `SatisfiesH3`. -/
theorem satisfiesH3_def (sys : DiscreteHopfieldSystem n P) :
    sys.SatisfiesH3 ↔ (∀ i j : Fin n, ∀ p : Fin P, ∃ B : ℝ, ∀ m : ℕ, |sys.b i j p m| ≤ B) ∧
      (∀ i j : Fin n, ∃ C : ℝ, ∀ m : ℕ, |sys.c i j m| ≤ C) := by rfl

@[simp, grind =]
theorem satisfiesH3_iff {sys : DiscreteHopfieldSystem n P} :
    sys.SatisfiesH3 ↔ (∀ i j : Fin n, ∀ p : Fin P, ∃ B : ℝ, ∀ m : ℕ, |sys.b i j p m| ≤ B) ∧
      (∀ i j : Fin n, ∃ C : ℝ, ∀ m : ℕ, |sys.c i j m| ≤ C) := by rfl

/-- Standing hypothesis `(H4)`: `∑_{l=0}^∞ |ζ_{ijl}| = 1` (with guarded summability via `HasSum`)
for all `i, j`. -/
def SatisfiesH4 (sys : DiscreteHopfieldSystem n P) : Prop :=
  ∀ i j : Fin n, HasSum (fun l : ℕ ↦ |sys.ζ i j l|) 1

/-- Definitional expansion of `SatisfiesH4`. -/
theorem satisfiesH4_def (sys : DiscreteHopfieldSystem n P) :
    sys.SatisfiesH4 ↔ ∀ i j : Fin n, HasSum (fun l : ℕ ↦ |sys.ζ i j l|) 1 := by rfl

@[simp, grind =]
theorem satisfiesH4_iff {sys : DiscreteHopfieldSystem n P} :
    sys.SatisfiesH4 ↔ ∀ i j : Fin n, HasSum (fun l : ℕ ↦ |sys.ζ i j l|) 1 := by rfl

/-- Extract guarded `Summable` of `l ↦ |ζ_{ijl}|` from `SatisfiesH4`. -/
theorem SatisfiesH4.summable {sys : DiscreteHopfieldSystem n P} (h4 : sys.SatisfiesH4)
    (i j : Fin n) : Summable fun l : ℕ ↦ |sys.ζ i j l| := (h4 i j).summable

/-- Extract `∑' l : ℕ, |ζ_{ijl}| = 1` from `SatisfiesH4`. -/
theorem SatisfiesH4.tsum_eq_one {sys : DiscreteHopfieldSystem n P} (h4 : sys.SatisfiesH4)
    (i j : Fin n) : (∑' l : ℕ, |sys.ζ i j l|) = 1 := (h4 i j).tsum_eq

/-- Standing hypothesis `(H5)`: `∑_{m=0}^∞ |I_i(m)| < ∞` for every `i`. -/
def SatisfiesH5 (sys : DiscreteHopfieldSystem n P) : Prop :=
  ∀ i : Fin n, Summable fun m : ℕ ↦ |sys.extInput i m|

/-- Definitional expansion of `SatisfiesH5`. -/
theorem satisfiesH5_def (sys : DiscreteHopfieldSystem n P) :
    sys.SatisfiesH5 ↔ ∀ i : Fin n, Summable fun m : ℕ ↦ |sys.extInput i m| := by rfl

@[simp, grind =]
theorem satisfiesH5_iff {sys : DiscreteHopfieldSystem n P} :
    sys.SatisfiesH5 ↔ ∀ i : Fin n, Summable fun m : ℕ ↦ |sys.extInput i m| := by rfl

/-- Under `(H5)`, `|I_i(m)| → 0` as `m → ∞` for every `i`. -/
theorem SatisfiesH5.tendsto_zero {sys : DiscreteHopfieldSystem n P} (h5 : sys.SatisfiesH5)
    (i : Fin n) : Tendsto (fun m : ℕ ↦ |sys.extInput i m|) atTop (𝓝 0) :=
  (h5 i).tendsto_atTop_zero

/-- Under `(H5)`, the vector sup-norm sequence `m ↦ ‖I(m)‖` is summable. -/
theorem SatisfiesH5.summable_norm_extInput {sys : DiscreteHopfieldSystem n P}
    (h5 : sys.SatisfiesH5) : Summable fun m : ℕ ↦ ‖fun i : Fin n ↦ sys.extInput i m‖ := by
  have hsum : Summable fun m : ℕ ↦ ∑ i : Fin n, |sys.extInput i m| :=
    summable_sum (s := Finset.univ) fun i _ ↦ h5 i
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum
  refine (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (sys.extInput i m))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (sys.extInput j m)) (Finset.mem_univ i)

/-- System activation hypothesis `(H6)` with constant families `F` and `G`. -/
def SatisfiesH6 (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, ∀ p : Fin P, IsH6Activation (sys.f i j p) (F i j p)) ∧
    (∀ i j : Fin n, IsH6Activation (sys.g i j) (G i j))

/-- Definitional expansion of `SatisfiesH6`. -/
theorem satisfiesH6_def (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) :
    sys.SatisfiesH6 F G ↔ (∀ i j : Fin n, ∀ p : Fin P, IsH6Activation (sys.f i j p) (F i j p)) ∧
      (∀ i j : Fin n, IsH6Activation (sys.g i j) (G i j)) := by rfl

@[simp, grind =]
theorem satisfiesH6_iff {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ} :
    sys.SatisfiesH6 F G ↔ (∀ i j : Fin n, ∀ p : Fin P, IsH6Activation (sys.f i j p) (F i j p)) ∧
      (∀ i j : Fin n, IsH6Activation (sys.g i j) (G i j)) := by rfl

/-- System activation hypothesis `(H6*)` with constant families `F` and `G`. -/
def SatisfiesH6Star (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, ∀ p : Fin P, IsH6StarActivation (sys.f i j p) (F i j p)) ∧
    (∀ i j : Fin n, IsH6StarActivation (sys.g i j) (G i j))

/-- Definitional expansion of `SatisfiesH6Star`. -/
theorem satisfiesH6Star_def (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) :
    sys.SatisfiesH6Star F G ↔
      (∀ i j : Fin n, ∀ p : Fin P, IsH6StarActivation (sys.f i j p) (F i j p)) ∧
        (∀ i j : Fin n, IsH6StarActivation (sys.g i j) (G i j)) := by rfl

@[simp, grind =]
theorem satisfiesH6Star_iff {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ} :
    sys.SatisfiesH6Star F G ↔
      (∀ i j : Fin n, ∀ p : Fin P, IsH6StarActivation (sys.f i j p) (F i j p)) ∧
        (∀ i j : Fin n, IsH6StarActivation (sys.g i j) (G i j)) := by rfl

/-- System hypothesis combining `SatisfiesH6Star sys F G` with global boundedness of all
activation functions `f_{ijp}` and `g_{ij}`. -/
def SatisfiesBoundedH6Star (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) : Prop :=
  sys.SatisfiesH6Star F G ∧
    (∀ i j : Fin n, ∀ p : Fin P, ∃ B : ℝ, ∀ u : ℝ, |sys.f i j p u| ≤ B) ∧
    (∀ i j : Fin n, ∃ B : ℝ, ∀ u : ℝ, |sys.g i j u| ≤ B)

/-- Definitional expansion of `SatisfiesBoundedH6Star`. -/
theorem satisfiesBoundedH6Star_def (sys : DiscreteHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) :
    sys.SatisfiesBoundedH6Star F G ↔ sys.SatisfiesH6Star F G ∧
      (∀ i j : Fin n, ∀ p : Fin P, ∃ B : ℝ, ∀ u : ℝ, |sys.f i j p u| ≤ B) ∧
      (∀ i j : Fin n, ∃ B : ℝ, ∀ u : ℝ, |sys.g i j u| ≤ B) := by rfl

@[simp, grind =]
theorem satisfiesBoundedH6Star_iff {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ} :
    sys.SatisfiesBoundedH6Star F G ↔ sys.SatisfiesH6Star F G ∧
      (∀ i j : Fin n, ∀ p : Fin P, ∃ B : ℝ, ∀ u : ℝ, |sys.f i j p u| ≤ B) ∧
      (∀ i j : Fin n, ∃ B : ℝ, ∀ u : ℝ, |sys.g i j u| ≤ B) := by rfl

/-- `SatisfiesH6 sys F G` implies `SatisfiesH6Star sys F G`. -/
theorem SatisfiesH6.satisfiesH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ} (h6 : sys.SatisfiesH6 F G) :
    sys.SatisfiesH6Star F G :=
  ⟨fun i j p ↦ (h6.1 i j p).isH6StarActivation, fun i j ↦ (h6.2 i j).isH6StarActivation⟩

/-- `SatisfiesH6 sys F G` implies `SatisfiesBoundedH6Star sys F G`. -/
theorem SatisfiesH6.satisfiesBoundedH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ} (h6 : sys.SatisfiesH6 F G) :
    sys.SatisfiesBoundedH6Star F G :=
  ⟨h6.satisfiesH6Star, fun i j p ↦ ⟨F i j p, (h6.1 i j p).abs_le⟩,
    fun i j ↦ ⟨G i j, (h6.2 i j).abs_le⟩⟩

/-- System activation hypothesis `(H6†)` with strict Lipschitz constants `F` and `G`. -/
def SatisfiesH6Dagger (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, ∀ p : Fin P, IsH6DaggerActivation (sys.f i j p) (F i j p)) ∧
    (∀ i j : Fin n, IsH6DaggerActivation (sys.g i j) (G i j))

/-- Definitional expansion of `SatisfiesH6Dagger`. -/
theorem satisfiesH6Dagger_def (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) :
    sys.SatisfiesH6Dagger F G ↔
      (∀ i j : Fin n, ∀ p : Fin P, IsH6DaggerActivation (sys.f i j p) (F i j p)) ∧
        (∀ i j : Fin n, IsH6DaggerActivation (sys.g i j) (G i j)) := by rfl

@[simp, grind =]
theorem satisfiesH6Dagger_iff {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ} :
    sys.SatisfiesH6Dagger F G ↔
      (∀ i j : Fin n, ∀ p : Fin P, IsH6DaggerActivation (sys.f i j p) (F i j p)) ∧
        (∀ i j : Fin n, IsH6DaggerActivation (sys.g i j) (G i j)) := by rfl

private lemma nonneg_and_limsup_le_iSup {u : ℕ → ℝ} (hu0 : ∀ m : ℕ, 0 ≤ u m)
    (hbdd : BddAbove (Set.range u)) :
    0 ≤ Filter.limsup u Filter.atTop ∧ Filter.limsup u Filter.atTop ≤ ⨆ m : ℕ, u m := by
  obtain ⟨B, hB⟩ := hbdd
  have hbu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨B, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦ hB ⟨m, rfl⟩)⟩
  have hcu : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (Filter.Eventually.of_forall hu0)
  refine ⟨Filter.le_limsup_of_le hbu fun b hb ↦ ?_,
    Filter.limsup_le_of_le hcu (Filter.Eventually.of_forall fun m ↦ le_ciSup ⟨B, hB⟩ m)⟩
  obtain ⟨m, hm⟩ := hb.exists
  exact (hu0 m).trans hm

/-- Every leakage magnitude `|a_i(m)|` is bounded above by `sys.aSup i`. -/
theorem abs_a_le_aSup (sys : DiscreteHopfieldSystem n P) (i : Fin n) (m : ℕ) :
    |sys.a i m| ≤ sys.aSup i :=
  le_ciSup (f := fun k : ℕ ↦ |sys.a i k|)
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (sys.abs_a_lt_one i k).le⟩ m

/-- `0 ≤ sys.aSup i` for every `i`. -/
theorem aSup_nonneg (sys : DiscreteHopfieldSystem n P) (i : Fin n) : 0 ≤ sys.aSup i :=
  (abs_nonneg (sys.a i 0)).trans (sys.abs_a_le_aSup i 0)

/-- `0 ≤ sys.aLimsup i` for every `i`. -/
theorem aLimsup_nonneg (sys : DiscreteHopfieldSystem n P) (i : Fin n) : 0 ≤ sys.aLimsup i :=
  (nonneg_and_limsup_le_iSup (fun m ↦ abs_nonneg (sys.a i m))
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (sys.abs_a_lt_one i k).le⟩).1

/-- `sys.aLimsup i ≤ sys.aSup i` for every `i`. -/
theorem aLimsup_le_aSup (sys : DiscreteHopfieldSystem n P) (i : Fin n) :
    sys.aLimsup i ≤ sys.aSup i :=
  (nonneg_and_limsup_le_iSup (fun m ↦ abs_nonneg (sys.a i m))
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (sys.abs_a_lt_one i k).le⟩).2

/-- Under `(H1)`, `sys.aLimsup i < 1` for every `i`. -/
theorem SatisfiesH1.aLimsup_lt_one {sys : DiscreteHopfieldSystem n P} (h1 : sys.SatisfiesH1)
    (i : Fin n) : sys.aLimsup i < 1 :=
  (sys.aLimsup_le_aSup i).trans_lt (h1 i)

/-- Under `(H3)`, `|b_{ijp}(m)| ≤ sys.bSup i j p` for every `m`. -/
theorem SatisfiesH3.abs_b_le_bSup {sys : DiscreteHopfieldSystem n P} (h3 : sys.SatisfiesH3)
    (i j : Fin n) (p : Fin P) (m : ℕ) : |sys.b i j p m| ≤ sys.bSup i j p := by
  obtain ⟨B, hB⟩ := h3.1 i j p
  exact le_ciSup (f := fun k : ℕ ↦ |sys.b i j p k|) ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩ m

/-- Under `(H3)`, `|c_{ij}(m)| ≤ sys.cSup i j` for every `m`. -/
theorem SatisfiesH3.abs_c_le_cSup {sys : DiscreteHopfieldSystem n P} (h3 : sys.SatisfiesH3)
    (i j : Fin n) (m : ℕ) : |sys.c i j m| ≤ sys.cSup i j := by
  obtain ⟨C, hC⟩ := h3.2 i j
  exact le_ciSup (f := fun k : ℕ ↦ |sys.c i j k|) ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩ m

/-- `0 ≤ sys.bSup i j p` unconditionally. -/
theorem bSup_nonneg (sys : DiscreteHopfieldSystem n P) (i j : Fin n) (p : Fin P) :
    0 ≤ sys.bSup i j p := Real.iSup_nonneg fun m ↦ abs_nonneg (sys.b i j p m)

/-- `0 ≤ sys.cSup i j` unconditionally. -/
theorem cSup_nonneg (sys : DiscreteHopfieldSystem n P) (i j : Fin n) : 0 ≤ sys.cSup i j :=
  Real.iSup_nonneg fun m ↦ abs_nonneg (sys.c i j m)

/-- Under `(H3)`, `0 ≤ sys.bLimsup i j p`. -/
theorem SatisfiesH3.bLimsup_nonneg {sys : DiscreteHopfieldSystem n P} (h3 : sys.SatisfiesH3)
    (i j : Fin n) (p : Fin P) : 0 ≤ sys.bLimsup i j p := by
  obtain ⟨B, hB⟩ := h3.1 i j p
  exact (nonneg_and_limsup_le_iSup (fun m ↦ abs_nonneg (sys.b i j p m))
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩).1

/-- Under `(H3)`, `sys.bLimsup i j p ≤ sys.bSup i j p`. -/
theorem SatisfiesH3.bLimsup_le_bSup {sys : DiscreteHopfieldSystem n P} (h3 : sys.SatisfiesH3)
    (i j : Fin n) (p : Fin P) : sys.bLimsup i j p ≤ sys.bSup i j p := by
  obtain ⟨B, hB⟩ := h3.1 i j p
  exact (nonneg_and_limsup_le_iSup (fun m ↦ abs_nonneg (sys.b i j p m))
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩).2

/-- Under `(H3)`, `0 ≤ sys.cLimsup i j`. -/
theorem SatisfiesH3.cLimsup_nonneg {sys : DiscreteHopfieldSystem n P} (h3 : sys.SatisfiesH3)
    (i j : Fin n) : 0 ≤ sys.cLimsup i j := by
  obtain ⟨C, hC⟩ := h3.2 i j
  exact (nonneg_and_limsup_le_iSup (fun m ↦ abs_nonneg (sys.c i j m))
    ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩).1

/-- Under `(H3)`, `sys.cLimsup i j ≤ sys.cSup i j`. -/
theorem SatisfiesH3.cLimsup_le_cSup {sys : DiscreteHopfieldSystem n P} (h3 : sys.SatisfiesH3)
    (i j : Fin n) : sys.cLimsup i j ≤ sys.cSup i j := by
  obtain ⟨C, hC⟩ := h3.2 i j
  exact (nonneg_and_limsup_le_iSup (fun m ↦ abs_nonneg (sys.c i j m))
    ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩).2

/-- Diagonal leakage matrix `𝓓^+ = diag(1 - a_1^+, …, 1 - a_n^+)`. -/
noncomputable def dPlus (sys : DiscreteHopfieldSystem n P) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ 1 - sys.aSup i

/-- Definitional expansion of `dPlus`. -/
theorem dPlus_def (sys : DiscreteHopfieldSystem n P) :
    sys.dPlus = Matrix.diagonal fun i ↦ 1 - sys.aSup i := by rfl

@[simp, grind =]
theorem dPlus_apply_self (sys : DiscreteHopfieldSystem n P) (i : Fin n) :
    sys.dPlus i i = 1 - sys.aSup i := by simp [dPlus_def]

/-- Off-diagonal entries of `sys.dPlus` vanish. -/
theorem dPlus_apply_of_ne (sys : DiscreteHopfieldSystem n P) {i j : Fin n} (hij : i ≠ j) :
    sys.dPlus i j = 0 := by simp [dPlus_def, hij]

/-- Worst-case system matrix `𝓜^+ = 𝓓^+ - [c_{ij}^+ G_{ij} + ∑_p b_{ijp}^+ F_{ijp}]`. -/
noncomputable def mPlus (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sys.dPlus - Matrix.of fun i j ↦ sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p

/-- Definitional expansion of `mPlus`. -/
theorem mPlus_def (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) :
    sys.mPlus F G = sys.dPlus - Matrix.of fun i j ↦
      sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p := by rfl

@[simp, grind =]
theorem mPlus_apply (sys : DiscreteHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) (i j : Fin n) :
    sys.mPlus F G i j =
      sys.dPlus i j - (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) := by rfl

/-- Asymptotic diagonal leakage matrix `𝓓̂ = diag(1 - â_1, …, 1 - â_n)`. -/
noncomputable def dHat (sys : DiscreteHopfieldSystem n P) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ 1 - sys.aLimsup i

/-- Definitional expansion of `dHat`. -/
theorem dHat_def (sys : DiscreteHopfieldSystem n P) :
    sys.dHat = Matrix.diagonal fun i ↦ 1 - sys.aLimsup i := by rfl

@[simp, grind =]
theorem dHat_apply_self (sys : DiscreteHopfieldSystem n P) (i : Fin n) :
    sys.dHat i i = 1 - sys.aLimsup i := by simp [dHat_def]

/-- Off-diagonal entries of `sys.dHat` vanish. -/
theorem dHat_apply_of_ne (sys : DiscreteHopfieldSystem n P) {i j : Fin n} (hij : i ≠ j) :
    sys.dHat i j = 0 := by simp [dHat_def, hij]

/-- Asymptotic system matrix `𝓜̂ = 𝓓̂ - [ĉ_{ij} G_{ij} + ∑_p b̂_{ijp} F_{ijp}]`. -/
noncomputable def mHat (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sys.dHat - Matrix.of fun i j ↦
    sys.cLimsup i j * G i j + ∑ p : Fin P, sys.bLimsup i j p * F i j p

/-- Definitional expansion of `mHat`. -/
theorem mHat_def (sys : DiscreteHopfieldSystem n P) (F : Fin n → Fin n → Fin P → ℝ)
    (G : Fin n → Fin n → ℝ) :
    sys.mHat F G = sys.dHat - Matrix.of fun i j ↦
      sys.cLimsup i j * G i j + ∑ p : Fin P, sys.bLimsup i j p * F i j p := by rfl

@[simp, grind =]
theorem mHat_apply (sys : DiscreteHopfieldSystem n P)
    (F : Fin n → Fin n → Fin P → ℝ) (G : Fin n → Fin n → ℝ) (i j : Fin n) :
    sys.mHat F G i j =
      sys.dHat i j - (sys.cLimsup i j * G i j + ∑ p : Fin P, sys.bLimsup i j p * F i j p) := by rfl

/-- Whenever `F, G ≥ 0`, `sys.mPlus F G` is a Z-matrix. -/
theorem isZMatrix_mPlus (sys : DiscreteHopfieldSystem n P) {F : Fin n → Fin n → Fin P → ℝ}
    {G : Fin n → Fin n → ℝ} (hF : ∀ i j p, 0 ≤ F i j p) (hG : ∀ i j, 0 ≤ G i j) :
    (sys.mPlus F G).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [mPlus_apply, sys.dPlus_apply_of_ne hij, zero_sub, neg_nonpos]
  exact add_nonneg (mul_nonneg (sys.cSup_nonneg i j) (hG i j))
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (sys.bSup_nonneg i j p) (hF i j p))

/-- Under `(H3)` and `F, G ≥ 0`, `sys.mHat F G` is a Z-matrix. -/
theorem isZMatrix_mHat (sys : DiscreteHopfieldSystem n P) (h3 : sys.SatisfiesH3)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (hF : ∀ i j p, 0 ≤ F i j p) (hG : ∀ i j, 0 ≤ G i j) :
    (sys.mHat F G).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [mHat_apply, sys.dHat_apply_of_ne hij, zero_sub, neg_nonpos]
  exact add_nonneg (mul_nonneg (h3.cLimsup_nonneg i j) (hG i j))
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (h3.bLimsup_nonneg i j p) (hF i j p))

/-- Entrywise comparison `𝓜^+ ≤ 𝓜̂` under `(H3)` and `F, G ≥ 0`. -/
theorem mPlus_le_mHat (sys : DiscreteHopfieldSystem n P) (h3 : sys.SatisfiesH3)
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (hF : ∀ i j p, 0 ≤ F i j p) (hG : ∀ i j, 0 ≤ G i j) (i j : Fin n) :
    sys.mPlus F G i j ≤ sys.mHat F G i j := by
  rw [mPlus_apply, mHat_apply]
  have hd : sys.dPlus i j ≤ sys.dHat i j := by
    by_cases hij : i = j
    · subst hij; rw [dPlus_apply_self, dHat_apply_self]; linarith [sys.aLimsup_le_aSup i]
    · rw [sys.dPlus_apply_of_ne hij, sys.dHat_apply_of_ne hij]
  have hsub : sys.cLimsup i j * G i j + ∑ p : Fin P, sys.bLimsup i j p * F i j p ≤
      sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p :=
    add_le_add (mul_le_mul_of_nonneg_right (h3.cLimsup_le_cSup i j) (hG i j))
      (Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_right (h3.bLimsup_le_bSup i j p) (hF i j p))
  linarith

end HypothesesAndMatrices

end DiscreteHopfieldSystem

/-- Non-degenerate `n = 2, P = 1` discrete-time Hopfield neural network with infinite distributed
delays and nonzero external inputs simultaneously satisfying `(H1)`–`(H6)`, `(H6*)`,
`SatisfiesBoundedH6Star`, `(mPlus F G).IsSingularMMatrix`, `IsPermIrreducible (mPlus F G)`, and
`(mHat F G).IsMMatrix`. -/
theorem exists_discreteHopfieldSystem_two_satisfying_all :
    ∃ (sys : DiscreteHopfieldSystem 2 1) (F : Fin 2 → Fin 2 → Fin 1 → ℝ)
      (G : Fin 2 → Fin 2 → ℝ),
      sys.SatisfiesH1 ∧ sys.SatisfiesH2 ∧ sys.SatisfiesH3 ∧ sys.SatisfiesH4 ∧ sys.SatisfiesH5 ∧
        sys.SatisfiesH6 F G ∧ sys.SatisfiesH6Star F G ∧ sys.SatisfiesBoundedH6Star F G ∧
        (sys.mPlus F G).IsSingularMMatrix ∧ IsPermIrreducible (sys.mPlus F G) ∧
        (sys.mHat F G).IsMMatrix := by
  let φ : ℝ → ℝ := fun u ↦ u / (1 + |u|)
  have hφ_cont : Continuous φ :=
    continuous_id.div (continuous_const.add continuous_abs) fun u ↦ by linarith [abs_nonneg u]
  have hφ_h6 : IsH6Activation φ 1 := by
    rw [isH6Activation_iff]
    refine ⟨hφ_cont, zero_lt_one, fun u hu ↦ ?_, fun u _ hu0 ↦ ?_⟩
    · have hden : 0 < 1 + |u| := by linarith [abs_nonneg u]
      rw [abs_div, abs_of_pos hden, div_le_one hden]; linarith
    · have hden : 0 < 1 + |u| := by linarith [abs_nonneg u]
      have hu_pos : 0 < |u| := abs_pos.mpr hu0
      rw [abs_div, abs_of_pos hden, one_mul, div_lt_iff₀ hden]; nlinarith
  let sys : DiscreteHopfieldSystem 2 1 :=
    { a := fun _ _ ↦ 1 / 2
      abs_a_lt_one := fun _ _ ↦ by norm_num
      ν := fun _ _ ↦ 1
      b := fun i j _ _ ↦ if i ≠ j then 1 / 4 else 0
      τ := fun _ _ _ _ ↦ 1
      c := fun i j _ ↦ if i ≠ j then 1 / 4 else 0
      ζ := fun _ _ l ↦ (1 / 2 : ℝ) ^ (l + 1)
      f := fun _ _ _ ↦ φ
      g := fun _ _ ↦ φ
      extInput := fun _ m ↦ (1 / 2 : ℝ) ^ m }
  let F : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let G : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have haSup : ∀ i : Fin 2, sys.aSup i = 1 / 2 := fun i ↦ by
    rw [DiscreteHopfieldSystem.aSup_def]
    have hconst : (fun _ : ℕ ↦ |(1 / 2 : ℝ)|) = fun _ ↦ (1 / 2 : ℝ) := by ext; norm_num
    exact (congrArg iSup hconst).trans (ciSup_const (ι := ℕ))
  have haLimsup : ∀ i : Fin 2, sys.aLimsup i = 1 / 2 := fun i ↦ by
    rw [DiscreteHopfieldSystem.aLimsup_def]
    have hconst : (fun _ : ℕ ↦ |(1 / 2 : ℝ)|) = fun _ ↦ (1 / 2 : ℝ) := by ext; norm_num
    rw [hconst, Filter.limsup_const]
  have h1 : sys.SatisfiesH1 := fun i ↦ by rw [haSup i]; norm_num
  have hshift : Tendsto (fun m : ℕ ↦ (m : ℤ) - 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨(B + 1).toNat, fun m hm ↦ by omega⟩
  have h2 : sys.SatisfiesH2 := ⟨fun _ ↦ hshift, fun _ _ _ ↦ hshift⟩
  have h3 : sys.SatisfiesH3 :=
    ⟨fun i j _ ↦ ⟨1 / 4, fun _ ↦ by by_cases h : i ≠ j <;> simp [sys, h]⟩,
      fun i j ↦ ⟨1 / 4, fun _ ↦ by by_cases h : i ≠ j <;> simp [sys, h]⟩⟩
  have h4 : sys.SatisfiesH4 := fun _ _ ↦ by
    have hgeom : HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l)
        ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hgeom
    refine hgeom.congr_fun fun l ↦ ?_
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (l + 1) := by positivity
    simp only [sys, abs_of_nonneg hpos]; ring
  have h5 : sys.SatisfiesH5 := fun _ ↦
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr
      fun _ ↦ by simp [sys]
  have h6 : sys.SatisfiesH6 F G := ⟨fun _ _ _ ↦ hφ_h6, fun _ _ ↦ hφ_h6⟩
  have hb_const (i j : Fin 2) :
      (fun m : ℕ ↦ |sys.b i j 0 m|) = fun _ ↦ if i ≠ j then (1 / 4 : ℝ) else 0 := by
    ext; by_cases h : i ≠ j <;> simp [sys, h]
  have hc_const (i j : Fin 2) :
      (fun m : ℕ ↦ |sys.c i j m|) = fun _ ↦ if i ≠ j then (1 / 4 : ℝ) else 0 := by
    ext; by_cases h : i ≠ j <;> simp [sys, h]
  have hbSup (i j : Fin 2) : sys.bSup i j 0 = if i ≠ j then 1 / 4 else 0 := by
    rw [DiscreteHopfieldSystem.bSup_def, hb_const, ciSup_const]
  have hcSup (i j : Fin 2) : sys.cSup i j = if i ≠ j then 1 / 4 else 0 := by
    rw [DiscreteHopfieldSystem.cSup_def, hc_const, ciSup_const]
  have hmPlus_eq : sys.mPlus F G = Matrix.of ![![(1 / 2 : ℝ), -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [DiscreteHopfieldSystem.dPlus_def, haSup, hbSup, hcSup, F, G] <;> norm_num
  have hmHat_eq : sys.mHat F G = sys.mPlus F G := by
    ext i j
    have hbL (p : Fin 1) : sys.bLimsup i j p = sys.bSup i j p := by
      rw [Subsingleton.elim p 0, DiscreteHopfieldSystem.bLimsup_def, hb_const, Filter.limsup_const,
        hbSup]
    have hcL : sys.cLimsup i j = sys.cSup i j := by
      rw [DiscreteHopfieldSystem.cLimsup_def, hc_const, Filter.limsup_const, hcSup]
    have hd : sys.dHat i j = sys.dPlus i j := by
      by_cases hij : i = j
      · subst hij; simp [haSup, haLimsup]
      · rw [sys.dHat_apply_of_ne hij, sys.dPlus_apply_of_ne hij]
    simp [hd, hbL, hcL]
  have hZ : (sys.mPlus F G).IsZMatrix :=
    sys.isZMatrix_mPlus (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
  have hker : (sys.mPlus F G) *ᵥ ![(1 : ℝ), 1] = 0 := by
    rw [hmPlus_eq]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hsing : (sys.mPlus F G).IsSingularMMatrix :=
    hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨![1, 1], hpos, hker⟩
  have hbirr : (sys.mPlus F G).IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    have hcard : s.card = 1 := by
      have hlt : s.card < 2 := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
      have hp : 0 < s.card := Finset.card_pos.mpr hs
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    fin_cases a
    · have h0 := hzero 1 (by decide) 0 (by decide)
      rw [hmPlus_eq] at h0; norm_num at h0
    · have h0 := hzero 0 (by decide) 1 (by decide)
      rw [hmPlus_eq] at h0; norm_num at h0
  have hpirr : IsPermIrreducible (sys.mPlus F G) :=
    (isPermIrreducible_iff_isBlockIrreducible_of_two_le (le_rfl : 2 ≤ 2)).mpr hbirr
  exact ⟨sys, F, G, h1, h2, h3, h4, h5, h6, h6.satisfiesH6Star, h6.satisfiesBoundedH6Star,
    hsing, hpirr, hmHat_eq ▸ hsing.isMMatrix⟩

end Papers.arxiv_2502_11016
