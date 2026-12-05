module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, "Code-based
   $[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$", arXiv:2505.24072,
   https://arxiv.org/abs/2505.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.InformationTheory.Hamming

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Binary Affine Spaces, $[k,t]$-Avoiders, Evasive Sets, and Reed–Muller Perspective

This module formalizes Sections 1–3 of Benedek Kovács, *Code-based $[3,1]$-avoiders in finite
affine spaces $\mathrm{AG}(n,2)$* (`arXiv:2505.24072`), under standard Lean axioms.

## Main declarations

* Affine $k$-flats, $[k,t]$-avoiders, arrow relation, spectrum, density, and conjecture:
  `IsKFlat`, `InducesKTFlat`, `IsKTAvoider`, `ArrowKT`, `spectrum`, `spectrumDensity`,
  `KovacsNagyConjecture`.
* $[k,c]$-evasive sets and probabilistic lower bound:
  `IsKEvasive`, `IsKEvasive.isKTAvoider_of_lt`, `exists_isKEvasive_card_ge`.
* $k$-profiles, even $k$-profiles, affine subspace avoiders, and finite symmetric differences:
  `kProfile`, `HasEvenKProfile`, `obs_subspace_even_kProfile`, `obs_subspace_avoider`,
  `isKTAvoider_one_iUnion`, `basic_avoider_iUnion_flats`, `isKFlat_subset_iUnion_of_le`,
  `symmDiffFin`, `hasEvenKProfile_symmDiffFin`, `isKTAvoider_one_symmDiffFin_flats`,
  `isKTAvoider_one_union_symmDiffFin_flats`.
* Binary Reed–Muller perspective and first-order elementwise disjunction weights:
  `elemDisj`, `mem_reedMullerCode_iff_symmDiff_flats`,
  `elemDisj_reedMullerCode_iff_union_symmDiff_flats`, `weight_elemDisj_reedMullerOne_iff`.
* Concrete non-vacuity witness on a quarter-space in $\mathrm{AG}(4,2)$:
  `quarterSpace4`, `isKFlat_quarterSpace4`, `ncard_quarterSpace4`,
  `isKTAvoider_quarterSpace4`, `isKEvasive_quarterSpace4`.

## Source correspondence

* `main.tex`:
  * Section 1:
    `IsKFlat`, `InducesKTFlat`, `IsKTAvoider`, `ArrowKT`, `spectrum`, `spectrumDensity`,
    `KovacsNagyConjecture`, `IsKEvasive`, `exists_isKEvasive_card_ge`.
  * Section 2:
    `kProfile`, `HasEvenKProfile`, `symmDiffFin`.
  * Section 3:
    `obs_subspace_even_kProfile`, `obs_subspace_avoider`, `isKTAvoider_one_iUnion`,
    `basic_avoider_iUnion_flats`, `isKFlat_subset_iUnion_of_le`, `hasEvenKProfile_symmDiffFin`,
    `isKTAvoider_one_symmDiffFin_flats`, `isKTAvoider_one_union_symmDiffFin_flats`.
  * Subsection 3.2 (Reed–Muller code perspective):
    `elemDisj`, `mem_reedMullerCode_iff_symmDiff_flats`,
    `elemDisj_reedMullerCode_iff_union_symmDiff_flats`, `weight_elemDisj_reedMullerOne_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_24072

open Finset Set
open scoped BigOperators

/-! ### 1. Affine $k$-flats, $[k,t]$-avoiders, spectrum, and Kovács–Nagy conjecture -/

section FlatsAndSpectrum

/-- An affine subspace $F \subseteq \mathbb{F}_2^n$ is a **$k$-flat** if it is nonempty and its
direction submodule has dimension $k$ over $\mathbb{F}_2$. -/
def IsKFlat {n : ℕ} (k : ℕ) (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  (F : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) F.direction = k

/-- Definitional characterization of `IsKFlat`. -/
theorem isKFlat_def {n : ℕ} (k : ℕ) (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsKFlat k F ↔
      (F : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) F.direction = k :=
  (Iff.rfl)

/-- An affine subspace $F$ is a $k$-flat if and only if it is nonempty and its direction has
rank $k$ over $\mathbb{F}_2$. -/
@[simp, grind =]
theorem isKFlat_iff {n : ℕ} (k : ℕ) (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsKFlat k F ↔
      (F : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) F.direction = k :=
  (Iff.rfl)

/-- A $k$-flat is nonempty. -/
theorem IsKFlat.nonempty {n k : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : IsKFlat k F) : (F : Set (Fin n → ZMod 2)).Nonempty :=
  hF.1

/-- The direction submodule of a $k$-flat has dimension $k$ over $\mathbb{F}_2$. -/
theorem IsKFlat.finrank_direction {n k : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : IsKFlat k F) : Module.finrank (ZMod 2) F.direction = k :=
  hF.2

/-- A $k$-flat in $\mathbb{F}_2^n$ contains exactly $2^k$ points. -/
theorem IsKFlat.ncard_eq {n k : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : IsKFlat k F) : (F : Set (Fin n → ZMod 2)).ncard = 2 ^ k := by
  have hcard : Nat.card F = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) F.direction :=
    AffineSubspace.card_eq_pow_finrank_direction hF.nonempty
  rw [ZMod.card, hF.finrank_direction] at hcard
  rw [← Nat.card_coe_set_eq]
  exact hcard

/-- The dimension $k$ of a $k$-flat in $\mathbb{F}_2^n$ satisfies $k \le n$. -/
theorem IsKFlat.le_dim {n k : ℕ} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : IsKFlat k F) : k ≤ n := by
  have hle := Submodule.finrank_le F.direction
  rw [hF.finrank_direction, Module.finrank_fin_fun] at hle
  exact hle

/-- A subset $S \subseteq \mathbb{F}_2^n$ **induces** a $[k,t]$-flat if there exists a $k$-flat
$F \subseteq \mathbb{F}_2^n$ such that $\lvert S \cap F\rvert = t$. -/
def InducesKTFlat {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) : Prop :=
  ∃ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    IsKFlat k F ∧ (S ∩ (F : Set (Fin n → ZMod 2))).ncard = t

/-- Definitional characterization of `InducesKTFlat`. -/
theorem inducesKTFlat_def {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) :
    InducesKTFlat k t S ↔
      ∃ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F ∧ (S ∩ (F : Set (Fin n → ZMod 2))).ncard = t :=
  (Iff.rfl)

/-- A set $S$ induces a $[k,t]$-flat if and only if some $k$-flat meets $S$ in $t$ points. -/
theorem inducesKTFlat_iff {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) :
    InducesKTFlat k t S ↔
      ∃ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F ∧ (S ∩ (F : Set (Fin n → ZMod 2))).ncard = t :=
  (Iff.rfl)

/-- A subset $S \subseteq \mathbb{F}_2^n$ is a **$[k,t]$-avoider** if it does not induce a
$[k,t]$-flat. -/
def IsKTAvoider {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) : Prop :=
  ¬ InducesKTFlat k t S

/-- Definitional characterization of `IsKTAvoider`. -/
theorem isKTAvoider_def {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsKTAvoider k t S ↔ ¬ InducesKTFlat k t S :=
  (Iff.rfl)

/-- A set $S$ is a $[k,t]$-avoider if and only if it does not induce a $[k,t]$-flat. -/
@[simp, grind =]
theorem isKTAvoider_iff {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsKTAvoider k t S ↔ ¬ InducesKTFlat k t S :=
  (Iff.rfl)

/-- Universal quantification characterization of `IsKTAvoider`: every $k$-flat meets $S$ in
cardinality different from $t$. -/
theorem isKTAvoider_iff_forall {n : ℕ} (k t : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsKTAvoider k t S ↔
      ∀ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F → (S ∩ (F : Set (Fin n → ZMod 2))).ncard ≠ t := by
  simp [isKTAvoider_iff, inducesKTFlat_iff]

/-- The arrow relation $[n,m] \to [k,t]$ holds when every $m$-element subset of $\mathbb{F}_2^n$
induces a $[k,t]$-flat. -/
def ArrowKT (n m k t : ℕ) : Prop :=
  ∀ S : Set (Fin n → ZMod 2), S.ncard = m → InducesKTFlat k t S

/-- Definitional characterization of `ArrowKT`. -/
theorem arrowKT_def (n m k t : ℕ) :
    ArrowKT n m k t ↔ ∀ S : Set (Fin n → ZMod 2), S.ncard = m → InducesKTFlat k t S :=
  (Iff.rfl)

/-- The arrow relation `ArrowKT n m k t` holds if and only if every $m$-element subset of
$\mathbb{F}_2^n$ induces a $[k,t]$-flat. -/
theorem arrowKT_iff (n m k t : ℕ) :
    ArrowKT n m k t ↔ ∀ S : Set (Fin n → ZMod 2), S.ncard = m → InducesKTFlat k t S :=
  (Iff.rfl)

/-- The $(n; k, t)$-spectrum $\mathrm{Sp}(n; k, t) = \{0 \le m \le 2^n : [n,m] \to [k,t]\}$. -/
def spectrum (n k t : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun m ↦ ArrowKT n m k t) (Classical.decPred _) (Finset.range (2 ^ n + 1))

/-- Definitional formula for `spectrum`. -/
theorem spectrum_def (n k t : ℕ) :
    spectrum n k t =
      @Finset.filter ℕ (fun m ↦ ArrowKT n m k t) (Classical.decPred _)
        (Finset.range (2 ^ n + 1)) :=
  (rfl)

/-- An integer $m$ lies in `spectrum n k t` if and only if $m \le 2^n$ and `ArrowKT n m k t`
holds. -/
@[simp, grind =]
theorem mem_spectrum_iff {n m k t : ℕ} :
    m ∈ spectrum n k t ↔ m ≤ 2 ^ n ∧ ArrowKT n m k t := by
  classical
  rw [spectrum_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The $(n; k, t)$-spectrum density $\rho(n; k, t) = \lvert\mathrm{Sp}(n; k, t)\rvert / 2^n$. -/
def spectrumDensity (n k t : ℕ) : ℝ :=
  ((spectrum n k t).card : ℝ) / (2 ^ n : ℝ)

/-- Definitional formula for `spectrumDensity`. -/
theorem spectrumDensity_def (n k t : ℕ) :
    spectrumDensity n k t = ((spectrum n k t).card : ℝ) / (2 ^ n : ℝ) :=
  (rfl)

/-- The Kovács–Nagy conjecture: for every $k \ge 1$ and $0 \le t \le 2^k$, the spectrum density
$\rho(n; k, t)$ tends to $1$ as $n \to \infty$. -/
def KovacsNagyConjecture : Prop :=
  ∀ k ≥ 1, ∀ t ≤ 2 ^ k,
    Filter.Tendsto (fun n ↦ spectrumDensity n k t) Filter.atTop (nhds 1)

/-- Definitional characterization of `KovacsNagyConjecture`. -/
theorem kovacsNagyConjecture_def :
    KovacsNagyConjecture ↔
      ∀ k ≥ 1, ∀ t ≤ 2 ^ k,
        Filter.Tendsto (fun n ↦ spectrumDensity n k t) Filter.atTop (nhds 1) :=
  (Iff.rfl)

/-- Equivalence characterization of `KovacsNagyConjecture`. -/
theorem kovacsNagyConjecture_iff :
    KovacsNagyConjecture ↔
      ∀ k ≥ 1, ∀ t ≤ 2 ^ k,
        Filter.Tendsto (fun n ↦ spectrumDensity n k t) Filter.atTop (nhds 1) :=
  (Iff.rfl)

end FlatsAndSpectrum

/-! ### 2. $[k, c]$-evasive sets and probabilistic lower bound -/

section EvasiveSets

/-- A subset $S \subseteq \mathbb{F}_2^n$ is **$[k,c]$-evasive** if $\lvert S \cap F\rvert \le c$
for every $k$-flat $F \subseteq \mathbb{F}_2^n$. -/
def IsKEvasive {n : ℕ} (k c : ℕ) (S : Set (Fin n → ZMod 2)) : Prop :=
  ∀ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    IsKFlat k F → (S ∩ (F : Set (Fin n → ZMod 2))).ncard ≤ c

/-- Definitional characterization of `IsKEvasive`. -/
theorem isKEvasive_def {n : ℕ} (k c : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsKEvasive k c S ↔
      ∀ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F → (S ∩ (F : Set (Fin n → ZMod 2))).ncard ≤ c :=
  (Iff.rfl)

/-- A set $S$ is $[k,c]$-evasive if and only if every $k$-flat intersects $S$ in at most $c$
points. -/
@[simp, grind =]
theorem isKEvasive_iff {n : ℕ} (k c : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsKEvasive k c S ↔
      ∀ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F → (S ∩ (F : Set (Fin n → ZMod 2))).ncard ≤ c :=
  (Iff.rfl)

/-- Every $[k,c]$-evasive set is a $[k,t]$-avoider for all $t > c$. -/
theorem IsKEvasive.isKTAvoider_of_lt {n k c t : ℕ} {S : Set (Fin n → ZMod 2)}
    (hS : IsKEvasive k c S) (hct : c < t) : IsKTAvoider k t S := by
  rw [isKTAvoider_iff_forall]
  intro F hF hcard
  have hle := hS F hF
  omega

private lemma sum_powerset_mul_pow {α : Type*} (U : Finset α) (p q : ℝ) :
    ∑ R ∈ U.powerset, p ^ R.card * q ^ (U.card - R.card) = (p + q) ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 :
          ∑ R ∈ U.powerset, p ^ R.card * q ^ ((insert a U).card - R.card) =
            q * ∑ R ∈ U.powerset, p ^ R.card * q ^ (U.card - R.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        rw [Finset.card_insert_of_notMem ha,
          Nat.sub_add_comm (Finset.card_le_card (Finset.mem_powerset.mp hR)), pow_succ]
        ring
      have h2 :
          ∑ R ∈ U.powerset, p ^ (insert a R).card * q ^ ((insert a U).card - (insert a R).card) =
            p * ∑ R ∈ U.powerset, p ^ R.card * q ^ (U.card - R.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haR,
          Nat.add_sub_add_right, pow_succ]
        ring
      rw [h1, h2, ih, Finset.card_insert_of_notMem ha, pow_succ']
      ring
    · intro R₁ hR₁ R₂ hR₂ heq
      have h1 : a ∉ R₁ := fun h ↦ ha (Finset.mem_powerset.mp hR₁ h)
      have h2 : a ∉ R₂ := fun h ↦ ha (Finset.mem_powerset.mp hR₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun s ↦ Finset.erase s a) heq
    · rw [Finset.disjoint_left]
      intro R hR hmem
      rcases Finset.mem_image.mp hmem with ⟨R', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self a R'))

private lemma sum_filter_subset_pow {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (p : ℝ) :
    ∑ R ∈ (Finset.univ : Finset (Finset α)).filter (A ⊆ ·),
      p ^ R.card * (1 - p) ^ (Fintype.card α - R.card) = p ^ A.card := by
  let U : Finset α := Finset.univ \ A
  have hsum_bij :
      ∑ R ∈ (Finset.univ : Finset (Finset α)).filter (A ⊆ ·),
          p ^ R.card * (1 - p) ^ (Fintype.card α - R.card) =
        ∑ R' ∈ U.powerset, p ^ (A.card + R'.card) * (1 - p) ^ (U.card - R'.card) := by
    refine (Finset.sum_bij (fun R' _ ↦ A ∪ R')
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
      (fun R₁ hR₁ R₂ hR₂ heq ↦ by
        have hd₁ := Disjoint.mono_right (Finset.mem_powerset.mp hR₁) disjoint_sdiff_self_right
        have hd₂ := Disjoint.mono_right (Finset.mem_powerset.mp hR₂) disjoint_sdiff_self_right
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
          congrArg (· \ A) heq)
      (fun R hR ↦ ⟨R \ A, Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hR).2⟩)
      (fun R' hR' ↦ by
        have hd := Disjoint.mono_right (Finset.mem_powerset.mp hR') disjoint_sdiff_self_right
        have hU : U.card + A.card = Fintype.card α := by
          rw [← Finset.card_univ (α := α)]
          exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        rw [Finset.card_union_of_disjoint hd, show Fintype.card α - (A.card + R'.card) =
          U.card - R'.card by omega])).symm
  rw [hsum_bij]
  have hfac :
      ∑ R' ∈ U.powerset, p ^ (A.card + R'.card) * (1 - p) ^ (U.card - R'.card) =
        p ^ A.card * ∑ R' ∈ U.powerset, p ^ R'.card * (1 - p) ^ (U.card - R'.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R' _ ↦ by rw [pow_add]; ring
  rw [hfac, sum_powerset_mul_pow, add_sub_cancel, one_pow, mul_one]

private lemma sum_card_mul_bern {V : Type*} [Fintype V] (p : ℝ) :
    ∑ R : Finset V, (R.card : ℝ) * (p ^ R.card * (1 - p) ^ (Fintype.card V - R.card)) =
      (Fintype.card V : ℝ) * p := by
  classical
  let w : Finset V → ℝ := fun R ↦ p ^ R.card * (1 - p) ^ (Fintype.card V - R.card)
  have hrewrite : ∑ R : Finset V, (R.card : ℝ) * w R =
      ∑ R : Finset V, ∑ v : V, if v ∈ R then w R else 0 :=
    Finset.sum_congr rfl fun R _ ↦ by
      rw [show (R.card : ℝ) = ∑ v : V, if v ∈ R then (1 : ℝ) else 0 by simp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ v : V, (∑ R : Finset V, if v ∈ R then w R else 0) = p := fun v ↦ by
    rw [← Finset.sum_filter, show (Finset.univ : Finset (Finset V)).filter (fun R ↦ v ∈ R) =
      Finset.univ.filter ({v} ⊆ ·) from by ext R; simp]
    simpa [w] using sum_filter_subset_pow (A := ({v} : Finset V)) p
  simp [hinner]

private lemma sum_filter_card_mul_bern {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset (Finset V)) (c : ℕ) (hT : ∀ A ∈ T, A.card = c) (p : ℝ) :
    ∑ R : Finset V,
        ((T.filter (· ⊆ R)).card : ℝ) * (p ^ R.card * (1 - p) ^ (Fintype.card V - R.card)) =
      (T.card : ℝ) * p ^ c := by
  let w : Finset V → ℝ := fun R ↦ p ^ R.card * (1 - p) ^ (Fintype.card V - R.card)
  have hrewrite : ∑ R : Finset V, ((T.filter (· ⊆ R)).card : ℝ) * w R =
      ∑ R : Finset V, ∑ A ∈ T, if A ⊆ R then w R else 0 :=
    Finset.sum_congr rfl fun R _ ↦ by
      rw [show ((T.filter (· ⊆ R)).card : ℝ) = ∑ A ∈ T, if A ⊆ R then (1 : ℝ) else 0 by simp,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ A ∈ T, (∑ R : Finset V, if A ⊆ R then w R else 0) = p ^ c := fun A hA ↦ by
    rw [← Finset.sum_filter, show (Finset.univ : Finset (Finset V)).filter (fun R ↦ A ⊆ R) =
      Finset.univ.filter (A ⊆ ·) from rfl]
    have hsub := sum_filter_subset_pow (A := A) p
    rw [hT A hA] at hsub
    exact hsub
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

private lemma card_kFlats_le {n k : ℕ} :
    ∃ ℱ : Finset (Finset (Fin n → ZMod 2)),
      ℱ.card ≤ (2 ^ n) ^ (k + 1) ∧
      (∀ G ∈ ℱ, G.card ≤ 2 ^ k) ∧
      (∀ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2), IsKFlat k F →
        @Finset.filter (Fin n → ZMod 2) (fun x ↦ x ∈ F) (Classical.decPred _) Finset.univ ∈ ℱ) := by
  classical
  let flatOfTuple :
      (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) → AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
    fun p ↦ AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2))
  let ℱ : Finset (Finset (Fin n → ZMod 2)) :=
    Finset.univ.image fun p ↦
      @Finset.filter (Fin n → ZMod 2) (fun x ↦ x ∈ flatOfTuple p) (Classical.decPred _) Finset.univ
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, pow_succ']
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨p, _, rfl⟩
    let F := flatOfTuple p
    have hne : (F : Set (Fin n → ZMod 2)).Nonempty := ⟨p.1, AffineSubspace.self_mem_mk' _ _⟩
    have hcard : Nat.card F = 2 ^ Module.finrank (ZMod 2) F.direction := by
      simpa [ZMod.card] using AffineSubspace.card_eq_pow_finrank_direction hne
    have hle_rk : Module.finrank (ZMod 2) F.direction ≤ k := by
      rw [show F.direction = Submodule.span (ZMod 2) (Set.range p.2) from
        AffineSubspace.direction_mk' _ _]
      refine (finrank_span_le_card (Set.range p.2)).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hset_eq : ((@Finset.filter (Fin n → ZMod 2) (fun x ↦ x ∈ F) (Classical.decPred _)
        Finset.univ : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) =
        (F : Set (Fin n → ZMod 2)) := by ext x; simp
    rw [← Set.ncard_coe_finset, hset_eq, ← Nat.card_coe_set_eq]
    change Nat.card F ≤ 2 ^ k
    rw [hcard]
    exact Nat.pow_le_pow_right (by omega) hle_rk
  · intro F hF
    obtain ⟨x₀, hx₀⟩ := hF.nonempty
    let b := Module.finBasisOfFinrankEq (ZMod 2) F.direction hF.finrank_direction
    let u : Fin k → Fin n → ZMod 2 := fun i ↦ (b i : Fin n → ZMod 2)
    have hspan : Submodule.span (ZMod 2) (Set.range u) = F.direction := by
      refine le_antisymm ?_ fun v hv ↦ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (b i).2
      · have hval := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
        change ∑ i : Fin k, b.repr ⟨v, hv⟩ i • u i = v at hval
        rw [← hval]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (⟨i, rfl⟩ : u i ∈ Set.range u))
    have hflat_eq : flatOfTuple (x₀, u) = F := by
      change AffineSubspace.mk' x₀ (Submodule.span (ZMod 2) (Set.range u)) = F
      rw [hspan, AffineSubspace.mk'_eq hx₀]
    refine Finset.mem_image.mpr ⟨(x₀, u), Finset.mem_univ _, ?_⟩
    congr 1; ext x; simp [hflat_eq]

/-- Probabilistic lower bound on the maximum size of a $[k,c]$-evasive set in $\mathbb{F}_2^n$ for
$1 \le k$ and $k + 1 \le c$. -/
theorem exists_isKEvasive_card_ge (k c : ℕ) (hk : 1 ≤ k) (hc : k + 1 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ S : Set (Fin n → ZMod 2),
      IsKEvasive k c S ∧ K * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤ (S.ncard : ℝ) := by
  classical
  by_cases hck : c < 2 ^ k
  · let C₀ : ℕ := Nat.choose (2 ^ k) (c + 1)
    have hC₀_pos : 1 ≤ C₀ := Nat.choose_pos (by omega)
    have hC₀_real_pos : (0 : ℝ) < 2 * (C₀ : ℝ) := by positivity
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    let q₀ : ℝ := ((2 * (C₀ : ℝ))⁻¹) ^ ((c : ℝ)⁻¹)
    have hq₀_pos : 0 < q₀ := Real.rpow_pos_of_pos (inv_pos.mpr hC₀_real_pos) _
    have hq₀_lt_one : q₀ < 1 := by
      have h2C : (1 : ℝ) < 2 * (C₀ : ℝ) := by
        have h1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_pos
        linarith
      exact Real.rpow_lt_one (inv_nonneg.mpr hC₀_real_pos.le) (inv_lt_one_of_one_lt₀ h2C)
        (inv_pos.mpr hc_pos)
    refine ⟨(1 / 2 : ℝ) * q₀, by positivity, 0, fun n _ ↦ ?_⟩
    let p : ℝ := q₀ * (2 : ℝ) ^ (-(((n : ℝ) * (k : ℝ)) / (c : ℝ)))
    have hrpow_pos : 0 < (2 : ℝ) ^ (-(((n : ℝ) * (k : ℝ)) / (c : ℝ))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hrpow_le_one : (2 : ℝ) ^ (-(((n : ℝ) * (k : ℝ)) / (c : ℝ))) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (by positivity))).trans_eq
        (Real.rpow_zero 2)
    have hp_pos : 0 < p := mul_pos hq₀_pos hrpow_pos
    have hp_lt_one : p < 1 :=
      (mul_le_mul_of_nonneg_left hrpow_le_one hq₀_pos.le).trans_lt (by simpa using hq₀_lt_one)
    let V := Fin n → ZMod 2
    have hV_card : Fintype.card V = 2 ^ n := by simp [V, ZMod.card]
    let T : Finset (Finset V) :=
      Finset.univ.filter fun A ↦
        A.card = c + 1 ∧ ∃ F : AffineSubspace (ZMod 2) V, IsKFlat k F ∧ (A : Set V) ⊆ (F : Set V)
    obtain ⟨ℱ, hℱ_card, hℱ_mem_card, hℱ_mem⟩ := card_kFlats_le (n := n) (k := k)
    have hT_sub : T ⊆ ℱ.biUnion fun G ↦ G.powersetCard (c + 1) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨_, hA_card, F, hF, hAF⟩
      exact Finset.mem_biUnion.mpr ⟨_, hℱ_mem F hF, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hAF hx⟩, hA_card⟩⟩
    have hT_card : T.card ≤ C₀ * (2 ^ n) ^ (k + 1) := by
      calc T.card
          ≤ (ℱ.biUnion fun G ↦ G.powersetCard (c + 1)).card := Finset.card_le_card hT_sub
        _ ≤ ∑ G ∈ ℱ, (G.powersetCard (c + 1)).card := Finset.card_biUnion_le
        _ ≤ ∑ _G ∈ ℱ, C₀ := Finset.sum_le_sum fun G hG ↦ by
            rw [Finset.card_powersetCard]; exact Nat.choose_le_choose (c + 1) (hℱ_mem_card G hG)
        _ = ℱ.card * C₀ := by simp
        _ ≤ (2 ^ n) ^ (k + 1) * C₀ := Nat.mul_le_mul_right C₀ hℱ_card
        _ = C₀ * (2 ^ n) ^ (k + 1) := mul_comm _ _
    let w : Finset V → ℝ := fun R ↦ p ^ R.card * (1 - p) ^ (Fintype.card V - R.card)
    have hw_pos : ∀ R : Finset V, 0 < w R := fun R ↦
      mul_pos (pow_pos hp_pos _) (pow_pos (sub_pos.mpr hp_lt_one) _)
    have hw_sum : ∑ R : Finset V, w R = 1 := by
      have hU := sum_powerset_mul_pow (Finset.univ : Finset V) p (1 - p)
      rw [add_sub_cancel, one_pow] at hU
      simpa [w, Finset.card_univ] using hU
    have hR_exp : ∑ R : Finset V, (R.card : ℝ) * w R = (2 ^ n : ℝ) * p := by
      simpa [w, hV_card] using sum_card_mul_bern (V := V) p
    have hbad_exp :
        ∑ R : Finset V, ((T.filter (· ⊆ R)).card : ℝ) * w R = (T.card : ℝ) * p ^ (c + 1) :=
      sum_filter_card_mul_bern T (c + 1) (fun A hA ↦ (Finset.mem_filter.mp hA).2.1) p
    have hpc : p ^ c = (2 * (C₀ : ℝ))⁻¹ * ((2 : ℝ) ^ (n * k))⁻¹ := by
      rw [← Real.rpow_natCast p c]; dsimp only [p]
      rw [Real.mul_rpow hq₀_pos.le hrpow_pos.le]
      have hq₀_c : q₀ ^ (c : ℝ) = (2 * (C₀ : ℝ))⁻¹ := by
        dsimp only [q₀]
        rw [← Real.rpow_mul (inv_pos.mpr hC₀_real_pos).le, inv_mul_cancel₀ hc_pos.ne',
          Real.rpow_one]
      have h2_c : ((2 : ℝ) ^ (-(((n : ℝ) * (k : ℝ)) / (c : ℝ)))) ^ (c : ℝ) =
          ((2 : ℝ) ^ (n * k))⁻¹ := by
        rw [← Real.rpow_mul (by norm_num), show -(((n : ℝ) * (k : ℝ)) / (c : ℝ)) * (c : ℝ) =
          -((n : ℝ) * (k : ℝ)) by field_simp, Real.rpow_neg (by norm_num), ← Nat.cast_mul,
          Real.rpow_natCast]
      rw [hq₀_c, h2_c]
    have hbound :
        ((1 / 2 : ℝ) * q₀) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
          (2 ^ n : ℝ) * p - (T.card : ℝ) * p ^ (c + 1) := by
      have hT_real : (T.card : ℝ) ≤ (C₀ : ℝ) * ((2 : ℝ) ^ n) ^ (k + 1) := by
        exact_mod_cast hT_card
      have hsub_le : (T.card : ℝ) * p ^ (c + 1) ≤ (1 / 2 : ℝ) * ((2 ^ n : ℝ) * p) := calc
        (T.card : ℝ) * p ^ (c + 1)
            ≤ ((C₀ : ℝ) * ((2 : ℝ) ^ n) ^ (k + 1)) * (p ^ c * p) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_right hT_real (by positivity)
          _ = (C₀ : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n * k)) *
                (((2 * (C₀ : ℝ))⁻¹ * ((2 : ℝ) ^ (n * k))⁻¹) * p) := by
              rw [hpc, ← pow_mul, ← pow_add]; ring_nf
          _ = (1 / 2 : ℝ) * ((2 ^ n : ℝ) * p) := by
              have hC₀_ne : (C₀ : ℝ) ≠ 0 := by positivity
              have h2nk_ne : (2 : ℝ) ^ (n * k) ≠ 0 := by positivity
              field_simp
      have hrhs_eq : (1 / 2 : ℝ) * ((2 ^ n : ℝ) * p) =
          ((1 / 2 : ℝ) * q₀) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
        have hpow_eq : (2 ^ n : ℝ) * p = q₀ * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
          dsimp only [p]
          calc (2 ^ n : ℝ) * (q₀ * (2 : ℝ) ^ (-(((n : ℝ) * (k : ℝ)) / (c : ℝ))))
              = q₀ * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(((n : ℝ) * (k : ℝ)) / (c : ℝ)))) := by
                rw [Real.rpow_natCast]; ring
            _ = q₀ * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
              rw [← Real.rpow_add (by norm_num),
                show (n : ℝ) + -(((n : ℝ) * (k : ℝ)) / (c : ℝ)) =
                  (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) by ring]
        rw [hpow_eq]; ring
      linarith
    have hexists_R : ∃ R : Finset V,
        ((1 / 2 : ℝ) * q₀) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) ≤
          (R.card : ℝ) - ((T.filter (· ⊆ R)).card : ℝ) := by
      by_contra hno; push Not at hno
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun R (_ : R ∈ Finset.univ) ↦ mul_lt_mul_of_pos_right (hno R) (hw_pos R)
      have hlhs : ∑ R : Finset V, ((R.card : ℝ) - ((T.filter (· ⊆ R)).card : ℝ)) * w R =
          (2 ^ n : ℝ) * p - (T.card : ℝ) * p ^ (c + 1) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hR_exp, hbad_exp]
      have hrhs : ∑ R : Finset V,
          (((1 / 2 : ℝ) * q₀) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ)))) * w R =
          ((1 / 2 : ℝ) * q₀) * (2 : ℝ) ^ ((n : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
        rw [← Finset.mul_sum, hw_sum, mul_one]
      rw [hlhs, hrhs] at hsum_lt; linarith
    rcases hexists_R with ⟨R, hR⟩
    let pick : Finset V → V := fun A ↦ if hA : A.Nonempty then hA.choose else 0
    have hpick_mem : ∀ A ∈ T, pick A ∈ A := fun A hA ↦ by
      have hne : A.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hA).2.1; omega)
      simpa [pick, hne] using hne.choose_spec
    let D : Finset V := (T.filter (· ⊆ R)).image pick
    let S_fin : Finset V := R \ D
    refine ⟨(S_fin : Set V), ?_, ?_⟩
    · rw [isKEvasive_iff]; intro F hF; by_contra hgt; push Not at hgt
      let SF : Finset V := S_fin.filter fun x ↦ x ∈ F
      have hSF_card : c + 1 ≤ SF.card := by
        rw [← Set.ncard_coe_finset, show (SF : Set V) = (S_fin : Set V) ∩ (F : Set V) from by
          ext x; simp [SF]]
        omega
      obtain ⟨A, hASF, hA_card⟩ := Finset.exists_subset_card_eq hSF_card
      have hA_sub_S : A ⊆ S_fin := fun x hx ↦ (Finset.mem_filter.mp (hASF hx)).1
      have hAT : A ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_card, F, hF,
        fun x hx ↦ (Finset.mem_filter.mp (hASF hx)).2⟩
      have hpick_D : pick A ∈ D := Finset.mem_image_of_mem pick
        (Finset.mem_filter.mpr ⟨hAT, hA_sub_S.trans Finset.sdiff_subset⟩)
      exact (Finset.mem_sdiff.mp (hA_sub_S (hpick_mem A hAT))).2 hpick_D
    · have hS_nat : R.card ≤ S_fin.card + D.card :=
        (Finset.card_le_card fun x hx ↦ by
          by_cases hxD : x ∈ D
          · exact Finset.mem_union_right _ hxD
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)).trans
            (Finset.card_union_le S_fin D)
      have hR_real : (R.card : ℝ) ≤ (S_fin.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hS_nat
      have hD_real : (D.card : ℝ) ≤ ((T.filter (· ⊆ R)).card : ℝ) := by
        exact_mod_cast (Finset.card_image_le : D.card ≤ (T.filter (· ⊆ R)).card)
      rw [Set.ncard_coe_finset]; linarith
  · push Not at hck
    refine ⟨1, one_pos, 0, fun n _ ↦ ⟨Set.univ, ?_, ?_⟩⟩
    · rw [isKEvasive_iff]; intro F hF; rw [Set.univ_inter, hF.ncard_eq]; exact hck
    · have hle_exp : (n : ℝ) * (1 - (k : ℝ) / (c : ℝ)) ≤ (n : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hdiv : 0 ≤ (k : ℝ) / (c : ℝ) := div_nonneg hk0 hc0.le
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hrpow := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hle_exp
      rw [Real.rpow_natCast] at hrpow
      rw [one_mul, Set.ncard_univ, Nat.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.card_zmod]
      push_cast; exact hrpow

end EvasiveSets

/-! ### 3. $k$-profiles, affine subspace avoiders, and finite symmetric differences -/

section ProfilesAndAvoiders

/-- The **$k$-profile** of $S \subseteq \mathbb{F}_2^n$ is the set of all cardinalities
$\lvert S \cap F\rvert$ as $F$ ranges over $k$-flats of $\mathbb{F}_2^n$. -/
def kProfile {n : ℕ} (k : ℕ) (S : Set (Fin n → ZMod 2)) : Set ℕ :=
  {t | ∃ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    IsKFlat k F ∧ (S ∩ (F : Set (Fin n → ZMod 2))).ncard = t}

/-- Definitional formula for `kProfile`. -/
theorem kProfile_def {n : ℕ} (k : ℕ) (S : Set (Fin n → ZMod 2)) :
    kProfile k S =
      {t | ∃ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F ∧ (S ∩ (F : Set (Fin n → ZMod 2))).ncard = t} :=
  (rfl)

/-- An integer $t$ belongs to the $k$-profile of $S$ if and only if some $k$-flat meets $S$ in $t$
points. -/
@[simp, grind =]
theorem mem_kProfile_iff {n k t : ℕ} {S : Set (Fin n → ZMod 2)} :
    t ∈ kProfile k S ↔
      ∃ F : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat k F ∧ (S ∩ (F : Set (Fin n → ZMod 2))).ncard = t :=
  (Iff.rfl)

/-- Membership in `kProfile k S` coincides with `InducesKTFlat k t S`. -/
theorem mem_kProfile_iff_inducesKTFlat {n k t : ℕ} {S : Set (Fin n → ZMod 2)} :
    t ∈ kProfile k S ↔ InducesKTFlat k t S :=
  (Iff.rfl)

/-- A subset $S \subseteq \mathbb{F}_2^n$ has an **even $k$-profile** if every element of
`kProfile k S` is even. -/
def HasEvenKProfile {n : ℕ} (k : ℕ) (S : Set (Fin n → ZMod 2)) : Prop :=
  ∀ t ∈ kProfile k S, Even t

/-- Definitional characterization of `HasEvenKProfile`. -/
theorem hasEvenKProfile_def {n : ℕ} (k : ℕ) (S : Set (Fin n → ZMod 2)) :
    HasEvenKProfile k S ↔ ∀ t ∈ kProfile k S, Even t :=
  (Iff.rfl)

/-- A set $S$ has an even $k$-profile if and only if every $t \in \mathrm{pf}_k(S)$ is even. -/
@[simp, grind =]
theorem hasEvenKProfile_iff {n k : ℕ} {S : Set (Fin n → ZMod 2)} :
    HasEvenKProfile k S ↔ ∀ t ∈ kProfile k S, Even t :=
  (Iff.rfl)

/-- Any set with an even $k$-profile is a $[k, 1]$-avoider. -/
theorem HasEvenKProfile.isKTAvoider_one {n k : ℕ} {S : Set (Fin n → ZMod 2)}
    (hS : HasEvenKProfile k S) : IsKTAvoider k 1 S := by
  rw [isKTAvoider_iff]
  intro h1
  exact Nat.not_even_one (hS 1 (mem_kProfile_iff_inducesKTFlat.mpr h1))

/-- Every $(n - k + 1)$-flat in $\mathbb{F}_2^n$ (with $1 \le k \le n$) has an even $k$-profile. -/
theorem obs_subspace_even_kProfile {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hH : IsKFlat (n - k + 1) H) :
    HasEvenKProfile k (H : Set (Fin n → ZMod 2)) := by
  rw [hasEvenKProfile_iff]
  rintro t ht
  rcases mem_kProfile_iff.mp ht with ⟨F, hF, rfl⟩
  by_cases hemp : ((H : Set (Fin n → ZMod 2)) ∩ (F : Set (Fin n → ZMod 2))).Nonempty
  · obtain ⟨p, hp⟩ := hemp
    let I : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := H ⊓ F
    have hpI : p ∈ I := (AffineSubspace.mem_inf_iff p H F).mpr hp
    have hI_ne : (I : Set (Fin n → ZMod 2)).Nonempty := ⟨p, hpI⟩
    have hI_dir : I.direction = H.direction ⊓ F.direction :=
      AffineSubspace.direction_inf_of_mem_inf hpI
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq H.direction F.direction
    have hsup_le : Module.finrank (ZMod 2) ↥(H.direction ⊔ F.direction) ≤ n := by
      have hle := Submodule.finrank_le (H.direction ⊔ F.direction)
      rwa [Module.finrank_fin_fun] at hle
    have hcodim : Module.finrank (ZMod 2) H.direction = n - (k - 1) := by
      rw [hH.finrank_direction]
      omega
    rw [hcodim, hF.finrank_direction, ← hI_dir] at hdim
    have hinf_pos : 1 ≤ Module.finrank (ZMod 2) I.direction := by omega
    have hcard : Nat.card I = 2 ^ Module.finrank (ZMod 2) I.direction := by
      have hc := AffineSubspace.card_eq_pow_finrank_direction hI_ne
      simpa [ZMod.card] using hc
    have hI_set : (I : Set (Fin n → ZMod 2)) =
        (H : Set (Fin n → ZMod 2)) ∩ (F : Set (Fin n → ZMod 2)) := rfl
    rw [← hI_set, ← Nat.card_coe_set_eq]
    change Even (Nat.card I)
    rw [hcard, ← Nat.sub_add_cancel hinf_pos, pow_succ]
    exact ⟨2 ^ (Module.finrank (ZMod 2) I.direction - 1), by ring⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.ncard_empty]
    exact Even.zero

/-- Every $(n - k + 1)$-flat in $\mathbb{F}_2^n$ (with $1 \le k \le n$) is a $[k, 1]$-avoider. -/
theorem obs_subspace_avoider {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hH : IsKFlat (n - k + 1) H) :
    IsKTAvoider k 1 (H : Set (Fin n → ZMod 2)) :=
  (obs_subspace_even_kProfile hk hkn hH).isKTAvoider_one

/-- An arbitrary union of $[k, 1]$-avoiders in $\mathbb{F}_2^n$ is a $[k, 1]$-avoider. -/
theorem isKTAvoider_one_iUnion {n k : ℕ} {ι : Type*} {S : ι → Set (Fin n → ZMod 2)}
    (hS : ∀ i, IsKTAvoider k 1 (S i)) : IsKTAvoider k 1 (⋃ i, S i) := by
  rw [isKTAvoider_iff_forall]
  intro F hF hcard
  have hne : ((⋃ i, S i) ∩ (F : Set (Fin n → ZMod 2))).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hne with ⟨x, hxU, hxF⟩
  rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
  have h1 : 1 ≤ (S i ∩ (F : Set (Fin n → ZMod 2))).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos).mpr ⟨x, hxi, hxF⟩)
  have h2 : (S i ∩ (F : Set (Fin n → ZMod 2))).ncard ≤
      ((⋃ j, S j) ∩ (F : Set (Fin n → ZMod 2))).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.subset_iUnion S i))
  exact (isKTAvoider_iff_forall k 1 (S i)).mp (hS i) F hF (by omega)

/-- Any union of $(n - k + 1)$-flats in $\mathbb{F}_2^n$ (with $1 \le k \le n$) is a
$[k, 1]$-avoider. -/
theorem basic_avoider_iUnion_flats {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {ι : Type*}
    {F : ι → AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : ∀ i, IsKFlat (n - k + 1) (F i)) :
    IsKTAvoider k 1 (⋃ i, (F i : Set (Fin n → ZMod 2))) :=
  isKTAvoider_one_iUnion fun i ↦ obs_subspace_avoider hk hkn (hF i)

/-- Any $d$-flat $F_0$ in $\mathbb{F}_2^n$ with $d_0 \le d$ can be covered by $d_0$-flats
contained in $F_0$. -/
theorem isKFlat_subset_iUnion_of_le {n d₀ d : ℕ} (hd : d₀ ≤ d)
    {F₀ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hF₀ : IsKFlat d F₀) :
    ∀ x ∈ F₀, ∃ F₁ : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat d₀ F₁ ∧ x ∈ F₁ ∧
      (F₁ : Set (Fin n → ZMod 2)) ⊆ (F₀ : Set (Fin n → ZMod 2)) := by
  intro x hx
  let b := Module.finBasisOfFinrankEq (ZMod 2) F₀.direction hF₀.finrank_direction
  let u : Fin d₀ → Fin n → ZMod 2 := fun i ↦ (b (Fin.castLE hd i) : Fin n → ZMod 2)
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range u)
  let F₁ : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' x W
  have hu_li : LinearIndependent (ZMod 2) u := by
    have hcomp : u = F₀.direction.subtype ∘ (b ∘ Fin.castLE hd) := rfl
    rw [hcomp]
    refine LinearIndependent.map' (b.linearIndependent.comp _ (Fin.castLE_injective hd))
      F₀.direction.subtype (Submodule.ker_subtype F₀.direction)
  have hW_rk : Module.finrank (ZMod 2) W = d₀ := by
    dsimp only [W]
    rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hW_le : W ≤ F₀.direction := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hd i)).2
  refine ⟨F₁, ?_, AffineSubspace.self_mem_mk' x W, ?_⟩
  · refine ⟨⟨x, AffineSubspace.self_mem_mk' x W⟩, ?_⟩
    change Module.finrank (ZMod 2) (AffineSubspace.mk' x W).direction = d₀
    rw [AffineSubspace.direction_mk']
    exact hW_rk
  · intro y hy
    have hyW : y -ᵥ x ∈ W := (AffineSubspace.mem_mk').mp hy
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction (hW_le hyW) hx

/-- The symmetric difference of a finite family of sets $S : \mathrm{Fin}\, a \to \mathrm{Set}\,
\alpha$, consisting of elements belonging to an odd number of the sets $S_j$. -/
def symmDiffFin {α : Type*} {a : ℕ} (S : Fin a → Set α) : Set α :=
  {x | Odd (@Finset.filter (Fin a) (fun j ↦ x ∈ S j) (Classical.decPred _) Finset.univ).card}

/-- Definitional formula for `symmDiffFin`. -/
theorem symmDiffFin_def {α : Type*} {a : ℕ} (S : Fin a → Set α) :
    symmDiffFin S =
      {x | Odd (@Finset.filter (Fin a) (fun j ↦ x ∈ S j) (Classical.decPred _) Finset.univ).card} :=
  (rfl)

/-- Membership in `symmDiffFin S` means belonging to an odd number of sets $S_j$. -/
@[simp, grind =]
theorem mem_symmDiffFin_iff {α : Type*} {a : ℕ} (S : Fin a → Set α) (x : α) :
    x ∈ symmDiffFin S ↔
      Odd (@Finset.filter (Fin a) (fun j ↦ x ∈ S j) (Classical.decPred _) Finset.univ).card :=
  (Iff.rfl)

/-- Membership in `symmDiffFin S` expressed using `Set.ncard`. -/
theorem mem_symmDiffFin_iff_ncard {α : Type*} {a : ℕ} (S : Fin a → Set α) (x : α) :
    x ∈ symmDiffFin S ↔ Odd {j : Fin a | x ∈ S j}.ncard := by
  classical
  rw [mem_symmDiffFin_iff, ← Set.ncard_coe_finset,
    show ((@Finset.filter (Fin a) (fun j ↦ x ∈ S j) (Classical.decPred _) Finset.univ :
      Finset (Fin a)) : Set (Fin a)) = {j : Fin a | x ∈ S j} from by ext j; simp]

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_natCast_eq_one_iff (m : ℕ) : (m : ZMod 2) = 1 ↔ Odd m := by
  have hmod : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    have hdiv := Nat.div_add_mod m 2
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    conv_lhs => rw [← hdiv]
    rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
  rw [hmod, Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

/-- Membership in `symmDiffFin S` holds at $x$ if and only if the $\mathbb{F}_2$-sum of the
indicator functions of $S_j$ evaluates to $1$ at $x$. -/
theorem mem_symmDiffFin_iff_sum_indicator {α : Type*} {a : ℕ} (S : Fin a → Set α) (x : α) :
    x ∈ symmDiffFin S ↔ (∑ j : Fin a, Set.indicator (S j) (1 : α → ZMod 2) x) = 1 := by
  classical
  have hsum : (∑ j : Fin a, Set.indicator (S j) (1 : α → ZMod 2) x) =
      ((@Finset.filter (Fin a) (fun j ↦ x ∈ S j) (Classical.decPred _)
        Finset.univ).card : ZMod 2) := by
    have hterm : ∀ j : Fin a, Set.indicator (S j) (1 : α → ZMod 2) x =
        @ite _ (x ∈ S j) (Classical.propDecidable (x ∈ S j)) (1 : ZMod 2) 0 := fun j ↦ by
      by_cases hj : x ∈ S j <;> simp [Set.indicator, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [mem_symmDiffFin_iff, hsum, zmod2_natCast_eq_one_iff]

/-- The $\mathbb{F}_2$-indicator function of `symmDiffFin S` is the pointwise sum of the
$\mathbb{F}_2$-indicator functions of the sets $S_j$. -/
theorem indicator_symmDiffFin {α : Type*} {a : ℕ} (S : Fin a → Set α) :
    Set.indicator (symmDiffFin S) (1 : α → ZMod 2) =
      ∑ j : Fin a, Set.indicator (S j) (1 : α → ZMod 2) := by
  ext x; rw [Finset.sum_apply]
  by_cases hx : x ∈ symmDiffFin S
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact ((mem_symmDiffFin_iff_sum_indicator S x).mp hx).symm
  · rw [Set.indicator_of_notMem hx]
    have hne : (∑ j : Fin a, Set.indicator (S j) (1 : α → ZMod 2) x) ≠ 1 :=
      fun h ↦ hx ((mem_symmDiffFin_iff_sum_indicator S x).mpr h)
    rcases zmod2_eq_zero_or_one (∑ j : Fin a, Set.indicator (S j) (1 : α → ZMod 2) x) with
        h0 | h1
    · exact h0.symm
    · exact (hne h1).elim

/-- The empty symmetric difference is empty. -/
@[simp]
theorem symmDiffFin_zero {α : Type*} (S : Fin 0 → Set α) : symmDiffFin S = ∅ := by
  ext x; simp [symmDiffFin_def]

/-- Inductive decomposition of a finite symmetric difference along `Fin (a + 1)`. -/
theorem symmDiffFin_succ {α : Type*} {a : ℕ} (S : Fin (a + 1) → Set α) :
    symmDiffFin S = symmDiff (S 0) (symmDiffFin fun j : Fin a ↦ S j.succ) := by
  ext x; rw [mem_symmDiffFin_iff_sum_indicator, Fin.sum_univ_succ, mem_symmDiff]
  have h1 : x ∈ S 0 ↔ Set.indicator (S 0) (1 : α → ZMod 2) x = 1 := by
    by_cases h : x ∈ S 0 <;> simp [h]
  have h2 : x ∈ symmDiffFin (fun j : Fin a ↦ S j.succ) ↔
      (∑ j : Fin a, Set.indicator (S j.succ) (1 : α → ZMod 2) x) = 1 :=
    mem_symmDiffFin_iff_sum_indicator _ x
  rw [h1, h2]
  rcases zmod2_eq_zero_or_one (Set.indicator (S 0) (1 : α → ZMod 2) x) with hu | hu <;>
    rcases zmod2_eq_zero_or_one
      (∑ j : Fin a, Set.indicator (S j.succ) (1 : α → ZMod 2) x) with hv | hv <;>
    simp [hu, hv]

/-- Set intersection distributes over finite symmetric differences. -/
theorem inter_symmDiffFin {α : Type*} {a : ℕ} (A : Set α) (S : Fin a → Set α) :
    A ∩ symmDiffFin S = symmDiffFin fun j ↦ A ∩ S j := by
  ext x; rw [Set.mem_inter_iff, mem_symmDiffFin_iff, mem_symmDiffFin_iff]
  by_cases hx : x ∈ A
  · simp only [hx, true_and]
    rw [show @Finset.filter (Fin a) (fun j ↦ x ∈ S j) (Classical.decPred _) Finset.univ =
      @Finset.filter (Fin a) (fun j ↦ x ∈ A ∩ S j) (Classical.decPred _) Finset.univ from
      by ext j; simp [hx]]
  · simp only [hx, false_and, false_iff]
    have hemp : @Finset.filter (Fin a) (fun j ↦ x ∈ A ∩ S j) (Classical.decPred _)
        Finset.univ = ∅ := by ext j; simp [hx]
    rw [hemp, Finset.card_empty]; decide

private lemma even_ncard_symmDiff {α : Type*} {U V : Set α} (hU_fin : U.Finite)
    (hV_fin : V.Finite) (hU : Even U.ncard) (hV : Even V.ncard) :
    Even (symmDiff U V).ncard := by
  have h1 : (U \ V).ncard + (U ∩ V).ncard = U.ncard := by
    rw [add_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard U V hU_fin]
  have h2 : (V \ U).ncard + (U ∩ V).ncard = V.ncard := by
    rw [Set.inter_comm U V, add_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard V U hV_fin]
  have h3 : (symmDiff U V).ncard = (U \ V).ncard + (V \ U).ncard :=
    Set.ncard_union_eq disjoint_sdiff_sdiff hU_fin.sdiff hV_fin.sdiff
  rcases hU with ⟨m, hm⟩; rcases hV with ⟨k, hk⟩
  exact ⟨m + k - (U ∩ V).ncard, by omega⟩

private lemma even_ncard_symmDiffFin {α : Type*} [Finite α] :
    ∀ {a : ℕ} (A : Fin a → Set α), (∀ j, Even (A j).ncard) → Even (symmDiffFin A).ncard
  | 0, A, _ => by
    rw [symmDiffFin_zero, Set.ncard_empty]
    exact Even.zero
  | _ + 1, A, hA => by
    rw [symmDiffFin_succ]
    exact even_ncard_symmDiff (Set.toFinite _) (Set.toFinite _) (hA 0)
      (even_ncard_symmDiffFin (fun j ↦ A j.succ) fun j ↦ hA j.succ)

/-- A finite symmetric difference of sets with even $k$-profiles has an even $k$-profile. -/
theorem hasEvenKProfile_symmDiffFin {n k a : ℕ} {S : Fin a → Set (Fin n → ZMod 2)}
    (hS : ∀ j, HasEvenKProfile k (S j)) :
    HasEvenKProfile k (symmDiffFin S) := by
  rw [hasEvenKProfile_iff]
  rintro t ht
  rcases mem_kProfile_iff.mp ht with ⟨F, hF, rfl⟩
  rw [Set.inter_comm, inter_symmDiffFin]
  refine even_ncard_symmDiffFin (fun j ↦ (F : Set (Fin n → ZMod 2)) ∩ S j) fun j ↦ ?_
  rw [Set.inter_comm]
  exact hS j _ (mem_kProfile_iff.mpr ⟨F, hF, rfl⟩)

/-- A finite symmetric difference of $(n - k + 1)$-flats in $\mathbb{F}_2^n$ (with
$1 \le k \le n$) is a $[k, 1]$-avoider. -/
theorem isKTAvoider_one_symmDiffFin_flats {n k a : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {F : Fin a → AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : ∀ j, IsKFlat (n - k + 1) (F j)) :
    IsKTAvoider k 1 (symmDiffFin fun j ↦ (F j : Set (Fin n → ZMod 2))) :=
  (hasEvenKProfile_symmDiffFin fun j ↦ obs_subspace_even_kProfile hk hkn (hF j)).isKTAvoider_one

/-- Any finite union of finite symmetric differences of $(n - k + 1)$-flats in $\mathbb{F}_2^n$
(with $1 \le k \le n$) is a $[k, 1]$-avoider. -/
theorem isKTAvoider_one_union_symmDiffFin_flats {n k b : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a : Fin b → ℕ} {F : ∀ i : Fin b, Fin (a i) → AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : ∀ i j, IsKFlat (n - k + 1) (F i j)) :
    IsKTAvoider k 1 (⋃ i : Fin b, symmDiffFin fun j ↦ (F i j : Set (Fin n → ZMod 2))) :=
  isKTAvoider_one_iUnion fun i ↦ isKTAvoider_one_symmDiffFin_flats hk hkn (hF i)

end ProfilesAndAvoiders

/-! ### 4. Reed–Muller code perspective -/

section ReedMullerPerspective

/-- Elementwise disjunction $\bigvee_{i=0}^{b-1} y_i$ of a finite family of binary vectors
$y : \mathrm{Fin}\, b \to \alpha \to \mathbb{F}_2$. -/
def elemDisj {α : Type*} {b : ℕ} (y : Fin b → α → ZMod 2) : α → ZMod 2 :=
  fun j ↦ if ∃ i, y i j = 1 then 1 else 0

/-- Definitional formula for `elemDisj`. -/
theorem elemDisj_def {α : Type*} {b : ℕ} (y : Fin b → α → ZMod 2) :
    elemDisj y = fun j ↦ if ∃ i, y i j = 1 then 1 else 0 :=
  (rfl)

/-- Evaluating `elemDisj y` at coordinate $j$ gives $1$ if some $y_i(j) = 1$, and $0$
otherwise. -/
@[simp, grind =]
theorem elemDisj_apply {α : Type*} {b : ℕ} (y : Fin b → α → ZMod 2) (j : α) :
    elemDisj y j = if ∃ i, y i j = 1 then 1 else 0 :=
  (rfl)

/-- The elementwise disjunction of $\mathbb{F}_2$-indicator functions of sets $S_i$ is the
$\mathbb{F}_2$-indicator function of $\bigcup_i S_i$. -/
theorem elemDisj_indicator {α : Type*} {b : ℕ} (S : Fin b → Set α) :
    elemDisj (fun i ↦ Set.indicator (S i) (1 : α → ZMod 2)) =
      Set.indicator (⋃ i, S i) (1 : α → ZMod 2) := by
  ext j
  rw [elemDisj_apply]
  by_cases hj : ∃ i, j ∈ S i
  · have h1 : ∃ i, Set.indicator (S i) (1 : α → ZMod 2) j = 1 := by
      rcases hj with ⟨i, hi⟩
      exact ⟨i, by simp [Set.indicator_of_mem hi]⟩
    rw [ite_eq_left h1, Set.indicator_of_mem (Set.mem_iUnion.mpr hj), Pi.one_apply]
  · have h0 : ¬ ∃ i, Set.indicator (S i) (1 : α → ZMod 2) j = 1 := by
      rintro ⟨i, hi⟩
      by_cases hji : j ∈ S i
      · exact hj ⟨i, hji⟩
      · simp [Set.indicator_of_notMem hji] at hi
    rw [ite_eq_right h0, Set.indicator_of_notMem (by simpa [Set.mem_iUnion] using hj)]

private lemma indicator_flat_mem_reedMullerCode {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hH : IsKFlat (n - k + 1) H) :
    Set.indicator (H : Set (Fin n → ZMod 2)) (1 : (Fin n → ZMod 2) → ZMod 2) ∈
      TauCeti.reedMullerCode (ZMod 2) ((k : ℤ) - 1) n := by
  obtain ⟨x₀, hx₀⟩ := hH.nonempty
  have hdual_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual H.direction) = k - 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual H.direction
    rw [Fintype.card_fin, hH.finrank_direction] at hsum
    omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (Submodule.euclideanDual H.direction) hdual_dim
  let v : Fin (k - 1) → Fin n → ZMod 2 := fun j ↦ (b j : Fin n → ZMod 2)
  have hmem_H_iff : ∀ y : Fin n → ZMod 2,
      y ∈ H ↔ ∀ j : Fin (k - 1), y ⬝ᵥ v j + x₀ ⬝ᵥ v j = 0 := by
    intro y
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub,
      ← Submodule.euclideanDual_euclideanDual H.direction]
    have hspan : Submodule.euclideanDual H.direction = Submodule.span (ZMod 2) (Set.range v) := by
      refine le_antisymm ?_ ?_
      · intro w hw
        have hval := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
        change ∑ j : Fin (k - 1), b.repr ⟨w, hw⟩ j • v j = w at hval
        rw [← hval]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (⟨j, rfl⟩ : v j ∈ Set.range v))
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact (b j).2
    rw [hspan, Submodule.mem_euclideanDual_span]
    constructor
    · intro h j
      have hj := h ⟨j, rfl⟩
      rw [dotProduct_comm, sub_dotProduct, sub_eq_zero] at hj
      exact (zmod2_add_eq_zero_iff _ _).mpr hj
    · rintro h _ ⟨j, rfl⟩
      rw [dotProduct_comm, sub_dotProduct, sub_eq_zero]
      exact (zmod2_add_eq_zero_iff _ _).mp (h j)
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    ∏ j : Fin (k - 1),
      (1 + (∑ m : Fin n, MvPolynomial.C (v j m) * MvPolynomial.X m) +
        MvPolynomial.C (x₀ ⬝ᵥ v j))
  have hP_eval : TauCeti.evalFuncLinearMap (ZMod 2) n P =
      Set.indicator (H : Set (Fin n → ZMod 2)) (1 : (Fin n → ZMod 2) → ZMod 2) := by
    ext y
    rw [TauCeti.evalFuncLinearMap_apply]
    simp only [P, map_prod, map_add, map_one, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    simp_rw [show ∀ j : Fin (k - 1), (∑ m : Fin n, v j m * y m) = y ⬝ᵥ v j from
      fun j ↦ by rw [dotProduct_comm]; rfl]
    by_cases hy : y ∈ H
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      exact Finset.prod_eq_one fun j _ ↦ by rw [add_assoc, (hmem_H_iff y).mp hy j, add_zero]
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ j : Fin (k - 1), y ⬝ᵥ v j + x₀ ⬝ᵥ v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hy ((hmem_H_iff y).mpr hall)
      rcases hex with ⟨j₀, hj₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rcases zmod2_eq_zero_or_one (y ⬝ᵥ v j₀ + x₀ ⬝ᵥ v j₀) with h0 | h1
      · exact (hj₀ h0).elim
      · rw [add_assoc, h1]; rfl
  have hP_deg : P.totalDegree ≤ k - 1 := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc (∑ j : Fin (k - 1),
            (1 + (∑ m : Fin n, MvPolynomial.C (v j m) * MvPolynomial.X m) +
              MvPolynomial.C (x₀ ⬝ᵥ v j)).totalDegree)
        ≤ ∑ _j : Fin (k - 1), 1 := Finset.sum_le_sum fun j _ ↦ by
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_))
              (by simp [MvPolynomial.totalDegree_C]))
          refine MvPolynomial.totalDegree_finsetSum_le fun m _ ↦
            (MvPolynomial.totalDegree_mul _ _).trans (by
              simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      _ = k - 1 := by simp
  have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [← hP_eval, ← hcast]
  exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hP_deg

private lemma monomialFun_eq_sum_indicator_flats {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin n → ℕ} (hi : i ∈ TauCeti.reducedExponentsLE 2 ((k : ℤ) - 1) n) :
    ∃ (c : ℕ) (F : Fin c → AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
      (∀ r, IsKFlat (n - k + 1) (F r)) ∧
      TauCeti.monomialFun (ZMod 2) i = ∑ r : Fin c,
        Set.indicator (F r : Set (Fin n → ZMod 2)) (1 : (Fin n → ZMod 2) → ZMod 2) := by
  classical
  rcases TauCeti.mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ i j = 1
  have hs_card : s.card ≤ k - 1 := by
    rw [← Nat.cast_sum] at hisum
    have hcard_eq : s.card = ∑ j : Fin n, i j := calc
      s.card = ∑ _j ∈ s, 1 := by simp
        _ = ∑ j : Fin n, if i j = 1 then 1 else 0 := by simp [s]
        _ = ∑ j : Fin n, i j := Finset.sum_congr rfl fun j _ ↦ by
            have hj := hilt j; interval_cases i j <;> simp
    omega
  have hkn1 : k - 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using Nat.sub_le_of_le_add (le_trans hkn (Nat.le_add_right n 1))
  obtain ⟨t, hst, ht_card⟩ := Finset.exists_superset_card_eq hs_card hkn1
  let G := {j : Fin n // j ∈ t \ s} → ZMod 2
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {w | ∀ j ∈ t, w j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {w₁ w₂} hw₁ hw₂ j hj ↦ by simp [hw₁ j hj, hw₂ j hj]
      smul_mem' := fun c {w} hw j hj ↦ by simp [hw j hj] }
  have hW_rk : Module.finrank (ZMod 2) W = n - k + 1 := by
    let e : W ≃ₗ[ZMod 2] ({j : Fin n // j ∉ t} → ZMod 2) :=
      { toFun := fun w j ↦ w.1 j.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun g ↦ ⟨fun j ↦ if hj : j ∉ t then g ⟨j, hj⟩ else 0, fun j hj ↦ by simp [hj]⟩
        left_inv := fun w ↦ by
          ext j
          by_cases hj : j ∈ t
          · simp [hj, w.2 j hj]
          · simp [hj]
        right_inv := fun g ↦ by ext j; simp [j.2] }
    rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe, ht_card]
    omega
  let base : G → Fin n → ZMod 2 := fun g j ↦
    if j ∈ s then 1 else if hj : j ∈ t \ s then g ⟨j, hj⟩ else 0
  let F₀ : G → AffineSubspace (ZMod 2) (Fin n → ZMod 2) := fun g ↦ AffineSubspace.mk' (base g) W
  have hF₀_flat : ∀ g, IsKFlat (n - k + 1) (F₀ g) := fun g ↦ by
    refine ⟨⟨base g, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
    change Module.finrank (ZMod 2) (AffineSubspace.mk' (base g) W).direction = n - k + 1
    rw [AffineSubspace.direction_mk']; exact hW_rk
  have hmem_F₀ : ∀ (g : G) (y : Fin n → ZMod 2),
      y ∈ F₀ g ↔ (∀ j ∈ s, y j = 1) ∧ ∀ j : {j : Fin n // j ∈ t \ s}, y j.1 = g j := fun g y ↦ by
    change (∀ j ∈ t, (y - base g) j = 0) ↔ _
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
      · have h0 := h j (hst hj)
        simp only [Pi.sub_apply, sub_eq_zero, base, hj, ↓reduceIte] at h0; exact h0
      · have h0 := h j.1 (Finset.mem_sdiff.mp j.2).1
        simp only [Pi.sub_apply, sub_eq_zero, base, (Finset.mem_sdiff.mp j.2).2, ↓reduceIte,
          j.2, dite_true] at h0
        exact h0
    · rintro ⟨hs_eq, hts_eq⟩ j hjt
      rw [Pi.sub_apply, sub_eq_zero]
      by_cases hjs : j ∈ s
      · simp [base, hjs, hs_eq j hjs]
      · have hjts : j ∈ t \ s := Finset.mem_sdiff.mpr ⟨hjt, hjs⟩
        dsimp only [base]; rw [ite_eq_right hjs, dite_eq_left hjts, hts_eq ⟨j, hjts⟩]
  have hmon_eq : TauCeti.monomialFun (ZMod 2) i =
      ∑ g : G, Set.indicator (F₀ g : Set (Fin n → ZMod 2)) (1 : (Fin n → ZMod 2) → ZMod 2) := by
    ext y; rw [TauCeti.monomialFun_apply, Finset.sum_apply]
    have hprod_s : (∏ j : Fin n, y j ^ i j) = ∏ j ∈ s, y j := by
      have hterm : ∀ j : Fin n, y j ^ i j = if j ∈ s then y j else 1 := fun j ↦ by
        have hj := hilt j; interval_cases hval : i j <;> simp [s, hval]
      simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hprod_s]
    by_cases hy : ∀ j ∈ s, y j = 1
    · let g₀ : G := fun j ↦ y j.1
      have huniq : ∀ g : G, y ∈ F₀ g ↔ g = g₀ := fun g ↦ by
        rw [hmem_F₀]
        exact ⟨fun h ↦ funext fun j ↦ (h.2 j).symm, fun h ↦ h ▸ ⟨hy, fun _ ↦ rfl⟩⟩
      rw [Finset.prod_eq_one hy, Fintype.sum_eq_single g₀]
      · rw [Set.indicator_of_mem ((huniq g₀).mpr rfl), Pi.one_apply]
      · intro g hg; rw [Set.indicator_of_notMem fun h ↦ hg ((huniq g).mp h)]
    · push Not at hy; rcases hy with ⟨j₀, hj₀s, hj₀1⟩
      have hj₀0 : y j₀ = 0 := by
        rcases zmod2_eq_zero_or_one (y j₀) with h0 | h1
        · exact h0
        · exact (hj₀1 h1).elim
      rw [Finset.prod_eq_zero hj₀s hj₀0]; symm
      exact Finset.sum_eq_zero fun g _ ↦
        Set.indicator_of_notMem (f := (1 : (Fin n → ZMod 2) → ZMod 2)) fun h ↦
          hj₀1 (((hmem_F₀ g y).mp h).1 j₀ hj₀s)
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  refine ⟨Fintype.card G, fun r ↦ F₀ (eG r), fun r ↦ hF₀_flat (eG r), ?_⟩
  rw [hmon_eq]
  exact (Fintype.sum_equiv eG _ (fun g ↦ Set.indicator (F₀ g : Set (Fin n → ZMod 2)) 1)
    fun _ ↦ rfl).symm

/-- Codewords of the binary Reed–Muller code $\mathcal{R}_2(k-1, n)$ (for $1 \le k \le n$) are
precisely the $\mathbb{F}_2$-indicator functions of finite symmetric differences of $(n-k+1)$-flats.
-/
theorem mem_reedMullerCode_iff_symmDiff_flats {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : (Fin n → ZMod 2) → ZMod 2) :
    x ∈ TauCeti.reedMullerCode (ZMod 2) ((k : ℤ) - 1) n ↔
      ∃ (c : ℕ) (F : Fin c → AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
        (∀ i, IsKFlat (n - k + 1) (F i)) ∧
        x = Set.indicator (symmDiffFin fun i ↦ (F i : Set (Fin n → ZMod 2))) 1 := by
  constructor
  · intro hx
    let S : Set ((Fin n → ZMod 2) → ZMod 2) :=
      {y | ∃ (c : ℕ) (F : Fin c → AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
        (∀ i, IsKFlat (n - k + 1) (F i)) ∧
        y = Set.indicator (symmDiffFin fun i ↦ (F i : Set (Fin n → ZMod 2))) 1}
    let M : Submodule (ZMod 2) ((Fin n → ZMod 2) → ZMod 2) :=
      { carrier := S
        zero_mem' := ⟨0, Fin.elim0, fun i ↦ i.elim0, by ext z; simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨c₁, F₁, hF₁, rfl⟩ ⟨c₂, F₂, hF₂, rfl⟩
          let F : Fin (c₁ + c₂) → AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
            fun i ↦ if hi : i.1 < c₁ then F₁ ⟨i.1, hi⟩ else F₂ ⟨i.1 - c₁, by omega⟩
          refine ⟨c₁ + c₂, F, fun i ↦ ?_, ?_⟩
          · dsimp only [F]; split_ifs <;> [exact hF₁ _; exact hF₂ _]
          · simp_rw [indicator_symmDiffFin, Fin.sum_univ_add]
            have hs1 : ∑ j : Fin c₁, Set.indicator (F₁ j : Set (Fin n → ZMod 2))
                (1 : (Fin n → ZMod 2) → ZMod 2) = ∑ j : Fin c₁,
                Set.indicator (F (Fin.castAdd c₂ j) : Set (Fin n → ZMod 2)) 1 :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hFeq : F (Fin.castAdd c₂ j) = F₁ j := by
                  dsimp only [F]; rw [dite_eq_left (show (Fin.castAdd c₂ j).1 < c₁ from j.2)]; rfl
                rw [hFeq]
            have hs2 : ∑ j : Fin c₂, Set.indicator (F₂ j : Set (Fin n → ZMod 2))
                (1 : (Fin n → ZMod 2) → ZMod 2) = ∑ j : Fin c₂,
                Set.indicator (F (Fin.natAdd c₁ j) : Set (Fin n → ZMod 2)) 1 :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hFeq : F (Fin.natAdd c₁ j) = F₂ j := by
                  dsimp only [F]
                  rw [dite_eq_right (show ¬ (Fin.natAdd c₁ j).1 < c₁ from by simp)]
                  congr 1; exact Fin.ext (by simp)
                rw [hFeq]
            rw [← hs1, ← hs2]
        smul_mem' := by
          rintro a y ⟨c, F, hF, rfl⟩
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by ext z; simp⟩
          · exact ⟨c, F, hF, by simp⟩ }
    have hle : TauCeti.reedMullerCode (ZMod 2) ((k : ℤ) - 1) n ≤ M := by
      rw [TauCeti.reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe] at hi
      obtain ⟨c, F, hF, hmon⟩ := monomialFun_eq_sum_indicator_flats hk hkn hi
      exact ⟨c, F, hF, by rw [hmon, indicator_symmDiffFin]⟩
    exact hle hx
  · rintro ⟨c, F, hF, rfl⟩
    rw [indicator_symmDiffFin]
    exact Submodule.sum_mem _ fun i _ ↦ indicator_flat_mem_reedMullerCode hk hkn (hF i)

/-- Functions arising as elementwise disjunctions of finite collections of codewords in
$\mathcal{R}_2(k-1, n)$ (for $1 \le k \le n$) are precisely the $\mathbb{F}_2$-indicator functions
of finite unions of finite symmetric differences of $(n - k + 1)$-flats. -/
theorem elemDisj_reedMullerCode_iff_union_symmDiff_flats {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : (Fin n → ZMod 2) → ZMod 2) :
    (∃ (b : ℕ) (y : Fin b → (Fin n → ZMod 2) → ZMod 2),
        (∀ i, y i ∈ TauCeti.reedMullerCode (ZMod 2) ((k : ℤ) - 1) n) ∧ x = elemDisj y) ↔
      ∃ (b : ℕ) (a : Fin b → ℕ)
        (F : ∀ i : Fin b, Fin (a i) → AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
        (∀ i j, IsKFlat (n - k + 1) (F i j)) ∧
        x = Set.indicator
          (⋃ i : Fin b, symmDiffFin fun j ↦ (F i j : Set (Fin n → ZMod 2))) 1 := by
  constructor
  · rintro ⟨b, y, hy, rfl⟩
    have hrep : ∀ i : Fin b, ∃ (c : ℕ) (F : Fin c → AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
        (∀ j, IsKFlat (n - k + 1) (F j)) ∧
        y i = Set.indicator (symmDiffFin fun j ↦ (F j : Set (Fin n → ZMod 2))) 1 :=
      fun i ↦ (mem_reedMullerCode_iff_symmDiff_flats hk hkn (y i)).mp (hy i)
    choose a F hF hy_eq using hrep
    refine ⟨b, a, F, hF, ?_⟩
    have hy_fun : y = fun i ↦ Set.indicator
        (symmDiffFin fun j ↦ (F i j : Set (Fin n → ZMod 2))) (1 : (Fin n → ZMod 2) → ZMod 2) :=
      funext hy_eq
    rw [hy_fun, elemDisj_indicator]
  · rintro ⟨b, a, F, hF, rfl⟩
    let y : Fin b → (Fin n → ZMod 2) → ZMod 2 := fun i ↦
      Set.indicator (symmDiffFin fun j ↦ (F i j : Set (Fin n → ZMod 2))) 1
    refine ⟨b, y, fun i ↦ ?_, ?_⟩
    · exact (mem_reedMullerCode_iff_symmDiff_flats hk hkn (y i)).mpr ⟨a i, F i, hF i, rfl⟩
    · rw [elemDisj_indicator]

private lemma mem_reedMullerCode_one_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ TauCeti.reedMullerCode (ZMod 2) 1 n ↔
      ∃ (a : Fin n → ZMod 2) (c : ZMod 2), f = fun x ↦ x ⬝ᵥ a + c := by
  constructor
  · intro hf
    let M : Submodule (ZMod 2) ((Fin n → ZMod 2) → ZMod 2) :=
      { carrier := {g | ∃ (a : Fin n → ZMod 2) (c : ZMod 2), g = fun x ↦ x ⬝ᵥ a + c}
        zero_mem' := ⟨0, 0, by ext x; simp⟩
        add_mem' := by
          rintro g₁ g₂ ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
          refine ⟨a₁ + a₂, c₁ + c₂, by ext x; simp [dotProduct_add]; ring⟩
        smul_mem' := by
          rintro r g ⟨a, c, rfl⟩
          refine ⟨r • a, r * c, by ext x; simp [dotProduct_smul, smul_eq_mul]; ring⟩ }
    have hle : TauCeti.reedMullerCode (ZMod 2) 1 n ≤ M := by
      rw [TauCeti.reedMullerCode_def, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, ZMod.card, ← Nat.cast_sum] at hi
      rcases hi with ⟨hilt, hisum⟩
      have hisum_le : ∑ j : Fin n, i j ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hisum_le with h0 | h1
      · have hi0 : ∀ j : Fin n, i j = 0 := fun j ↦
          Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
        refine ⟨0, 1, by ext x; simp [TauCeti.monomialFun_apply, hi0]⟩
      · have hex : ∃ j₀ : Fin n, i j₀ = 1 := by
          by_contra hno; push Not at hno
          have hzero : ∑ j : Fin n, i j = 0 := Finset.sum_eq_zero fun j _ ↦ by
            have hj := hilt j; have hne := hno j; omega
          omega
        rcases hex with ⟨j₀, hj₀⟩
        have hother : ∀ j : Fin n, j ≠ j₀ → i j = 0 := fun j hj ↦ by
          by_contra hne0
          have hpair : ∑ k ∈ ({j₀, j} : Finset (Fin n)), i k ≤ ∑ k : Fin n, i k :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_pair hj.symm, hj₀] at hpair
          have hge1 : 1 ≤ i j := Nat.pos_of_ne_zero hne0
          omega
        refine ⟨Pi.single j₀ 1, 0, ?_⟩
        ext x
        rw [TauCeti.monomialFun_apply, add_zero, dotProduct_single, mul_one,
          Finset.prod_eq_single j₀ (fun j _ hne ↦ by rw [hother j hne, pow_zero])
            (fun h ↦ (h (Finset.mem_univ j₀)).elim), hj₀, pow_one]
    exact hle hf
  · rintro ⟨a, c, rfl⟩
    let P : MvPolynomial (Fin n) (ZMod 2) :=
      (∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j) + MvPolynomial.C c
    have hP_eval : TauCeti.evalFuncLinearMap (ZMod 2) n P = fun x ↦ x ⬝ᵥ a + c := by
      ext x
      rw [TauCeti.evalFuncLinearMap_apply]
      simp [P, dotProduct, mul_comm]
    have hP_deg : P.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le ?_ (by simp [MvPolynomial.totalDegree_C]))
      exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    rw [← hP_eval]
    exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hP_deg

private lemma hammingNorm_eq_two_pow_sub_ncard_zero {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    hammingNorm f = 2 ^ n - {x : Fin n → ZMod 2 | f x = 0}.ncard := by
  let Z : Set (Fin n → ZMod 2) := {x | f x = 0}
  have hsupp : Function.support f = Zᶜ := by ext x; simp [Z]
  have hsum := Set.ncard_add_ncard_compl Z (Set.toFinite _)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsum
  rw [TauCeti.hammingNorm_eq_ncard_support, hsupp]
  change (Zᶜ).ncard = 2 ^ n - Z.ncard
  omega

/-- Possible Hamming weights of elementwise disjunctions of finite collections of codewords in the
first-order binary Reed–Muller code $\mathcal{R}_2(1, n)$ (for any $n \in \mathbb{N}$, in
particular $n \ge 1$). -/
theorem weight_elemDisj_reedMullerOne_iff {n : ℕ} (w : ℕ) :
    (∃ (b : ℕ) (y : Fin b → (Fin n → ZMod 2) → ZMod 2),
        (∀ i, y i ∈ TauCeti.reedMullerCode (ZMod 2) 1 n) ∧ hammingNorm (elemDisj y) = w) ↔
      w = 0 ∨ w = 2 ^ n ∨ ∃ c, 1 ≤ c ∧ c ≤ n ∧ w = 2 ^ n - 2 ^ (n - c) := by
  constructor
  · rintro ⟨b, y, hy, rfl⟩
    have hy_aff : ∀ i : Fin b, ∃ (a : Fin n → ZMod 2) (c : ZMod 2),
        y i = fun x ↦ x ⬝ᵥ a + c := fun i ↦ (mem_reedMullerCode_one_iff (y i)).mp (hy i)
    choose a c hy_eq using hy_aff
    let F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {x | ∀ i : Fin b, x ⬝ᵥ a i = c i}
        smul_vsub_vadd_mem' := fun r x₁ x₂ x₃ hx₁ hx₂ hx₃ i ↦ by
          have h1 : x₁ ⬝ᵥ a i = c i := hx₁ i
          have h2 : x₂ ⬝ᵥ a i = c i := hx₂ i
          have h3 : x₃ ⬝ᵥ a i = c i := hx₃ i
          simp only [vsub_eq_sub, vadd_eq_add, add_dotProduct, smul_dotProduct,
            sub_dotProduct, smul_eq_mul, h1, h2, h3, sub_self, mul_zero, zero_add] }
    have hZ_eq : {x : Fin n → ZMod 2 | elemDisj y x = 0} = (F : Set (Fin n → ZMod 2)) := by
      ext x
      have hzero_iff : elemDisj y x = 0 ↔ ∀ i, y i x = 0 := by
        rw [elemDisj_apply]
        constructor
        · intro h i
          have hno : ¬ ∃ i', y i' x = 1 := fun hex ↦ by
            rw [ite_eq_left hex] at h; exact one_ne_zero h
          rcases zmod2_eq_zero_or_one (y i x) with h0 | h1
          · exact h0
          · exact (hno ⟨i, h1⟩).elim
        · intro h
          have hno : ¬ ∃ i, y i x = 1 := fun ⟨i, hi⟩ ↦ by
            rw [h i] at hi; exact zero_ne_one hi
          rw [ite_eq_right hno]
      change elemDisj y x = 0 ↔ ∀ i : Fin b, x ⬝ᵥ a i = c i
      rw [hzero_iff]
      refine forall_congr' fun i ↦ ?_
      rw [hy_eq i, zmod2_add_eq_zero_iff]
    rw [hammingNorm_eq_two_pow_sub_ncard_zero, hZ_eq]
    by_cases hF_ne : (F : Set (Fin n → ZMod 2)).Nonempty
    · let d := Module.finrank (ZMod 2) F.direction
      have hd_le : d ≤ n := by
        have hle := Submodule.finrank_le F.direction
        rwa [Module.finrank_fin_fun] at hle
      have hF_card : (F : Set (Fin n → ZMod 2)).ncard = 2 ^ d := by
        have hc := AffineSubspace.card_eq_pow_finrank_direction hF_ne
        rw [ZMod.card] at hc
        rw [← Nat.card_coe_set_eq]; exact hc
      rw [hF_card]
      by_cases hdn : d = n
      · left; rw [hdn, Nat.sub_self]
      · right; right
        refine ⟨n - d, by omega, by omega, ?_⟩
        rw [show n - (n - d) = d by omega]
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      rw [hF_ne, Set.ncard_empty, Nat.sub_zero]
      right; left; rfl
  · rintro (rfl | rfl | ⟨c, hc1, hcn, rfl⟩)
    · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
      have h0 : elemDisj (α := Fin n → ZMod 2) Fin.elim0 = 0 := by ext x; simp [elemDisj_apply]
      rw [h0, hammingNorm_zero]
    · refine ⟨1, fun _ _ ↦ 1, fun _ ↦ (mem_reedMullerCode_one_iff _).mpr ⟨0, 1, by ext x; simp⟩,
        ?_⟩
      have h1 : elemDisj (fun _ : Fin 1 ↦ fun _ : Fin n → ZMod 2 ↦ (1 : ZMod 2)) =
          Function.const (Fin n → ZMod 2) (1 : ZMod 2) := by ext x; simp [elemDisj_apply]
      rw [h1, TauCeti.hammingNorm_const]
      simp [ZMod.card]
    · let y : Fin c → (Fin n → ZMod 2) → ZMod 2 := fun i x ↦ x ⟨i.1, lt_of_lt_of_le i.2 hcn⟩
      refine ⟨c, y, fun i ↦ (mem_reedMullerCode_one_iff (y i)).mpr
        ⟨Pi.single ⟨i.1, lt_of_lt_of_le i.2 hcn⟩ 1, 0, by ext x; simp [y, dotProduct_single]⟩, ?_⟩
      let Z : Set (Fin n → ZMod 2) := {x | ∀ j : Fin n, j.1 < c → x j = 0}
      have hZ_eq : {x : Fin n → ZMod 2 | elemDisj y x = 0} = Z := by
        ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, elemDisj_apply]
        constructor
        · intro h j hj
          have hno : ¬ ∃ i : Fin c, y i x = 1 := fun hex ↦ by
            rw [ite_eq_left hex] at h; exact one_ne_zero h
          rcases zmod2_eq_zero_or_one (x j) with h0 | h1
          · exact h0
          · exact (hno ⟨⟨j.1, hj⟩, h1⟩).elim
        · intro h
          have hno : ¬ ∃ i : Fin c, y i x = 1 := fun ⟨i, hi⟩ ↦ by
            dsimp only [y] at hi
            rw [h ⟨i.1, lt_of_lt_of_le i.2 hcn⟩ i.2] at hi
            exact zero_ne_one hi
          rw [ite_eq_right hno]
      have heq : ↥Z ≃ ({j : Fin n // c ≤ j.1} → ZMod 2) :=
        { toFun := fun x j ↦ x.1 j.1
          invFun := fun g ↦
            ⟨fun j ↦ if hj : c ≤ j.1 then g ⟨j, hj⟩ else 0, fun j hj ↦ by simp [not_le.mpr hj]⟩
          left_inv := fun x ↦ by
            ext j; by_cases hj : c ≤ j.1 <;> simp [hj, fun h ↦ x.2 j (not_le.mp h)]
          right_inv := fun g ↦ by ext j; simp [j.2] }
      have heqv : {j : Fin n // c ≤ j.1} ≃ Fin (n - c) :=
        { toFun := fun j ↦ ⟨j.1.1 - c, by omega⟩
          invFun := fun k ↦ ⟨⟨c + k.1, by omega⟩, by simp⟩
          left_inv := fun j ↦ by ext; simp; omega
          right_inv := fun k ↦ by ext; simp }
      have hZ_card : Z.ncard = 2 ^ (n - c) := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_fun, Nat.card_zmod,
          Nat.card_eq_fintype_card, Fintype.card_congr heqv, Fintype.card_fin]
      rw [hammingNorm_eq_two_pow_sub_ncard_zero, hZ_eq, hZ_card]

end ReedMullerPerspective

/-! ### 5. Non-vacuity witness on a quarter-space in $\mathrm{AG}(4,2)$ -/

section NonVacuity

/-- Explicit quarter-space $\{x \in \mathbb{F}_2^4 \mid x_0 = 1 \land x_1 = 1\}$ in
$\mathrm{AG}(4, 2)$. -/
def quarterSpace4 : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2) where
  carrier := {x | x 0 = 1 ∧ x 1 = 1}
  smul_vsub_vadd_mem' := fun r x₁ x₂ x₃ hx₁ hx₂ hx₃ ↦ by
    have h1 : x₁ 0 = 1 ∧ x₁ 1 = 1 := hx₁
    have h2 : x₂ 0 = 1 ∧ x₂ 1 = 1 := hx₂
    have h3 : x₃ 0 = 1 ∧ x₃ 1 = 1 := hx₃
    simp [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Definitional carrier formula for `quarterSpace4`. -/
theorem quarterSpace4_def :
    (quarterSpace4 : Set (Fin 4 → ZMod 2)) = {x | x 0 = 1 ∧ x 1 = 1} :=
  (rfl)

/-- Membership characterization for `quarterSpace4`. -/
@[simp, grind =]
theorem mem_quarterSpace4_iff (x : Fin 4 → ZMod 2) :
    x ∈ quarterSpace4 ↔ x 0 = 1 ∧ x 1 = 1 :=
  (Iff.rfl)

/-- `quarterSpace4` is a $2$-flat in $\mathrm{AG}(4, 2)$. -/
theorem isKFlat_quarterSpace4 : IsKFlat 2 quarterSpace4 := by
  let x₀ : Fin 4 → ZMod 2 := fun _ ↦ 1
  have hx₀ : x₀ ∈ quarterSpace4 := ⟨rfl, rfl⟩
  let e : quarterSpace4.direction ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun v j ↦ v.1 ⟨j.1 + 2, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨fun j ↦ if hj : j.1 < 2 then 0 else g ⟨j.1 - 2, by omega⟩, by
          rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀, vadd_eq_add]
          simp [x₀]⟩
      left_inv := fun v ↦ by
        ext j
        have hv : v.1 +ᵥ x₀ ∈ quarterSpace4 :=
          AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀
        have hv0 : v.1 0 = 0 := by
          rcases zmod2_eq_zero_or_one (v.1 0) with h | h
          · exact h
          · have hbad : (1 : ZMod 2) + 1 = 1 := by simpa [x₀, h] using hv.1
            exact absurd hbad (by decide)
        have hv1 : v.1 1 = 0 := by
          rcases zmod2_eq_zero_or_one (v.1 1) with h | h
          · exact h
          · have hbad : (1 : ZMod 2) + 1 = 1 := by simpa [x₀, h] using hv.2
            exact absurd hbad (by decide)
        fin_cases j <;> simp [hv0, hv1]
      right_inv := fun g ↦ by ext j; fin_cases j <;> simp }
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- `quarterSpace4` has cardinality $4$. -/
theorem ncard_quarterSpace4 : (quarterSpace4 : Set (Fin 4 → ZMod 2)).ncard = 4 := by
  simpa using isKFlat_quarterSpace4.ncard_eq

/-- `quarterSpace4` is a genuine nontrivial $[3, 1]$-avoider in $\mathrm{AG}(4, 2)$. -/
theorem isKTAvoider_quarterSpace4 :
    IsKTAvoider 3 1 (quarterSpace4 : Set (Fin 4 → ZMod 2)) :=
  obs_subspace_avoider (n := 4) (k := 3) (by omega) (by omega) isKFlat_quarterSpace4

/-- `quarterSpace4` is a genuine nontrivial $[3, 4]$-evasive set in $\mathrm{AG}(4, 2)$
(satisfying $k + 1 \le c < 2^k$). -/
theorem isKEvasive_quarterSpace4 :
    IsKEvasive 3 4 (quarterSpace4 : Set (Fin 4 → ZMod 2)) := by
  rw [isKEvasive_iff]
  intro F _
  calc ((quarterSpace4 : Set (Fin 4 → ZMod 2)) ∩ (F : Set (Fin 4 → ZMod 2))).ncard
      ≤ (quarterSpace4 : Set (Fin 4 → ZMod 2)).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    _ = 4 := ncard_quarterSpace4

/-- Non-vacuity sanity witness: there exists a proper nonempty subset of $\mathbb{F}_2^4$ that is
both a $[3, 1]$-avoider and $[3, 4]$-evasive. -/
theorem exists_nontrivial_avoider_and_evasive :
    ∃ S : Set (Fin 4 → ZMod 2), S.Nonempty ∧ S ≠ Set.univ ∧
      IsKTAvoider 3 1 S ∧ IsKEvasive 3 4 S := by
  refine ⟨(quarterSpace4 : Set (Fin 4 → ZMod 2)), isKFlat_quarterSpace4.nonempty, ?_,
    isKTAvoider_quarterSpace4, isKEvasive_quarterSpace4⟩
  intro h
  have hz : (0 : Fin 4 → ZMod 2) ∈ quarterSpace4 := by
    change (0 : Fin 4 → ZMod 2) ∈ (quarterSpace4 : Set (Fin 4 → ZMod 2))
    rw [h]
    trivial
  exact zero_ne_one hz.1

end NonVacuity

end Papers.arxiv_2505_24072
