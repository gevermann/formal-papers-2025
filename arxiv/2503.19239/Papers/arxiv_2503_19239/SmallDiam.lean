module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, Hong Liu, Guiying Yan,
   "Isodiametric inequality for vector spaces", arXiv:2503.19239,
   https://arxiv.org/abs/2503.19239. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19239.MetricSpace

import Mathlib.LinearAlgebra.Dual.Lemmas
import Papers.arxiv_2503_19239.Intersecting
import Papers.arxiv_2503_19239.Preliminaries

/-!
# Isodiametric Inequality for Vector Spaces: Small-Diameter Cases (`d ≤ 3`)

Formalization of the $n > 2d$ cases for $d \in \{0, 1, 2, 3\}$ of the isodiametric inequality for
the $q$-Hamming metric on subspaces of a finite-dimensional vector space over a finite field, from
Section 3 (Subsections 3.1 and 3.2) of Jiaqi Liao, Hong Liu, and Guiying Yan, *Isodiametric
inequality for vector spaces* (`main.tex`), under standard Lean
axioms.

## Main declarations

- `Submodule.card_le_of_subspaceDiam_le_zero`: diameter-$0$ bound $|\mathcal{F}| \le 1$.
- `Submodule.card_le_of_subspaceDiam_le_one`: diameter-$1$ bound $|\mathcal{F}| \le 2$.
- `Submodule.card_le_of_subspaceDiam_le_two`: diameter-$2$ bound
  $|\mathcal{F}| \le 1 + \binom{\dim_F V}{1}_q$ for $\dim_F V > 4$.
- `Submodule.card_le_of_subspaceDiam_le_three`: diameter-$3$ bound
  $|\mathcal{F}| \le 1 + \binom{\dim_F V}{1}_q + \binom{\dim_F V - 1}{1}_q$ for $\dim_F V > 6$.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem `\label{main_thm}` ($n > 2d$, $d \in \{0, 1, 2, 3\}$) and Section 3
    (line 365): `Submodule.card_le_of_subspaceDiam_le_zero`,
    `Submodule.card_le_of_subspaceDiam_le_one`.
  - Section 3, Subsection 3.1 (lines 373–410, case $d = 2$):
    `Submodule.card_le_of_subspaceDiam_le_two`.
  - Section 3, Subsection 3.2 (lines 411–456, case $d = 3$):
    `Submodule.card_le_of_subspaceDiam_le_three`.

-/

@[expose] public section

namespace Papers.arxiv_2503_19239

namespace Submodule

open _root_.Submodule

/-! ### 1. Private arithmetic and slice-counting helpers -/

section Helpers

private lemma natCard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    Nat.card s ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have huniq : Unique ↥s :=
      { default := ⟨a, ha⟩
        uniq := fun x ↦ Subtype.ext (hs x.2 ha) }
    rw [Nat.card_unique]

private lemma exists_ne_of_one_lt_natCard {α : Type*} {s : Set α} (h : 1 < Nat.card s) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  by_contra hsub
  push Not at hsub
  exact absurd (natCard_le_one_of_subsingleton fun x hx y hy ↦ hsub x hx y hy) (by omega)

private lemma qBinom_one_right_add_add_one_le {q a b : ℕ} (hq : 2 ≤ q) :
    qBinom q a 1 + qBinom q b 1 + 1 ≤ qBinom q (max a b + 1) 1 := by
  have ha : qBinom q a 1 ≤ qBinom q (max a b) 1 := qBinom_mono_left q (le_max_left a b)
  have hb : qBinom q b 1 ≤ qBinom q (max a b) 1 := qBinom_mono_left q (le_max_right a b)
  have hmul : 2 * qBinom q (max a b) 1 ≤ q * qBinom q (max a b) 1 := Nat.mul_le_mul_right _ hq
  rw [qBinom_succ_succ q (max a b) 0, pow_one, zero_add, qBinom_zero_right]
  omega

private lemma one_le_qBinom_one_right {q n : ℕ} (hn : 1 ≤ n) : 1 ≤ qBinom q n 1 :=
  Nat.qBinom_pos q hn

private lemma two_le_natCard_divisionRing (F : Type*) [DivisionRing F] [Finite F] :
    2 ≤ Nat.card F :=
  Finite.one_lt_card

private lemma natCard_dimSlice_zero_le_one {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ℱ : Set (Submodule F V)) :
    Nat.card (dimSlice ℱ 0) ≤ 1 :=
  (natCard_dimSlice_le_qBinom ℱ 0).trans_eq (qBinom_zero_right _ _)

private lemma natCard_dimSlice_le_one_of_le {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {k : ℕ}
    {Y : Submodule F V} (hY : Module.finrank F Y ≤ k) (hle : ∀ X ∈ dimSlice ℱ k, X ≤ Y) :
    Nat.card (dimSlice ℱ k) ≤ 1 := by
  refine natCard_le_one_of_subsingleton fun X₁ hX₁ X₂ hX₂ ↦ ?_
  have h1 : X₁ = Y := Submodule.eq_of_le_of_finrank_le (hle X₁ hX₁) (hX₁.2 ▸ hY)
  have h2 : X₂ = Y := Submodule.eq_of_le_of_finrank_le (hle X₂ hX₂) (hX₂.2 ▸ hY)
  exact h1.trans h2.symm

private lemma finrank_inf_lt_of_ne {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Y₁ Y₂ : Submodule F V} {r : ℕ}
    (h1 : Module.finrank F Y₁ = r) (h2 : Module.finrank F Y₂ = r) (hne : Y₁ ≠ Y₂) :
    Module.finrank F ↥(Y₁ ⊓ Y₂) < r := by
  have hle : Module.finrank F ↥(Y₁ ⊓ Y₂) ≤ r := h1 ▸ Submodule.finrank_mono inf_le_left
  by_contra hge
  push Not at hge
  have hEq1 : Y₁ ⊓ Y₂ = Y₁ := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have hEq2 : Y₁ ⊓ Y₂ = Y₂ := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact hne (hEq1.symm.trans hEq2)

private lemma natCard_dimSlice_le_qBinom_one_of_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {k : ℕ}
    {Y : Submodule F V} (hY : Module.finrank F Y ≤ k + 1) (hle : ∀ X ∈ dimSlice ℱ k, X ≤ Y) :
    Nat.card (dimSlice ℱ k) ≤ qBinom (Nat.card F) (k + 1) 1 := by
  have hFinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hcard :
      Nat.card (dimSlice ℱ k) ≤ Nat.card {X : Submodule F V // X ≤ Y ∧ Module.finrank F X = k} :=
    Nat.card_le_card_of_injective
      (fun X : dimSlice ℱ k ↦
        (⟨X.1, hle X.1 X.2, X.2.2⟩ : {X : Submodule F V // X ≤ Y ∧ Module.finrank F X = k}))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [natCard_le_and_finrank_eq Y k] at hcard
  rcases lt_trichotomy (Module.finrank F Y) k with hlt | heq | hgt
  · rw [qBinom_eq_zero_of_lt _ hlt] at hcard
    exact hcard.trans (Nat.zero_le _)
  · rw [heq, qBinom_self] at hcard
    exact hcard.trans (one_le_qBinom_one_right (Nat.succ_pos k))
  · have hy : Module.finrank F Y = k + 1 := by omega
    rw [hy] at hcard
    have hsymm : qBinom (Nat.card F) (k + 1) k = qBinom (Nat.card F) (k + 1) 1 := by
      simpa [Nat.add_sub_cancel] using qBinom_symm (Nat.card F) (Nat.succ_pos k : 1 ≤ k + 1)
    exact hcard.trans_eq hsymm

private lemma natCard_dimSlice_le_qBinom_one_of_le_bound {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 3) {k y B : ℕ} {Y : Submodule F V}
    (hY : Module.finrank F Y ≤ y) (hle : ∀ X ∈ dimSlice ℱ k, X ≤ Y)
    (h1 : 1 ≤ k → y - k + 1 ≤ B) (h2 : k + 1 ≤ B) :
    Nat.card (dimSlice ℱ k) ≤ qBinom (Nat.card F) B 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (natCard_dimSlice_zero_le_one ℱ).trans (one_le_qBinom_one_right (by omega))
  · rcases le_or_gt (Module.finrank F Y) k with hYk | hYk
    · exact (natCard_dimSlice_le_one_of_le hYk hle).trans (one_le_qBinom_one_right (by omega))
    · have hInt : IsSIntersecting (k - 1) (dimSlice ℱ k) := by
        simpa using isSIntersecting_dimSlice_of_subspaceDiam_le (k := k) hdiam
      have hbound := natCard_le_max_qBinom_of_le_of_isSIntersecting
        (Y := Y) (k := k) (s := k - 1) (ℱ := dimSlice ℱ k) (by omega)
        (fun _ hX ↦ hX.2) hle hInt
      have hsub1 : k - (k - 1) = 1 := by omega
      have hsub2 : 2 * k - (k - 1) = k + 1 := by omega
      have hsub3 : Module.finrank F Y - (k - 1) ≤ B := by
        have := h1 hk
        omega
      rw [hsub1, hsub2] at hbound
      exact hbound.trans (max_le (qBinom_mono_left _ hsub3) (qBinom_mono_left _ h2))

private lemma natCard_dimSlice_le_qBinom_one_of_bound {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 3) {k B : ℕ}
    (h1 : 1 ≤ k → Module.finrank F V - k + 1 ≤ B) (h2 : k + 1 ≤ B) :
    Nat.card (dimSlice ℱ k) ≤ qBinom (Nat.card F) B 1 :=
  natCard_dimSlice_le_qBinom_one_of_le_bound hdiam (Y := ⊤) (finrank_top F V).le
    (fun _ _ ↦ le_top) h1 h2

private lemma natCard_eq_sum_Icc_dimSlice {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {m D : ℕ}
    (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + D)) (hmD : m + D ≤ Module.finrank F V) :
    Nat.card ℱ = ∑ k ∈ Finset.Icc m (m + D), Nat.card (dimSlice ℱ k) := by
  rw [natCard_eq_sum_dimSlice]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k _ hk_not
    have hemp : dimSlice ℱ k = ∅ := by
      by_contra hne
      have hmem : k ∈ dimSupp ℱ := Set.nonempty_iff_ne_empty.mpr hne
      have hicc := hsupp hmem
      exact hk_not (Finset.mem_Icc.mpr hicc)
    simp [hemp]

private lemma mem_dimSupp_add_dimSpan {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {m : ℕ}
    (hm : m ∈ dimSupp ℱ) (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + dimSpan ℱ)) :
    m + dimSpan ℱ ∈ dimSupp ℱ := by
  rcases Nat.eq_zero_or_pos (dimSpan ℱ) with h0 | hpos
  · simpa [h0] using hm
  · by_contra hnot
    have hle : dimSpan ℱ ≤ dimSpan ℱ - 1 := by
      refine dimSpan_le_iff.mpr fun A hA B hB ↦ ?_
      have hA_supp : Module.finrank F A ∈ dimSupp ℱ := mem_dimSupp_iff.mpr ⟨A, hA, rfl⟩
      have hB_supp : Module.finrank F B ∈ dimSupp ℱ := mem_dimSupp_iff.mpr ⟨B, hB, rfl⟩
      obtain ⟨hAlo, hAhi⟩ := hsupp hA_supp
      obtain ⟨hBlo, hBhi⟩ := hsupp hB_supp
      have hA_ne : Module.finrank F A ≠ m + dimSpan ℱ := fun h ↦ hnot (h ▸ hA_supp)
      have hB_ne : Module.finrank F B ≠ m + dimSpan ℱ := fun h ↦ hnot (h ▸ hB_supp)
      omega
    omega

private lemma sum_Icc_add_one (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.Icc m (m + 1), f k = f m + f (m + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_add_two (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.Icc m (m + 2), f k = f m + f (m + 1) + f (m + 2) := by
  rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega), sum_Icc_add_one]

private lemma sum_Icc_add_three (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.Icc m (m + 3), f k = f m + f (m + 1) + f (m + 2) + f (m + 3) := by
  rw [show m + 3 = (m + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega), sum_Icc_add_two]

private lemma natCard_dualAnnihilator_image {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (ℱ : Set (Submodule F V)) :
    Nat.card (dualAnnihilator '' ℱ) = Nat.card ℱ :=
  (Nat.card_congr (Equiv.Set.image _ ℱ dualAnnihilator_injective)).symm

end Helpers

/-! ### 2. Cases `d = 0` and `d = 1` -/

section DiamZeroAndOne

/-- **Isodiametric bound for diameter `0`**: over any division ring $F$, any family
$\mathcal{F}$ of subspaces of a finite-dimensional $F$-vector space $V$ with
$\mathrm{diam}(\mathcal{F}) \le 0$ has cardinality at most $1$. -/
theorem card_le_of_subspaceDiam_le_zero {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 0) :
    Nat.card ℱ ≤ 1 := by
  refine natCard_le_one_of_subsingleton fun A hA B hB ↦ ?_
  have hdist : subspaceDist A B = 0 :=
    Nat.eq_zero_of_le_zero ((subspaceDist_le_subspaceDiam hA hB).trans hdiam)
  exact subspaceDist_eq_zero_iff.mp hdist

/-- **Isodiametric bound for diameter `1`**: over any division ring $F$, any family $\mathcal{F}$
of subspaces of a finite-dimensional $F$-vector space $V$ with $\mathrm{diam}(\mathcal{F}) \le 1$
has cardinality at most $2$. -/
theorem card_le_of_subspaceDiam_le_one {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 1) :
    Nat.card ℱ ≤ 2 := by
  classical
  by_cases hsub : ℱ.Subsingleton
  · exact (natCard_le_one_of_subsingleton hsub).trans (by decide)
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨A, hA, B, hB, hne⟩ := hsub
    have hAB_le : subspaceDist A B ≤ 1 := (subspaceDist_le_subspaceDiam hA hB).trans hdiam
    have hAB_ne : subspaceDist A B ≠ 0 := fun h0 ↦ hne (subspaceDist_eq_zero_iff.mp h0)
    have hAB_grass := subspaceDist_add_two_mul_inf A B
    have hmem : ∀ C ∈ ℱ, C = A ∨ C = B := fun C hC ↦ by
      have hAC_le : subspaceDist A C ≤ 1 := (subspaceDist_le_subspaceDiam hA hC).trans hdiam
      have hBC_le : subspaceDist B C ≤ 1 := (subspaceDist_le_subspaceDiam hB hC).trans hdiam
      have hAC_grass := subspaceDist_add_two_mul_inf A C
      have hBC_grass := subspaceDist_add_two_mul_inf B C
      have hzero : subspaceDist A C = 0 ∨ subspaceDist B C = 0 := by omega
      rcases hzero with h0 | h0
      · exact Or.inl (subspaceDist_eq_zero_iff.mp h0).symm
      · exact Or.inr (subspaceDist_eq_zero_iff.mp h0).symm
    have hinj : Function.Injective (fun C : ↥ℱ ↦ decide (C.1 = A)) := by
      intro C₁ C₂ heq
      rcases hmem C₁.1 C₁.2 with h1 | h1 <;> rcases hmem C₂.1 C₂.2 with h2 | h2
      · exact Subtype.ext (h1.trans h2.symm)
      · simp [h1, h2, hne.symm] at heq
      · simp [h1, h2, hne.symm] at heq
      · exact Subtype.ext (h1.trans h2.symm)
    exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by simp)

end DiamZeroAndOne

/-! ### 3. Case `d = 2` (`dim V > 4`) -/

section DiamTwo

private lemma card_le_of_subspaceDiam_le_two_of_minSupp {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 4 < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 2) {m : ℕ}
    (hm2 : 2 * m ≤ Module.finrank F V - dimSpan ℱ) (hm_mem : m ∈ dimSupp ℱ)
    (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + dimSpan ℱ)) :
    Nat.card ℱ ≤ 1 + qBinom (Nat.card F) (Module.finrank F V) 1 := by
  set n := Module.finrank F V
  set q := Nat.card F
  set D := dimSpan ℱ
  have hq : 2 ≤ q := two_le_natCard_divisionRing F
  have hdiam3 : subspaceDiam ℱ ≤ 3 := by omega
  have hD : D ≤ 2 := (dimSpan_le_subspaceDiam ℱ).trans hdiam
  have hcard : Nat.card ℱ = ∑ k ∈ Finset.Icc m (m + D), Nat.card (dimSlice ℱ k) :=
    natCard_eq_sum_Icc_dimSlice hsupp (by omega)
  have hD_cases : D = 0 ∨ D = 1 ∨ D = 2 := by omega
  rcases hD_cases with hD0 | hD1 | hD2
  · rw [hcard, hD0, add_zero, Finset.Icc_self, Finset.sum_singleton]
    have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q n 1 :=
      natCard_dimSlice_le_qBinom_one_of_bound hdiam3 (by omega) (by omega)
    omega
  · rw [hcard, hD1, sum_Icc_add_one]
    rcases le_or_gt (Nat.card (dimSlice ℱ (m + 1))) 1 with h1 | h1
    · have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q n 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam3 (by omega) (by omega)
      omega
    · obtain ⟨Y₁, hY₁, Y₂, hY₂, hne⟩ := exists_ne_of_one_lt_natCard h1
      have hZ_dim : Module.finrank F ↥(Y₁ ⊓ Y₂) ≤ m :=
        Nat.lt_succ_iff.mp (finrank_inf_lt_of_ne hY₁.2 hY₂.2 hne)
      have hleZ : ∀ X ∈ dimSlice ℱ m, X ≤ Y₁ ⊓ Y₂ := fun X hX ↦
        le_inf (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₁)
          (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₂)
      have h0 : Nat.card (dimSlice ℱ m) ≤ 1 := natCard_dimSlice_le_one_of_le hZ_dim hleZ
      have hm1 : Nat.card (dimSlice ℱ (m + 1)) ≤ qBinom q n 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam3 (by omega) (by omega)
      omega
  · rw [hcard, hD2, sum_Icc_add_two]
    have hq_step : qBinom q (n - 1) 1 + qBinom q (n - 1) 1 + 1 ≤ qBinom q n 1 := by
      have h := qBinom_one_right_add_add_one_le (a := n - 1) (b := n - 1) hq
      rwa [max_self, Nat.sub_add_cancel (by omega)] at h
    rcases le_or_gt (Nat.card (dimSlice ℱ (m + 2))) 1 with h2 | h2
    · have hm2_mem : m + 2 ∈ dimSupp ℱ := hD2 ▸ mem_dimSupp_add_dimSpan hm_mem hsupp
      obtain ⟨Y, hY_mem, hY_dim⟩ := mem_dimSupp_iff.mp hm2_mem
      have hY : Y ∈ dimSlice ℱ (m + 2) := ⟨hY_mem, hY_dim⟩
      have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q (n - 1) 1 :=
        natCard_dimSlice_le_qBinom_one_of_le_bound hdiam3 (Y := Y) (y := m + 2) hY_dim.le
          (fun X hX ↦ le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY)
          (by omega) (by omega)
      have hm1 : Nat.card (dimSlice ℱ (m + 1)) ≤ qBinom q (n - 1) 1 :=
        (natCard_dimSlice_le_qBinom_one_of_le (Y := Y) (by omega)
          fun X hX ↦ le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY).trans
          (qBinom_mono_left q (by omega))
      omega
    · obtain ⟨Y₁, hY₁, Y₂, hY₂, hne⟩ := exists_ne_of_one_lt_natCard h2
      have hZ_dim : Module.finrank F ↥(Y₁ ⊓ Y₂) ≤ m + 1 :=
        Nat.lt_succ_iff.mp (finrank_inf_lt_of_ne hY₁.2 hY₂.2 hne)
      have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q (n - 1) 1 :=
        (natCard_dimSlice_le_qBinom_one_of_le (Y := Y₁ ⊓ Y₂) hZ_dim fun X hX ↦
          le_inf (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₁)
            (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₂)).trans
          (qBinom_mono_left q (by omega))
      have hm1 : Nat.card (dimSlice ℱ (m + 1)) ≤ 1 :=
        natCard_dimSlice_le_one_of_le (Y := Y₁ ⊓ Y₂) hZ_dim fun X hX ↦
          le_inf (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₁)
            (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₂)
      have hm2_le : Nat.card (dimSlice ℱ (m + 2)) ≤ qBinom q (n - 1) 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam3 (by omega) (by omega)
      omega

/-- **Isodiametric bound for diameter `2`**: over a finite field $F$, if $4 < \dim_F V$ and
$\mathcal{F}$ is a family of subspaces of $V$ with $\mathrm{diam}(\mathcal{F}) \le 2$, then
$|\mathcal{F}| \le 1 + \binom{\dim_F V}{1}_q$. -/
theorem card_le_of_subspaceDiam_le_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 4 < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 2) :
    Nat.card ℱ ≤ 1 + qBinom (Nat.card F) (Module.finrank F V) 1 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, hm2, ⟨hm_mem, hsupp⟩ | ⟨hm_mem, hsupp⟩⟩ := exists_dual_minSupp_le hne
    · exact card_le_of_subspaceDiam_le_two_of_minSupp hn hdiam hm2 hm_mem hsupp
    · have hfin : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
        Subspace.dual_finrank_eq
      have hcard := card_le_of_subspaceDiam_le_two_of_minSupp
        (V := Module.Dual F V) (ℱ := dualAnnihilator '' ℱ)
        (hfin.symm ▸ hn)
        (by rwa [subspaceDiam_dualAnnihilator_image])
        (by rwa [hfin, dimSpan_dualAnnihilator_image])
        hm_mem
        (by rwa [dimSpan_dualAnnihilator_image])
      rwa [natCard_dualAnnihilator_image, hfin] at hcard

end DiamTwo

/-! ### 4. Case `d = 3` (`dim V > 6`) -/

section DiamThree

private lemma card_le_of_subspaceDiam_le_three_of_minSupp {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 6 < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 3) {m : ℕ}
    (hm2 : 2 * m ≤ Module.finrank F V - dimSpan ℱ) (hm_mem : m ∈ dimSupp ℱ)
    (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + dimSpan ℱ)) :
    Nat.card ℱ ≤
      1 + qBinom (Nat.card F) (Module.finrank F V) 1 +
        qBinom (Nat.card F) (Module.finrank F V - 1) 1 := by
  set n := Module.finrank F V
  set q := Nat.card F
  set D := dimSpan ℱ
  have hq : 2 ≤ q := two_le_natCard_divisionRing F
  have hD : D ≤ 3 := (dimSpan_le_subspaceDiam ℱ).trans hdiam
  have hcard : Nat.card ℱ = ∑ k ∈ Finset.Icc m (m + D), Nat.card (dimSlice ℱ k) :=
    natCard_eq_sum_Icc_dimSlice hsupp (by omega)
  have hq_step1 : qBinom q (n - 1) 1 + qBinom q (n - 1) 1 + 1 ≤ qBinom q n 1 := by
    have h := qBinom_one_right_add_add_one_le (a := n - 1) (b := n - 1) hq
    rwa [max_self, Nat.sub_add_cancel (by omega)] at h
  have hq_step2 : qBinom q (n - 2) 1 + qBinom q (n - 2) 1 + 1 ≤ qBinom q (n - 1) 1 := by
    have h := qBinom_one_right_add_add_one_le (a := n - 2) (b := n - 2) hq
    rwa [max_self, show n - 2 + 1 = n - 1 by omega] at h
  have hD_cases : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 := by omega
  rcases hD_cases with hD0 | hD1 | hD2 | hD3
  · rw [hcard, hD0, add_zero, Finset.Icc_self, Finset.sum_singleton]
    have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q n 1 :=
      natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
    omega
  · rw [hcard, hD1, sum_Icc_add_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [zero_add]
      have h0 : Nat.card (dimSlice ℱ 0) ≤ 1 := natCard_dimSlice_zero_le_one ℱ
      have h1 : Nat.card (dimSlice ℱ 1) ≤ qBinom q n 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      omega
    · have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q n 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      have h1 : Nat.card (dimSlice ℱ (m + 1)) ≤ qBinom q (n - 1) 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      omega
  · rw [hcard, hD2, sum_Icc_add_two]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add]
      have h0 : Nat.card (dimSlice ℱ 0) ≤ 1 := natCard_dimSlice_zero_le_one ℱ
      have h1 : Nat.card (dimSlice ℱ 1) ≤ qBinom q n 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      have h2 : Nat.card (dimSlice ℱ 2) ≤ qBinom q (n - 1) 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      omega
    · have h1 : Nat.card (dimSlice ℱ (m + 1)) ≤ qBinom q (n - 1) 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      rcases le_or_gt (Nat.card (dimSlice ℱ (m + 2))) 1 with h2 | h2
      · have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q n 1 :=
          natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
        omega
      · obtain ⟨Y₁, hY₁, Y₂, hY₂, hne⟩ := exists_ne_of_one_lt_natCard h2
        have hZ_dim : Module.finrank F ↥(Y₁ ⊓ Y₂) ≤ m + 1 :=
          Nat.lt_succ_iff.mp (finrank_inf_lt_of_ne hY₁.2 hY₂.2 hne)
        have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q (n - 1) 1 :=
          (natCard_dimSlice_le_qBinom_one_of_le (Y := Y₁ ⊓ Y₂) hZ_dim fun X hX ↦
            le_inf (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₁)
              (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₂)).trans
            (qBinom_mono_left q (by omega))
        have hm2_le : Nat.card (dimSlice ℱ (m + 2)) ≤ qBinom q (n - 1) 1 :=
          natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
        omega
  · rw [hcard, hD3, sum_Icc_add_three]
    have h2 : Nat.card (dimSlice ℱ (m + 2)) ≤ qBinom q (n - 1) 1 :=
      natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
    rcases le_or_gt (Nat.card (dimSlice ℱ (m + 3))) 1 with h3 | h3
    · have hm3_mem : m + 3 ∈ dimSupp ℱ := hD3 ▸ mem_dimSupp_add_dimSpan hm_mem hsupp
      obtain ⟨Y, hY_mem, hY_dim⟩ := mem_dimSupp_iff.mp hm3_mem
      have hY : Y ∈ dimSlice ℱ (m + 3) := ⟨hY_mem, hY_dim⟩
      have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q (n - 2) 1 :=
        natCard_dimSlice_le_qBinom_one_of_le_bound hdiam (Y := Y) (y := m + 3) hY_dim.le
          (fun X hX ↦ le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY)
          (by omega) (by omega)
      have h1 : Nat.card (dimSlice ℱ (m + 1)) ≤ qBinom q (n - 2) 1 :=
        natCard_dimSlice_le_qBinom_one_of_le_bound hdiam (Y := Y) (y := m + 3) hY_dim.le
          (fun X hX ↦ le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY)
          (by omega) (by omega)
      have hmono : qBinom q (n - 1) 1 ≤ qBinom q n 1 := qBinom_mono_left q (by omega)
      omega
    · obtain ⟨Y₁, hY₁, Y₂, hY₂, hne⟩ := exists_ne_of_one_lt_natCard h3
      have hZ_dim : Module.finrank F ↥(Y₁ ⊓ Y₂) ≤ m + 2 :=
        Nat.lt_succ_iff.mp (finrank_inf_lt_of_ne hY₁.2 hY₂.2 hne)
      have h0 : Nat.card (dimSlice ℱ m) ≤ qBinom q (n - 2) 1 :=
        natCard_dimSlice_le_qBinom_one_of_le_bound hdiam (Y := Y₁ ⊓ Y₂) (y := m + 2) hZ_dim
          (fun X hX ↦
            le_inf (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₁)
              (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₂))
          (by omega) (by omega)
      have h1 : Nat.card (dimSlice ℱ (m + 1)) ≤ qBinom q (n - 2) 1 :=
        (natCard_dimSlice_le_qBinom_one_of_le (Y := Y₁ ⊓ Y₂) hZ_dim fun X hX ↦
          le_inf (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₁)
            (le_of_mem_dimSlice_of_subspaceDiam_le hdiam (by omega) hX hY₂)).trans
          (qBinom_mono_left q (by omega))
      have hm3_le : Nat.card (dimSlice ℱ (m + 3)) ≤ qBinom q (n - 1) 1 :=
        natCard_dimSlice_le_qBinom_one_of_bound hdiam (by omega) (by omega)
      omega

/-- **Isodiametric bound for diameter `3`**: over a finite field $F$, if $6 < \dim_F V$ and
$\mathcal{F}$ is a family of subspaces of $V$ with $\mathrm{diam}(\mathcal{F}) \le 3$, then
$|\mathcal{F}| \le 1 + \binom{\dim_F V}{1}_q + \binom{\dim_F V - 1}{1}_q$. -/
theorem card_le_of_subspaceDiam_le_three {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 6 < Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 3) :
    Nat.card ℱ ≤
      1 + qBinom (Nat.card F) (Module.finrank F V) 1 +
        qBinom (Nat.card F) (Module.finrank F V - 1) 1 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, hm2, ⟨hm_mem, hsupp⟩ | ⟨hm_mem, hsupp⟩⟩ := exists_dual_minSupp_le hne
    · exact card_le_of_subspaceDiam_le_three_of_minSupp hn hdiam hm2 hm_mem hsupp
    · have hfin : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
        Subspace.dual_finrank_eq
      have hcard := card_le_of_subspaceDiam_le_three_of_minSupp
        (V := Module.Dual F V) (ℱ := dualAnnihilator '' ℱ)
        (hfin.symm ▸ hn)
        (by rwa [subspaceDiam_dualAnnihilator_image])
        (by rwa [hfin, dimSpan_dualAnnihilator_image])
        hm_mem
        (by rwa [dimSpan_dualAnnihilator_image])
      rwa [natCard_dualAnnihilator_image, hfin] at hcard

end DiamThree

end Submodule

end Papers.arxiv_2503_19239
