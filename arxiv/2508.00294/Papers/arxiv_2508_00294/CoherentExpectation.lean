module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import Papers.arxiv_2508_00294.DeFinettiPrevision
public import Papers.arxiv_2508_00294.Representability

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Coherent Comparative Expectations (`arxiv-2508.00294`, Theorem 1 & Example 3)

Theorem 1 (`\label{bbEtheorem}`, lines 432–447 and 772–780) and Example 3
(`\label{coherencyexample}`, lines 537–541) of Pedersen and Alexander (`arXiv:2508.00294`):
extension of $\rho$-coherent systems (CS1), linear-space characterization of $\rho$-coherence
(CS2) and its bounded Archimedean corollary, Hahn-field and ordered-field expectation
representations (CS3) with event-probability restrictions, and everywhere-defined extensions of
$\mathbb{R}$-valued expectations (Example 3); see `CoherentExpectationErrata.lean` for sharpness.

## Main declarations

- `IsFieldProbability`, `IsFieldExpectation.isFieldProbability_indicatorGamble`.
- `bbEtheorem_cs1`, `IsCompleteOn.isWeakOrderOn_of_isRhoCoherent`,
  `exists_complete_isRhoCoherent_extension`, `exists_complete_isRhoCoherent_extension_gambleWeakGt`,
  `exists_complete_isRhoCoherent_extension_gambleSimplyGt`,
  `exists_complete_isRhoCoherent_extension_gambleUnifGt`.
- `indifSubmodule`, `PreorderQuotient`, `bbEtheorem_cs2`, `bbEtheorem_cs2_gambleWeakGt`,
  `IsArchimedeanOn`, `isArchimedeanOn_iff_archimedean`,
  `isComparativePrevisionSystem_and_isDeFinettiCoherent_iff_archimedean`.
- `exists_isPosArchimedeanSelection_mem`, `isRhoCoherent_of_isFieldExpectation_represents`,
  `exists_hahnLexical_expectation_of_isRhoCoherent`, `bbEtheorem_cs3_iff_of_strictPref_one_zero`,
  `bbEtheorem_cs3`, `bbEtheorem_cs3_gambleWeakGt`, `bbEtheorem_cs3_gambleSimplyGt`,
  `bbEtheorem_cs3_gambleUnifGt`, `exists_fieldProbability_of_isRhoCoherent`.
- `coherencyexample_iff`, `coherencyexample_iff_gambleWeakGt`,
  `coherencyexample_iff_gambleSimplyGt`, `coherencyexample_iff_gambleUnifGt`.

## Source correspondence

`main.tex`. -/

@[expose] public section

open scoped HahnSeries

namespace Papers.arxiv_2508_00294

open scoped Papers.arxiv_2508_00294

section FieldProbabilities
variable {Ω : Type*}

/-- An $\mathbb{F}$-valued finitely additive probability function on $\mathcal{P}(\Omega)$. -/
def IsFieldProbability (F : Type*) [Field F] [LinearOrder F] (p : Set Ω → F) : Prop :=
  (∀ E : Set Ω, 0 ≤ p E) ∧ p Set.univ = 1 ∧
    ∀ E₁ E₂ : Set Ω, Disjoint E₁ E₂ → p (E₁ ∪ E₂) = p E₁ + p E₂
lemma isFieldProbability_def (F : Type*) [Field F] [LinearOrder F] (p : Set Ω → F) :
    IsFieldProbability F p = ((∀ E : Set Ω, 0 ≤ p E) ∧ p Set.univ = 1 ∧
      ∀ E₁ E₂ : Set Ω, Disjoint E₁ E₂ → p (E₁ ∪ E₂) = p E₁ + p E₂) := rfl
@[simp, grind =] lemma isFieldProbability_iff {F : Type*} [Field F] [LinearOrder F]
    {p : Set Ω → F} : IsFieldProbability F p ↔
      (∀ E : Set Ω, 0 ≤ p E) ∧ p Set.univ = 1 ∧
        ∀ E₁ E₂ : Set Ω, Disjoint E₁ E₂ → p (E₁ ∪ E₂) = p E₁ + p E₂ := Iff.rfl

section Helpers
variable {F : Type*} [Field F] [LinearOrder F] {p : Set Ω → F}
lemma IsFieldProbability.nonneg (hp : IsFieldProbability F p) (E : Set Ω) : 0 ≤ p E := hp.1 E
lemma IsFieldProbability.map_univ (hp : IsFieldProbability F p) : p Set.univ = 1 := hp.2.1
lemma IsFieldProbability.map_union_disjoint (hp : IsFieldProbability F p) {E₁ E₂ : Set Ω}
    (hd : Disjoint E₁ E₂) : p (E₁ ∪ E₂) = p E₁ + p E₂ := hp.2.2 E₁ E₂ hd
lemma IsFieldProbability.map_empty [IsStrictOrderedRing F] (hp : IsFieldProbability F p) :
    p ∅ = 0 := by
  have h := hp.map_union_disjoint (Set.disjoint_empty ∅); rw [Set.empty_union] at h; linarith
lemma IsFieldProbability.mono [IsStrictOrderedRing F] (hp : IsFieldProbability F p)
    {E₁ E₂ : Set Ω} (hsub : E₁ ⊆ E₂) : p E₁ ≤ p E₂ := by
  have h := hp.map_union_disjoint (disjoint_sdiff_self_right : Disjoint E₁ (E₂ \ E₁))
  rw [Set.union_sdiff_cancel hsub] at h; linarith [hp.nonneg (E₂ \ E₁)]
lemma IsFieldProbability.le_one [IsStrictOrderedRing F] (hp : IsFieldProbability F p) (E : Set Ω) :
    p E ≤ 1 := hp.map_univ ▸ hp.mono (Set.subset_univ E)
lemma IsFieldProbability.map_compl [IsStrictOrderedRing F] (hp : IsFieldProbability F p)
    (E : Set Ω) : p Eᶜ = 1 - p E := by
  have h := hp.map_union_disjoint (disjoint_compl_right (a := E))
  rw [Set.union_compl_self, hp.map_univ] at h; linarith
end Helpers

/-- Restricting an $\mathbb{F}$-valued expectation on $X$ (containing all indicator gambles) to
events yields an $\mathbb{F}$-valued finitely additive probability function. -/
theorem IsFieldExpectation.isFieldProbability_indicatorGamble {F : Type*} [Field F]
    [LinearOrder F] [Algebra ℝ F] {X : Set (Ω → ℝ)} {E : (Ω → ℝ) → F}
    (hE : IsFieldExpectation F X E) (hind : ∀ A : Set Ω, indicatorGamble A ∈ X) :
    IsFieldProbability F (fun A ↦ E (indicatorGamble A)) := by
  have h0X : (0 : Ω → ℝ) ∈ X := by simpa [constGamble_zero] using hind ∅
  have h1X : constGamble (Ω := Ω) 1 ∈ X := by simpa using hind Set.univ
  refine ⟨fun A ↦ ?_, by dsimp only; rw [indicatorGamble_univ, hE.map_one h1X], fun A B hAB ↦ ?_⟩
  · have hle := hE.mono_gambleLe (hind A) h0X (gambleLe_constGamble_zero_indicatorGamble A)
    rwa [hE.map_zero h0X] at hle
  · dsimp only
    have hsum : indicatorGamble (A ∪ B) =
        (1 : ℝ) • indicatorGamble A + (1 : ℝ) • indicatorGamble B := by
      ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B
      · exact absurd hB (Set.disjoint_left.mp hAB hA)
      all_goals simp [hA, hB]
    rw [hsum, hE.map_linearComb 1 1 (hind A) (hind B) (hsum ▸ hind (A ∪ B))]; simp
end FieldProbabilities

section ExtensionAndCS1
variable {Ω : Type*}

private lemma restrict_relExtends_coherent {X Y : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (hXY : X ⊆ Y) (hCoh : IsRhoCoherent X pref rho) :
    RelExtends X pref Y (fun a b ↦ a ∈ X ∧ b ∈ X ∧ pref a b) ∧
      IsRhoCoherent Y (fun a b ↦ a ∈ X ∧ b ∈ X ∧ pref a b) rho := by
  refine ⟨⟨hXY, fun a ha b hb h ↦ ⟨ha, hb, h⟩, fun a ha b hb h ↦ ?_⟩, ?_⟩
  · rw [relAp_iff] at h ⊢; exact ⟨⟨ha, hb, h.1⟩, fun ⟨_, _, hba⟩ ↦ h.2 hba⟩
  · rw [isRhoCoherent_iff]; intro n hn f g c _ _ hc ⟨hp, hle, hd⟩
    exact (isRhoCoherent_iff.mp hCoh) n hn f g c (fun i ↦ (hp i).1) (fun i ↦ (hp i).2.1) hc
      ⟨fun i ↦ (hp i).2.2, hle, hd.elim (fun ⟨k, hk⟩ ↦ Or.inl ⟨k, fun hgk ↦
        hk ⟨(hp k).2.1, (hp k).1, hgk⟩⟩) Or.inr⟩

/-- Any $\rho$-coherent comparative expectation system $(X, \succsim)$ extends to a $\rho$-coherent
comparative expectation system on any superset $Y \supseteq X$. -/
theorem bbEtheorem_cs1 {X Y : Set (Ω → ℝ)} {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hXY : X ⊆ Y) (hCoh : IsRhoCoherent X pref rho) :
    ∃ pref' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      RelExtends X pref Y pref' ∧ IsRhoCoherent Y pref' rho :=
  ⟨_, restrict_relExtends_coherent hXY hCoh⟩

/-- Every complete $\rho$-coherent preference relation on $Y$ is a weak order on $Y$. -/
theorem IsCompleteOn.isWeakOrderOn_of_isRhoCoherent {Y : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (hComp : IsCompleteOn Y pref)
    (hCoh : IsRhoCoherent Y pref rho) : IsWeakOrderOn Y pref := by
  refine ⟨hComp, ⟨fun a ha ↦ hComp.refl ha, fun a ha b hb c hc hab hbc ↦ ?_⟩⟩
  by_contra hnac
  exact (isRhoCoherent_iff.mp hCoh) 3 (by omega) ![a, b, c] ![b, c, a] (fun _ ↦ 1)
    (fun i ↦ match i with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb | ⟨2, _⟩ => hc)
    (fun i ↦ match i with | ⟨0, _⟩ => hb | ⟨1, _⟩ => hc | ⟨2, _⟩ => ha) (fun _ ↦ zero_lt_one)
    ⟨fun i ↦ match i with
        | ⟨0, _⟩ => hab | ⟨1, _⟩ => hbc | ⟨2, _⟩ => (hComp a ha c hc).resolve_left hnac,
      fun ω ↦ by simp [Fin.sum_univ_three]; linarith, Or.inl ⟨2, by simpa using hnac⟩⟩

private inductive PosComb (S : (Ω → ℝ) → (Ω → ℝ) → Prop) : (Ω → ℝ) → Prop
  | zero : PosComb S 0
  | step {a b y : Ω → ℝ} {c : ℝ} : S a b → 0 < c → PosComb S y → PosComb S (c • (b - a) + y)
private def StrictComb (S : (Ω → ℝ) → (Ω → ℝ) → Prop) (x : Ω → ℝ) : Prop :=
  ∃ (a b y : Ω → ℝ) (c : ℝ), S a b ∧ ¬ S b a ∧ 0 < c ∧ PosComb S y ∧ x = c • (b - a) + y
private lemma posComb_add {S : (Ω → ℝ) → (Ω → ℝ) → Prop} {x z : Ω → ℝ}
    (hx : PosComb S x) (hz : PosComb S z) : PosComb S (x + z) := by
  induction hx with
  | zero => simpa using hz
  | step hs hc _ ih => rw [add_assoc]; exact .step hs hc ih
private lemma posComb_smul {S : (Ω → ℝ) → (Ω → ℝ) → Prop} {α : ℝ} (hα : 0 < α) {x : Ω → ℝ}
    (hx : PosComb S x) : PosComb S (α • x) := by
  induction hx with
  | zero => rw [smul_zero]; exact .zero
  | step hs hc _ ih => rw [smul_add, smul_smul]; exact .step hs (mul_pos hα hc) ih
private lemma strictComb_add_posComb {S : (Ω → ℝ) → (Ω → ℝ) → Prop} {x z : Ω → ℝ}
    (hx : StrictComb S x) (hz : PosComb S z) : StrictComb S (x + z) := by
  obtain ⟨a, b, y, c, hs, hns, hc, hy, rfl⟩ := hx
  exact ⟨a, b, y + z, c, hs, hns, hc, posComb_add hy hz, add_assoc _ _ _⟩
private lemma strictComb_smul {S : (Ω → ℝ) → (Ω → ℝ) → Prop} {α : ℝ} (hα : 0 < α) {x : Ω → ℝ}
    (hx : StrictComb S x) : StrictComb S (α • x) := by
  obtain ⟨a, b, y, c, hs, hns, hc, hy, rfl⟩ := hx
  exact ⟨a, b, α • y, α * c, hs, hns, mul_pos hα hc, posComb_smul hα hy,
    by rw [smul_add, smul_smul]⟩
private lemma posComb_to_fin {S : (Ω → ℝ) → (Ω → ℝ) → Prop} {x : Ω → ℝ} (hx : PosComb S x) :
    ∃ (n : ℕ) (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, S (f i) (g i) ∧ 0 < c i) ∧ x = ∑ i, c i • (g i - f i) := by
  induction hx with
  | zero => exact ⟨0, finZeroElim, finZeroElim, finZeroElim, fun i ↦ i.elim0, by simp⟩
  | @step a b y c hs hc _ ih =>
    obtain ⟨n, f, g, d, h, rfl⟩ := ih
    exact ⟨n + 1, Fin.cons a f, Fin.cons b g, Fin.cons c d, fun i ↦ Fin.cases ⟨hs, hc⟩ h i,
      by simp [Fin.sum_univ_succ]⟩
private lemma fin_to_posComb {S : (Ω → ℝ) → (Ω → ℝ) → Prop} :
    ∀ {n : ℕ} (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, S (f i) (g i) ∧ 0 < c i) → PosComb S (∑ i, c i • (g i - f i))
  | 0, _, _, _, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact .zero
  | n + 1, f, g, c, h => by
    rw [Fin.sum_univ_succ]; exact .step (h 0).1 (h 0).2 (fin_to_posComb _ _ _ fun i ↦ h i.succ)
private lemma fin_to_strictComb {S : (Ω → ℝ) → (Ω → ℝ) → Prop} :
    ∀ {n : ℕ} (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∀ i, S (f i) (g i) ∧ 0 < c i) → (∃ k, ¬ S (g k) (f k)) →
      StrictComb S (∑ i, c i • (g i - f i))
  | 0, _, _, _, _, ⟨k, _⟩ => k.elim0
  | n + 1, f, g, c, h, ⟨k, hnk⟩ => by
    cases k using Fin.cases with
    | zero =>
      exact ⟨f 0, g 0, _, c 0, (h 0).1, hnk, (h 0).2,
        fin_to_posComb _ _ _ (fun i ↦ h i.succ), Fin.sum_univ_succ _⟩
    | succ j =>
      obtain ⟨a, b, y, d, hs, hns, hd, hy, heq⟩ :=
        fin_to_strictComb (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ c i.succ)
          (fun i ↦ h i.succ) ⟨j, hnk⟩
      exact ⟨a, b, c 0 • (g 0 - f 0) + y, d, hs, hns, hd, .step (h 0).1 (h 0).2 hy,
        by rw [Fin.sum_univ_succ, heq]; abel⟩

private lemma isRhoCoherent_iff_combs {Y : Set (Ω → ℝ)} {S rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hdom : ∀ a b, S a b → a ∈ Y ∧ b ∈ Y) :
    IsRhoCoherent Y S rho ↔ (∀ x, StrictComb S x → ¬ gambleLe 0 x) ∧
      (∀ x, PosComb S x → gambleLe 0 x → ¬ rho x 0) := by
  have hrho_sub : ∀ A B : Ω → ℝ, rho A B ↔ rho (A - B) 0 := fun A B ↦ by
    simpa [sub_eq_add_neg] using
      hrho.2 (x := A) (y := B) (z := -B) trivial trivial trivial (α := 1) zero_lt_one
  have hsum_diff : ∀ {n : ℕ} (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      (∑ i, c i • g i) - (∑ i, c i • f i) = ∑ i, c i • (g i - f i) := fun f g c ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hle_iff : ∀ {n : ℕ} (f g : Fin n → Ω → ℝ) (c : Fin n → ℝ),
      gambleLe (∑ i, c i • f i) (∑ i, c i • g i) ↔ gambleLe 0 (∑ i, c i • (g i - f i)) :=
    fun f g c ↦ ⟨fun h ω ↦ by
        have h1 := congrFun (hsum_diff f g c) ω; simp only [Pi.sub_apply] at h1
        simp only [Pi.zero_apply]; linarith [h ω],
      fun h ω ↦ by
        have h1 := congrFun (hsum_diff f g c) ω; simp only [Pi.sub_apply] at h1
        have h0 := h ω; simp only [Pi.zero_apply] at h0; linarith⟩
  rw [isRhoCoherent_iff]; constructor
  · intro hCoh; refine ⟨fun x ⟨a, b, y, c₀, hs, hns, hc₀, hy, hx⟩ hle ↦ ?_,
      fun x hx hle hrx ↦ ?_⟩
    · obtain ⟨n, f, g, c, h, rfl⟩ := posComb_to_fin hy
      let F : Fin (n + 1) → Ω → ℝ := Fin.cons a f; let G : Fin (n + 1) → Ω → ℝ := Fin.cons b g
      let C : Fin (n + 1) → ℝ := Fin.cons c₀ c
      have hV : ∀ i, S (F i) (G i) ∧ 0 < C i := fun i ↦ Fin.cases ⟨hs, hc₀⟩ h i
      have hsum : ∑ i, C i • (G i - F i) = x := by simp [F, G, C, Fin.sum_univ_succ, hx]
      exact hCoh (n + 1) (Nat.succ_pos n) F G C (fun i ↦ (hdom _ _ (hV i).1).1)
        (fun i ↦ (hdom _ _ (hV i).1).2) (fun i ↦ (hV i).2)
        ⟨fun i ↦ (hV i).1, (hle_iff F G C).mpr (hsum ▸ hle), Or.inl ⟨0, hns⟩⟩
    · obtain ⟨n, f, g, c, h, rfl⟩ := posComb_to_fin hx
      by_cases hn : n = 0
      · subst hn; exact hrho.1.irrefl (a := 0) trivial (by simpa using hrx)
      · exact hCoh n (Nat.pos_of_ne_zero hn) f g c (fun i ↦ (hdom _ _ (h i).1).1)
          (fun i ↦ (hdom _ _ (h i).1).2) (fun i ↦ (h i).2)
          ⟨fun i ↦ (h i).1, (hle_iff f g c).mpr hle,
            Or.inr ((hrho_sub _ _).mpr (by rwa [hsum_diff]))⟩
  · rintro ⟨hno_str, hno_rho⟩ n _ f g c _ _ hc ⟨hp, hle, hd⟩
    exact hd.elim
      (fun hk ↦ hno_str _ (fin_to_strictComb f g c (fun i ↦ ⟨hp i, hc i⟩) hk)
        ((hle_iff f g c).mp hle))
      (fun h4 ↦ hno_rho _ (fin_to_posComb f g c fun i ↦ ⟨hp i, hc i⟩) ((hle_iff f g c).mp hle)
        ((hrho_sub _ _).mp h4 |> fun h ↦ by rwa [hsum_diff] at h))

private lemma decompose_single {R : (Ω → ℝ) → (Ω → ℝ) → Prop} {u v x : Ω → ℝ}
    (hx : PosComb (fun a b ↦ R a b ∨ (a = u ∧ b = v)) x) :
    ∃ (y : Ω → ℝ) (a : ℝ), PosComb R y ∧ 0 ≤ a ∧ x = a • (v - u) + y := by
  classical
  induction hx with
  | zero => exact ⟨0, 0, .zero, le_rfl, by simp⟩
  | @step p q z c hs hc _ ih =>
    obtain ⟨y, a, hy, ha, rfl⟩ := ih
    by_cases hR : R p q
    · exact ⟨c • (q - p) + y, a, .step hR hc hy, ha, by abel⟩
    · obtain ⟨rfl, rfl⟩ := hs.resolve_left hR
      exact ⟨y, c + a, hy, add_nonneg hc.le ha, by rw [add_smul, add_assoc]⟩
private lemma decompose_double {R : (Ω → ℝ) → (Ω → ℝ) → Prop} {u v x : Ω → ℝ}
    (hx : PosComb (fun a b ↦ R a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) x) :
    ∃ (y : Ω → ℝ) (w : ℝ), PosComb R y ∧ x = w • (v - u) + y := by
  classical
  induction hx with
  | zero => exact ⟨0, 0, .zero, by simp⟩
  | @step p q z c hs hc _ ih =>
    obtain ⟨y, w, hy, rfl⟩ := ih
    by_cases hR : R p q
    · exact ⟨c • (q - p) + y, w, .step hR hc hy, by abel⟩
    · rcases hs.resolve_left hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨y, c + w, hy, by rw [add_smul, add_assoc]⟩
      · exact ⟨y, w - c, hy, by
          ext ω; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
private lemma cancel_comb_contradiction {R rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hcomp : ∀ ⦃f g h : Ω → ℝ⦄, gambleLe f h → rho f g → rho h g)
    (hno_str : ∀ x, StrictComb R x → ¬ gambleLe 0 x)
    (hno_rho : ∀ x, PosComb R x → gambleLe 0 x → ¬ rho x 0)
    {d y₃ y₂ : Ω → ℝ} (hy₃ : PosComb R y₃) (hy₂ : PosComb R y₂) {w b : ℝ} (hw : 0 < w)
    (hb : 0 < b) (hle₃ : gambleLe 0 (w • d + y₃)) (hle₂ : gambleLe 0 (b • (-d) + y₂))
    (hstr₃ : StrictComb R y₃ ∨ rho (w • d + y₃) 0) : False := by
  have hsum : b • y₃ + w • y₂ = b • (w • d + y₃) + w • (b • (-d) + y₂) := by
    ext ω; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have hle_comb : gambleLe 0 (b • y₃ + w • y₂) := fun ω ↦ by
    rw [hsum]; simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hb.le (hle₃ ω)) (mul_nonneg hw.le (hle₂ ω))
  rcases hstr₃ with hsc | hrho₃
  · exact hno_str _ (strictComb_add_posComb (strictComb_smul hb hsc) (posComb_smul hw hy₂)) hle_comb
  · have hrho_b : rho (b • (w • d + y₃)) 0 := by
      simpa using (hrho.2 (x := w • d + y₃) (y := 0) (z := 0) trivial trivial trivial hb).mp hrho₃
    have hle_b : gambleLe (b • (w • d + y₃)) (b • y₃ + w • y₂) := fun ω ↦ by
      rw [hsum]; have h2 := mul_nonneg hw.le (hle₂ ω)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢; linarith
    exact hno_rho _ (posComb_add (posComb_smul hb hy₃) (posComb_smul hw hy₂)) hle_comb
      (hcomp hle_b hrho_b)
private lemma chain_vec_ub {α : Type*} {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) {c : Set α} (hc : IsChain r c) :
    ∀ {n : ℕ}, 0 < n → ∀ (f : Fin n → α), (∀ i, f i ∈ c) → ∃ m ∈ c, ∀ i, r (f i) m
  | 0, hn, _, _ => absurd hn (lt_irrefl 0)
  | 1, _, f, hf => ⟨f 0, hf 0, fun i ↦ by fin_cases i; exact hrefl (f 0)⟩
  | n + 2, _, f, hf => by
    obtain ⟨m, hmc, hm⟩ := chain_vec_ub hrefl htrans hc (Nat.succ_pos n)
      (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    rcases eq_or_ne (f 0) m with heq | hne
    · exact ⟨m, hmc, fun i ↦ Fin.cases (heq ▸ hrefl (f 0)) hm i⟩
    · exact (hc (hf 0) hmc hne).elim (fun h0m ↦ ⟨m, hmc, fun i ↦ Fin.cases h0m hm i⟩)
        (fun hm0 ↦ ⟨f 0, hf 0, fun i ↦ Fin.cases (hrefl (f 0)) (fun j ↦ htrans (hm j) hm0) i⟩)
private lemma single_ext_witness {Y : Set (Ω → ℝ)} {R rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hR_dom : ∀ a b, R a b → a ∈ Y ∧ b ∈ Y) (hno_str : ∀ x, StrictComb R x → ¬ gambleLe 0 x)
    (hno_rho : ∀ x, PosComb R x → gambleLe 0 x → ¬ rho x 0)
    {x z : Ω → ℝ} (hx : x ∈ Y) (hz : z ∈ Y)
    (hnS : ¬ IsRhoCoherent Y (fun a b ↦ R a b ∨ (a = x ∧ b = z)) rho) :
    ∃ (y : Ω → ℝ) (a : ℝ), PosComb R y ∧ 0 < a ∧ gambleLe 0 (a • (z - x) + y) := by
  have hSdom : ∀ a b, (R a b ∨ (a = x ∧ b = z)) → a ∈ Y ∧ b ∈ Y := fun a b h ↦
    h.elim (hR_dom a b) fun ⟨rfl, rfl⟩ ↦ ⟨hx, hz⟩
  rw [isRhoCoherent_iff_combs hrho hSdom, not_and_or] at hnS
  rcases hnS with h1 | h2
  · obtain ⟨s, hs⟩ := Classical.not_forall.mp h1
    obtain ⟨⟨p, q, w, c, hpq, hnpq, hc, hw, rfl⟩, hle⟩ := Classical.not_imp.mp hs
    rw [not_not] at hle; obtain ⟨y, a, hy, ha, rfl⟩ := decompose_single hw
    by_cases hRpq : R p q
    · refine ⟨c • (q - p) + y, a, .step hRpq hc hy, lt_of_le_of_ne ha fun heq ↦ ?_,
        by simpa [add_left_comm] using hle⟩
      exact hno_str _ ⟨p, q, y, c, hRpq, fun hr ↦ hnpq (Or.inl hr), hc, hy, rfl⟩
        (by simpa [← heq] using hle)
    · obtain ⟨rfl, rfl⟩ := hpq.resolve_left hRpq
      exact ⟨y, c + a, hy, add_pos_of_pos_of_nonneg hc ha,
        by simpa [add_smul, add_assoc] using hle⟩
  · obtain ⟨s, hs⟩ := Classical.not_forall.mp h2
    obtain ⟨hs_pos, hs'⟩ := Classical.not_imp.mp hs
    obtain ⟨hle, hrs⟩ := Classical.not_imp.mp hs'; rw [not_not] at hrs
    obtain ⟨y, a, hy, ha, rfl⟩ := decompose_single hs_pos
    exact ⟨y, a, hy, lt_of_le_of_ne ha fun heq ↦ hno_rho y hy (by simpa [← heq] using hle)
      (by simpa [← heq] using hrs), hle⟩

/-- **Complete $\rho$-coherent extension theorem**: when `rho` is a strict linear preorder on all
gambles compatible with statewise dominance (`gambleLe f h → rho f g → rho h g`), every
$\rho$-coherent system $(X, \succsim)$ extends to a $\rho$-coherent weak order on
$Y \supseteq X$. -/
theorem exists_complete_isRhoCoherent_extension {X Y : Set (Ω → ℝ)}
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hcomp : ∀ ⦃f g h : Ω → ℝ⦄, gambleLe f h → rho f g → rho h g)
    (hXY : X ⊆ Y) (hCoh : IsRhoCoherent X pref rho) :
    ∃ pref' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      RelExtends X pref Y pref' ∧ IsWeakOrderOn Y pref' ∧ IsRhoCoherent Y pref' rho := by
  classical
  let Cand := { R : (Ω → ℝ) → (Ω → ℝ) → Prop //
    (∀ a b, R a b → a ∈ Y ∧ b ∈ Y) ∧ RelExtends X pref Y R ∧ IsRhoCoherent Y R rho }
  let r (p₁ p₂ : Cand) : Prop := ∀ a b, p₁.1 a b → p₂.1 a b
  obtain ⟨hR₀_ext, hR₀_coh⟩ := restrict_relExtends_coherent hXY hCoh
  let base : Cand := ⟨_, fun _ _ h ↦ ⟨hXY h.1, hXY h.2.1⟩, hR₀_ext, hR₀_coh⟩
  have hchains : ∀ c : Set Cand, IsChain r c → ∃ ub : Cand, ∀ p ∈ c, r p ub := by
    intro c hc; rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨base, fun _ h ↦ False.elim h⟩
    · let Rub (a b : Ω → ℝ) : Prop := ∃ p ∈ c, p.1 a b
      have hext_ub : RelExtends X pref Y Rub :=
        ⟨hXY, fun a ha b hb hab ↦ ⟨p₀, hp₀, p₀.2.2.1.2.1 a ha b hb hab⟩,
          fun a ha b hb hab ↦ ⟨⟨p₀, hp₀, (p₀.2.2.1.2.2 a ha b hb hab).1⟩,
            fun ⟨q, _, hqba⟩ ↦ (q.2.2.1.2.2 a ha b hb hab).2 hqba⟩⟩
      have hcoh_ub : IsRhoCoherent Y Rub rho := by
        rw [isRhoCoherent_iff]; intro n hn f g sc _ _ hsc ⟨hp, hle, hd⟩
        obtain ⟨m, hmc, hm_ub⟩ := chain_vec_ub (fun _ _ _ ↦ id)
          (fun h₁₂ h₂₃ a b h ↦ h₂₃ a b (h₁₂ a b h)) hc hn (fun i ↦ (hp i).choose)
          (fun i ↦ (hp i).choose_spec.1)
        have hmi : ∀ i, m.1 (f i) (g i) := fun i ↦ hm_ub i _ _ (hp i).choose_spec.2
        exact (isRhoCoherent_iff.mp m.2.2.2) n hn f g sc
          (fun i ↦ (m.2.1 _ _ (hmi i)).1) (fun i ↦ (m.2.1 _ _ (hmi i)).2) hsc
          ⟨hmi, hle, hd.elim (fun ⟨k, hnk⟩ ↦ Or.inl ⟨k, fun hmk ↦ hnk ⟨m, hmc, hmk⟩⟩) Or.inr⟩
      exact ⟨⟨Rub, fun a b ⟨p, _, hpab⟩ ↦ p.2.1 a b hpab, hext_ub, hcoh_ub⟩,
        fun p hp _ _ hab ↦ ⟨p, hp, hab⟩⟩
  obtain ⟨⟨R, hR_dom, hR_ext, hR_coh⟩, hm_max⟩ := exists_maximal_of_chains_bounded hchains
    (fun {p₁ p₂ p₃} h₁₂ h₂₃ a b h ↦ h₂₃ a b (h₁₂ a b h))
  obtain ⟨hno_str, hno_rho⟩ := (isRhoCoherent_iff_combs hrho hR_dom).mp hR_coh
  have hComp : IsCompleteOn Y R := by
    intro u hu v hv; by_contra hnot; obtain ⟨hnuv, hnvu⟩ := not_or.mp hnot
    have hnot_coh : ∀ S : (Ω → ℝ) → (Ω → ℝ) → Prop, (∀ a b, R a b → S a b) →
        (∀ a b, S a b → R a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
        (S u v ∨ S v u) → ¬ IsRhoCoherent Y S rho := by
      intro S hRS hsub hnew hScoh
      have hSdom : ∀ a b, S a b → a ∈ Y ∧ b ∈ Y := fun a b hs ↦ by
        rcases hsub a b hs with hr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hR_dom a b hr, ⟨hu, hv⟩, ⟨hv, hu⟩]
      have hSext : RelExtends X pref Y S := ⟨hXY,
        fun a ha b hb hab ↦ hRS a b (hR_ext.2.1 a ha b hb hab),
        fun a ha b hb hab ↦ ⟨hRS a b (hR_ext.2.2 a ha b hb hab).1, fun hsba ↦ by
          rcases hsub b a hsba with hrba | ⟨hbu, hav⟩ | ⟨hbv, hau⟩
          · exact (hR_ext.2.2 a ha b hb hab).2 hrba
          · exact hnvu (hav ▸ hbu ▸ hR_ext.2.1 a ha b hb hab.1)
          · exact hnuv (hau ▸ hbv ▸ hR_ext.2.1 a ha b hb hab.1)⟩⟩
      have hSR := hm_max ⟨S, hSdom, hSext, hScoh⟩ hRS
      exact hnew.elim (fun h ↦ hnuv (hSR u v h)) (fun h ↦ hnvu (hSR v u h))
    obtain ⟨y₁, a, hy₁, ha_pos, hle₁⟩ := single_ext_witness hrho hR_dom hno_str hno_rho hu hv
      (hnot_coh _ (fun _ _ ↦ Or.inl)
        (fun _ _ h ↦ h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h'))) (Or.inl (Or.inr ⟨rfl, rfl⟩)))
    obtain ⟨y₂, b, hy₂, hb_pos, hle₂⟩ := single_ext_witness hrho hR_dom hno_str hno_rho hv hu
      (hnot_coh _ (fun _ _ ↦ Or.inl)
        (fun _ _ h ↦ h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h'))) (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    let R₃ (a b : Ω → ℝ) : Prop := R a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    have hR₃_dom : ∀ a b, R₃ a b → a ∈ Y ∧ b ∈ Y := fun a b h ↦
      h.elim (hR_dom a b) fun h' ↦ h'.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hu, hv⟩)
        (fun ⟨rfl, rfl⟩ ↦ ⟨hv, hu⟩)
    have hn3 := hnot_coh R₃ (fun _ _ ↦ Or.inl) (fun _ _ ↦ id)
      (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [isRhoCoherent_iff_combs hrho hR₃_dom, not_and_or] at hn3
    obtain ⟨y₃, w, hy₃, hle₃, hstr₃⟩ : ∃ (y₃ : Ω → ℝ) (w : ℝ), PosComb R y₃ ∧
        gambleLe 0 (w • (v - u) + y₃) ∧ (StrictComb R y₃ ∨ rho (w • (v - u) + y₃) 0) := by
      rcases hn3 with h1 | h2
      · obtain ⟨s, hs⟩ := Classical.not_forall.mp h1
        obtain ⟨⟨p, q, z, c, hpq, hnpq, hc, hz, rfl⟩, hle⟩ := Classical.not_imp.mp hs
        rw [not_not] at hle
        have hRpq : R p q := by
          rcases hpq with hr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr
          · exact False.elim (hnpq (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact False.elim (hnpq (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        obtain ⟨y, w, hy, rfl⟩ := decompose_double hz
        exact ⟨c • (q - p) + y, w, .step hRpq hc hy, by simpa [add_left_comm] using hle,
          Or.inl ⟨p, q, y, c, hRpq, fun hr ↦ hnpq (Or.inl hr), hc, hy, rfl⟩⟩
      · obtain ⟨s, hs⟩ := Classical.not_forall.mp h2
        obtain ⟨hs_pos, hs'⟩ := Classical.not_imp.mp hs
        obtain ⟨hle, hrs⟩ := Classical.not_imp.mp hs'; rw [not_not] at hrs
        obtain ⟨y, w, hy, rfl⟩ := decompose_double hs_pos
        exact ⟨y, w, hy, hle, Or.inr hrs⟩
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have hrew : w • (v - u) + y₃ = (-w) • (u - v) + y₃ := by
        ext ω; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      exact cancel_comb_contradiction hrho hcomp hno_str hno_rho hy₃ hy₁ (neg_pos.mpr hw) ha_pos
        (hrew ▸ hle₃) ((neg_sub u v).symm ▸ hle₁) (hrew ▸ hstr₃)
    · have hy₃_le : gambleLe 0 y₃ := by simpa using hle₃
      exact hstr₃.elim (fun hsc ↦ hno_str y₃ hsc hy₃_le)
        (fun hrw ↦ hno_rho y₃ hy₃ hy₃_le (by simpa using hrw))
    · exact cancel_comb_contradiction hrho hcomp hno_str hno_rho hy₃ hy₂ hw hb_pos
        hle₃ ((neg_sub v u).symm ▸ hle₂) hstr₃
  exact ⟨R, hR_ext, hComp.isWeakOrderOn_of_isRhoCoherent hR_coh, hR_coh⟩

/-- Complete extension of any $>$-coherent (`gambleWeakGt`) system $(X, \succsim)$ to $Y$. -/
theorem exists_complete_isRhoCoherent_extension_gambleWeakGt {X Y : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hXY : X ⊆ Y) (hCoh : IsRhoCoherent X pref gambleWeakGt) :
    ∃ pref', RelExtends X pref Y pref' ∧ IsWeakOrderOn Y pref' ∧
      IsRhoCoherent Y pref' gambleWeakGt :=
  exists_complete_isRhoCoherent_extension isStrictPreorderedLinearSpaceOn_top_gambleWeakGt
    (fun _ _ _ hfh ⟨hle, ω, hlt⟩ ↦ ⟨fun ω' ↦ (hle ω').trans (hfh ω'), ⟨ω, hlt.trans_le (hfh ω)⟩⟩)
    hXY hCoh
/-- Complete extension of any $\gtrdot$-coherent (`gambleSimplyGt`) system to $Y$. -/
theorem exists_complete_isRhoCoherent_extension_gambleSimplyGt [Nonempty Ω] {X Y : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hXY : X ⊆ Y) (hCoh : IsRhoCoherent X pref gambleSimplyGt) :
    ∃ pref', RelExtends X pref Y pref' ∧ IsWeakOrderOn Y pref' ∧
      IsRhoCoherent Y pref' gambleSimplyGt :=
  exists_complete_isRhoCoherent_extension isStrictPreorderedLinearSpaceOn_top_gambleSimplyGt
    (fun _ _ _ hfh hfg ω ↦ (hfg ω).trans_le (hfh ω)) hXY hCoh
/-- Complete extension of any $\gg$-coherent (`gambleUnifGt`) system $(X, \succsim)$ to $Y$. -/
theorem exists_complete_isRhoCoherent_extension_gambleUnifGt [Nonempty Ω] {X Y : Set (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hXY : X ⊆ Y) (hCoh : IsDeFinettiCoherent X pref) :
    ∃ pref', RelExtends X pref Y pref' ∧ IsWeakOrderOn Y pref' ∧ IsDeFinettiCoherent Y pref' :=
  exists_complete_isRhoCoherent_extension isStrictPreorderedLinearSpaceOn_top_gambleUnifGt
    (fun _ _ _ hfh ⟨c, hc, hle⟩ ↦ ⟨c, hc, fun ω ↦ (hle ω).trans (hfh ω)⟩) hXY hCoh
end ExtensionAndCS1

section PreorderQuotientAndCS2
variable {Ω : Type*}

private lemma indif_iff_sub_zero {L : Submodule ℝ (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hTP : IsTotallyPreorderedLinearSpaceOn L pref) {x y : L} :
    indif pref x.1 y.1 ↔ indif pref (x - y).1 0 := by
  have hsub : ∀ a b : L, pref a.1 b.1 ↔ pref (a - b).1 0 := fun a b ↦ by
    simpa [sub_eq_add_neg] using hTP.2 a.2 b.2 (L.neg_mem b.2) zero_lt_one
  have hneg : pref (-(x - y)).1 0 ↔ pref 0 (x - y).1 := by
    simpa using hTP.2 (L.neg_mem (x - y).2) L.zero_mem (x - y).2 zero_lt_one
  rw [indif_iff, indif_iff, hsub x y, hsub y x, show y - x = -(x - y) from (neg_sub x y).symm, hneg]
/-- Indifference subspace $\{x \in L \mid x \sim \mathbf{0}\}$ of $(L, \succsim)$. -/
def indifSubmodule (L : Submodule ℝ (Ω → ℝ)) {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hTP : IsTotallyPreorderedLinearSpaceOn L pref) : Submodule ℝ L where
  carrier := {x : L | indif pref x.1 0}
  zero_mem' := ⟨hTP.1.2.refl L.zero_mem, hTP.1.2.refl L.zero_mem⟩
  add_mem' {x y} hx hy :=
    ⟨hTP.1.2.trans (L.add_mem x.2 y.2) y.2 L.zero_mem
        (by simpa using (hTP.2 x.2 L.zero_mem y.2 zero_lt_one).mp hx.1) hy.1,
      hTP.1.2.trans L.zero_mem y.2 (L.add_mem x.2 y.2) hy.2
        (by simpa using (hTP.2 L.zero_mem x.2 y.2 zero_lt_one).mp hx.2)⟩
  smul_mem' r x hx := by
    change indif pref (r • x.1) 0
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hpos : 0 < -r := neg_pos.mpr hr
      have h1 : pref ((-r) • x.1) 0 := by simpa using (hTP.2 x.2 L.zero_mem L.zero_mem hpos).mp hx.1
      have h2 : pref 0 ((-r) • x.1) := by simpa using (hTP.2 L.zero_mem x.2 L.zero_mem hpos).mp hx.2
      exact ⟨by simpa [neg_smul] using
          (hTP.2 L.zero_mem (L.smul_mem (-r) x.2) (L.smul_mem r x.2) zero_lt_one).mp h2,
        by simpa [neg_smul] using
          (hTP.2 (L.smul_mem (-r) x.2) L.zero_mem (L.smul_mem r x.2) zero_lt_one).mp h1⟩
    · rw [zero_smul]; exact ⟨hTP.1.2.refl L.zero_mem, hTP.1.2.refl L.zero_mem⟩
    · exact ⟨by simpa using (hTP.2 x.2 L.zero_mem L.zero_mem hr).mp hx.1,
        by simpa using (hTP.2 L.zero_mem x.2 L.zero_mem hr).mp hx.2⟩

/-- Quotient ordered real vector space $\mathbb{V}_{\mathscr{L}} = \mathscr{L}/{\sim}$. -/
def PreorderQuotient (L : Submodule ℝ (Ω → ℝ)) {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hTP : IsTotallyPreorderedLinearSpaceOn L pref) : Type _ :=
  L ⧸ indifSubmodule L hTP

namespace PreorderQuotient
variable {L : Submodule ℝ (Ω → ℝ)} {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
  (hTP : IsTotallyPreorderedLinearSpaceOn L pref)
noncomputable instance : AddCommGroup (PreorderQuotient L hTP) :=
  inferInstanceAs (AddCommGroup (L ⧸ indifSubmodule L hTP))
noncomputable instance : Module ℝ (PreorderQuotient L hTP) :=
  inferInstanceAs (Module ℝ (L ⧸ indifSubmodule L hTP))
/-- Canonical `ℝ`-linear quotient map `L →ₗ[ℝ] PreorderQuotient L hTP`. -/
def mk : L →ₗ[ℝ] PreorderQuotient L hTP := (indifSubmodule L hTP).mkQ
lemma mk_surjective : Function.Surjective (mk hTP) := Submodule.mkQ_surjective _
@[simp, grind =] lemma mk_eq_mk_iff {x y : L} : mk hTP x = mk hTP y ↔ indif pref x.1 y.1 := by
  change Submodule.Quotient.mk x = Submodule.Quotient.mk y ↔ indif pref x.1 y.1
  rw [Submodule.Quotient.eq, indif_iff_sub_zero hTP]; rfl
instance : LE (PreorderQuotient L hTP) where
  le := Quotient.lift₂ (fun x y : L ↦ pref y.1 x.1) fun x₁ y₁ x₂ y₂ hx hy ↦ propext <| by
    have hx' : indif pref x₁.1 x₂.1 := (indif_iff_sub_zero hTP).mpr
      ((Submodule.quotientRel_def (indifSubmodule L hTP)).mp hx)
    have hy' : indif pref y₁.1 y₂.1 := (indif_iff_sub_zero hTP).mpr
      ((Submodule.quotientRel_def (indifSubmodule L hTP)).mp hy)
    exact ⟨fun h ↦ hTP.1.2.trans y₂.2 y₁.2 x₂.2 hy'.2 (hTP.1.2.trans y₁.2 x₁.2 x₂.2 h hx'.1),
      fun h ↦ hTP.1.2.trans y₁.2 y₂.2 x₁.2 hy'.1 (hTP.1.2.trans y₂.2 x₂.2 x₁.2 h hx'.2)⟩
@[simp, grind =] lemma mk_le_mk_iff {x y : L} : mk hTP x ≤ mk hTP y ↔ pref y.1 x.1 := Iff.rfl
instance : PartialOrder (PreorderQuotient L hTP) where
  le_refl q := by obtain ⟨x, rfl⟩ := mk_surjective hTP q; exact hTP.1.2.refl x.2
  le_trans a b c := by
    obtain ⟨x, rfl⟩ := mk_surjective hTP a; obtain ⟨y, rfl⟩ := mk_surjective hTP b
    obtain ⟨z, rfl⟩ := mk_surjective hTP c; exact fun hxy hyz ↦ hTP.1.2.trans z.2 y.2 x.2 hyz hxy
  le_antisymm a b := by
    obtain ⟨x, rfl⟩ := mk_surjective hTP a; obtain ⟨y, rfl⟩ := mk_surjective hTP b
    exact fun hxy hyx ↦ (mk_eq_mk_iff hTP).mpr ⟨hyx, hxy⟩
noncomputable instance : LinearOrder (PreorderQuotient L hTP) :=
  { (inferInstance : PartialOrder (PreorderQuotient L hTP)) with
    le_total := fun a b ↦ by
      obtain ⟨x, rfl⟩ := mk_surjective hTP a; obtain ⟨y, rfl⟩ := mk_surjective hTP b
      exact hTP.1.1 y.1 y.2 x.1 x.2
    toDecidableLE := Classical.decRel _ }
@[simp, grind =] lemma mk_lt_mk_iff {x y : L} :
    mk hTP x < mk hTP y ↔ strictPref pref y.1 x.1 := by
  rw [lt_iff_le_not_ge, mk_le_mk_iff, mk_le_mk_iff, strictPref_iff]
instance : IsOrderedAddMonoid (PreorderQuotient L hTP) where
  add_le_add_left a b hab c := by
    obtain ⟨x, rfl⟩ := mk_surjective hTP a; obtain ⟨y, rfl⟩ := mk_surjective hTP b
    obtain ⟨z, rfl⟩ := mk_surjective hTP c
    rw [← map_add, ← map_add, mk_le_mk_iff]
    simpa [add_comm] using (hTP.2 y.2 x.2 z.2 zero_lt_one).mp hab
instance : IsOrderedModule ℝ (PreorderQuotient L hTP) where
  smul_le_smul_of_nonneg_left r hr a b hab := by
    obtain ⟨x, rfl⟩ := mk_surjective hTP a; obtain ⟨y, rfl⟩ := mk_surjective hTP b
    rcases hr.eq_or_lt with rfl | hrpos
    · simp
    · rw [← map_smul, ← map_smul, mk_le_mk_iff]; simpa using (hTP.2 y.2 x.2 L.zero_mem hrpos).mp hab
  smul_le_smul_of_nonneg_right a ha r s hrs := by
    obtain ⟨x, rfl⟩ := mk_surjective hTP a
    rw [← map_zero (mk hTP), mk_le_mk_iff] at ha
    rcases hrs.eq_or_lt with rfl | hlt
    · exact le_rfl
    · rw [← map_smul, ← map_smul, mk_le_mk_iff]
      have h1 : pref ((s - r) • x.1) 0 := by
        simpa using (hTP.2 x.2 L.zero_mem L.zero_mem (sub_pos.mpr hlt)).mp ha
      have h2 := (hTP.2 (L.smul_mem (s - r) x.2) L.zero_mem (L.smul_mem r x.2) zero_lt_one).mp h1
      have hsum : (s - r) • x.1 + r • x.1 = s • x.1 := by rw [sub_smul, sub_add_cancel]
      simpa [hsum] using h2
end PreorderQuotient

/-- For a weak order $(L, \succsim)$ on a linear space $L$ of gambles and a strict linear preorder
$\rho$ respected by $>$, $(L, \succsim)$ is $\rho$-coherent iff $(L, \succsim)$ is a totally
preordered linear space, monotone under `gambleLe`, whose strict part $\succ$ respects $\rho$. -/
theorem bbEtheorem_cs2 {L : Submodule ℝ (Ω → ℝ)} {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref)
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hresp : RelRespects Set.univ gambleWeakGt rho) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref rho ↔ IsTotallyPreorderedLinearSpaceOn L pref ∧
      (∀ f ∈ L, ∀ g ∈ L, gambleLe g f → pref f g) ∧
      RelRespects (L : Set (Ω → ℝ)) (strictPref pref) rho := by
  have hrhoL : IsStrictPreorderOn (L : Set (Ω → ℝ)) rho :=
    ⟨fun a _ ↦ hrho.1.1 a trivial, fun a _ b _ c _ ↦ hrho.1.2 a trivial b trivial c trivial⟩
  constructor
  · intro hCoh
    have hlin_imp : ∀ ⦃x y z : Ω → ℝ⦄, x ∈ L → y ∈ L → z ∈ L → ∀ ⦃α : ℝ⦄, 0 < α →
        pref x y → pref (α • x + z) (α • y + z) := fun x y z hx hy hz α hα hxy ↦ by
      have haxz := L.add_mem (L.smul_mem α hx) hz; have hayz := L.add_mem (L.smul_mem α hy) hz
      by_contra hnot
      exact (isRhoCoherent_iff.mp hCoh) 2 (by omega) ![x, α • y + z] ![y, α • x + z] ![α, 1]
        (fun i ↦ match i with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hayz)
        (fun i ↦ match i with | ⟨0, _⟩ => hy | ⟨1, _⟩ => haxz)
        (fun i ↦ match i with | ⟨0, _⟩ => hα | ⟨1, _⟩ => zero_lt_one)
        ⟨fun i ↦ match i with
            | ⟨0, _⟩ => hxy | ⟨1, _⟩ => (hWO.1 _ haxz _ hayz).resolve_left hnot,
          fun ω ↦ by simp [Fin.sum_univ_two, smul_eq_mul]; linarith,
          Or.inl ⟨1, by simpa using hnot⟩⟩
    have hTP : IsTotallyPreorderedLinearSpaceOn L pref := ⟨hWO, fun x y z hx hy hz α hα ↦
      ⟨hlin_imp hx hy hz hα, fun h ↦ by
        have h' := hlin_imp (L.add_mem (L.smul_mem α hx) hz) (L.add_mem (L.smul_mem α hy) hz)
          (L.neg_mem (L.smul_mem α⁻¹ hz)) (inv_pos.mpr hα) h
        have hcancel : ∀ w : Ω → ℝ, α⁻¹ • (α • w + z) + -(α⁻¹ • z) = w := fun w ↦ by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, add_neg_cancel_right]
        rwa [hcancel x, hcancel y] at h'⟩⟩
    have hmono : ∀ f ∈ L, ∀ g ∈ L, gambleLe g f → pref f g := fun f hf g hg hle ↦ by
      by_contra hnot
      exact (isRhoCoherent_iff.mp hCoh) 1 Nat.one_pos (fun _ ↦ g) (fun _ ↦ f) (fun _ ↦ 1)
        (fun _ ↦ hg) (fun _ ↦ hf) (fun _ ↦ zero_lt_one)
        ⟨fun _ ↦ (hWO.1 f hf g hg).resolve_left hnot, by simpa using hle, Or.inl ⟨0, hnot⟩⟩
    refine ⟨hTP, hmono, RelRespects.of_isStrictPreorderOn hrhoL hWO.2.isStrictPreorderOn_relAp
      fun f hf g hg hfg ↦ ?_⟩
    have hle := (hresp.relExtends.2.1 f (Set.mem_univ f) g (Set.mem_univ g) hfg).gambleLe
    exact ⟨hmono f hf g hg hle, fun hgf ↦ (isRhoCoherent_iff.mp hCoh) 1 Nat.one_pos
      (fun _ ↦ g) (fun _ ↦ f) (fun _ ↦ 1) (fun _ ↦ hg) (fun _ ↦ hf) (fun _ ↦ zero_lt_one)
      ⟨fun _ ↦ hgf, by simpa using hle, Or.inr (by simpa using hfg)⟩⟩
  · rintro ⟨hTP, hmono, hR⟩
    rw [isRhoCoherent_iff]; intro n _ f g c hf hg hc ⟨hp, hle, hd⟩
    have hF : (∑ i, c i • f i) ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (c i) (hf i)
    have hG : (∑ i, c i • g i) ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (c i) (hg i)
    let q := PreorderQuotient.mk hTP
    have hq_sum : ∀ (u : Fin n → Ω → ℝ) (hu : ∀ i, u i ∈ L) (hS : (∑ i, c i • u i) ∈ L),
        q ⟨∑ i, c i • u i, hS⟩ = ∑ i, c i • q ⟨u i, hu i⟩ := fun u hu hS ↦ by
      rw [show (⟨∑ i, c i • u i, hS⟩ : L) = ∑ i, c i • ⟨u i, hu i⟩ from Subtype.ext (by simp),
        map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul q (c i) _
    have hterm_le : ∀ i, c i • q ⟨g i, hg i⟩ ≤ c i • q ⟨f i, hf i⟩ := fun i ↦
      smul_le_smul_of_nonneg_left ((PreorderQuotient.mk_le_mk_iff hTP).mpr (hp i)) (hc i).le
    have hGF_le : q ⟨∑ i, c i • f i, hF⟩ ≤ q ⟨∑ i, c i • g i, hG⟩ :=
      (PreorderQuotient.mk_le_mk_iff hTP).mpr (hmono _ hG _ hF hle)
    rcases hd with ⟨k, hnk⟩ | h4
    · have hlt_k : c k • q ⟨g k, hg k⟩ < c k • q ⟨f k, hf k⟩ := by
        rw [← map_smul, ← map_smul, PreorderQuotient.mk_lt_mk_iff]
        simpa using (hTP.2.relAp (hf k) (hg k) L.zero_mem (hc k)).mp ⟨hp k, hnk⟩
      refine not_lt_of_ge hGF_le ?_; rw [hq_sum g hg hG, hq_sum f hf hF]
      exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨k, Finset.mem_univ k, hlt_k⟩
    · have hle_sum : q ⟨∑ i, c i • g i, hG⟩ ≤ q ⟨∑ i, c i • f i, hF⟩ := by
        rw [hq_sum g hg hG, hq_sum f hf hF]; exact Finset.sum_le_sum fun i _ ↦ hterm_le i
      exact (hR.relExtends.2.1 _ hG _ hF h4).2 ((PreorderQuotient.mk_le_mk_iff hTP).mp hle_sum)
/-- Linear-space characterization of $>$-coherence (`gambleWeakGt`): $(L, \succsim)$ is
$>$-coherent iff it is a totally preordered linear space whose strict part respects $>$. -/
theorem bbEtheorem_cs2_gambleWeakGt {L : Submodule ℝ (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref gambleWeakGt ↔ IsTotallyPreorderedLinearSpaceOn L pref ∧
      RelRespects (L : Set (Ω → ℝ)) (strictPref pref) gambleWeakGt := by
  have hresp_self : RelRespects Set.univ (gambleWeakGt (Ω := Ω)) gambleWeakGt :=
    RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleWeakGt
      isStrictPreorderOn_univ_gambleWeakGt fun _ _ _ _ ↦ id
  rw [bbEtheorem_cs2 hWO isStrictPreorderedLinearSpaceOn_top_gambleWeakGt hresp_self]
  refine ⟨fun ⟨hTP, _, hR⟩ ↦ ⟨hTP, hR⟩, fun ⟨hTP, hR⟩ ↦ ⟨hTP, fun f hf g hg hle ↦ ?_, hR⟩⟩
  by_cases heq : g = f
  · subst heq; exact hWO.2.refl hg
  · exact (hR.relExtends.2.1 f hf g hg (gambleWeakGt_iff_gambleLe_and_ne.mpr ⟨hle, heq⟩)).1
/-- A preordered linear space $(L, \succsim)$ is Archimedean when for all $f \succ \mathbf{0}$ and
$g \succ \mathbf{0}$ in $L$, $n \cdot f \succ g$ for some $n \in \mathbb{N}$. -/
def IsArchimedeanOn (L : Submodule ℝ (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ∀ f ∈ L, ∀ g ∈ L, strictPref pref f 0 → strictPref pref g 0 → ∃ n : ℕ, strictPref pref (n • f) g
lemma isArchimedeanOn_def (L : Submodule ℝ (Ω → ℝ)) (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    IsArchimedeanOn L pref = (∀ f ∈ L, ∀ g ∈ L, strictPref pref f 0 → strictPref pref g 0 →
      ∃ n : ℕ, strictPref pref (n • f) g) := rfl
@[simp, grind =] lemma isArchimedeanOn_iff {L : Submodule ℝ (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} : IsArchimedeanOn L pref ↔
      ∀ f ∈ L, ∀ g ∈ L, strictPref pref f 0 → strictPref pref g 0 →
        ∃ n : ℕ, strictPref pref (n • f) g := Iff.rfl
/-- `IsArchimedeanOn L pref` holds iff `PreorderQuotient L hTP` is `Archimedean`. -/
theorem isArchimedeanOn_iff_archimedean {L : Submodule ℝ (Ω → ℝ)}
    {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} (hTP : IsTotallyPreorderedLinearSpaceOn L pref) :
    IsArchimedeanOn L pref ↔ Archimedean (PreorderQuotient L hTP) := by
  constructor
  · intro hArch; refine ⟨fun x y hy ↦ ?_⟩
    obtain ⟨g, rfl⟩ := PreorderQuotient.mk_surjective hTP x
    obtain ⟨f, rfl⟩ := PreorderQuotient.mk_surjective hTP y
    rw [← map_zero (PreorderQuotient.mk hTP), PreorderQuotient.mk_lt_mk_iff] at hy
    by_cases hg : strictPref pref g.1 0
    · obtain ⟨n, hn⟩ := hArch f.1 f.2 g.1 g.2 hy hg
      exact ⟨n, by rw [← map_nsmul, PreorderQuotient.mk_le_mk_iff]; exact hn.1⟩
    · refine ⟨0, ?_⟩; rw [zero_nsmul, ← map_zero (PreorderQuotient.mk hTP),
        PreorderQuotient.mk_le_mk_iff]
      by_contra hn0g; exact hg ⟨(hTP.1.1 g.1 g.2 0 L.zero_mem).resolve_right hn0g, hn0g⟩
  · intro hArch f hf g hg hf0 _
    have hy : 0 < PreorderQuotient.mk hTP ⟨f, hf⟩ := by
      rwa [← map_zero (PreorderQuotient.mk hTP), PreorderQuotient.mk_lt_mk_iff]
    obtain ⟨n, hn⟩ := hArch.arch (PreorderQuotient.mk hTP ⟨g, hg⟩ +
      PreorderQuotient.mk hTP ⟨f, hf⟩) hy
    have hlt := lt_of_lt_of_le (lt_add_of_pos_right _ hy) hn
    exact ⟨n, by rwa [← map_nsmul, PreorderQuotient.mk_lt_mk_iff] at hlt⟩

/-- On a nonempty state space, if $L$ is a linear space of bounded gambles containing all constant
gambles, then $(L, \succsim)$ is a de Finetti coherent comparative prevision system iff
$(L, \succsim)$ is an Archimedean totally preordered linear space whose strict part $\succ$
respects $\gg$ (`gambleUnifGt`). -/
theorem isComparativePrevisionSystem_and_isDeFinettiCoherent_iff_archimedean [Nonempty Ω]
    {L : Submodule ℝ (Ω → ℝ)} (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L)
    (hbound : ∀ f ∈ L, IsBoundedGamble f) {pref : (Ω → ℝ) → (Ω → ℝ) → Prop} :
    IsComparativePrevisionSystem (L : Set (Ω → ℝ)) pref ∧
      IsDeFinettiCoherent (L : Set (Ω → ℝ)) pref ↔ IsTotallyPreorderedLinearSpaceOn L pref ∧
      IsArchimedeanOn L pref ∧ RelRespects (L : Set (Ω → ℝ)) (strictPref pref) gambleUnifGt := by
  constructor
  · rintro ⟨hCPS, hCoh⟩
    obtain ⟨hTP, _, hR⟩ := (bbEtheorem_cs2 (hCPS.isWeakOrderOn_of_isDeFinettiCoherent hCoh)
      isStrictPreorderedLinearSpaceOn_top_gambleUnifGt
      relRespects_univ_gambleWeakGt_gambleUnifGt).mp hCoh
    refine ⟨hTP, fun f hf g hg hf0 _ ↦ ?_, hR⟩
    let P := deFinettiPrice (L : Set (Ω → ℝ)) pref; have hrep := deFinettiPrice_represents hCPS hCoh
    have hP0 : P 0 = 0 := by
      simpa [constGamble_zero] using deFinettiPrice_constGamble hCPS hCoh (hconst 0)
    have hPf : 0 < P f := hP0 ▸ (hrep.strictPref_iff hf L.zero_mem).mp hf0
    obtain ⟨n, hn⟩ := exists_lt_nsmul hPf (P g)
    refine ⟨n, (hrep.strictPref_iff (L.nsmul_mem hf n) hg).mpr ?_⟩
    have hPn : P (n • f) = n • P f := by
      rw [← Nat.cast_smul_eq_nsmul ℝ n f, nsmul_eq_mul]
      simpa using deFinettiPrice_linear hCPS hCoh n 0 hf L.zero_mem
        (by simpa using L.smul_mem (n : ℝ) hf)
    change P g < P (n • f); rwa [hPn]
  · rintro ⟨hTP, hArch, hR⟩
    have : Archimedean (PreorderQuotient L hTP) := (isArchimedeanOn_iff_archimedean hTP).mp hArch
    let u := PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩
    have hu_pos : 0 < u := by
      rw [← map_zero (PreorderQuotient.mk hTP), PreorderQuotient.mk_lt_mk_iff]
      simpa [constGamble_zero] using hR.relExtends.2.1 _ (hconst 1) _ (hconst 0)
        (gambleUnifGt_constGamble_iff.mpr zero_lt_one)
    have : Nontrivial (PreorderQuotient L hTP) := ⟨⟨u, 0, hu_pos.ne'⟩⟩
    obtain ⟨e, he_mono⟩ := holder_embedding_of_archimedean (PreorderQuotient L hTP)
    have heu_pos : 0 < e u := by simpa only [map_zero] using he_mono hu_pos
    let P (x : L) : ℝ := e (PreorderQuotient.mk hTP x) / e u
    have hP_le : ∀ x y : L, pref x.1 y.1 ↔ P y ≤ P x := fun x y ↦ by
      rw [← PreorderQuotient.mk_le_mk_iff hTP, ← he_mono.le_iff_le]
      exact (div_le_div_iff_of_pos_right heu_pos).symm
    have hP_const : ∀ c : ℝ, P ⟨constGamble c, hconst c⟩ = c := fun c ↦ by
      have hc : (⟨constGamble c, hconst c⟩ : L) = c • ⟨constGamble 1, hconst 1⟩ :=
        Subtype.ext (by ext ω; simp)
      dsimp only [P]; rw [hc, map_smul, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ heu_pos.ne']
    have hCPS : IsComparativePrevisionSystem (L : Set (Ω → ℝ)) pref :=
      ⟨hbound, hTP.1.1, fun f hf ↦ ⟨P ⟨f, hf⟩, hconst _,
        ⟨(hP_le ⟨f, hf⟩ ⟨_, hconst _⟩).mpr (hP_const _).le,
          (hP_le ⟨_, hconst _⟩ ⟨f, hf⟩).mpr (hP_const _).ge⟩⟩⟩
    have hmono : ∀ f ∈ L, ∀ g ∈ L, gambleLe g f → pref f g := fun f hf g hg hle ↦ by
      rw [hP_le ⟨f, hf⟩ ⟨g, hg⟩]; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hstr := hR.relExtends.2.1 _ (L.add_mem hf (hconst ε)) _ hg ⟨ε / 2, half_pos hε,
        fun ω ↦ by simp only [Pi.add_apply, constGamble_apply]; linarith [hle ω]⟩
      have hlt : P ⟨g, hg⟩ < P ⟨f + constGamble ε, L.add_mem hf (hconst ε)⟩ :=
        lt_of_le_not_ge ((hP_le _ _).mp hstr.1) (fun hge ↦ hstr.2 ((hP_le _ _).mpr hge))
      have hadd : P ⟨f + constGamble ε, L.add_mem hf (hconst ε)⟩ = P ⟨f, hf⟩ + ε := by
        change e (PreorderQuotient.mk hTP (⟨f, hf⟩ + ⟨constGamble ε, hconst ε⟩)) / e u = _
        rw [map_add, map_add, add_div]; exact congrArg (P ⟨f, hf⟩ + ·) (hP_const ε)
      linarith
    exact ⟨hCPS, (bbEtheorem_cs2 hTP.1 isStrictPreorderedLinearSpaceOn_top_gambleUnifGt
      relRespects_univ_gambleWeakGt_gambleUnifGt).mpr ⟨hTP, hmono, hR⟩⟩
end PreorderQuotientAndCS2

section RepresentationAndCS3
universe u
variable {Ω : Type u}

/-- Every strictly positive $u > 0$ belongs to some positive Archimedean selection $A$. -/
theorem exists_isPosArchimedeanSelection_mem {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] {u : V} (hu : 0 < u) :
    ∃ A : Set V, IsPosArchimedeanSelection A ∧ u ∈ A := by
  obtain ⟨A₀, hA₀⟩ := exists_isPosArchimedeanSelection V
  obtain ⟨u₀, hu₀A, huu₀⟩ := hA₀.1.2.1 u hu.ne'
  refine ⟨(A₀ \ {u₀}) ∪ {u}, ⟨⟨fun v hv ↦ ?_, fun w hw ↦ ?_, fun v hv w hw hvw ↦ ?_⟩,
    fun v hv ↦ ?_⟩, Or.inr (Set.mem_singleton u)⟩
  · rcases hv with ⟨hvA, _⟩ | rfl; exacts [hA₀.1.1 v hvA, hu.ne']
  · obtain ⟨w', hw'A, hww'⟩ := hA₀.1.2.1 w hw
    exact if heq : w' = u₀ then ⟨u, Or.inr (Set.mem_singleton u),
        equivalence_archEquiv.trans hww' (heq ▸ equivalence_archEquiv.symm huu₀)⟩
      else ⟨w', Or.inl ⟨hw'A, heq⟩, hww'⟩
  · rcases hv with ⟨hvA, hvne⟩ | rfl <;> rcases hw with ⟨hwA, hwne⟩ | rfl
    · exact hA₀.1.2.2 v hvA w hwA hvw
    · exact False.elim (hvne (hA₀.1.2.2 v hvA u₀ hu₀A (equivalence_archEquiv.trans hvw huu₀)))
    · exact False.elim (hwne (hA₀.1.2.2 w hwA u₀ hu₀A
        (equivalence_archEquiv.trans (equivalence_archEquiv.symm hvw) huu₀)))
    · rfl
  · rcases hv with ⟨hvA, _⟩ | rfl; exacts [hA₀.2 v hvA, hu]
/-- Backward direction of CS3: any system $(L, \succsim)$ represented by a $\rho$-increasing
$\mathbb{F}$-valued expectation on $L$ is $\rho$-coherent with $\mathbf{1} \succ \mathbf{0}$. -/
theorem isRhoCoherent_of_isFieldExpectation_represents {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Algebra ℝ F]
    {E : (Ω → ℝ) → F} (hE : IsFieldExpectation F (L : Set (Ω → ℝ)) E)
    (hinc : IsRhoIncreasing F (L : Set (Ω → ℝ)) rho E)
    (hrep : RepresentsExpectation (L : Set (Ω → ℝ)) pref E) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref rho ∧ strictPref pref (constGamble 1) (constGamble 0) := by
  refine ⟨?_, by rw [hrep.strictPref_iff (hconst 1) (hconst 0), hE.map_one (hconst 1),
    constGamble_zero, hE.map_zero_of_submodule]; exact zero_lt_one⟩
  rw [isRhoCoherent_iff]; intro n _ f g c hf hg hc ⟨hp, hle, hd⟩
  have hF : (∑ i, c i • f i) ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (c i) (hf i)
  have hG : (∑ i, c i • g i) ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (c i) (hg i)
  have hsF := hE.map_sum_smul_of_submodule c f hf; have hsG := hE.map_sum_smul_of_submodule c g hg
  have hcF : ∀ i, 0 < algebraMap ℝ F (c i) := fun i ↦ by
    simpa only [map_zero] using algebraMap_strictMono_of_orderedField F (hc i)
  rcases hd with ⟨k, hnk⟩ | hrho_GF
  · refine not_lt_of_ge (hE.mono_gambleLe hG hF hle) ?_; rw [hsG, hsF]
    exact Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left ((hrep (hf i) (hg i)).mp (hp i)) (hcF i).le)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left
        ((hrep.strictPref_iff (hf k) (hg k)).mp ⟨hp k, hnk⟩) (hcF k)⟩
  · refine not_lt_of_ge ?_ (hinc hG hF hrho_GF); rw [hsG, hsF]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((hrep (hf i) (hg i)).mp (hp i)) (hcF i).le
/-- **Hahn-field representation of coherent expectations**: every $\rho$-coherent weak order on a
linear space $L$ containing all constant gambles with $\mathbf{1} \succ \mathbf{0}$ is represented
by a $\rho$-increasing expectation valued in `Lex ℝ⟦intSpanNegSub A u⟧`. -/
theorem exists_hahnLexical_expectation_of_isRhoCoherent {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref)
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hresp : RelRespects Set.univ gambleWeakGt rho)
    (hCoh : IsRhoCoherent (L : Set (Ω → ℝ)) pref rho)
    (h10 : strictPref pref (constGamble 1) (constGamble 0)) :
    ∃ (hTP : IsTotallyPreorderedLinearSpaceOn L pref) (A : Set (PreorderQuotient L hTP)),
      IsPosArchimedeanSelection A ∧ PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩ ∈ A ∧
      ∃ E : (Ω → ℝ) → Lex ℝ⟦intSpanNegSub A (PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩)⟧,
        IsFieldExpectation
          (Lex ℝ⟦intSpanNegSub A (PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩)⟧)
          (L : Set (Ω → ℝ)) E ∧
        IsRhoIncreasing
          (Lex ℝ⟦intSpanNegSub A (PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩)⟧)
          (L : Set (Ω → ℝ)) rho E ∧ RepresentsExpectation (L : Set (Ω → ℝ)) pref E := by
  classical
  obtain ⟨hTP, hmono, hR⟩ := (bbEtheorem_cs2 hWO hrho hresp).mp hCoh
  let u := PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩
  have hu_pos : 0 < u := by
    rw [← map_zero (PreorderQuotient.mk hTP), PreorderQuotient.mk_lt_mk_iff]
    simpa [constGamble_zero] using h10
  obtain ⟨A, hA, huA⟩ := exists_isPosArchimedeanSelection_mem hu_pos
  obtain ⟨ψ, -, hψu, -, -, -, hψ_ord, -⟩ := thm_HH hA huA
  let E (f : Ω → ℝ) : Lex ℝ⟦intSpanNegSub A u⟧ :=
    if hf : f ∈ L then ψ (PreorderQuotient.mk hTP ⟨f, hf⟩) else 0
  have hE_mem : ∀ (f : Ω → ℝ) (hf : f ∈ L), E f = ψ (PreorderQuotient.mk hTP ⟨f, hf⟩) :=
    fun f hf ↦ by simp [E, hf]
  refine ⟨hTP, A, hA, huA, E, ⟨fun h1 ↦ by rw [hE_mem _ h1]; exact hψu,
    fun r s f hf g hg hcomb ↦ ?_, fun f hf g hg hle ↦ ?_⟩,
    fun f g hf hg hfg ↦ ?_, fun f g hf hg ↦ ?_⟩
  · rw [hE_mem _ hcomb, hE_mem f hf, hE_mem g hg,
      show PreorderQuotient.mk hTP ⟨r • f + s • g, hcomb⟩ =
        r • PreorderQuotient.mk hTP ⟨f, hf⟩ + s • PreorderQuotient.mk hTP ⟨g, hg⟩ by
          rw [← map_smul, ← map_smul, ← map_add]; rfl,
      map_add, map_smul, map_smul, ← Algebra.smul_def, ← Algebra.smul_def]
  · rw [hE_mem f hf, hE_mem g hg, ← hψ_ord, PreorderQuotient.mk_le_mk_iff]
    exact hmono f hf g hg hle
  · rw [hE_mem f hf, hE_mem g hg]
    have hlt_q : PreorderQuotient.mk hTP ⟨g, hg⟩ < PreorderQuotient.mk hTP ⟨f, hf⟩ :=
      (PreorderQuotient.mk_lt_mk_iff hTP).mpr (hR.relExtends.2.1 f hf g hg hfg)
    exact lt_of_le_not_ge ((hψ_ord _ _).mp hlt_q.le) (fun hge ↦ hlt_q.not_ge ((hψ_ord _ _).mpr hge))
  · rw [hE_mem f hf, hE_mem g hg, ← hψ_ord, PreorderQuotient.mk_le_mk_iff]
/-- Ordered-field expectation representation equivalence: $(L, \succsim)$ is $\rho$-coherent with
$\mathbf{1} \succ \mathbf{0}$ iff it is represented by a $\rho$-increasing $\mathbb{F}$-valued
expectation on $L$ for some totally ordered field extension $\mathbb{F}$. -/
theorem bbEtheorem_cs3_iff_of_strictPref_one_zero {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref)
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hresp : RelRespects Set.univ gambleWeakGt rho) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref rho ∧ strictPref pref (constGamble 1) (constGamble 0) ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F (L : Set (Ω → ℝ)) E ∧
        IsRhoIncreasing F (L : Set (Ω → ℝ)) rho E ∧
        RepresentsExpectation (L : Set (Ω → ℝ)) pref E := by
  refine ⟨fun ⟨hCoh, h10⟩ ↦ ?_, fun ⟨_, _, _, _, _, _, hE, hinc, hrep⟩ ↦
    isRhoCoherent_of_isFieldExpectation_represents hconst hE hinc hrep⟩
  obtain ⟨hTP, A, _, _, E, hE, hinc, hrep⟩ :=
    exists_hahnLexical_expectation_of_isRhoCoherent hconst hWO hrho hresp hCoh h10
  exact ⟨Lex ℝ⟦intSpanNegSub A (PreorderQuotient.mk hTP ⟨constGamble 1, hconst 1⟩)⟧,
    inferInstance, inferInstance, inferInstance, inferInstance, E, hE, hinc, hrep⟩
/-- Ordered-field expectation representation equivalence whenever $\mathbf{1} \,\rho\, \mathbf{0}$
holds (covering $>$, $\gtrdot$, and $\gg$ on any nonempty state space). -/
theorem bbEtheorem_cs3 {L : Submodule ℝ (Ω → ℝ)} (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L)
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref)
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hresp : RelRespects Set.univ gambleWeakGt rho) (h10 : rho (constGamble 1) (constGamble 0)) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref rho ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F (L : Set (Ω → ℝ)) E ∧
        IsRhoIncreasing F (L : Set (Ω → ℝ)) rho E ∧
        RepresentsExpectation (L : Set (Ω → ℝ)) pref E := by
  rw [← and_iff_left_of_imp (fun hCoh ↦
    ((bbEtheorem_cs2 hWO hrho hresp).mp hCoh).2.2.relExtends.2.1 _ (hconst 1) _ (hconst 0) h10),
    bbEtheorem_cs3_iff_of_strictPref_one_zero hconst hWO hrho hresp]
/-- Ordered-field expectation representation equivalence for weak dominance `gambleWeakGt` ($>$). -/
theorem bbEtheorem_cs3_gambleWeakGt [Nonempty Ω] {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref gambleWeakGt ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F (L : Set (Ω → ℝ)) E ∧
        IsRhoIncreasing F (L : Set (Ω → ℝ)) gambleWeakGt E ∧
        RepresentsExpectation (L : Set (Ω → ℝ)) pref E :=
  bbEtheorem_cs3 hconst hWO isStrictPreorderedLinearSpaceOn_top_gambleWeakGt
    (RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleWeakGt
      isStrictPreorderOn_univ_gambleWeakGt fun _ _ _ _ ↦ id)
    (gambleWeakGt_constGamble_iff.mpr zero_lt_one)
/-- Ordered-field expectation representation equivalence for simple dominance `gambleSimplyGt`. -/
theorem bbEtheorem_cs3_gambleSimplyGt [Nonempty Ω] {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref) :
    IsRhoCoherent (L : Set (Ω → ℝ)) pref gambleSimplyGt ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F (L : Set (Ω → ℝ)) E ∧
        IsRhoIncreasing F (L : Set (Ω → ℝ)) gambleSimplyGt E ∧
        RepresentsExpectation (L : Set (Ω → ℝ)) pref E :=
  bbEtheorem_cs3 hconst hWO isStrictPreorderedLinearSpaceOn_top_gambleSimplyGt
    relRespects_univ_gambleWeakGt_gambleSimplyGt (gambleSimplyGt_constGamble_iff.mpr zero_lt_one)
/-- Ordered-field expectation representation equivalence for uniform dominance `gambleUnifGt`. -/
theorem bbEtheorem_cs3_gambleUnifGt [Nonempty Ω] {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {pref : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref) :
    IsDeFinettiCoherent (L : Set (Ω → ℝ)) pref ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F (L : Set (Ω → ℝ)) E ∧
        IsRhoIncreasing F (L : Set (Ω → ℝ)) gambleUnifGt E ∧
        RepresentsExpectation (L : Set (Ω → ℝ)) pref E :=
  bbEtheorem_cs3 hconst hWO isStrictPreorderedLinearSpaceOn_top_gambleUnifGt
    relRespects_univ_gambleWeakGt_gambleUnifGt (gambleUnifGt_constGamble_iff.mpr zero_lt_one)
/-- Restriction of an ordered-field expectation representing a $\rho$-coherent weak order on $L$ to
event indicators yields an $\mathbb{F}$-valued probability function representing $\succsim$. -/
theorem exists_fieldProbability_of_isRhoCoherent {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) (hind : ∀ A : Set Ω, indicatorGamble A ∈ L)
    {pref rho : (Ω → ℝ) → (Ω → ℝ) → Prop} (hWO : IsWeakOrderOn (L : Set (Ω → ℝ)) pref)
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hresp : RelRespects Set.univ gambleWeakGt rho)
    (hCoh : IsRhoCoherent (L : Set (Ω → ℝ)) pref rho)
    (h10 : strictPref pref (constGamble 1) (constGamble 0)) :
    ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
      (_ : Algebra ℝ F) (p : Set Ω → F), IsFieldProbability F p ∧
      (∀ A B : Set Ω, rho (indicatorGamble A) (indicatorGamble B) → p B < p A) ∧
      (∀ A B : Set Ω, pref (indicatorGamble A) (indicatorGamble B) ↔ p B ≤ p A) := by
  obtain ⟨F, _, _, _, _, E, hE, hinc, hrep⟩ :=
    (bbEtheorem_cs3_iff_of_strictPref_one_zero hconst hWO hrho hresp).mp ⟨hCoh, h10⟩
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    fun A ↦ E (indicatorGamble A), hE.isFieldProbability_indicatorGamble hind,
    fun A B hAB ↦ hinc (hind A) (hind B) hAB, fun A B ↦ hrep (hind A) (hind B)⟩
end RepresentationAndCS3

section EverywhereDefinedExtensionExample
universe u
variable {Ω : Type u}
/-- An $\mathbb{R}$-valued expectation $\mathbb{P}$ on a linear space $L$ containing all constant
gambles is $\rho$-increasing iff $\mathbb{P}$ extends to a $\rho$-increasing $\mathbb{F}$-valued
expectation on all gambles (when $\rho$ is compatible with `gambleLe`). -/
theorem coherencyexample_iff {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {P : (Ω → ℝ) → ℝ}
    (hP : IsFieldExpectation ℝ (L : Set (Ω → ℝ)) P) {rho : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hrho : IsStrictPreorderedLinearSpaceOn (⊤ : Submodule ℝ (Ω → ℝ)) rho)
    (hresp : RelRespects Set.univ gambleWeakGt rho)
    (hcomp : ∀ ⦃f g h : Ω → ℝ⦄, gambleLe f h → rho f g → rho h g) :
    IsRhoIncreasing ℝ (L : Set (Ω → ℝ)) rho P ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F Set.univ E ∧
        IsRhoIncreasing F Set.univ rho E ∧ ∀ f ∈ L, E f = algebraMap ℝ F (P f) := by
  constructor
  · intro hinc
    let pref (f g : Ω → ℝ) : Prop := P g ≤ P f
    obtain ⟨hCoh_L, h10_L⟩ := isRhoCoherent_of_isFieldExpectation_represents hconst hP hinc
      (fun _ _ _ _ ↦ Iff.rfl)
    obtain ⟨pref', hExt, hWO_top, hCoh_top⟩ := exists_complete_isRhoCoherent_extension hrho hcomp
      (Set.subset_univ (L : Set (Ω → ℝ))) hCoh_L
    have hWO_top' : IsWeakOrderOn ((⊤ : Submodule ℝ (Ω → ℝ)) : Set (Ω → ℝ)) pref' := by
      simpa [Submodule.top_coe] using hWO_top
    obtain ⟨F, _, _, _, _, E, hE, hinc_E, hrep_E⟩ :=
      (bbEtheorem_cs3_iff_of_strictPref_one_zero (fun _ ↦ trivial) hWO_top' hrho hresp).mp
        ⟨by simpa [Submodule.top_coe] using hCoh_top, hExt.2.2 _ (hconst 1) _ (hconst 0) h10_L⟩
    refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, E,
      by simpa [Submodule.top_coe] using hE, by simpa [Submodule.top_coe] using hinc_E,
      fun f hf ↦ ?_⟩
    have hPc : P (constGamble (P f)) = P f := by
      simpa using hP.map_constGamble_of_submodule hconst (P f)
    have hp' : indif pref' f (constGamble (P f)) :=
      ⟨hExt.2.1 _ hf _ (hconst (P f)) (le_of_eq hPc),
        hExt.2.1 _ (hconst (P f)) _ hf (le_of_eq hPc.symm)⟩
    rw [(hrep_E.indif_iff (hf := trivial) (hg := trivial)).mp hp',
      hE.map_constGamble_of_submodule (fun _ ↦ trivial) (P f)]
  · rintro ⟨F, _, _, _, _, E, _, hinc_E, hext⟩ f g hf hg hfg
    have hlt := hinc_E (Set.mem_univ f) (Set.mem_univ g) hfg; rw [hext f hf, hext g hg] at hlt
    exact (algebraMap_strictMono_of_orderedField F).lt_iff_lt.mp hlt
/-- Everywhere-defined extension of a $>$-increasing $\mathbb{R}$-valued expectation on $L$. -/
theorem coherencyexample_iff_gambleWeakGt {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {P : (Ω → ℝ) → ℝ}
    (hP : IsFieldExpectation ℝ (L : Set (Ω → ℝ)) P) :
    IsRhoIncreasing ℝ (L : Set (Ω → ℝ)) gambleWeakGt P ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F Set.univ E ∧
        IsRhoIncreasing F Set.univ gambleWeakGt E ∧ ∀ f ∈ L, E f = algebraMap ℝ F (P f) :=
  coherencyexample_iff hconst hP isStrictPreorderedLinearSpaceOn_top_gambleWeakGt
    (RelRespects.of_isStrictPreorderOn isStrictPreorderOn_univ_gambleWeakGt
      isStrictPreorderOn_univ_gambleWeakGt fun _ _ _ _ ↦ id)
    fun _ _ _ hfh ⟨hle, ω, hlt⟩ ↦ ⟨fun ω' ↦ (hle ω').trans (hfh ω'), ⟨ω, hlt.trans_le (hfh ω)⟩⟩
/-- Everywhere-defined extension of a $\gtrdot$-increasing real expectation on $L$. -/
theorem coherencyexample_iff_gambleSimplyGt [Nonempty Ω] {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {P : (Ω → ℝ) → ℝ}
    (hP : IsFieldExpectation ℝ (L : Set (Ω → ℝ)) P) :
    IsRhoIncreasing ℝ (L : Set (Ω → ℝ)) gambleSimplyGt P ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F Set.univ E ∧
        IsRhoIncreasing F Set.univ gambleSimplyGt E ∧ ∀ f ∈ L, E f = algebraMap ℝ F (P f) :=
  coherencyexample_iff hconst hP isStrictPreorderedLinearSpaceOn_top_gambleSimplyGt
    relRespects_univ_gambleWeakGt_gambleSimplyGt fun _ _ _ hfh hfg ω ↦ (hfg ω).trans_le (hfh ω)
/-- Everywhere-defined extension of a $\gg$-increasing $\mathbb{R}$-valued expectation on $L$. -/
theorem coherencyexample_iff_gambleUnifGt [Nonempty Ω] {L : Submodule ℝ (Ω → ℝ)}
    (hconst : ∀ c : ℝ, constGamble (Ω := Ω) c ∈ L) {P : (Ω → ℝ) → ℝ}
    (hP : IsFieldExpectation ℝ (L : Set (Ω → ℝ)) P) :
    IsRhoIncreasing ℝ (L : Set (Ω → ℝ)) gambleUnifGt P ↔
      ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F)
        (_ : Algebra ℝ F) (E : (Ω → ℝ) → F), IsFieldExpectation F Set.univ E ∧
        IsRhoIncreasing F Set.univ gambleUnifGt E ∧ ∀ f ∈ L, E f = algebraMap ℝ F (P f) :=
  coherencyexample_iff hconst hP isStrictPreorderedLinearSpaceOn_top_gambleUnifGt
    relRespects_univ_gambleWeakGt_gambleUnifGt
    fun _ _ _ hfh ⟨c, hc, hle⟩ ↦ ⟨c, hc, fun ω ↦ (hle ω).trans (hfh ω)⟩
end EverywhereDefinedExtensionExample

end Papers.arxiv_2508_00294
