module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Kettinger, "A Generalized Davenport
   Constant of the Second Kind", arXiv:2506.13532, https://arxiv.org/abs/2506.13532. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2506_13532.DavenportDefs

import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder

/-!
# Geroldinger's Omega Invariants and Introductory Concrete Examples

Formalization of Geroldinger's element, domain, and ideal omega invariants together with the
concrete arithmetic examples from Section 1 of Jared Kettinger, *A Generalized Davenport Constant
of the Second Kind* (`arXiv:2506.13532v4`):

1. Geroldinger's `elementOmegaInvariant`, `domainOmegaInvariant`, and `idealOmegaInvariant`
   (Section 1, discussion after Example 1.8).
2. Example 1.5 in `ℤ√(-49)` ($\cong \mathbb{Z}[7i]$): factorizations `490 = 7 * 7 * 2 * 5 =
   (21 - 7i)(21 + 7i)` and `2 ≤ elementElasticity (490 : ℤ√(-49))`.
3. Example 1.8 for `(5) ⊆ ℤ[i]`: `generalizedDavenportConstant = ⊤` alongside
   `idealOmegaInvariant = 2`.

## Main declarations

* `elementOmegaInvariant`, `domainOmegaInvariant`, `idealOmegaInvariant`,
  `elementOmegaInvariant_eq_idealOmegaInvariant_span`.
* `irreducible_seven_neg49`, `irreducible_two_neg49`, `irreducible_five_neg49`,
  `irreducible_21_neg_one_neg49`, `irreducible_21_one_neg49`, `factorizationLengths_490_neg49`,
  `two_le_elementElasticity_490_neg49`.
* `generalizedDavenportConstant_span_five`, `exists_minimal_subsetProd_span_five`,
  `exists_proper_subprod_span_five`, `idealOmegaInvariant_span_five`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 1, Example 1.5 (`main.tex` lines 539–541):
  `irreducible_seven_neg49`, `irreducible_two_neg49`, `irreducible_five_neg49`,
  `irreducible_21_neg_one_neg49`, `irreducible_21_one_neg49`, `eq_7_mul_7_mul_2_mul_5_neg49`,
  `eq_21_neg_one_mul_21_one_neg49`, `factorizationLengths_490_neg49`,
  `two_le_elementElasticity_490_neg49`.
* `arXiv:2506.13532v4`, Section 1, Example 1.8 & omega invariant (`main.tex` lines 568–575):
  `elementOmegaInvariant`, `domainOmegaInvariant`, `idealOmegaInvariant`,
  `elementOmegaInvariant_eq_idealOmegaInvariant_span`,
  `generalizedDavenportConstant_span_five`, `exists_minimal_subsetProd_span_five`,
  `exists_proper_subprod_span_five`, `idealOmegaInvariant_span_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13532

open scoped ENNReal

/-! ### 1. Geroldinger's omega invariants -/

section OmegaInvariants

private lemma enat_sInf_mem_of_le_natCast' {P : ℕ → Prop} {n : ℕ}
    (hle : sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧ P m} ≤ n) : ∃ m ≤ n, P m := by
  set S : Set ℕ∞ := {d : ℕ∞ | ∃ m : ℕ, d = m ∧ P m}
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact (ENat.natCast_lt_top n).not_ge ((by rw [hemp, sInf_empty] : sInf S = ⊤) ▸ hle)
  obtain ⟨m, hm_eq, hm⟩ := csInf_mem hSne
  exact ⟨m, by exact_mod_cast (hm_eq ▸ hle : (m : ℕ∞) ≤ n), hm⟩

private lemma omega_prop_mono {R : Type*} [CommMonoid R] (P : R → Prop) {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ b : Fin (m + 1) → R, P (∏ i, b i) →
      ∃ S : Finset (Fin (m + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ P (∏ i ∈ S, b i)) :
    ∀ b : Fin (n + 1) → R, P (∏ i, b i) →
      ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ P (∏ i ∈ S, b i) := by
  classical
  intro b hb
  let emb : Fin m ↪ Fin (n + 1) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let tail : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) ↦ m ≤ j.1)
  let init : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < m)
  let b' : Fin (m + 1) → R := fun i ↦
    if h : i.1 < m then b ⟨i.1, by omega⟩ else ∏ j ∈ tail, b j
  have hprod_eq : ∏ i, b' i = ∏ j, b j := by
    rw [Fin.prod_univ_castSucc]
    have hlast : b' (Fin.last m) = ∏ j ∈ tail, b j := by simp [b']
    have hcast : ∏ i : Fin m, b' i.castSucc = ∏ j ∈ init, b j := by
      have hmap : Finset.univ.map emb = init := by
        ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, init, Finset.mem_filter]
        exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
      rw [← hmap, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.1 < m := i.2; simp only [b', Fin.val_castSucc, hi, ↓reduceDIte]; rfl
    rw [hlast, hcast]
    have hdisj : Disjoint init tail := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [init, tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂; omega
    have hunion : init ∪ tail = Finset.univ := by
      ext j; simp only [init, tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge j.1 m⟩
    rw [← Finset.prod_union hdisj, hunion]
  obtain ⟨S', hS'ne, hS'proper, hS'P⟩ := hm b' (hprod_eq.symm ▸ hb)
  let S₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.castSucc ∈ S')
  let S : Finset (Fin (n + 1)) := if Fin.last m ∈ S' then S₀.map emb ∪ tail else S₀.map emb
  have hS₀_disj : Disjoint (S₀.map emb) tail := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    rcases Finset.mem_map.mp hj₁ with ⟨i, -, rfl⟩
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂
    have hi_lt : (emb i).1 < m := i.2; omega
  have hS_prod : ∏ j ∈ S, b j = ∏ i ∈ S', b' i := by
    have hmap_S₀ : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = S'.erase (Fin.last m) := by
      ext i
      simp only [Finset.mem_map, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      refine ⟨fun ⟨k, hk, hki⟩ ↦ ⟨hki ▸ Fin.castSucc_ne_last k, hki ▸ hk⟩, fun ⟨hne, hi⟩ ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hne; exact ⟨k, hi, rfl⟩
    have hprod_S₀ : ∏ j ∈ S₀.map emb, b j = ∏ i ∈ S'.erase (Fin.last m), b' i := by
      rw [← hmap_S₀, Finset.prod_map, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.1 < m := i.2
      simp only [b', Function.Embedding.coeFn_mk, Fin.val_castSucc, hi, ↓reduceDIte]; rfl
    by_cases hlast : Fin.last m ∈ S'
    · simp only [S, hlast, ↓reduceIte, Finset.prod_union hS₀_disj, hprod_S₀]
      rw [mul_comm, ← Finset.mul_prod_erase S' b' hlast]; simp [b']
    · simp only [S, hlast, ↓reduceIte, hprod_S₀, Finset.erase_eq_of_notMem hlast]
  have hSne : S.Nonempty := by
    rcases hS'ne with ⟨i, hi⟩
    by_cases hlast : Fin.last m ∈ S'
    · exact ⟨⟨m, by omega⟩, by simp [S, hlast, tail]⟩
    · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (fun heq ↦ hlast (heq ▸ hi))
      exact ⟨emb k, by simp [S, hlast, S₀, hi]⟩
  have hSproper : S ≠ Finset.univ := by
    have hex : ∃ i : Fin (m + 1), i ∉ S' := by
      by_contra! hall; exact hS'proper (Finset.eq_univ_of_forall hall)
    rcases hex with ⟨i, hi⟩; intro huniv
    by_cases hlast : i = Fin.last m
    · subst hlast
      have hmem : (⟨m, by omega⟩ : Fin (n + 1)) ∈ S := huniv ▸ Finset.mem_univ _
      simp only [S, hi, ↓reduceIte, Finset.mem_map] at hmem
      rcases hmem with ⟨k, -, hk⟩; have hval : k.1 = m := congrArg Fin.val hk; omega
    · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      have hmem : emb k ∈ S := huniv ▸ Finset.mem_univ _
      by_cases hl : Fin.last m ∈ S'
      · simp only [S, hl, ↓reduceIte, Finset.mem_union, Finset.mem_map, tail, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨k', hk', heq⟩ | hge
        · have hk_eq : k' = k := emb.injective heq
          subst hk_eq; exact hi (Finset.mem_filter.mp hk').2
        · have hk_lt : (emb k).1 < m := k.2; omega
      · simp only [S, hl, ↓reduceIte, Finset.mem_map] at hmem
        rcases hmem with ⟨k', hk', heq⟩
        have hk_eq : k' = k := emb.injective heq
        subst hk_eq; exact hi (Finset.mem_filter.mp hk').2
  exact ⟨S, hSne, hSproper, hS_prod ▸ hS'P⟩

/-- Geroldinger's *omega invariant* $\omega_R(a) \in \mathbb{N} \cup \{\infty\}$ of `a : R`: the
smallest `n` such that `a ∣ ∏ i : Fin (n + 1), b i` implies `a` divides a nonempty proper
subproduct. -/
noncomputable def elementOmegaInvariant {R : Type*} [CommMonoid R] (a : R) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧
    ∀ b : Fin (n + 1) → R, a ∣ ∏ i, b i →
      ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ a ∣ ∏ i ∈ S, b i}

/-- Definitional unfolding of `elementOmegaInvariant`. -/
theorem elementOmegaInvariant_def {R : Type*} [CommMonoid R] (a : R) :
    elementOmegaInvariant a =
      sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧
        ∀ b : Fin (n + 1) → R, a ∣ ∏ i, b i →
          ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ a ∣ ∏ i ∈ S, b i} := by rfl

/-- Upper-bound characterization of `elementOmegaInvariant`. -/
theorem elementOmegaInvariant_le_natCast_iff {R : Type*} [CommMonoid R] {a : R} {n : ℕ} :
    elementOmegaInvariant a ≤ n ↔
      ∀ b : Fin (n + 1) → R, a ∣ ∏ i, b i →
        ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ a ∣ ∏ i ∈ S, b i := by
  refine ⟨fun hle ↦ ?_, fun h ↦ sInf_le ⟨n, rfl, h⟩⟩
  obtain ⟨m, hmn, hm⟩ := enat_sInf_mem_of_le_natCast' hle
  exact omega_prop_mono (fun x ↦ a ∣ x) hmn hm

/-- Strict lower-bound characterization of `elementOmegaInvariant`. -/
theorem natCast_lt_elementOmegaInvariant_iff {R : Type*} [CommMonoid R] {a : R} {n : ℕ} :
    (n : ℕ∞) < elementOmegaInvariant a ↔
      ∃ b : Fin (n + 1) → R, a ∣ ∏ i, b i ∧
        ∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ Finset.univ → ¬ (a ∣ ∏ i ∈ S, b i) := by
  rw [← not_le, elementOmegaInvariant_le_natCast_iff]; push Not; rfl

/-- The *global omega invariant* $\omega(R) := \sup \{ \omega_R(a) \mid a \in \mathrm{Irr}(R) \}$
of a commutative monoid `R`. -/
noncomputable def domainOmegaInvariant (R : Type*) [CommMonoid R] : ℕ∞ :=
  ⨆ (a : R) (_ : Irreducible a), elementOmegaInvariant a

/-- Definitional unfolding of `domainOmegaInvariant`. -/
theorem domainOmegaInvariant_def (R : Type*) [CommMonoid R] :
    domainOmegaInvariant R = ⨆ (a : R) (_ : Irreducible a), elementOmegaInvariant a := by rfl

/-- Geroldinger's *ideal omega invariant* $\omega(I) \in \mathbb{N} \cup \{\infty\}$ of `I`:
the smallest `n` such that `(∏ i : Fin (n + 1), a i) ∈ I` implies some nonempty proper subproduct
lies in `I`. -/
noncomputable def idealOmegaInvariant {R : Type*} [CommSemiring R] (I : Ideal R) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧
    ∀ a : Fin (n + 1) → R, (∏ i, a i) ∈ I →
      ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ (∏ i ∈ S, a i) ∈ I}

/-- Definitional unfolding of `idealOmegaInvariant`. -/
theorem idealOmegaInvariant_def {R : Type*} [CommSemiring R] (I : Ideal R) :
    idealOmegaInvariant I =
      sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧
        ∀ a : Fin (n + 1) → R, (∏ i, a i) ∈ I →
          ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ (∏ i ∈ S, a i) ∈ I} := by rfl

/-- Upper-bound characterization of `idealOmegaInvariant`. -/
theorem idealOmegaInvariant_le_natCast_iff {R : Type*} [CommSemiring R] {I : Ideal R} {n : ℕ} :
    idealOmegaInvariant I ≤ n ↔
      ∀ a : Fin (n + 1) → R, (∏ i, a i) ∈ I →
        ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ (∏ i ∈ S, a i) ∈ I := by
  refine ⟨fun hle ↦ ?_, fun h ↦ sInf_le ⟨n, rfl, h⟩⟩
  obtain ⟨m, hmn, hm⟩ := enat_sInf_mem_of_le_natCast' hle
  exact omega_prop_mono (fun x ↦ x ∈ I) hmn hm

/-- Strict lower-bound characterization of `idealOmegaInvariant`. -/
theorem natCast_lt_idealOmegaInvariant_iff {R : Type*} [CommSemiring R] {I : Ideal R} {n : ℕ} :
    (n : ℕ∞) < idealOmegaInvariant I ↔
      ∃ a : Fin (n + 1) → R, (∏ i, a i) ∈ I ∧
        ∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ Finset.univ → (∏ i ∈ S, a i) ∉ I := by
  rw [← not_le, idealOmegaInvariant_le_natCast_iff]; push Not; rfl

/-- For any element `a` of a commutative ring `R`, `elementOmegaInvariant a` coincides with
`idealOmegaInvariant (Ideal.span {a})`. -/
theorem elementOmegaInvariant_eq_idealOmegaInvariant_span {R : Type*} [CommRing R] (a : R) :
    elementOmegaInvariant a = idealOmegaInvariant (Ideal.span ({a} : Set R)) := by
  rw [elementOmegaInvariant_def, idealOmegaInvariant_def]; simp only [Ideal.mem_span_singleton]

end OmegaInvariants

/-! ### 2. Example 1.5 in $\mathbb{Z}[7i] \cong \mathbb{Z}[\sqrt{-49}]$ -/

section Zsqrtd490Example

/-- `7` is irreducible in `ℤ√(-49)` ($\cong \mathbb{Z}[7i]$). -/
theorem irreducible_seven_neg49 : Irreducible (7 : ℤ√(-49)) := by
  simpa using Zsqrtd.irreducible_intCast_of_prime_of_lt_neg (d := -49) (p := 7)
    (by decide) (Nat.prime_iff_prime_int.mp (by decide)) (by decide) (by decide)

/-- `2` is irreducible in `ℤ√(-49)` ($\cong \mathbb{Z}[7i]$). -/
theorem irreducible_two_neg49 : Irreducible (2 : ℤ√(-49)) := by
  simpa using Zsqrtd.irreducible_intCast_of_prime_of_lt_neg (d := -49) (p := 2)
    (by decide) Int.prime_two (by decide) (by decide)

/-- `5` is irreducible in `ℤ√(-49)` ($\cong \mathbb{Z}[7i]$). -/
theorem irreducible_five_neg49 : Irreducible (5 : ℤ√(-49)) := by
  simpa using Zsqrtd.irreducible_intCast_of_prime_of_lt_neg (d := -49) (p := 5)
    (by decide) (Nat.prime_iff_prime_int.mp (by decide)) (by decide) (by decide)

private lemma irreducible_of_norm_eq_490_neg49 {z : ℤ√(-49)} (hz : z.norm = 490) :
    Irreducible z := by
  refine ⟨by rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-49 : ℤ) ≤ 0), hz]; decide,
    fun a b hab ↦ ?_⟩
  by_contra! hnot; rcases hnot with ⟨ha, hb⟩
  have hmul : a.norm * b.norm = 490 := by rw [← Zsqrtd.norm_mul, ← hab, hz]
  have ha0 := Zsqrtd.norm_nonneg (by decide : (-49 : ℤ) ≤ 0) a
  have hb0 := Zsqrtd.norm_nonneg (by decide : (-49 : ℤ) ≤ 0) b
  have ha_ne1 := mt (Zsqrtd.norm_eq_one_iff' (by decide) a).mp ha
  have hb_ne1 := mt (Zsqrtd.norm_eq_one_iff' (by decide) b).mp hb
  have ha_ne0 : a.norm ≠ 0 := fun h ↦ by rw [h, zero_mul] at hmul; omega
  have hb_ne0 : b.norm ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul; omega
  have hno_small : ∀ w : ℤ√(-49), 1 < w.norm → w.norm ≤ 22 → ¬ (w.norm ∣ 490) := by
    intro w hw1 hw22 ⟨k, hk⟩
    have him0 : w.im = 0 := by
      by_contra him
      have := Zsqrtd.neg_le_norm_of_im_ne_zero (by decide : (-49 : ℤ) < 0) him; omega
    have hwnorm : w.norm = w.re * w.re := by simp [Zsqrtd.norm_def, him0]
    have hre_bound : -4 ≤ w.re ∧ w.re ≤ 4 :=
      ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
    have hre_ne : w.re ≠ -1 ∧ w.re ≠ 0 ∧ w.re ≠ 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; rw [h] at hwnorm; omega)
    rw [hwnorm] at hk
    have h6 : w.re = -4 ∨ w.re = -3 ∨ w.re = -2 ∨ w.re = 2 ∨ w.re = 3 ∨ w.re = 4 := by omega
    rcases h6 with h | h | h | h | h | h <;> (rw [h] at hk; omega)
  rcases le_or_gt a.norm 22 with ha22 | ha22
  · exact hno_small a (by omega) ha22 ⟨b.norm, hmul.symm⟩
  · exact hno_small b (by omega) (by nlinarith) ⟨a.norm, by linarith⟩

/-- `21 - 7i` (represented as `⟨21, -1⟩`) is irreducible in `ℤ√(-49)`. -/
theorem irreducible_21_neg_one_neg49 : Irreducible (⟨21, -1⟩ : ℤ√(-49)) :=
  irreducible_of_norm_eq_490_neg49 (by decide)

/-- `21 + 7i` (represented as `⟨21, 1⟩`) is irreducible in `ℤ√(-49)`. -/
theorem irreducible_21_one_neg49 : Irreducible (⟨21, 1⟩ : ℤ√(-49)) :=
  irreducible_of_norm_eq_490_neg49 (by decide)

/-- Length-4 irreducible factorization `490 = 7 * 7 * 2 * 5` in `ℤ√(-49)`. -/
theorem eq_7_mul_7_mul_2_mul_5_neg49 : (490 : ℤ√(-49)) = 7 * 7 * 2 * 5 := by decide

/-- Length-2 irreducible factorization `490 = (21 - 7i)(21 + 7i)` in `ℤ√(-49)`. -/
theorem eq_21_neg_one_mul_21_one_neg49 : (490 : ℤ√(-49)) = ⟨21, -1⟩ * ⟨21, 1⟩ := by decide

/-- In `ℤ√(-49)` ($\cong \mathbb{Z}[7i]$), `490` admits irreducible factorizations of lengths
`2` and `4`. -/
theorem factorizationLengths_490_neg49 :
    ({2, 4} : Set ℕ) ⊆ factorizationLengths (490 : ℤ√(-49)) := by
  have h2 : 2 ∈ factorizationLengths (490 : ℤ√(-49)) := by
    rw [mem_factorizationLengths_iff]
    refine ⟨{⟨21, -1⟩, ⟨21, 1⟩}, ⟨fun a ha ↦ ?_, ?_⟩, by simp⟩
    · rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact irreducible_21_neg_one_neg49
      · exact (Multiset.mem_singleton.mp ha) ▸ irreducible_21_one_neg49
    · change Associated ((⟨21, -1⟩ : ℤ√(-49)) * ⟨21, 1⟩) 490
      rw [← eq_21_neg_one_mul_21_one_neg49]
  have h4 : 4 ∈ factorizationLengths (490 : ℤ√(-49)) := by
    rw [mem_factorizationLengths_iff]
    refine ⟨{7, 7, 2, 5}, ⟨fun a ha ↦ ?_, ?_⟩, by simp⟩
    · rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact irreducible_seven_neg49
      · rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact irreducible_seven_neg49
        · rcases Multiset.mem_cons.mp ha with rfl | ha
          · exact irreducible_two_neg49
          · exact (Multiset.mem_singleton.mp ha) ▸ irreducible_five_neg49
    · change Associated ((7 : ℤ√(-49)) * (7 * (2 * 5))) 490
      rw [eq_7_mul_7_mul_2_mul_5_neg49]; ring_nf; exact Associated.refl _
  exact Set.insert_subset_iff.mpr ⟨h2, Set.singleton_subset_iff.mpr h4⟩

/-- In `ℤ√(-49)` ($\cong \mathbb{Z}[7i]$), the element `490` has elasticity at least `2`. -/
theorem two_le_elementElasticity_490_neg49 :
    (2 : ℝ≥0∞) ≤ elementElasticity (490 : ℤ√(-49)) := by
  have hsub := factorizationLengths_490_neg49
  have hdiv : ((4 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) ≤ elementElasticity (490 : ℤ√(-49)) :=
    div_le_elementElasticity (hsub (by simp)) (hsub (by simp))
  have heq : ((4 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) = 2 := by
    rw [show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, Nat.cast_two,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  exact heq ▸ hdiv

end Zsqrtd490Example

/-! ### 3. Example 1.8 for $(5) \subseteq \mathbb{Z}[i]$ -/

section GaussianFiveIdealExample

private lemma irreducible_of_norm_eq_five {z : GaussianInt} (hz : z.norm = 5) :
    Irreducible z := by
  refine ⟨by rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0), hz]; decide,
    fun a b hab ↦ ?_⟩
  have hmul : a.norm * b.norm = 5 := by rw [← Zsqrtd.norm_mul, ← hab, hz]
  have ha0 := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) a
  have hb0 := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) b
  rw [← Zsqrtd.norm_eq_one_iff' (by decide), ← Zsqrtd.norm_eq_one_iff' (by decide)]
  have hnat : a.norm.natAbs ∣ 5 :=
    ⟨b.norm.natAbs, by zify; nlinarith [abs_of_nonneg ha0, abs_of_nonneg hb0]⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hnat with h1 | h5
  · exact Or.inl (by omega)
  · have ha5 : a.norm = 5 := by omega
    exact Or.inr (by nlinarith)

private lemma prime_two_add_i : Prime (⟨2, 1⟩ : GaussianInt) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_norm_eq_five (by decide))

private lemma prime_two_sub_i : Prime (⟨2, -1⟩ : GaussianInt) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_norm_eq_five (by decide))

private lemma two_add_i_mul_two_sub_i : (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 := by decide

private lemma not_two_sub_i_dvd_two_add_i : ¬ ((⟨2, -1⟩ : GaussianInt) ∣ ⟨2, 1⟩) := by
  rintro ⟨c, hc⟩
  have h5 : (5 : GaussianInt) * c = ⟨3, 4⟩ := calc
    (5 : GaussianInt) * c = (⟨2, 1⟩ : GaussianInt) * (⟨2, -1⟩ * c) := by
      rw [← mul_assoc, two_add_i_mul_two_sub_i]
    _ = (⟨2, 1⟩ : GaussianInt) * ⟨2, 1⟩ := by rw [← hc]
    _ = ⟨3, 4⟩ := by decide
  have hre := congrArg Zsqrtd.re h5; simp at hre; omega

private lemma not_five_dvd_pow_two_add_i (k : ℕ) :
    ¬ ((5 : GaussianInt) ∣ (⟨2, 1⟩ : GaussianInt) ^ k) := fun hdvd ↦
  not_two_sub_i_dvd_two_add_i <| prime_two_sub_i.dvd_of_dvd_pow <|
    dvd_trans ⟨⟨2, 1⟩, by rw [mul_comm, two_add_i_mul_two_sub_i]⟩ hdvd

/-- For the ideal `I = (5) ⊆ ℤ[i]`, the generalized Davenport constant `D_I(ℤ[i])` is infinite. -/
theorem generalizedDavenportConstant_span_five :
    generalizedDavenportConstant ((Ideal.span {(5 : GaussianInt)} : Ideal GaussianInt) :
      Set GaussianInt) = ⊤ := by
  rw [generalizedDavenportConstant_eq_top_iff]
  intro n
  refine ⟨fun _ : Fin n ↦ (⟨2, 1⟩ : GaussianInt),
    isIrreducibleProd_iff.mpr fun _ ↦ prime_two_add_i.irreducible, ?_⟩
  intro hsub
  rcases hasSubsetSubprod_iff.mp hsub with ⟨S, -, hSmem⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, Finset.prod_const] at hSmem
  exact not_five_dvd_pow_two_add_i S.card hSmem

/-- In `ℤ[i]`, the length-2 product `(2 + i)(2 - i) = 5` is a `(5)`-product admitting no nonempty
proper `(5)`-subproduct. -/
theorem exists_minimal_subsetProd_span_five :
    ∃ π : Fin 2 → GaussianInt,
      IsSubsetProd ((Ideal.span {(5 : GaussianInt)} : Ideal GaussianInt) : Set GaussianInt) π ∧
      ∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ →
        (∏ i ∈ S, π i) ∉ Ideal.span {(5 : GaussianInt)} := by
  let π : Fin 2 → GaussianInt := ![⟨2, 1⟩, ⟨2, -1⟩]
  refine ⟨π, isSubsetProd_iff.mpr ⟨isIrreducibleProd_iff.mpr fun i ↦ ?_, ?_⟩,
    fun S hSne hSproper hSmem ↦ ?_⟩
  · fin_cases i
    · exact prime_two_add_i.irreducible
    · exact prime_two_sub_i.irreducible
  · rw [SetLike.mem_coe, Ideal.mem_span_singleton, Fin.prod_univ_two]
    simp [π, two_add_i_mul_two_sub_i]
  · rw [Ideal.mem_span_singleton] at hSmem
    have hcard_lt : S.card < 2 := by
      have hle := Finset.card_le_univ S
      have hne : S.card ≠ (Finset.univ : Finset (Fin 2)).card :=
        fun h ↦ hSproper (Finset.eq_univ_of_card S h)
      simp only [Finset.card_univ, Fintype.card_fin] at hle hne; omega
    have hpos := Finset.card_pos.mpr hSne
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    fin_cases j
    · simp only [Finset.prod_singleton, π] at hSmem
      exact not_five_dvd_pow_two_add_i 1 (by simpa using hSmem)
    · simp only [Finset.prod_singleton, π] at hSmem
      rcases dvd_trans ⟨⟨2, -1⟩, two_add_i_mul_two_sub_i.symm⟩ hSmem with ⟨c, hc⟩
      exact not_two_sub_i_dvd_two_add_i ⟨star c, by simpa [map_mul] using congrArg star hc⟩

/-- Every tuple of length `n > 2` in `ℤ[i]` whose product lies in `(5)` admits a nonempty proper
subproduct in `(5)`. -/
theorem exists_proper_subprod_span_five {n : ℕ} (hn : 2 < n) (a : Fin n → GaussianInt)
    (ha : (∏ i, a i) ∈ Ideal.span {(5 : GaussianInt)}) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      (∏ i ∈ S, a i) ∈ Ideal.span {(5 : GaussianInt)} := by
  rw [Ideal.mem_span_singleton] at ha
  have hdvd1 : (⟨2, 1⟩ : GaussianInt) ∣ ∏ i, a i :=
    dvd_trans ⟨⟨2, -1⟩, two_add_i_mul_two_sub_i.symm⟩ ha
  have hdvd2 : (⟨2, -1⟩ : GaussianInt) ∣ ∏ i, a i :=
    dvd_trans ⟨⟨2, 1⟩, by rw [mul_comm, two_add_i_mul_two_sub_i]⟩ ha
  have hprime_prod : ∀ {p : GaussianInt} (hp : Prime p) (s : Finset (Fin n)),
      p ∣ ∏ i ∈ s, a i → ∃ i ∈ s, p ∣ a i := fun {p} hp s ↦ by
    induction s using Finset.induction_on with
    | empty => intro h; exact (hp.not_isUnit (isUnit_of_dvd_one (by simpa using h))).elim
    | insert x s hx ih =>
      intro h; rw [Finset.prod_insert hx] at h
      rcases hp.dvd_or_dvd h with hx' | hs'
      · exact ⟨x, Finset.mem_insert_self x s, hx'⟩
      · obtain ⟨i, hi, hid⟩ := ih hs'; exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
  obtain ⟨j, -, hj⟩ := hprime_prod prime_two_add_i Finset.univ hdvd1
  obtain ⟨k, -, hk⟩ := hprime_prod prime_two_sub_i Finset.univ hdvd2
  refine ⟨{j, k}, ⟨j, by simp⟩, fun huniv ↦ ?_, ?_⟩
  · have hcard : ({j, k} : Finset (Fin n)).card ≤ 2 := by
      simpa using Finset.card_insert_le j {k}
    have hcard_eq := congrArg Finset.card huniv
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_eq; omega
  · rw [Ideal.mem_span_singleton]
    by_cases hjk : j = k
    · subst hjk; simp only [Finset.pair_eq_singleton, Finset.prod_singleton]
      rcases hj with ⟨c, hc⟩; rw [hc] at hk
      rcases (prime_two_sub_i.dvd_or_dvd hk).resolve_left not_two_sub_i_dvd_two_add_i with ⟨d, rfl⟩
      exact ⟨d, by rw [hc, ← mul_assoc, two_add_i_mul_two_sub_i]⟩
    · rw [Finset.prod_pair hjk, ← two_add_i_mul_two_sub_i]; exact mul_dvd_mul hj hk

/-- Geroldinger's ideal omega invariant of `(5) ⊆ ℤ[i]` equals `2`. -/
theorem idealOmegaInvariant_span_five :
    idealOmegaInvariant (Ideal.span {(5 : GaussianInt)}) = 2 := by
  refine le_antisymm ?_ ?_
  · exact (idealOmegaInvariant_le_natCast_iff (n := 2)).mpr
      fun a ha ↦ exists_proper_subprod_span_five (by decide) a ha
  · have hlt : ((1 : ℕ) : ℕ∞) < idealOmegaInvariant (Ideal.span {(5 : GaussianInt)}) := by
      rw [natCast_lt_idealOmegaInvariant_iff]
      obtain ⟨π, hsub, hproper⟩ := exists_minimal_subsetProd_span_five
      obtain ⟨-, hprod⟩ := isSubsetProd_iff.mp hsub
      exact ⟨π, hprod, hproper⟩
    exact Order.add_one_le_of_lt hlt

end GaussianFiveIdealExample

end Papers.arxiv_2506_13532
