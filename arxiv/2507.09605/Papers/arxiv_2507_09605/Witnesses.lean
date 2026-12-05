module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Izabella Łaba, Mukul Rai Choudhuri, Joshua
   Zahl, "A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method",
   arXiv:2507.09605 (source 2025-07-12-planebrush.tex, pub. 2025-07-13; no vN tag in
   SOURCE_LICENSE.txt), https://arxiv.org/abs/2507.09605, DOI:
   https://doi.org/10.1007/s40687-025-00594-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2507_09605.DvirKakeya
public import Papers.arxiv_2507_09605.Planebrush

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity, Sharpness, and Five-Dimensional Counterexample Witnesses

This module constructs concrete finite-field witnesses verifying joint satisfiability of the main
theorems, sharpness of Córdoba's union bound, non-triviality of planiness, and the $5$-dimensional
counterexample showing why the distinct-directions remark of Theorem `\ref{thm-pb4}` requires
$n \le 4$.

## Main declarations

- `Papers.arxiv_2507_09605.exists_planyKakeya_four_proper`: for every finite field
  $\mathbb{F}_q$ with $q > 3$, constructs a proper plany Kakeya subset
  $K \subsetneq \mathbb{F}_q^4$.
- `Papers.arxiv_2507_09605.prime601_planebrush_joint_witness`: jointly inhabits all hypotheses
  of `planebrush_lines_bound_explicit` and `planebrush_plany_kakeya_four_bound` over
  $\mathbb{F}_{601}$.
- `Papers.arxiv_2507_09605.prime601_hairbrush_and_dvir_witness`: jointly inhabits
  `hairbrush_kakeya_three_bound`, `cordoba_kakeya_bound`, and `dvir_finiteField_kakeya` over
  $\mathbb{F}_{601}$.
- `Papers.arxiv_2507_09605.cordoba_union_card_ge_two_lines_sharp`: sharpness of
  `cordoba_union_card_ge` for two intersecting lines in $\mathbb{F}_q^2$.
- `Papers.arxiv_2507_09605.not_isPlanyLines_three_axes`: negative witness proving three
  coordinate axes through the origin in $\mathbb{F}_q^3$ are not plany.
- `Papers.arxiv_2507_09605.exists_plany_five_dim_distinct_directions_gt`: constructs, for any
  finite field with $q > 4$, a plany collection of $q^4 > 4q^3$ lines in $\mathbb{F}_q^5$ with
  pairwise distinct directions (demonstrating why $n \le 4$ is required for the distinct-directions
  bound in Theorem `\ref{thm-pb4}`).

## Source correspondence

- `2025-07-12-planebrush.tex`:
  - Section 2, Theorem `\ref{thm-pb4}` (lines 173–179):
    `exists_planyKakeya_four_proper`, `prime601_planebrush_joint_witness`,
    `exists_plany_five_dim_distinct_directions_gt`.
  - Section 3, Lemma `\ref{cordlemma}` (lines 194–203):
    `cordoba_union_card_ge_two_lines_sharp`.

## Formalization Notes

- Section 2, Theorem `\ref{thm-pb4}` (line 174): the parenthetical remark asserting that the
  hypotheses (including $|\mathcal{L}| \le 4q^3$) hold whenever all lines point in different
  directions requires $n \le 4$; `exists_plany_five_dim_distinct_directions_gt` constructs a plany
  distinct-direction family of size $q^4 > 4q^3$ in $\mathbb{F}_q^5$.
-/

public section

namespace Papers.arxiv_2507_09605

open AffineSubspace
open scoped LinearAlgebra.Projectivization

section HelperGeometry

private lemma prime_601 : Nat.Prime 601 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by norm_num, fun m hm2 hm_sq ↦ ?_⟩
  have hmul : m * m ≤ 601 := Nat.le_sqrt.mp hm_sq
  have hm25 : m < 25 := by nlinarith
  interval_cases m <;> norm_num

private lemma exists_ne_zero_ne_one {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) :
    ∃ u : F, u ≠ 0 ∧ u ≠ 1 := by
  classical
  have hsub : (({0, 1} : Finset F) : Finset F).card ≤ 2 :=
    (Finset.card_insert_le (0 : F) ({1} : Finset F)).trans (by norm_num)
  have hpos : 0 < (Finset.univ \ ({0, 1} : Finset F)).card := by
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset F) ({0, 1} : Finset F)
    have hinter : (Finset.univ ∩ ({0, 1} : Finset F)).card ≤ 2 := by
      rw [Finset.univ_inter]
      exact hsub
    have hcard : (Finset.univ : Finset F).card = Fintype.card F := Finset.card_univ
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu
  exact ⟨u, fun h ↦ hu.2 (Or.inl h), fun h ↦ hu.2 (Or.inr h)⟩

private lemma exists_ne_zero_ne_self {F : Type*} [Field F] [Fintype F]
    (hF : 3 < Fintype.card F) (u : F) :
    ∃ v : F, v ≠ 0 ∧ v ≠ u := by
  classical
  have hsub : (({0, u} : Finset F) : Finset F).card ≤ 2 :=
    (Finset.card_insert_le (0 : F) ({u} : Finset F)).trans (by norm_num)
  have hpos : 0 < (Finset.univ \ ({0, u} : Finset F)).card := by
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset F) ({0, u} : Finset F)
    have hinter : (Finset.univ ∩ ({0, u} : Finset F)).card ≤ 2 := by
      rw [Finset.univ_inter]
      exact hsub
    have hcard : (Finset.univ : Finset F).card = Fintype.card F := Finset.card_univ
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
  exact ⟨v, fun h ↦ hv.2 (Or.inl h), fun h ↦ hv.2 (Or.inr h)⟩

private lemma exists_not_sq_add_self {F : Type*} [Field F] [Finite F] :
    ∃ r : F, ∀ t : F, t ^ 2 + t ≠ r := by
  let f : F → F := fun t ↦ t ^ 2 + t
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have heq : f (-1) = f 0 := by
      dsimp [f]
      ring
    have h0 : (-1 : F) = 0 := hinj heq
    exact neg_ne_zero.mpr (one_ne_zero (α := F)) h0
  have hnot_surj : ¬ Function.Surjective f := fun hsurj ↦
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  exact hnot_surj

private lemma mem_mk'_span_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {x a v : V} : x ∈ mk' a (F ∙ v) ↔ ∃ t : F, x = a + t • v := by
  rw [mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : t • v + a = x - a + a := congrArg (· + a) ht
    simpa [sub_add_cancel, add_comm] using h1.symm
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

private lemma mk'_span_le_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a v : V} {P : AffineSubspace F V} :
    mk' a (F ∙ v) ≤ P ↔ a ∈ P ∧ v ∈ P.direction := by
  constructor
  · intro hle
    have ha : a ∈ P := hle (self_mem_mk' a (F ∙ v))
    have hav : a + v ∈ P := hle (mem_mk'_span_iff.mpr ⟨1, by simp⟩)
    refine ⟨ha, ?_⟩
    have hsub := vsub_mem_direction hav ha
    simpa [vsub_eq_sub, add_sub_cancel_left] using hsub
  · rintro ⟨ha, hv⟩ x hx
    obtain ⟨t, rfl⟩ := mem_mk'_span_iff.mp hx
    simpa [add_comm] using vadd_mem_of_mem_direction (P.direction.smul_mem t hv) ha

private lemma exists_sup_finrank_eq_of_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k : ℕ} (hk : k ≤ Module.finrank F V)
    (W : Submodule F V) (hW : Module.finrank F W ≤ k) :
    ∃ W' : Submodule F V, W ≤ W' ∧ Module.finrank F W' = k := by
  suffices h : ∀ d : ℕ, ∀ W : Submodule F V,
      k - Module.finrank F W = d → Module.finrank F W ≤ k →
      ∃ W' : Submodule F V, W ≤ W' ∧ Module.finrank F W' = k from
    h (k - Module.finrank F W) W rfl hW
  intro d
  induction d with
  | zero =>
      intro W hd hle
      exact ⟨W, le_rfl, by omega⟩
  | succ d ih =>
      intro W hd hle
      have hlt : Module.finrank F W < Module.finrank F V := by omega
      have hne_top : W ≠ ⊤ := fun htop ↦ by
        rw [htop, finrank_top] at hlt
        exact lt_irrefl _ hlt
      have hv_ex : ∃ v : V, v ∉ W := by
        by_contra h
        push Not at h
        exact hne_top (Submodule.eq_top_iff'.mpr h)
      obtain ⟨v, hv⟩ := hv_ex
      let W₁ := W ⊔ F ∙ v
      have hfin₁ : Module.finrank F W₁ = Module.finrank F W + 1 :=
        Submodule.finrank_sup_span_singleton hv
      obtain ⟨W', hW₁W', hW'k⟩ := ih W₁ (by omega) (by omega)
      exact ⟨W', le_sup_left.trans hW₁W', hW'k⟩

private lemma exists_isFlatOfDim_two_of_card_le_two {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → F) (S : Finset (AffineSubspace F (Fin n → F)))
    (hS : ∀ l ∈ S, l.IsFlatOfDim 1 ∧ x ∈ l) (hcard : S.card ≤ 2) :
    ∃ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 ∧ ∀ l ∈ S, l ≤ P := by
  classical
  let W : Submodule F (Fin n → F) := S.sup (fun l : AffineSubspace F (Fin n → F) ↦ l.direction)
  have hW_fin : Module.finrank F ↥W ≤ S.card := by
    have hgen : ∀ T : Finset (AffineSubspace F (Fin n → F)),
        (∀ l ∈ T, l.IsFlatOfDim 1) →
        Module.finrank F ↥(T.sup (fun l : AffineSubspace F (Fin n → F) ↦ l.direction)) ≤
          T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          intro _
          simp
      | @insert l T hlT ih =>
          intro hl1
          rw [Finset.sup_insert, Finset.card_insert_of_notMem hlT]
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq l.direction
            (T.sup (fun l' : AffineSubspace F (Fin n → F) ↦ l'.direction))
          have hl_dim : Module.finrank F ↥l.direction = 1 :=
            (hl1 l (Finset.mem_insert_self l T)).finrank_direction
          have hT_dim := ih fun l' hl' ↦ hl1 l' (Finset.mem_insert_of_mem hl')
          omega
    exact hgen S fun l hl ↦ (hS l hl).1
  have hkn : 2 ≤ Module.finrank F (Fin n → F) := by
    rw [Module.finrank_fin_fun]
    exact hn
  obtain ⟨W', hWW', hW'dim⟩ := exists_sup_finrank_eq_of_le hkn W (hW_fin.trans hcard)
  refine ⟨mk' x W', (isFlatOfDim_mk' x W' 2).mpr hW'dim, fun l hl y hy ↦ ?_⟩
  rw [mem_mk']
  have hdir_le : l.direction ≤ W' :=
    (Finset.le_sup (f := fun l' : AffineSubspace F (Fin n → F) ↦ l'.direction) hl).trans hWW'
  exact hdir_le (vsub_mem_direction hy (hS l hl).2)

end HelperGeometry

section PlanyFourWitness

private noncomputable def line0 {F : Type*} [Field F] (a b c : F) :
    AffineSubspace F (Fin 4 → F) :=
  mk' ![0, 0, a, b] (F ∙ ![1, a, b, c])

private noncomputable def line1a {F : Type*} [Field F] (c : F) :
    AffineSubspace F (Fin 4 → F) :=
  mk' ![1, 0, c, 0] (F ∙ ![0, 1, 0, c])

private noncomputable def line1b {F : Type*} [Field F] (r c : F) :
    AffineSubspace F (Fin 4 → F) :=
  mk' ![1, 0, c, r] (F ∙ ![0, 1, 1, c - 1])

private noncomputable def line1c {F : Type*} [Field F] (b c : F) :
    AffineSubspace F (Fin 4 → F) :=
  mk' ![b, 0, c, 0] (F ∙ ![0, 1, b, c])

private noncomputable def line2 {F : Type*} [Field F] (u c : F) :
    AffineSubspace F (Fin 4 → F) :=
  mk' ![0, u, 0, 0] (F ∙ ![0, 0, 1, c])

private noncomputable def line3 (F : Type*) [Field F] :
    AffineSubspace F (Fin 4 → F) :=
  mk' ![0, 0, 0, 0] (F ∙ ![0, 0, 0, 1])

private lemma isFlatOfDim_one_mk'_of_entry {F : Type*} [Field F] {a v : Fin 4 → F}
    (i : Fin 4) (hi : v i ≠ 0) : (mk' a (F ∙ v)).IsFlatOfDim 1 := by
  have hv : v ≠ 0 := fun h ↦ hi (by simp [h])
  exact (isFlatOfDim_mk' a (F ∙ v) 1).mpr (finrank_span_singleton hv)

private lemma mem_line0_coords {F : Type*} [Field F] {a b c : F} {x : Fin 4 → F}
    (hx : x ∈ line0 a b c) :
    x 1 = x 0 * a ∧ x 2 = a + x 0 * b ∧ x 3 = b + x 0 * c := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = t := by simpa using congrFun ht 0
  have h1 : x 1 = t * a := by simpa using congrFun ht 1
  have h2 : x 2 = a + t * b := by simpa using congrFun ht 2
  have h3 : x 3 = b + t * c := by simpa using congrFun ht 3
  subst h0
  exact ⟨h1, h2, h3⟩

private lemma mem_line1a_coords {F : Type*} [Field F] {c : F} {x : Fin 4 → F}
    (hx : x ∈ line1a c) :
    x 0 = 1 ∧ x 2 = c ∧ x 3 = x 1 * c := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = 1 := by simpa using congrFun ht 0
  have h1 : x 1 = t := by simpa using congrFun ht 1
  have h2 : x 2 = c := by simpa using congrFun ht 2
  have h3 : x 3 = t * c := by simpa using congrFun ht 3
  subst h1
  exact ⟨h0, h2, h3⟩

private lemma mem_line1b_coords {F : Type*} [Field F] {r c : F} {x : Fin 4 → F}
    (hx : x ∈ line1b r c) :
    x 0 = 1 ∧ x 2 = c + x 1 ∧ x 3 = r + x 1 * (c - 1) := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = 1 := by simpa using congrFun ht 0
  have h1 : x 1 = t := by simpa using congrFun ht 1
  have h2 : x 2 = c + t := by simpa using congrFun ht 2
  have h3 : x 3 = r + t * (c - 1) := by simpa using congrFun ht 3
  subst h1
  exact ⟨h0, h2, h3⟩

private lemma mem_line1c_coords {F : Type*} [Field F] {b c : F} {x : Fin 4 → F}
    (hx : x ∈ line1c b c) :
    x 0 = b ∧ x 2 = c + x 1 * b ∧ x 3 = x 1 * c := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = b := by simpa using congrFun ht 0
  have h1 : x 1 = t := by simpa using congrFun ht 1
  have h2 : x 2 = c + t * b := by simpa using congrFun ht 2
  have h3 : x 3 = t * c := by simpa using congrFun ht 3
  subst h1
  exact ⟨h0, h2, h3⟩

private lemma mem_line2_coords {F : Type*} [Field F] {u c : F} {x : Fin 4 → F}
    (hx : x ∈ line2 u c) :
    x 0 = 0 ∧ x 1 = u ∧ x 3 = x 2 * c := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = 0 := by simpa using congrFun ht 0
  have h1 : x 1 = u := by simpa using congrFun ht 1
  have h2 : x 2 = t := by simpa using congrFun ht 2
  have h3 : x 3 = t * c := by simpa using congrFun ht 3
  subst h2
  exact ⟨h0, h1, h3⟩

private lemma mem_line3_coords {F : Type*} [Field F] {x : Fin 4 → F} (hx : x ∈ line3 F) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = 0 := by simpa using congrFun ht 0
  have h1 : x 1 = 0 := by simpa using congrFun ht 1
  have h2 : x 2 = 0 := by simpa using congrFun ht 2
  exact ⟨h0, h1, h2⟩

private lemma plany_four_lines_cover_directions {F : Type*} [Field F] [Fintype F]
    (u r : F) :
    let L0 : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact Finset.univ.image fun p : F × F × F ↦ line0 p.1 p.2.1 p.2.2
    let L1a : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact (Finset.univ : Finset F).image line1a
    let L1b : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact (Finset.univ : Finset F).image (line1b r)
    let L1c : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical
      exact ((((Finset.univ : Finset F).erase 0).erase 1) ×ˢ (Finset.univ : Finset F)).image
        fun p ↦ line1c p.1 p.2
    let L2 : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact (Finset.univ : Finset F).image (line2 u)
    let L : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact L0 ∪ L1a ∪ L1b ∪ L1c ∪ L2 ∪ {line3 F}
    ∀ θ : ℙ F (Fin 4 → F), ∃ l ∈ L, l.direction = θ.submodule := by
  classical
  intro L0 L1a L1b L1c L2 L θ
  let w := θ.rep
  have hw : w ≠ 0 := θ.rep_ne_zero
  rw [Projectivization.submodule_eq θ]
  by_cases hw0 : w 0 ≠ 0
  · let s := (w 0)⁻¹
    have hs : s ≠ 0 := inv_ne_zero hw0
    refine ⟨line0 (s * w 1) (s * w 2) (s * w 3), ?_, ?_⟩
    · repeat' apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(s * w 1, s * w 2, s * w 3), Finset.mem_univ _, rfl⟩
    · have hvec : s • w = ![1, s * w 1, s * w 2, s * w 3] := by
        ext i
        fin_cases i
        · simpa [s] using inv_mul_cancel₀ hw0
        · simp [s]
        · simp [s]
        · simp [s]
      rw [line0, direction_mk', ← hvec, Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs)]
  · push Not at hw0
    by_cases hw1 : w 1 ≠ 0
    · let s := (w 1)⁻¹
      have hs : s ≠ 0 := inv_ne_zero hw1
      let b := s * w 2
      let c := s * w 3
      have hvec : s • w = ![0, 1, b, c] := by
        ext i
        fin_cases i
        · simp [hw0]
        · simpa [s] using inv_mul_cancel₀ hw1
        · simp [b, s]
        · simp [c, s]
      by_cases hb0 : b = 0
      · refine ⟨line1a c, ?_, ?_⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          apply Finset.mem_union_left; apply Finset.mem_union_left
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
        · rw [line1a, direction_mk',
            ← Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs) w, hvec, hb0]
      · by_cases hb1 : b = 1
        · refine ⟨line1b r (c + 1), ?_, ?_⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            apply Finset.mem_union_left
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨c + 1, Finset.mem_univ _, rfl⟩)
          · have hsub1 : c + 1 - 1 = c := add_sub_cancel_right c 1
            rw [line1b, direction_mk', hsub1,
              ← Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs) w, hvec, hb1]
        · refine ⟨line1c b c, ?_, ?_⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, c), ?_, rfl⟩)
            exact Finset.mem_product.mpr
              ⟨Finset.mem_erase.mpr ⟨hb1, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩,
                Finset.mem_univ _⟩
          · rw [line1c, direction_mk',
              ← Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs) w, hvec]
    · push Not at hw1
      by_cases hw2 : w 2 ≠ 0
      · let s := (w 2)⁻¹
        have hs : s ≠ 0 := inv_ne_zero hw2
        refine ⟨line2 u (s * w 3), ?_, ?_⟩
        · apply Finset.mem_union_left
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨s * w 3, Finset.mem_univ _, rfl⟩)
        · have hvec : s • w = ![0, 0, 1, s * w 3] := by
            ext i
            fin_cases i
            · simp [hw0]
            · simp [hw1]
            · simpa [s] using inv_mul_cancel₀ hw2
            · simp [s]
          rw [line2, direction_mk', ← hvec, Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs)]
      · push Not at hw2
        have hw3 : w 3 ≠ 0 := by
          intro h3
          apply hw
          ext i
          fin_cases i <;> assumption
        let s := (w 3)⁻¹
        have hs : s ≠ 0 := inv_ne_zero hw3
        refine ⟨line3 F, Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
        have hvec : s • w = ![0, 0, 0, 1] := by
          ext i
          fin_cases i
          · simp [hw0]
          · simp [hw1]
          · simp [hw2]
          · simpa [s] using inv_mul_cancel₀ hw3
        rw [line3, direction_mk', ← hvec, Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs)]

private lemma plany_four_lines_isPlany {F : Type*} [Field F] [Fintype F]
    {u r : F} (hu0 : u ≠ 0) (hr : ∀ t : F, t ^ 2 + t ≠ r) :
    let L0 : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact Finset.univ.image fun p : F × F × F ↦ line0 p.1 p.2.1 p.2.2
    let L1a : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact (Finset.univ : Finset F).image line1a
    let L1b : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact (Finset.univ : Finset F).image (line1b r)
    let L1c : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical
      exact ((((Finset.univ : Finset F).erase 0).erase 1) ×ˢ (Finset.univ : Finset F)).image
        fun p ↦ line1c p.1 p.2
    let L2 : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact (Finset.univ : Finset F).image (line2 u)
    let L : Finset (AffineSubspace F (Fin 4 → F)) := by
      classical exact L0 ∪ L1a ∪ L1b ∪ L1c ∪ L2 ∪ {line3 F}
    IsPlanyLines L := by
  classical
  intro L0 L1a L1b L1c L2 L
  have hL_dim : ∀ l ∈ L, l.IsFlatOfDim 1 := by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_singleton, L] at hl
    rcases hl with ((((hl0 | hl1a) | hl1b) | hl1c) | hl2) | rfl
    · obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl0
      exact isFlatOfDim_one_mk'_of_entry 0 (one_ne_zero (α := F))
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1a
      exact isFlatOfDim_one_mk'_of_entry 1 (one_ne_zero (α := F))
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1b
      exact isFlatOfDim_one_mk'_of_entry 1 (one_ne_zero (α := F))
    · obtain ⟨⟨b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl1c
      exact isFlatOfDim_one_mk'_of_entry 1 (one_ne_zero (α := F))
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl2
      exact isFlatOfDim_one_mk'_of_entry 2 (one_ne_zero (α := F))
    · exact isFlatOfDim_one_mk'_of_entry 3 (one_ne_zero (α := F))
  rw [isPlanyLines_iff]
  intro x _
  by_cases hx0 : x 0 = 0
  · by_cases hx1 : x 1 = 0
    · let v₁ : Fin 4 → F := ![1, x 2, x 3, 0]
      let v₂ : Fin 4 → F := ![0, 0, 0, 1]
      have hv₂_not : v₂ ∉ F ∙ v₁ := by
        intro hmem
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
        have hk0 : k = 0 := by simpa [v₁, v₂] using congrFun hk 0
        have hk3 : (0 : F) = 1 := by simpa [v₁, v₂, hk0] using congrFun hk 3
        exact one_ne_zero hk3.symm
      have hv₁_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (α := F) (by simpa [v₁] using congrFun h 0)
      have hW_dim : Module.finrank F ↥((F ∙ v₁) ⊔ (F ∙ v₂)) = 2 := by
        rw [Submodule.finrank_sup_span_singleton hv₂_not, finrank_span_singleton hv₁_ne]
      let P : AffineSubspace F (Fin 4 → F) := mk' x ((F ∙ v₁) ⊔ (F ∙ v₂))
      refine ⟨P, (isFlatOfDim_mk' x _ 2).mpr hW_dim, fun l hl hxl ↦ ?_⟩
      simp only [Finset.mem_union, Finset.mem_singleton, L] at hl
      rcases hl with ((((hl0 | hl1a) | hl1b) | hl1c) | hl2) | rfl
      · obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl0
        have hco := mem_line0_coords hxl
        simp only [hx0, zero_mul, add_zero] at hco
        have ha : a = x 2 := hco.2.1.symm
        have hb : b = x 3 := hco.2.2.symm
        rw [line0, mk'_span_le_iff]
        refine ⟨?_, ?_⟩
        · have hx_eq : ![0, 0, a, b] = x := by
            ext i
            fin_cases i <;> simp [hx0, hx1, ha, hb]
          rw [hx_eq]
          exact self_mem_mk' x _
        · have hdec : ![1, a, b, c] = v₁ + c • v₂ := by
            ext i
            fin_cases i <;> simp [v₁, v₂, ha, hb]
          rw [hdec]
          dsimp only [P]
          rw [direction_mk']
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₁))
            (Submodule.mem_sup_right
              (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v₂)))
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1a
        exact absurd (hx0 ▸ (mem_line1a_coords hxl).1) zero_ne_one
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1b
        exact absurd (hx0 ▸ (mem_line1b_coords hxl).1) zero_ne_one
      · obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hl1c
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_product.mp hbc).1).2).1
        exact absurd (hx0 ▸ (mem_line1c_coords hxl).1).symm hb0
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl2
        exact absurd (hx1 ▸ (mem_line2_coords hxl).2.1).symm hu0
      · have hx3 := mem_line3_coords hxl
        rw [line3, mk'_span_le_iff]
        dsimp only [P]
        rw [direction_mk']
        refine ⟨?_, Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂)⟩
        rw [mem_mk']
        have hsub : ![0, 0, 0, 0] -ᵥ x = (-x 3) • v₂ := by
          ext i
          fin_cases i <;> simp [v₂, hx0, hx1, hx3.2.2]
        rw [hsub]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ (-x 3)
          (Submodule.mem_span_singleton_self v₂))
    · let v₁ : Fin 4 → F := ![0, 0, 1, 0]
      let v₂ : Fin 4 → F := ![0, 0, 0, 1]
      have hv₂_not : v₂ ∉ F ∙ v₁ := by
        intro hmem
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
        have hk3 : k * 0 = 1 := by simpa [v₁, v₂] using congrFun hk 3
        simp at hk3
      have hv₁_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (α := F) (by simpa [v₁] using congrFun h 2)
      have hW_dim : Module.finrank F ↥((F ∙ v₁) ⊔ (F ∙ v₂)) = 2 := by
        rw [Submodule.finrank_sup_span_singleton hv₂_not, finrank_span_singleton hv₁_ne]
      let P : AffineSubspace F (Fin 4 → F) := mk' ![0, u, 0, 0] ((F ∙ v₁) ⊔ (F ∙ v₂))
      refine ⟨P, (isFlatOfDim_mk' ![0, u, 0, 0] _ 2).mpr hW_dim, fun l hl hxl ↦ ?_⟩
      simp only [Finset.mem_union, Finset.mem_singleton, L] at hl
      rcases hl with ((((hl0 | hl1a) | hl1b) | hl1c) | hl2) | rfl
      · obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl0
        have hco := mem_line0_coords hxl
        rw [hx0, zero_mul] at hco
        exact absurd hco.1 hx1
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1a
        exact absurd (hx0 ▸ (mem_line1a_coords hxl).1) zero_ne_one
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1b
        exact absurd (hx0 ▸ (mem_line1b_coords hxl).1) zero_ne_one
      · obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hl1c
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_product.mp hbc).1).2).1
        exact absurd (hx0 ▸ (mem_line1c_coords hxl).1).symm hb0
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl2
        rw [line2, mk'_span_le_iff]
        refine ⟨self_mem_mk' ![0, u, 0, 0] _, ?_⟩
        have hdec : ![0, 0, 1, c] = v₁ + c • v₂ := by
          ext i
          fin_cases i <;> simp [v₁, v₂]
        rw [hdec]
        dsimp only [P]
        rw [direction_mk']
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₁))
          (Submodule.mem_sup_right
            (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v₂)))
      · exact absurd (mem_line3_coords hxl).2.1 hx1
  · let S := L.filter (fun l ↦ x ∈ l)
    have hS_sub : S ⊆ L0.filter (fun l ↦ x ∈ l) ∪
        (L1a ∪ L1b ∪ L1c).filter (fun l ↦ x ∈ l) := by
      intro l hl
      obtain ⟨hlL, hxl⟩ := Finset.mem_filter.mp hl
      simp only [Finset.mem_union, Finset.mem_singleton, L] at hlL
      rcases hlL with ((((hl0 | hl1a) | hl1b) | hl1c) | hl2) | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl0, hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hl1a), hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hl1b), hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ hl1c, hxl⟩)
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl2
        exact absurd (mem_line2_coords hxl).1 hx0
      · exact absurd (mem_line3_coords hxl).1 hx0
    have hcard0 : (L0.filter (fun l ↦ x ∈ l)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro l₁ hl₁ l₂ hl₂
      obtain ⟨hl₁0, hxl₁⟩ := Finset.mem_filter.mp hl₁
      obtain ⟨hl₂0, hxl₂⟩ := Finset.mem_filter.mp hl₂
      obtain ⟨⟨a₁, b₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hl₁0
      obtain ⟨⟨a₂, b₂, c₂⟩, _, rfl⟩ := Finset.mem_image.mp hl₂0
      have hc₁ := mem_line0_coords hxl₁
      have hc₂ := mem_line0_coords hxl₂
      have ha : a₁ = a₂ := mul_left_cancel₀ hx0 (hc₁.1.symm.trans hc₂.1)
      subst ha
      have hb : b₁ = b₂ := mul_left_cancel₀ hx0 (add_left_cancel (hc₁.2.1.symm.trans hc₂.2.1))
      subst hb
      have hc : c₁ = c₂ := mul_left_cancel₀ hx0 (add_left_cancel (hc₁.2.2.symm.trans hc₂.2.2))
      subst hc
      rfl
    have hcard1 : ((L1a ∪ L1b ∪ L1c).filter (fun l ↦ x ∈ l)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro l₁ hl₁ l₂ hl₂
      obtain ⟨hl₁u, hxl₁⟩ := Finset.mem_filter.mp hl₁
      obtain ⟨hl₂u, hxl₂⟩ := Finset.mem_filter.mp hl₂
      simp only [Finset.mem_union] at hl₁u hl₂u
      rcases hl₁u with (hl₁a | hl₁b) | hl₁c
      · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hl₁a
        have h1 := mem_line1a_coords hxl₁
        rcases hl₂u with (hl₂a | hl₂b) | hl₂c
        · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂a
          have h2 := mem_line1a_coords hxl₂
          rw [h1.2.1.symm.trans h2.2.1]
        · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂b
          have h2 := mem_line1b_coords hxl₂
          have hcc : c₁ = c₂ + x 1 := h1.2.1.symm.trans h2.2.1
          have hquad : x 1 ^ 2 + x 1 = r := by
            have h3 : x 1 * c₁ = r + x 1 * (c₂ - 1) := h1.2.2.symm.trans h2.2.2
            rw [hcc] at h3
            calc x 1 ^ 2 + x 1 = x 1 * (c₂ + x 1) - x 1 * (c₂ - 1) := by ring
              _ = (r + x 1 * (c₂ - 1)) - x 1 * (c₂ - 1) := by rw [h3]
              _ = r := by ring
          exact absurd hquad (hr (x 1))
        · obtain ⟨⟨b₂, c₂⟩, hbc₂, rfl⟩ := Finset.mem_image.mp hl₂c
          have hb1 : b₂ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_product.mp hbc₂).1).1
          exact absurd (h1.1.symm.trans (mem_line1c_coords hxl₂).1).symm hb1
      · obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hl₁b
        have h1 := mem_line1b_coords hxl₁
        rcases hl₂u with (hl₂a | hl₂b) | hl₂c
        · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂a
          have h2 := mem_line1a_coords hxl₂
          have hcc : c₂ = c₁ + x 1 := h2.2.1.symm.trans h1.2.1
          have hquad : x 1 ^ 2 + x 1 = r := by
            have h3 : x 1 * c₂ = r + x 1 * (c₁ - 1) := h2.2.2.symm.trans h1.2.2
            rw [hcc] at h3
            calc x 1 ^ 2 + x 1 = x 1 * (c₁ + x 1) - x 1 * (c₁ - 1) := by ring
              _ = (r + x 1 * (c₁ - 1)) - x 1 * (c₁ - 1) := by rw [h3]
              _ = r := by ring
          exact absurd hquad (hr (x 1))
        · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂b
          have h2 := mem_line1b_coords hxl₂
          have hc : c₁ = c₂ := add_right_cancel (h1.2.1.symm.trans h2.2.1)
          rw [hc]
        · obtain ⟨⟨b₂, c₂⟩, hbc₂, rfl⟩ := Finset.mem_image.mp hl₂c
          have hb1 : b₂ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_product.mp hbc₂).1).1
          exact absurd (h1.1.symm.trans (mem_line1c_coords hxl₂).1).symm hb1
      · obtain ⟨⟨b₁, c₁⟩, hbc₁, rfl⟩ := Finset.mem_image.mp hl₁c
        have hb1 : b₁ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_product.mp hbc₁).1).1
        have h1 := mem_line1c_coords hxl₁
        rcases hl₂u with (hl₂a | hl₂b) | hl₂c
        · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂a
          exact absurd ((mem_line1a_coords hxl₂).1.symm.trans h1.1).symm hb1
        · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hl₂b
          exact absurd ((mem_line1b_coords hxl₂).1.symm.trans h1.1).symm hb1
        · obtain ⟨⟨b₂, c₂⟩, _, rfl⟩ := Finset.mem_image.mp hl₂c
          have h2 := mem_line1c_coords hxl₂
          have hb : b₁ = b₂ := h1.1.symm.trans h2.1
          subst hb
          have hc : c₁ = c₂ := add_right_cancel (h1.2.1.symm.trans h2.2.1)
          subst hc
          rfl
    have hS_card : S.card ≤ 2 := by
      calc S.card ≤ (L0.filter (fun l ↦ x ∈ l) ∪
            (L1a ∪ L1b ∪ L1c).filter (fun l ↦ x ∈ l)).card := Finset.card_le_card hS_sub
        _ ≤ (L0.filter (fun l ↦ x ∈ l)).card +
              ((L1a ∪ L1b ∪ L1c).filter (fun l ↦ x ∈ l)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add hcard0 hcard1
        _ = 2 := rfl
    obtain ⟨P, hP, hPcov⟩ := exists_isFlatOfDim_two_of_card_le_two (by norm_num : 2 ≤ 4) x S
      (fun l hl ↦ ⟨hL_dim l (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩) hS_card
    exact ⟨P, hP, fun l hlL hxl ↦ hPcov l (Finset.mem_filter.mpr ⟨hlL, hxl⟩)⟩

/-- For every finite field $\mathbb{F}_q$ with $q > 3$, there exists a proper plany Kakeya subset
$K \subsetneq \mathbb{F}_q^4$. -/
theorem exists_planyKakeya_four_proper {F : Type*} [Field F] [Fintype F]
    (hF : 3 < Fintype.card F) :
    ∃ K : Finset (Fin 4 → F), IsPlanyKakeya (K : Set (Fin 4 → F)) ∧ K ≠ Finset.univ := by
  classical
  obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one (by omega : 2 < Fintype.card F)
  obtain ⟨v, hv0, hvu⟩ := exists_ne_zero_ne_self hF u
  obtain ⟨r, hr⟩ := exists_not_sq_add_self (F := F)
  let L0 : Finset (AffineSubspace F (Fin 4 → F)) :=
    Finset.univ.image fun p : F × F × F ↦ line0 p.1 p.2.1 p.2.2
  let L1a : Finset (AffineSubspace F (Fin 4 → F)) := (Finset.univ : Finset F).image line1a
  let L1b : Finset (AffineSubspace F (Fin 4 → F)) := (Finset.univ : Finset F).image (line1b r)
  let L1c : Finset (AffineSubspace F (Fin 4 → F)) :=
    ((((Finset.univ : Finset F).erase 0).erase 1) ×ˢ (Finset.univ : Finset F)).image
      fun p ↦ line1c p.1 p.2
  let L2 : Finset (AffineSubspace F (Fin 4 → F)) := (Finset.univ : Finset F).image (line2 u)
  let L : Finset (AffineSubspace F (Fin 4 → F)) := L0 ∪ L1a ∪ L1b ∪ L1c ∪ L2 ∪ {line3 F}
  have hL_dim : ∀ l ∈ L, l.IsFlatOfDim 1 := by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_singleton, L] at hl
    rcases hl with ((((hl0 | hl1a) | hl1b) | hl1c) | hl2) | rfl
    · obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl0
      exact isFlatOfDim_one_mk'_of_entry 0 (one_ne_zero (α := F))
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1a
      exact isFlatOfDim_one_mk'_of_entry 1 (one_ne_zero (α := F))
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1b
      exact isFlatOfDim_one_mk'_of_entry 1 (one_ne_zero (α := F))
    · obtain ⟨⟨b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl1c
      exact isFlatOfDim_one_mk'_of_entry 1 (one_ne_zero (α := F))
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl2
      exact isFlatOfDim_one_mk'_of_entry 2 (one_ne_zero (α := F))
    · exact isFlatOfDim_one_mk'_of_entry 3 (one_ne_zero (α := F))
  refine ⟨lineUnion L, ?_, ?_⟩
  · rw [isPlanyKakeya_def]
    refine ⟨L, hL_dim, plany_four_lines_cover_directions u r,
      plany_four_lines_isPlany hu0 hr, ?_⟩
    ext x
    simp
  · intro heq
    have hx_mem : (![0, v, 0, 0] : Fin 4 → F) ∈ lineUnion L := by
      rw [heq]
      exact Finset.mem_univ _
    obtain ⟨l, hlL, hxl⟩ := mem_lineUnion.mp hx_mem
    simp only [Finset.mem_union, Finset.mem_singleton, L] at hlL
    rcases hlL with ((((hl0 | hl1a) | hl1b) | hl1c) | hl2) | rfl
    · obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp hl0
      have hco := mem_line0_coords hxl
      have h0 : (![0, v, 0, 0] : Fin 4 → F) 0 = 0 := rfl
      have h1 : (![0, v, 0, 0] : Fin 4 → F) 1 = v := rfl
      rw [h0, zero_mul] at hco
      exact hv0 (h1 ▸ hco.1)
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1a
      exact zero_ne_one (mem_line1a_coords hxl).1
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl1b
      exact zero_ne_one (mem_line1b_coords hxl).1
    · obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hl1c
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_product.mp hbc).1).2).1
      exact hb0 (mem_line1c_coords hxl).1.symm
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl2
      exact hvu (mem_line2_coords hxl).2.1
    · exact hv0 (mem_line3_coords hxl).2.1

end PlanyFourWitness

section JointAndSharpnessWitnesses

private lemma planebrush_joint_witness_of_gt_600 {F : Type} [Field F] [Fintype F]
    (h600 : 600 < Fintype.card F) :
    ∃ (K : Finset (Fin 4 → F))
      (L : Finset (AffineSubspace F (Fin 4 → F))),
      K ≠ Finset.univ ∧
      IsPlanyKakeya (K : Set (Fin 4 → F)) ∧
      IsPlanyLines L ∧
      (∀ l ∈ L, l.IsFlatOfDim 1) ∧
      (∀ P : AffineSubspace F (Fin 4 → F), P.IsFlatOfDim 2 →
        ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ P}).ncard ≤
          2 * Fintype.card F) ∧
      (∀ V : AffineSubspace F (Fin 4 → F), V.IsFlatOfDim 3 →
        ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ V}).ncard ≤
          3 * Fintype.card F ^ 2) ∧
      L.card ≤ 4 * Fintype.card F ^ 3 ∧
      (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
        ((lineUnion L).card : ℝ) ∧
      ∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ ((10 : ℝ) / 3) ≤ (K.card : ℝ) := by
  have h3 : 3 < Fintype.card F := by omega
  obtain ⟨K, hK, hKne⟩ := exists_planyKakeya_four_proper (F := F) h3
  obtain ⟨L, hplany, hlines, huniq, hLcard, _⟩ := exists_plany_kakeya_lines_of_isPlanyKakeya hK
  rw [natCard_projectivization_four] at hLcard
  have hL_le : L.card ≤ 4 * Fintype.card F ^ 3 := by nlinarith
  have hplane : ∀ P : AffineSubspace F (Fin 4 → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ P}).ncard ≤
        2 * Fintype.card F := fun _ hP ↦
    ncard_le_two_flat_of_distinct_directions L hlines huniq hP
  have hthree : ∀ V : AffineSubspace F (Fin 4 → F), V.IsFlatOfDim 3 →
      ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ V}).ncard ≤
        3 * Fintype.card F ^ 2 := fun _ hV ↦
    ncard_le_three_flat_of_distinct_directions L hlines huniq hV
  obtain ⟨C, hCpos, hCbound⟩ := planebrush_plany_kakeya_four_bound
  exact ⟨K, L, hKne, hK, hplany, hlines, hplane, hthree, hL_le,
    planebrush_lines_bound_explicit h600 L hplany hlines hplane hthree hL_le,
    ⟨C, hCpos, hCbound h600 K hK⟩⟩

/-- Concrete intended-domain joint witness over $\mathbb{F}_{601}$ for the planebrush theorem:
exhibits a field of prime order $601 > 600$, a proper plany Kakeya set
$K \subsetneq \mathbb{F}_{601}^4$, and a plany line collection $\mathcal{L}$ jointly satisfying
all hypotheses of `planebrush_lines_bound_explicit` and `planebrush_plany_kakeya_four_bound`. -/
theorem prime601_planebrush_joint_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 601 ∧
      ∃ (K : Finset (Fin 4 → F))
        (L : Finset (AffineSubspace F (Fin 4 → F))),
        K ≠ Finset.univ ∧
        IsPlanyKakeya (K : Set (Fin 4 → F)) ∧
        IsPlanyLines L ∧
        (∀ l ∈ L, l.IsFlatOfDim 1) ∧
        (∀ P : AffineSubspace F (Fin 4 → F), P.IsFlatOfDim 2 →
          ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ P}).ncard ≤
            2 * Fintype.card F) ∧
        (∀ V : AffineSubspace F (Fin 4 → F), V.IsFlatOfDim 3 →
          ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ V}).ncard ≤
            3 * Fintype.card F ^ 2) ∧
        L.card ≤ 4 * Fintype.card F ^ 3 ∧
        (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
          ((lineUnion L).card : ℝ) ∧
        ∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ ((10 : ℝ) / 3) ≤ (K.card : ℝ) := by
  let _ : Fact (Nat.Prime 601) := ⟨prime_601⟩
  have hcard : Fintype.card (ZMod 601) = 601 := ZMod.card 601
  have h600 : 600 < Fintype.card (ZMod 601) := by omega
  exact ⟨ZMod 601, ZMod.instField 601, ZMod.fintype 601, hcard,
    planebrush_joint_witness_of_gt_600 h600⟩

private lemma hairbrush_and_dvir_witness_of_gt_600 {F : Type} [Field F] [Fintype F]
    (h600 : 600 < Fintype.card F) :
    ∃ K : Finset (Fin 3 → F),
      IsKakeyaSet (K : Set (Fin 3 → F)) ∧
      (∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ ((5 : ℝ) / 2) ≤ (K.card : ℝ)) ∧
      (∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ 2 ≤ (K.card : ℝ)) ∧
      (∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ 3 ≤ (K.card : ℝ)) := by
  have hK : IsKakeyaSet ((Finset.univ : Finset (Fin 3 → F)) : Set (Fin 3 → F)) := by
    rw [Finset.coe_univ, isKakeyaSet_iff_exists_mk']
    intro θ
    exact ⟨0, Set.subset_univ _⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := hairbrush_kakeya_three_bound
  obtain ⟨C₂, hC₂, hb₂⟩ := cordoba_kakeya_bound (n := 3) (by norm_num)
  obtain ⟨C₃, hC₃, hb₃⟩ := dvir_finiteField_kakeya (n := 3) (by norm_num)
  have hdvir : C₃ * (Fintype.card F : ℝ) ^ 3 ≤ ((Finset.univ : Finset (Fin 3 → F)).card : ℝ) := by
    simpa using hb₃ (Finset.univ : Finset (Fin 3 → F)) hK
  exact ⟨Finset.univ, hK, ⟨C₁, hC₁, hb₁ h600 _ hK⟩, ⟨C₂, hC₂, hb₂ h600 _ hK⟩,
    ⟨C₃, hC₃, hdvir⟩⟩

/-- Joint intended-domain witness over $\mathbb{F}_{601}^3$ verifying `IsKakeyaSet` alongside
`hairbrush_kakeya_three_bound`, `cordoba_kakeya_bound`, and `dvir_finiteField_kakeya`. -/
theorem prime601_hairbrush_and_dvir_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 601 ∧
      ∃ K : Finset (Fin 3 → F),
        IsKakeyaSet (K : Set (Fin 3 → F)) ∧
        (∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ ((5 : ℝ) / 2) ≤ (K.card : ℝ)) ∧
        (∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ 2 ≤ (K.card : ℝ)) ∧
        (∃ C > (0 : ℝ), C * (Fintype.card F : ℝ) ^ 3 ≤ (K.card : ℝ)) := by
  let _ : Fact (Nat.Prime 601) := ⟨prime_601⟩
  have hcard : Fintype.card (ZMod 601) = 601 := ZMod.card 601
  have h600 : 600 < Fintype.card (ZMod 601) := by omega
  exact ⟨ZMod 601, ZMod.instField 601, ZMod.fintype 601, hcard,
    hairbrush_and_dvir_witness_of_gt_600 h600⟩

/-- Sharpness of `cordoba_union_card_ge`: two coordinate lines in $\mathbb{F}_q^2$ achieve exact
equality $\left|A_0 \cup A_1\right| = \sum_{i=0}^1 |A_i| - \frac{2(2-1)}{2}$. -/
theorem cordoba_union_card_ge_two_lines_sharp {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    let A : Fin 2 → Finset (Fin 2 → F) := fun i ↦ match i with
      | 0 => flatPoints (mk' (0 : Fin 2 → F) (F ∙ ![1, 0]))
      | 1 => flatPoints (mk' (0 : Fin 2 → F) (F ∙ ![0, 1]))
    (∀ i j : Fin 2, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
      ((Finset.univ.biUnion A).card : ℝ) =
        (∑ i : Fin 2, ((A i).card : ℝ)) - (2 : ℝ) * ((2 : ℝ) - 1) / 2 := by
  classical
  intro A
  let l₀ : AffineSubspace F (Fin 2 → F) := mk' (0 : Fin 2 → F) (F ∙ ![1, 0])
  let l₁ : AffineSubspace F (Fin 2 → F) := mk' (0 : Fin 2 → F) (F ∙ ![0, 1])
  have hl₀ : l₀.IsFlatOfDim 1 := by
    have hv : (![1, 0] : Fin 2 → F) ≠ 0 :=
      fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)
    exact (isFlatOfDim_mk' _ _ 1).mpr (finrank_span_singleton hv)
  have hl₁ : l₁.IsFlatOfDim 1 := by
    have hv : (![0, 1] : Fin 2 → F) ≠ 0 :=
      fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 1)
    exact (isFlatOfDim_mk' _ _ 1).mpr (finrank_span_singleton hv)
  have hne : l₀ ≠ l₁ := by
    intro heq
    have hdir : l₀.direction = l₁.direction := congrArg AffineSubspace.direction heq
    have hm : (![1, 0] : Fin 2 → F) ∈ l₁.direction := by
      rw [← hdir, direction_mk']
      exact Submodule.mem_span_singleton_self _
    rw [direction_mk', Submodule.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    have h0 : c * 0 = (1 : F) := by simpa using congrFun hc 0
    simp at h0
  have hinter : ∀ i j : Fin 2, i ≠ j → (A i ∩ A j).card ≤ 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact card_flatPoints_inter_le_one hl₀ hl₁ hne
    · rw [Finset.inter_comm]
      exact card_flatPoints_inter_le_one hl₀ hl₁ hne
    · exact absurd rfl hij
  have hinter_eq : A 0 ∩ A 1 = {0} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, A, mem_flatPoints]
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx0
      obtain ⟨s, hs⟩ := mem_mk'_span_iff.mp hx1
      have h1 : x 1 = 0 := by simpa using congrFun ht 1
      have h0' : x 0 = 0 := by simpa using congrFun hs 0
      ext k
      fin_cases k <;> simp [h0', h1]
    · rintro rfl
      exact ⟨self_mem_mk' _ _, self_mem_mk' _ _⟩
  have hunion_eq : Finset.univ.biUnion A = A 0 ∪ A 1 := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
      by rintro (hx | hx) <;> [exact ⟨0, hx⟩; exact ⟨1, hx⟩]⟩
  have hadd : (A 0 ∪ A 1).card + (A 0 ∩ A 1).card = (A 0).card + (A 1).card :=
    Finset.card_union_add_card_inter (A 0) (A 1)
  rw [hinter_eq, Finset.card_singleton] at hadd
  have haddR : ((A 0 ∪ A 1).card : ℝ) + 1 = ((A 0).card : ℝ) + ((A 1).card : ℝ) := by
    exact_mod_cast hadd
  refine ⟨hinter, ?_⟩
  rw [hunion_eq, Fin.sum_univ_two]
  linarith

/-- Negative witness showing `IsPlanyLines` is non-trivial: three coordinate axes passing through
the origin in $\mathbb{F}_q^3$ do not form a plany line family. -/
theorem not_isPlanyLines_three_axes {F : Type*} [Field F] :
    let L : Finset (AffineSubspace F (Fin 3 → F)) := by
      classical
      exact {mk' (0 : Fin 3 → F) (F ∙ Pi.single 0 1),
        mk' (0 : Fin 3 → F) (F ∙ Pi.single 1 1),
        mk' (0 : Fin 3 → F) (F ∙ Pi.single 2 1)}
    ¬ IsPlanyLines L := by
  classical
  intro L hplany
  rw [isPlanyLines_iff] at hplany
  let l₀ : AffineSubspace F (Fin 3 → F) := mk' (0 : Fin 3 → F) (F ∙ Pi.single 0 1)
  let l₁ : AffineSubspace F (Fin 3 → F) := mk' (0 : Fin 3 → F) (F ∙ Pi.single 1 1)
  let l₂ : AffineSubspace F (Fin 3 → F) := mk' (0 : Fin 3 → F) (F ∙ Pi.single 2 1)
  have hl₀L : l₀ ∈ L := by simp [L, l₀]
  have h0l₀ : (0 : Fin 3 → F) ∈ l₀ := self_mem_mk' _ _
  obtain ⟨P, hP, hcov⟩ := hplany 0 ⟨l₀, hl₀L, h0l₀⟩
  have hl₀P : l₀ ≤ P := hcov l₀ hl₀L h0l₀
  have hl₁P : l₁ ≤ P := hcov l₁ (by simp [L, l₁]) (self_mem_mk' _ _)
  have hl₂P : l₂ ≤ P := hcov l₂ (by simp [L, l₂]) (self_mem_mk' _ _)
  have hsingle_mem : ∀ i : Fin 3, Pi.single i (1 : F) ∈ P.direction := fun i ↦ by
    fin_cases i
    · exact (mk'_span_le_iff.mp hl₀P).2
    · exact (mk'_span_le_iff.mp hl₁P).2
    · exact (mk'_span_le_iff.mp hl₂P).2
  have htop : P.direction = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • Pi.single 0 (1 : F) + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    rw [hx]
    exact P.direction.add_mem
      (P.direction.add_mem (P.direction.smul_mem _ (hsingle_mem 0))
        (P.direction.smul_mem _ (hsingle_mem 1)))
      (P.direction.smul_mem _ (hsingle_mem 2))
  have hfin := hP.finrank_direction
  rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
  omega

end JointAndSharpnessWitnesses

section FiveDimCounterexample

private noncomputable def fiveDimLine {F : Type*} [Field F] (a b c d : F) :
    AffineSubspace F (Fin 5 → F) :=
  mk' ![0, 0, a, b, c] (F ∙ ![1, a, b, c, d])

private lemma mem_fiveDimLine_coords {F : Type*} [Field F] {a b c d : F} {x : Fin 5 → F}
    (hx : x ∈ fiveDimLine a b c d) :
    x 1 = x 0 * a ∧ x 2 = a + x 0 * b ∧ x 3 = b + x 0 * c ∧ x 4 = c + x 0 * d := by
  obtain ⟨t, ht⟩ := mem_mk'_span_iff.mp hx
  have h0 : x 0 = t := by simpa using congrFun ht 0
  have h1 : x 1 = t * a := by simpa using congrFun ht 1
  have h2 : x 2 = a + t * b := by simpa using congrFun ht 2
  have h3 : x 3 = b + t * c := by simpa using congrFun ht 3
  have h4 : x 4 = c + t * d := by simpa using congrFun ht 4
  subst h0
  exact ⟨h1, h2, h3, h4⟩

/-- Five-dimensional counterexample to the unrestricted distinct-directions hypothesis for the
planebrush bound: for any finite field $\mathbb{F}_q$ with $q > 4$ (in particular $q > 600$),
there exists a plany collection $\mathcal{L}$ of $q^4 > 4q^3$ lines in $\mathbb{F}_q^5$ with
pairwise distinct directions (satisfying both the $2$-plane $\le 2q$ and $3$-plane $\le 3q^2$
bounds). -/
theorem exists_plany_five_dim_distinct_directions_gt {F : Type*} [Field F] [Fintype F]
    (hq : 4 < Fintype.card F) :
    ∃ L : Finset (AffineSubspace F (Fin 5 → F)),
      IsPlanyLines L ∧
      (∀ l ∈ L, l.IsFlatOfDim 1) ∧
      (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂) ∧
      (∀ P : AffineSubspace F (Fin 5 → F), P.IsFlatOfDim 2 →
        ({l ∈ (L : Set (AffineSubspace F (Fin 5 → F))) | l ≤ P}).ncard ≤ 2 * Fintype.card F) ∧
      (∀ V : AffineSubspace F (Fin 5 → F), V.IsFlatOfDim 3 →
        ({l ∈ (L : Set (AffineSubspace F (Fin 5 → F))) | l ≤ V}).ncard ≤
          3 * Fintype.card F ^ 2) ∧
      4 * Fintype.card F ^ 3 < L.card := by
  classical
  let f : F × F × F × F → AffineSubspace F (Fin 5 → F) :=
    fun p ↦ fiveDimLine p.1 p.2.1 p.2.2.1 p.2.2.2
  let L : Finset (AffineSubspace F (Fin 5 → F)) := Finset.univ.image f
  have hdir_inj : ∀ p₁ p₂ : F × F × F × F,
      (f p₁).direction = (f p₂).direction → p₁ = p₂ := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ hdir
    have hm : (![1, a₁, b₁, c₁, d₁] : Fin 5 → F) ∈ (f (a₂, b₂, c₂, d₂)).direction := by
      rw [← hdir]
      dsimp only [f]
      rw [fiveDimLine, direction_mk']
      exact Submodule.mem_span_singleton_self _
    dsimp only [f] at hm
    rw [fiveDimLine, direction_mk', Submodule.mem_span_singleton] at hm
    obtain ⟨k, hk⟩ := hm
    have hk0 : k = 1 := by simpa using congrFun hk 0
    subst hk0
    have ha : a₂ = a₁ := by simpa using congrFun hk 1
    have hb : b₂ = b₁ := by simpa using congrFun hk 2
    have hc : c₂ = c₁ := by simpa using congrFun hk 3
    have hd : d₂ = d₁ := by simpa using congrFun hk 4
    subst ha hb hc hd
    rfl
  have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦
    hdir_inj p₁ p₂ (congrArg AffineSubspace.direction heq)
  have hlines : ∀ l ∈ L, l.IsFlatOfDim 1 := by
    intro l hl
    obtain ⟨⟨a, b, c, d⟩, _, rfl⟩ := Finset.mem_image.mp hl
    have hv : (![1, a, b, c, d] : Fin 5 → F) ≠ 0 :=
      fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)
    exact (isFlatOfDim_mk' _ _ 1).mpr (finrank_span_singleton hv)
  have huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂ := by
    intro l₁ hl₁ l₂ hl₂ hdir
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hl₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hl₂
    rw [hdir_inj p₁ p₂ hdir]
  have hplany : IsPlanyLines L := by
    rw [isPlanyLines_iff]
    intro x _
    by_cases hx0 : x 0 = 0
    · let v₁ : Fin 5 → F := ![1, x 2, x 3, x 4, 0]
      let v₂ : Fin 5 → F := ![0, 0, 0, 0, 1]
      have hv₂_not : v₂ ∉ F ∙ v₁ := by
        intro hmem
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
        have hk0 : k = 0 := by simpa [v₁, v₂] using congrFun hk 0
        have hk4 : (0 : F) = 1 := by simpa [v₁, v₂, hk0] using congrFun hk 4
        exact one_ne_zero hk4.symm
      have hv₁_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (α := F) (by simpa [v₁] using congrFun h 0)
      have hW_dim : Module.finrank F ↥((F ∙ v₁) ⊔ (F ∙ v₂)) = 2 := by
        rw [Submodule.finrank_sup_span_singleton hv₂_not, finrank_span_singleton hv₁_ne]
      let P : AffineSubspace F (Fin 5 → F) :=
        mk' ![0, 0, x 2, x 3, x 4] ((F ∙ v₁) ⊔ (F ∙ v₂))
      refine ⟨P, (isFlatOfDim_mk' ![0, 0, x 2, x 3, x 4] _ 2).mpr hW_dim, fun l hl hxl ↦ ?_⟩
      obtain ⟨⟨a, b, c, d⟩, _, rfl⟩ := Finset.mem_image.mp hl
      have hco := mem_fiveDimLine_coords hxl
      simp only [hx0, zero_mul, add_zero] at hco
      have ha : a = x 2 := hco.2.1.symm
      have hb : b = x 3 := hco.2.2.1.symm
      have hc : c = x 4 := hco.2.2.2.symm
      dsimp only [f]
      rw [fiveDimLine, mk'_span_le_iff, ha, hb, hc]
      refine ⟨self_mem_mk' _ _, ?_⟩
      have hdec : ![1, x 2, x 3, x 4, d] = v₁ + d • v₂ := by
        ext i
        fin_cases i <;> simp [v₁, v₂]
      rw [hdec]
      dsimp only [P]
      rw [direction_mk']
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₁))
        (Submodule.mem_sup_right
          (Submodule.smul_mem _ d (Submodule.mem_span_singleton_self v₂)))
    · let S := L.filter (fun l ↦ x ∈ l)
      have hS_card : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro l₁ hl₁ l₂ hl₂
        obtain ⟨hl₁L, hxl₁⟩ := Finset.mem_filter.mp hl₁
        obtain ⟨hl₂L, hxl₂⟩ := Finset.mem_filter.mp hl₂
        obtain ⟨⟨a₁, b₁, c₁, d₁⟩, _, rfl⟩ := Finset.mem_image.mp hl₁L
        obtain ⟨⟨a₂, b₂, c₂, d₂⟩, _, rfl⟩ := Finset.mem_image.mp hl₂L
        have hc₁ := mem_fiveDimLine_coords hxl₁
        have hc₂ := mem_fiveDimLine_coords hxl₂
        have ha : a₁ = a₂ := mul_left_cancel₀ hx0 (hc₁.1.symm.trans hc₂.1)
        subst ha
        have hb : b₁ = b₂ := mul_left_cancel₀ hx0 (add_left_cancel (hc₁.2.1.symm.trans hc₂.2.1))
        subst hb
        have hc : c₁ = c₂ := mul_left_cancel₀ hx0 (add_left_cancel (hc₁.2.2.1.symm.trans hc₂.2.2.1))
        subst hc
        have hd : d₁ = d₂ := mul_left_cancel₀ hx0 (add_left_cancel (hc₁.2.2.2.symm.trans hc₂.2.2.2))
        subst hd
        rfl
      obtain ⟨P, hP, hcov⟩ := exists_isFlatOfDim_two_of_card_le_two (by norm_num : 2 ≤ 5) x S
        (fun l hl ↦ ⟨hlines l (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩)
        (hS_card.trans (by norm_num))
      exact ⟨P, hP, fun l hl hxl ↦ hcov l (Finset.mem_filter.mpr ⟨hl, hxl⟩)⟩
  have hL_card : L.card = Fintype.card F ^ 4 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod]
    ring
  have hL_gt : 4 * Fintype.card F ^ 3 < L.card := by
    rw [hL_card]
    have hq_pos : 0 < Fintype.card F ^ 3 := by positivity
    calc 4 * Fintype.card F ^ 3 < Fintype.card F * Fintype.card F ^ 3 :=
          Nat.mul_lt_mul_of_pos_right hq hq_pos
      _ = Fintype.card F ^ 4 := by ring
  exact ⟨L, hplany, hlines, huniq,
    fun _ hP ↦ ncard_le_two_flat_of_distinct_directions L hlines huniq hP,
    fun _ hV ↦ ncard_le_three_flat_of_distinct_directions L hlines huniq hV, hL_gt⟩

/-- Specialization of `exists_plany_five_dim_distinct_directions_gt` to $\mathbb{F}_{601}^5$. -/
theorem prime601_plany_five_dim_distinct_directions_gt :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 601 ∧
      ∃ L : Finset (AffineSubspace F (Fin 5 → F)),
        IsPlanyLines L ∧
        (∀ l ∈ L, l.IsFlatOfDim 1) ∧
        (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂) ∧
        4 * Fintype.card F ^ 3 < L.card := by
  let _ : Fact (Nat.Prime 601) := ⟨prime_601⟩
  have hcard : Fintype.card (ZMod 601) = 601 := ZMod.card 601
  obtain ⟨L, hplany, hlines, huniq, -, -, hgt⟩ :=
    exists_plany_five_dim_distinct_directions_gt (F := ZMod 601) (by omega)
  exact ⟨ZMod 601, ZMod.instField 601, ZMod.fintype 601, hcard, L, hplany, hlines, huniq, hgt⟩

end FiveDimCounterexample

end Papers.arxiv_2507_09605
