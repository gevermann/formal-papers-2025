module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vincent Schinina, "On the Sumset of Sets of Size k", arXiv:2505.07679 (v2),
https://arxiv.org/abs/2505.07679v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_07679/README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_07679.OrderedGroupSumsets

import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel

/-!
# A Missing Interval from Sumset Sizes in Torsion-Free Abelian Groups

This module formalizes Levi's orderability theorem (Theorem 2.10) via a self-contained Zorn's lemma
proof and all of Section 3 (Theorems 3.3–3.7 and Corollary 3.8) of Vincent Schinina, *On the Sumset
of Sets of Size `k`* (`arXiv:2505.07679v2`), showing that for every torsion-free additive abelian
group `G` and every `k ≥ 4`, the integer interval `[h * k - h + 2, h * k - 1]` is disjoint from the
`h`-fold sumset-size set `ℛ_G(h, k)`, while both surrounding values `h * k - h + 1` and `h * k` are
attained whenever `G` is nontrivial.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2505_07679`:

- Orderability of torsion-free additive abelian groups:
  - `Papers.arxiv_2505_07679.exists_linearOrder_of_isAddTorsionFree`
- Nontrivial elements in `h`-fold sumsets of ordered configurations and inductive dichotomy:
  - `Papers.arxiv_2505_07679.sub_one_le_card_nontrivialSumset_of_forall_ne_nsmul`
  - `Papers.arxiv_2505_07679.sub_one_le_card_nontrivialSumset_of_eq_nsmul`
  - `Papers.arxiv_2505_07679.isArithProg_or_sub_one_le_card_nontrivialSumset`
- Missing sumset-size interval in torsion-free additive abelian groups:
  - `Papers.arxiv_2505_07679.eq_or_mul_le_of_mem_sumsetSizes`
  - `Papers.arxiv_2505_07679.sumsetSizes_inter_Icc_eq_empty`
  - `Papers.arxiv_2505_07679.sumsetSizes_inter_int_Icc_eq_empty`
- Almost-arithmetic progressions and sharpness of the interval endpoints:
  - `Papers.arxiv_2505_07679.nsmul_almostArithProg_eq`
  - `Papers.arxiv_2505_07679.card_almostArithProg`
  - `Papers.arxiv_2505_07679.card_nsmul_almostArithProg`
  - `Papers.arxiv_2505_07679.mul_mem_sumsetSizes`
  - `Papers.arxiv_2505_07679.mul_sub_add_one_mem_sumsetSizes`
- Intended-domain non-vacuity and hypothesis-sharpness witnesses:
  - `Papers.arxiv_2505_07679.sumsetSizes_int_prod_int_three_four_witness`
  - `Papers.arxiv_2505_07679.sumsetSizes_int_prod_int_four_four_witness`
  - `Papers.arxiv_2505_07679.eleven_mem_sumsetSizes_zmod_eleven_inter_Icc`
  - `Papers.arxiv_2505_07679.four_notMem_sumsetSizes_int_two_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.07679v2`, L234–L478):
- Section 2 (`main.tex` L234–L239):
  - Theorem 2.10 (`\thlabel{torsion-free abelian implies ordered}`, L234–L239):
    `Papers.arxiv_2505_07679.exists_linearOrder_of_isAddTorsionFree`.
- Section 3 (`main.tex` L284–L478):
  - Theorem 3.3 (`\thlabel{1}`, L284–L307):
    `Papers.arxiv_2505_07679.sub_one_le_card_nontrivialSumset_of_forall_ne_nsmul`.
  - Theorem 3.4 (`\thlabel{2}`, L309–L334):
    `Papers.arxiv_2505_07679.sub_one_le_card_nontrivialSumset_of_eq_nsmul`.
  - Theorem 3.5 (`\thlabel{existence of h-1 nontrivial elements in hB}`, L336–L408):
    `Papers.arxiv_2505_07679.isArithProg_or_sub_one_le_card_nontrivialSumset`.
  - Theorem 3.6 (main missing-interval theorem, L411–L441):
    `Papers.arxiv_2505_07679.eq_or_mul_le_of_mem_sumsetSizes`,
    `Papers.arxiv_2505_07679.sumsetSizes_inter_Icc_eq_empty`,
    `Papers.arxiv_2505_07679.sumsetSizes_inter_int_Icc_eq_empty`.
  - Left-endpoint attainment remark (L443):
    `Papers.arxiv_2505_07679.mul_sub_add_one_mem_sumsetSizes`.
  - Theorem 3.7 (`\thlabel{A exists with |hA|=hk}`, L445–L471):
    `Papers.arxiv_2505_07679.nsmul_almostArithProg_eq`,
    `Papers.arxiv_2505_07679.card_almostArithProg`,
    `Papers.arxiv_2505_07679.card_nsmul_almostArithProg`.
  - Corollary 3.8 (L472–L477):
    `Papers.arxiv_2505_07679.mul_mem_sumsetSizes`.
  - Non-vacuity and sharpness witnesses:
    `Papers.arxiv_2505_07679.sumsetSizes_int_prod_int_three_four_witness`,
    `Papers.arxiv_2505_07679.sumsetSizes_int_prod_int_four_four_witness`,
    `Papers.arxiv_2505_07679.eleven_mem_sumsetSizes_zmod_eleven_inter_Icc`,
    `Papers.arxiv_2505_07679.four_notMem_sumsetSizes_int_two_two`.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2505_07679

/-! ### Section 2: Orderability of torsion-free additive abelian groups -/

private lemma nsmul_neg_eq' {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    n • (-x) = -(n • x) := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, ih, succ_nsmul]
    abel

private lemma nsmul_mem_of_cone {G : Type*} [AddCommGroup G] {P : Set G}
    (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) {x : G} (hx : x ∈ P) :
    ∀ {n : ℕ}, 0 < n → n • x ∈ P := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hx
    · rw [succ_nsmul]
      exact hadd _ (ih hk) _ hx

/-- Every torsion-free additive abelian group admits a translation-invariant linear order. -/
theorem exists_linearOrder_of_isAddTorsionFree (G : Type*) [AddCommGroup G]
    [IsAddTorsionFree G] :
    ∃ l : LinearOrder G, @IsOrderedAddMonoid G _ l.toPreorder := by
  classical
  let 𝒞 : Set (Set G) := {P | (0 : G) ∉ P ∧ ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P}
  obtain ⟨P, hP_mem, hP_max⟩ := zorn_subset 𝒞 fun c hc_sub hc_chain ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs x hx ↦ ⟨s, hs, hx⟩⟩
    · rintro ⟨Q, hQc, h0Q⟩
      exact (hc_sub hQc).1 h0Q
    · rintro x ⟨Q₁, hQ₁c, hxQ₁⟩ y ⟨Q₂, hQ₂c, hyQ₂⟩
      have hcomp : Q₁ ⊆ Q₂ ∨ Q₂ ⊆ Q₁ := by
        by_cases h12 : Q₁ = Q₂
        · subst h12; exact Or.inl fun _ h ↦ h
        · exact hc_chain hQ₁c hQ₂c h12
      rcases hcomp with h12 | h21
      · exact ⟨Q₂, hQ₂c, (hc_sub hQ₂c).2 x (h12 hxQ₁) y hyQ₂⟩
      · exact ⟨Q₁, hQ₁c, (hc_sub hQ₁c).2 x hxQ₁ y (h21 hyQ₂)⟩
  obtain ⟨h0, hadd⟩ := hP_mem
  have hneg_witness : ∀ x : G, x ≠ 0 → x ∉ P → ∃ p ∈ P, ∃ n : ℕ, 0 < n ∧ p + n • x = 0 := by
    intro x hx0 hxP
    let Q : Set G :=
      {z | (∃ p ∈ P, ∃ n : ℕ, z = p + n • x) ∨ (∃ n : ℕ, 0 < n ∧ z = n • x)}
    have hPQ : P ⊆ Q := fun p hp ↦ Or.inl ⟨p, hp, 0, by simp⟩
    have hxQ : x ∈ Q := Or.inr ⟨1, Nat.one_pos, by simp⟩
    have hQ_add : ∀ z₁ ∈ Q, ∀ z₂ ∈ Q, z₁ + z₂ ∈ Q := by
      intro z₁ hz₁ z₂ hz₂
      rcases hz₁ with ⟨p₁, hp₁, n₁, rfl⟩ | ⟨n₁, hn₁, rfl⟩
      · rcases hz₂ with ⟨p₂, hp₂, n₂, rfl⟩ | ⟨n₂, _, rfl⟩
        · refine Or.inl ⟨p₁ + p₂, hadd p₁ hp₁ p₂ hp₂, n₁ + n₂, ?_⟩
          rw [add_nsmul]; abel
        · refine Or.inl ⟨p₁, hp₁, n₁ + n₂, ?_⟩
          rw [add_nsmul]; abel
      · rcases hz₂ with ⟨p₂, hp₂, n₂, rfl⟩ | ⟨n₂, _, rfl⟩
        · refine Or.inl ⟨p₂, hp₂, n₁ + n₂, ?_⟩
          rw [add_nsmul]; abel
        · refine Or.inr ⟨n₁ + n₂, Nat.add_pos_left hn₁ n₂, ?_⟩
          rw [add_nsmul]
    have h0Q : (0 : G) ∈ Q := by
      by_contra h0notQ
      exact hxP (hP_max ⟨h0notQ, hQ_add⟩ hPQ hxQ)
    rcases h0Q with ⟨p, hp, n, hn_eq⟩ | ⟨n, hn_pos, hn_eq⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [zero_nsmul, add_zero] at hn_eq
        exact (h0 (hn_eq ▸ hp)).elim
      · exact ⟨p, hp, n, hn_pos, hn_eq.symm⟩
    · exact ((isAddTorsionFree_iff_forall_nsmul_ne_zero.mp ‹IsAddTorsionFree G›) x hx0 n hn_pos
        hn_eq.symm).elim
  have htot : ∀ x : G, x = 0 ∨ x ∈ P ∨ -x ∈ P := by
    intro x
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hxP : x ∈ P
      · exact Or.inr (Or.inl hxP)
      · by_cases hnxP : -x ∈ P
        · exact Or.inr (Or.inr hnxP)
        · exfalso
          obtain ⟨p, hp, n, hn_pos, hpx⟩ := hneg_witness x hx0 hxP
          obtain ⟨q, hq, m, hm_pos, hqx⟩ := hneg_witness (-x) (neg_ne_zero.mpr hx0) hnxP
          have hsum_mem : m • p + n • q ∈ P :=
            hadd _ (nsmul_mem_of_cone hadd hp hm_pos) _ (nsmul_mem_of_cone hadd hq hn_pos)
          have h1 : m • p + (m * n) • x = 0 := by
            have h := congrArg (m • ·) hpx
            simpa [nsmul_add, mul_nsmul'] using h
          have h2 : n • q + (n * m) • (-x) = 0 := by
            have h := congrArg (n • ·) hqx
            simpa [nsmul_add, mul_nsmul'] using h
          have hneg : (m * n) • x + (n * m) • (-x) = 0 := by
            rw [Nat.mul_comm n m, nsmul_neg_eq']
            abel
          have hsum_zero : m • p + n • q = 0 := by
            calc
              m • p + n • q = m • p + n • q + ((m * n) • x + (n * m) • (-x)) := by
                rw [hneg, add_zero]
              _ = (m • p + (m * n) • x) + (n • q + (n * m) • (-x)) := by abel
              _ = 0 := by rw [h1, h2, add_zero]
          exact h0 (hsum_zero ▸ hsum_mem)
  let leG : G → G → Prop := fun a b ↦ a = b ∨ b - a ∈ P
  have hle_refl : ∀ a : G, leG a a := fun _ ↦ Or.inl rfl
  have hle_trans : ∀ a b c : G, leG a b → leG b c → leG a c := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · refine Or.inr ?_
        have hsub : (b - a) + (c - b) = c - a := by abel
        exact hsub ▸ hadd _ hab _ hbc
  have hle_antisymm : ∀ a b : G, leG a b → leG b a → a = b := by
    intro a b hab hba
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · have hsub : (b - a) + (a - b) = 0 := by abel
        exact (h0 (hsub ▸ hadd _ hab _ hba)).elim
  have hle_total : ∀ a b : G, leG a b ∨ leG b a := by
    intro a b
    rcases htot (b - a) with h | h | h
    · exact Or.inl (Or.inl (sub_eq_zero.mp h).symm)
    · exact Or.inl (Or.inr h)
    · have hsub : -(b - a) = a - b := by abel
      exact Or.inr (Or.inr (hsub ▸ h))
  let l : LinearOrder G :=
    { le := leG
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      toDecidableLE := Classical.decRel leG }
  have hleft : ∀ a b : G, leG a b → ∀ c : G, leG (c + a) (c + b) := by
    intro a b hab c
    rcases hab with rfl | hab
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hsub : (c + b) - (c + a) = b - a := by abel
      exact hsub ▸ hab
  have hright : ∀ a b : G, leG a b → ∀ c : G, leG (a + c) (b + c) := by
    intro a b hab c
    rw [add_comm a c, add_comm b c]
    exact hleft a b hab c
  have ho : @IsOrderedAddMonoid G _ l.toPreorder := ⟨hright, hleft⟩
  exact ⟨l, ho⟩

/-! ### Section 3: Lower bounds on nontrivial sumset elements and induction -/

section NontrivialLowerBounds

open Finset

private lemma three_nsmul_mem_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {c₁ c₂ c₃ h : ℕ} (hc : c₁ + c₂ + c₃ = h) :
    c₁ • x + c₂ • y + c₃ • z ∈ h • S := by
  have hmem : c₁ • x + c₂ • y + c₃ • z ∈ (c₁ • S + c₂ • S) + c₃ • S :=
    add_mem_add (add_mem_add (nsmul_mem_nsmul hx) (nsmul_mem_nsmul hy)) (nsmul_mem_nsmul hz)
  rwa [← add_nsmul, ← add_nsmul, hc] at hmem

private lemma sub_one_le_card_of_strictMonoOn_Icc {G : Type*} [LinearOrder G] {S : Finset G}
    {h : ℕ} (hh : 2 ≤ h) {φ : ℕ → G} (hmono : StrictMonoOn φ (Set.Icc 1 (h - 1)))
    (hmem : ∀ e ∈ Finset.Icc 1 (h - 1), φ e ∈ S) :
    h - 1 ≤ #S := by
  have hsub : (Finset.Icc 1 (h - 1)).image φ ⊆ S := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact hmem e he
  have hinj : Set.InjOn φ (Finset.Icc 1 (h - 1) : Set ℕ) := by
    simpa [coe_Icc] using hmono.injOn
  calc
    h - 1 = #(Finset.Icc 1 (h - 1)) := by rw [Nat.card_Icc]; omega
    _ = #((Finset.Icc 1 (h - 1)).image φ) := (card_image_of_injOn hinj).symm
    _ ≤ #S := card_le_card hsub

section OrderedHelpers

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma eq_consecutive_comb_of_mem_trivialSumset_of_Ioo {h : ℕ} (hh : 1 ≤ h)
    {S : Finset G} {u v x : G} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hgap : ∀ z ∈ S, z ≤ u ∨ v ≤ z) (hx_gt : h • u < x) (hx_lt : x < h • v)
    (hx_triv : x ∈ trivialSumset h S) :
    ∃ i ∈ Finset.Ioo 0 h, x = (h - i) • u + i • v := by
  rcases (mem_trivialSumset_iff_consecutive hh).mp hx_triv with
    ⟨a, haS, rfl⟩ | ⟨a, haS, b, hbS, ⟨hab, hno⟩, i, hi, rfl⟩
  · rcases hgap a haS with hau | hva
    · exact ((nsmul_le_nsmul_right hau h).not_gt hx_gt).elim
    · exact ((nsmul_le_nsmul_right hva h).not_gt hx_lt).elim
  · have hi_lt : i < h := (mem_Ioo.mp hi).2
    rcases hgap b hbS with hbu | hvb
    · have hle : (h - i) • a + i • b ≤ h • u := by
        calc
          (h - i) • a + i • b ≤ (h - i) • u + i • u :=
            add_le_add (nsmul_le_nsmul_right (hab.le.trans hbu) _) (nsmul_le_nsmul_right hbu _)
          _ = h • u := by rw [← add_nsmul, Nat.sub_add_cancel hi_lt.le]
      exact (hle.not_gt hx_gt).elim
    · rcases hgap a haS with hau | hva
      · have hau_eq : a = u := by
          by_contra hne
          exact hno u hu ⟨lt_of_le_of_ne hau hne, huv.trans_le hvb⟩
        have hvb_eq : b = v := by
          by_contra hne
          exact hno v hv ⟨hau.trans_lt huv, lt_of_le_of_ne hvb (Ne.symm hne)⟩
        subst hau_eq hvb_eq
        exact ⟨i, hi, rfl⟩
      · have hge : h • v ≤ (h - i) • a + i • b := by
          calc
            h • v = (h - i) • v + i • v := by rw [← add_nsmul, Nat.sub_add_cancel hi_lt.le]
            _ ≤ (h - i) • a + i • b :=
              add_le_add (nsmul_le_nsmul_right hva _) (nsmul_le_nsmul_right (hva.trans hab.le) _)
        exact (hge.not_gt hx_lt).elim

private lemma nsmul_strictMono_right {b : G} (hb : 0 < b) : StrictMono fun n : ℕ ↦ n • b := by
  intro m n hmn
  have hpos : 0 < (n - m) • b := nsmul_pos_of_pos hb (Nat.sub_pos_of_lt hmn)
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn.le
  calc
    m • b < m • b + (n - m) • b := lt_add_of_pos_right _ hpos
    _ = n • b := by rw [← add_nsmul, hadd]

private lemma sub_one_le_card_nontrivialSumset_top3_ne_nsmul {h : ℕ} (hh : 1 ≤ h)
    {b c : G} (hb : 0 < b) (hc : 0 < c) (hcb : ∀ d : ℕ, 0 < d → c ≠ d • b)
    {S : Finset G} {u₀ : G} (hu₀ : u₀ ∈ S) (hu₁ : u₀ + b ∈ S) (hu₂ : u₀ + b + c ∈ S)
    (htop : ∀ z ∈ S, z ≤ u₀ ∨ z = u₀ + b ∨ z = u₀ + b + c) :
    h - 1 ≤ #(nontrivialSumset h S) := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simp
  · let φ : ℕ → G := fun e ↦ h • u₀ + e • b + c
    have hmono : StrictMonoOn φ (Set.Icc 1 (h - 1)) := by
      intro e₁ _ e₂ _ he₁₂
      exact add_lt_add_left (add_lt_add_right (nsmul_strictMono_right hb he₁₂) _) _
    refine sub_one_le_card_of_strictMonoOn_Icc hh2 hmono fun e he ↦ ?_
    obtain ⟨he1, heh⟩ := mem_Icc.mp he
    rw [mem_nontrivialSumset_iff]
    refine ⟨?_, fun htriv ↦ ?_⟩
    · have he_eq : e - 1 + 1 = e := by omega
      have hh_eq : h - e + e = h := by omega
      have halg : (h - e) • u₀ + (e - 1) • (u₀ + b) + 1 • (u₀ + b + c) = φ e := by
        calc
          (h - e) • u₀ + (e - 1) • (u₀ + b) + 1 • (u₀ + b + c)
              = (h - e) • u₀ + ((e - 1) • u₀ + u₀) + ((e - 1) • b + b) + c := by
            rw [nsmul_add, one_nsmul]; abel
          _ = (h - e) • u₀ + e • u₀ + e • b + c := by
            rw [← succ_nsmul, ← succ_nsmul, he_eq]
          _ = φ e := by rw [← add_nsmul, hh_eq]
      exact halg ▸ three_nsmul_mem_nsmul hu₀ hu₁ hu₂ (by omega)
    · set u₁ := u₀ + b
      set u₂ := u₀ + b + c
      rcases lt_trichotomy (φ e) (h • u₁) with hlt | heq | hgt
      · have hgt₀ : h • u₀ < φ e := by
          have hpos : 0 < e • b + c :=
            add_pos (nsmul_pos_of_pos hb (by omega)) hc
          simpa [φ, add_assoc] using lt_add_of_pos_right (h • u₀) hpos
        have hgap₀ : ∀ z ∈ S, z ≤ u₀ ∨ u₁ ≤ z := by
          intro z hz
          rcases htop z hz with hz₀ | rfl | rfl
          · exact Or.inl hz₀
          · exact Or.inr le_rfl
          · exact Or.inr (le_add_of_nonneg_right hc.le)
        obtain ⟨i, hi, hi_eq⟩ := eq_consecutive_comb_of_mem_trivialSumset_of_Ioo hh hu₀ hu₁
          (lt_add_of_pos_right u₀ hb) hgap₀ hgt₀ hlt htriv
        have hi_lt : i < h := (mem_Ioo.mp hi).2
        have hrhs : (h - i) • u₀ + i • u₁ = h • u₀ + i • b := by
          calc
            (h - i) • u₀ + i • (u₀ + b) = ((h - i) + i) • u₀ + i • b := by
              rw [nsmul_add, add_nsmul]; abel
            _ = h • u₀ + i • b := by rw [Nat.sub_add_cancel hi_lt.le]
        have hebi : e • b + c = i • b := by
          simpa [φ, add_assoc, hrhs] using hi_eq
        rcases le_or_gt i e with hie | hei
        · have hle : i • b ≤ e • b := (nsmul_strictMono_right hb).monotone hie
          exact (lt_add_of_le_of_pos hle hc).ne' hebi
        · have hsub : e + (i - e) = i := Nat.add_sub_of_le hei.le
          have hc_eq : c = (i - e) • b := by
            apply add_left_cancel (a := e • b)
            rw [hebi, ← add_nsmul, hsub]
          exact hcb (i - e) (Nat.sub_pos_of_lt hei) hc_eq
      · have hh_split : e + (h - e) = h := by omega
        have hc_eq : c = (h - e) • b := by
          apply add_left_cancel (a := h • u₀ + e • b)
          calc
            h • u₀ + e • b + c = h • (u₀ + b) := heq
            _ = h • u₀ + (e + (h - e)) • b := by rw [nsmul_add, hh_split]
            _ = h • u₀ + e • b + (h - e) • b := by rw [add_nsmul, add_assoc]
        exact hcb (h - e) (by omega) hc_eq
      · have hlt_u₁c : φ e < h • u₁ + c := by
          have heb : e • b < h • b := nsmul_strictMono_right hb (by omega)
          have h1 : h • u₀ + e • b < h • u₁ := by
            simpa [u₁, nsmul_add] using add_lt_add_right heb (h • u₀)
          exact add_lt_add_left h1 c
        have hle_u₂ : h • u₁ + c ≤ h • u₂ := by
          have hc_le : c ≤ h • c := by
            simpa using (nsmul_strictMono_right hc).monotone hh
          simpa [u₂, u₁, add_assoc, nsmul_add] using add_le_add_right hc_le (h • (u₀ + b))
        have hgap₁ : ∀ z ∈ S, z ≤ u₁ ∨ u₂ ≤ z := by
          intro z hz
          rcases htop z hz with hz₀ | rfl | rfl
          · exact Or.inl (hz₀.trans (le_add_of_nonneg_right hb.le))
          · exact Or.inl le_rfl
          · exact Or.inr le_rfl
        obtain ⟨i, hi, hi_eq⟩ := eq_consecutive_comb_of_mem_trivialSumset_of_Ioo hh hu₁ hu₂
          (lt_add_of_pos_right u₁ hc) hgap₁ hgt (hlt_u₁c.trans_le hle_u₂) htriv
        obtain ⟨hi_pos, hi_lt⟩ := mem_Ioo.mp hi
        have hrhs : (h - i) • u₁ + i • u₂ = h • u₁ + i • c := by
          calc
            (h - i) • u₁ + i • u₂ = ((h - i) + i) • u₁ + i • c := by
              simp only [u₂, u₁, nsmul_add, add_nsmul]; abel
            _ = h • u₁ + i • c := by rw [Nat.sub_add_cancel hi_lt.le]
        have hc_le_ic : c ≤ i • c := by
          simpa using (nsmul_strictMono_right hc).monotone (Nat.succ_le_of_lt hi_pos)
        have hge : h • u₁ + c ≤ φ e := by
          rw [hi_eq, hrhs]
          exact add_le_add_right hc_le_ic (h • u₁)
        exact hlt_u₁c.not_ge hge

private lemma sub_one_le_card_nontrivialSumset_top3_eq_nsmul {h : ℕ} (hh : 1 ≤ h)
    {b c : G} (hb : 0 < b) {d : ℕ} (hd : 1 < d) (hcb : c = d • b)
    {S : Finset G} {u₀ : G} (hu₀ : u₀ ∈ S) (hu₁ : u₀ + b ∈ S) (hu₂ : u₀ + b + c ∈ S)
    (htop : ∀ z ∈ S, z ≤ u₀ ∨ z = u₀ + b ∨ z = u₀ + b + c) :
    h - 1 ≤ #(nontrivialSumset h S) := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simp
  · set u₁ := u₀ + b
    set u₂ := u₀ + b + c
    let φ : ℕ → G := fun e ↦ h • u₁ + (e * d - 1) • b
    have hmono : StrictMonoOn φ (Set.Icc 1 (h - 1)) := by
      intro e₁ he₁ e₂ _ he₁₂
      have he₁_pos : 1 ≤ e₁ := he₁.1
      have hmul_lt : e₁ * d < e₂ * d := Nat.mul_lt_mul_of_pos_right he₁₂ (by omega)
      have he₁d : 1 ≤ e₁ * d := by
        calc
          1 = 1 * 1 := rfl
          _ ≤ e₁ * d := Nat.mul_le_mul he₁_pos (by omega)
      exact add_lt_add_right (nsmul_strictMono_right hb (by omega)) (h • u₁)
    refine sub_one_le_card_of_strictMonoOn_Icc hh2 hmono fun e he ↦ ?_
    obtain ⟨he1, heh⟩ := mem_Icc.mp he
    have hed2 : 2 ≤ e * d := by
      calc
        2 = 1 * 2 := rfl
        _ ≤ e * d := Nat.mul_le_mul he1 hd
    rw [mem_nontrivialSumset_iff]
    refine ⟨?_, fun htriv ↦ ?_⟩
    · have hc_sum : 1 + (h - e - 1) + e = h := by omega
      have hb_sum : (h - e - 1) + (e + e * d) = h + (e * d - 1) := by omega
      have halg : 1 • u₀ + (h - e - 1) • u₁ + e • u₂ = φ e := by
        calc
          1 • u₀ + (h - e - 1) • u₁ + e • u₂
              = (1 + (h - e - 1) + e) • u₀ + ((h - e - 1) + (e + e * d)) • b := by
            simp only [u₁, u₂, hcb, one_nsmul, nsmul_add, add_nsmul, mul_nsmul']
            abel
          _ = h • u₀ + (h + (e * d - 1)) • b := by rw [hc_sum, hb_sum]
          _ = φ e := by simp only [φ, u₁, nsmul_add, add_nsmul]; abel
      exact halg ▸ three_nsmul_mem_nsmul hu₀ hu₁ hu₂ hc_sum
    · have hc_pos : 0 < c := hcb ▸ nsmul_pos_of_pos hb (by omega)
      have hgt₁ : h • u₁ < φ e :=
        lt_add_of_pos_right (h • u₁) (nsmul_pos_of_pos hb (by omega))
      have hlt₂ : φ e < h • u₂ := by
        have hhd_lt : e * d - 1 < h * d := by
          have h1 : e * d < h * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have hnb : (e * d - 1) • b < (h * d) • b := nsmul_strictMono_right hb hhd_lt
        have hu₂_mul : h • u₂ = h • u₁ + (h * d) • b := by
          simp only [u₂, u₁, hcb, add_assoc, nsmul_add, mul_nsmul']
        rw [hu₂_mul]
        exact add_lt_add_right hnb (h • u₁)
      have hgap₁ : ∀ z ∈ S, z ≤ u₁ ∨ u₂ ≤ z := by
        intro z hz
        rcases htop z hz with hz₀ | rfl | rfl
        · exact Or.inl (hz₀.trans (le_add_of_nonneg_right hb.le))
        · exact Or.inl le_rfl
        · exact Or.inr le_rfl
      obtain ⟨i, hi, hi_eq⟩ := eq_consecutive_comb_of_mem_trivialSumset_of_Ioo hh hu₁ hu₂
        (lt_add_of_pos_right u₁ hc_pos) hgap₁ hgt₁ hlt₂ htriv
      have hi_lt : i < h := (mem_Ioo.mp hi).2
      have hrhs : (h - i) • u₁ + i • u₂ = h • u₁ + (i * d) • b := by
        calc
          (h - i) • u₁ + i • u₂ = ((h - i) + i) • u₁ + (i * d) • b := by
            simp only [u₂, u₁, hcb, nsmul_add, add_nsmul, mul_nsmul']; abel
          _ = h • u₁ + (i * d) • b := by rw [Nat.sub_add_cancel hi_lt.le]
      have hnsmul_eq : (e * d - 1) • b = (i * d) • b :=
        add_left_cancel (hi_eq.trans hrhs)
      have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
      have hnat_eq : e * d - 1 = i * d := IsAddTorsionFree.nsmul_left_injective hb.ne' hnsmul_eq
      rcases lt_or_ge i e with hie | hei
      · have hle : (i + 1) * d ≤ e * d := Nat.mul_le_mul_right d hie
        have hmul : (i + 1) * d = i * d + d := Nat.succ_mul i d
        omega
      · have hle : e * d ≤ i * d := Nat.mul_le_mul_right d hei
        omega

private lemma top3_of_insert_image_Icc {k : ℕ} (hk : 4 ≤ k) {a : ℕ → G}
    (ha_pos : ∀ i ∈ Finset.Icc 1 (k - 3), 0 < a i)
    (ha_mono : StrictMonoOn a (Set.Icc 1 (k - 3))) {b c : G} {A : Finset G}
    (hA : A = insert 0 ((Finset.Icc 1 (k - 3)).image a ∪ {a (k - 3) + b, a (k - 3) + b + c})) :
    a (k - 3) ∈ A ∧ a (k - 3) + b ∈ A ∧ a (k - 3) + b + c ∈ A ∧
      ∀ z ∈ A, z ≤ a (k - 3) ∨ z = a (k - 3) + b ∨ z = a (k - 3) + b + c := by
  have hk3 : k - 3 ∈ Finset.Icc 1 (k - 3) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hk3_pos : 0 < a (k - 3) := ha_pos (k - 3) hk3
  refine ⟨?_, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [hA]
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem a hk3))
  · rw [hA]
    exact mem_insert_of_mem (mem_union_right _ (by simp))
  · rw [hA]
    exact mem_insert_of_mem (mem_union_right _ (by simp))
  · rw [hA, mem_insert, mem_union, mem_image] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩ | hz_pair
    · exact Or.inl hk3_pos.le
    · exact Or.inl (ha_mono.monotoneOn (mem_Icc.mp hi) (mem_Icc.mp hk3) (mem_Icc.mp hi).2)
    · simp only [mem_insert, mem_singleton] at hz_pair
      exact Or.inr hz_pair

/-- In an ordered additive abelian group `G`, if `k ≥ 4`, `1 ≤ h`, `0 < a_1 < ⋯ < a_{k-3}`,
`0 < b`, `0 < c`, and `c ≠ d • b` for every positive natural number `d`, then the `h`-fold sumset
of `A = {0, a_1, ..., a_{k-3}, a_{k-3} + b, a_{k-3} + b + c}` contains at least `h - 1` nontrivial
elements. -/
theorem sub_one_le_card_nontrivialSumset_of_forall_ne_nsmul
    {h k : ℕ} (hh : 1 ≤ h) (hk : 4 ≤ k)
    {a : ℕ → G} (ha_pos : ∀ i ∈ Finset.Icc 1 (k - 3), 0 < a i)
    (ha_mono : StrictMonoOn a (Set.Icc 1 (k - 3)))
    {b c : G} (hb : 0 < b) (hc : 0 < c) (hcb : ∀ d : ℕ, 0 < d → c ≠ d • b)
    {A : Finset G}
    (hA : A = insert 0 ((Finset.Icc 1 (k - 3)).image a ∪ {a (k - 3) + b, a (k - 3) + b + c})) :
    h - 1 ≤ #(nontrivialSumset h A) := by
  obtain ⟨hu₀, hu₁, hu₂, htop⟩ := top3_of_insert_image_Icc hk ha_pos ha_mono hA
  exact sub_one_le_card_nontrivialSumset_top3_ne_nsmul hh hb hc hcb hu₀ hu₁ hu₂ htop

/-- In an ordered additive abelian group `G`, if `k ≥ 4`, `1 ≤ h`, `0 < a_1 < ⋯ < a_{k-3}`,
`0 < b`, and `c = d • b` for some natural number `d > 1`, then the `h`-fold sumset of
`A = {0, a_1, ..., a_{k-3}, a_{k-3} + b, a_{k-3} + b + c}` contains at least `h - 1` nontrivial
elements. -/
theorem sub_one_le_card_nontrivialSumset_of_eq_nsmul
    {h k : ℕ} (hh : 1 ≤ h) (hk : 4 ≤ k)
    {a : ℕ → G} (ha_pos : ∀ i ∈ Finset.Icc 1 (k - 3), 0 < a i)
    (ha_mono : StrictMonoOn a (Set.Icc 1 (k - 3)))
    {b c : G} (hb : 0 < b) {d : ℕ} (hd : 1 < d) (hcb : c = d • b)
    {A : Finset G}
    (hA : A = insert 0 ((Finset.Icc 1 (k - 3)).image a ∪ {a (k - 3) + b, a (k - 3) + b + c})) :
    h - 1 ≤ #(nontrivialSumset h A) := by
  obtain ⟨hu₀, hu₁, hu₂, htop⟩ := top3_of_insert_image_Icc hk ha_pos ha_mono hA
  exact sub_one_le_card_nontrivialSumset_top3_eq_nsmul hh hb hd hcb hu₀ hu₁ hu₂ htop

end OrderedHelpers

private lemma Icc_one_succ (j : ℕ) :
    Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

private lemma sum_Icc_one_succ {G : Type*} [AddCommGroup G] (b : ℕ → G) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 (j + 1), b i) = (∑ i ∈ Finset.Icc 1 j, b i) + b (j + 1) := by
  have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
  rw [Icc_one_succ, sum_insert hnot, add_comm]

private lemma fin_strictMono_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ i : Fin n, g i = i := by
  have hge : ∀ k : ℕ, (hk : k < n) → k ≤ (g ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr1
      have hr : r ≤ (g ⟨r, by omega⟩).1 := ih (by omega)
      have hlt : (g ⟨r, by omega⟩).1 < (g ⟨r + 1, hr1⟩).1 :=
        hg (Fin.lt_def.mpr (Nat.lt_succ_self r))
      omega
  have hle : ∀ m : ℕ, ∀ k : ℕ, (hk : k < n) → k + m = n - 1 → (g ⟨k, hk⟩).1 ≤ k := by
    intro m
    induction m with
    | zero =>
      intro k hk hkm
      have hlt := (g ⟨k, hk⟩).2
      omega
    | succ r ih =>
      intro k hk hkm
      have hk1 : k + 1 < n := by omega
      have hr : (g ⟨k + 1, hk1⟩).1 ≤ k + 1 := ih (k + 1) hk1 (by omega)
      have hlt : (g ⟨k, hk⟩).1 < (g ⟨k + 1, hk1⟩).1 :=
        hg (Fin.lt_def.mpr (Nat.lt_succ_self k))
      omega
  intro i
  exact Fin.ext (le_antisymm (hle (n - 1 - i.1) i.1 i.2 (by omega)) (hge i.1 i.2))

private lemma eq_of_strictMono_of_image_univ_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {f₁ f₂ : Fin n → α} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (him : Finset.univ.image f₁ = Finset.univ.image f₂) :
    f₁ = f₂ := by
  have hex : ∀ i : Fin n, ∃ j : Fin n, f₂ j = f₁ i := fun i ↦ by
    have hmem : f₁ i ∈ Finset.univ.image f₂ := him ▸ mem_image_of_mem f₁ (mem_univ i)
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    exact ⟨j, hj⟩
  let g : Fin n → Fin n := fun i ↦ (hex i).choose
  have hg_eq : ∀ i, f₂ (g i) = f₁ i := fun i ↦ (hex i).choose_spec
  have hg_mono : StrictMono g := fun i j hij ↦
    hf₂.lt_iff_lt.mp (by rw [hg_eq, hg_eq]; exact hf₁ hij)
  funext i
  have hi := hg_eq i
  rwa [fin_strictMono_eq_id hg_mono i, eq_comm] at hi

section OrderedInduction

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma partialSum_strictMonoOn {a : G} {b : ℕ → G} {m : ℕ}
    (hb : ∀ i ∈ Finset.Icc 1 m, 0 < b i) :
    StrictMonoOn (fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i) (Set.Icc 0 m) := by
  intro j₁ hj₁ j₂ hj₂ hlt
  have hstep : ∀ d : ℕ, 0 < d → j₁ + d ≤ m →
      a + (∑ i ∈ Finset.Icc 1 j₁, b i) < a + ∑ i ∈ Finset.Icc 1 (j₁ + d), b i := by
    intro d hd hdm
    induction d with
    | zero => omega
    | succ r ih =>
      have hr1 : j₁ + r + 1 ∈ Finset.Icc 1 m := mem_Icc.mpr ⟨by omega, hdm⟩
      have hbr : 0 < b (j₁ + r + 1) := hb _ hr1
      have hsucc : a + (∑ i ∈ Finset.Icc 1 (j₁ + r), b i) <
          a + ∑ i ∈ Finset.Icc 1 (j₁ + (r + 1)), b i := by
        rw [← Nat.add_assoc, sum_Icc_one_succ, ← add_assoc]
        exact lt_add_of_pos_right _ hbr
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · simpa using hsucc
      · exact (ih hr_pos (by omega)).trans hsucc
  have hj_eq : j₁ + (j₂ - j₁) = j₂ := Nat.add_sub_of_le hlt.le
  have hres := hstep (j₂ - j₁) (Nat.sub_pos_of_lt hlt) (by have := hj₂.2; omega)
  rwa [hj_eq] at hres

private lemma partialSum_pos {a : G} (ha : 0 < a) {b : ℕ → G} {m : ℕ}
    (hb : ∀ i ∈ Finset.Icc 1 m, 0 < b i) {j : ℕ} (hj : j ∈ Finset.Icc 0 m) :
    0 < a + ∑ i ∈ Finset.Icc 1 j, b i := by
  have hmono := partialSum_strictMonoOn (a := a) hb
  have hle : a + (∑ i ∈ Finset.Icc 1 0, b i) ≤ a + ∑ i ∈ Finset.Icc 1 j, b i :=
    hmono.monotoneOn ⟨le_rfl, Nat.zero_le m⟩ (mem_Icc.mp hj) (Nat.zero_le j)
  have h0 : (∑ i ∈ Finset.Icc 1 0, b i) = 0 := by simp
  rw [h0, add_zero] at hle
  exact ha.trans_le hle

private lemma prefix_insert_zero_nontrivialSumset_subset {m : ℕ} {f : ℕ → G}
    (hf_pos : 0 < f (m + 1)) (hf_mono : StrictMonoOn f (Set.Icc 0 (m + 1))) (h : ℕ) :
    nontrivialSumset h (insert 0 ((Finset.Icc 0 m).image f)) ⊆
      nontrivialSumset h (insert 0 ((Finset.Icc 0 (m + 1)).image f)) := by
  refine (nontrivialSumset_subset_of_forall_le ?_ ?_ h).2
  · intro z hz
    simp only [mem_insert, mem_image, mem_Icc] at hz ⊢
    rcases hz with rfl | ⟨j, ⟨_, hj⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨Nat.zero_le _, by omega⟩, rfl⟩
  · intro x hx y hy hyx
    simp only [mem_insert, mem_image, mem_Icc] at hx hy ⊢
    rcases hy with rfl | ⟨j, ⟨_, hj⟩, rfl⟩
    · exact Or.inl rfl
    · rcases lt_or_eq_of_le hj with hj_lt | rfl
      · exact Or.inr ⟨j, ⟨Nat.zero_le _, by omega⟩, rfl⟩
      · exfalso
        rcases hx with rfl | ⟨r, ⟨_, hr⟩, rfl⟩
        · exact hf_pos.not_ge hyx
        · exact (hf_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ (by omega)).not_ge hyx

private lemma isArithProg_or_sub_one_le_card_nontrivialSumset_four
    {h : ℕ} (hh : 1 ≤ h) {a : G} (ha : 0 < a)
    {b : ℕ → G} (hb : ∀ i ∈ Finset.Icc 1 2, 0 < b i) (hlast : b 2 = b 1)
    {A B : Finset G}
    (hA : A = insert 0 ((Finset.Icc 0 2).image fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i))
    (hB : B = insert 0 ((Finset.Icc 0 1).image fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i)) :
    IsArithProg 4 A ∨ h - 1 ≤ #(nontrivialSumset h B) := by
  let s : ℕ → G := fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i
  have hs0 : s 0 = a := by simp [s]
  have hs_succ : ∀ j : ℕ, s (j + 1) = s j + b (j + 1) := fun j ↦ by
    simp only [s, sum_Icc_one_succ, add_assoc]
  have hb1 : 0 < b 1 := hb 1 (by simp)
  have hB_eq : B = {0, a, a + b 1} := by
    have hIcc01 : Finset.Icc 0 1 = {0, 1} := by decide
    rw [hB, hIcc01]
    ext z
    simp
  have hu₀ : (0 : G) ∈ B := by simp [hB_eq]
  have hu₁ : (0 : G) + a ∈ B := by simp [hB_eq]
  have hu₂ : (0 : G) + a + b 1 ∈ B := by simp [hB_eq]
  have htopB : ∀ z ∈ B, z ≤ 0 ∨ z = (0 : G) + a ∨ z = (0 : G) + a + b 1 := by
    intro z hz
    rw [hB_eq] at hz
    simp only [mem_insert, mem_singleton, zero_add] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  by_cases hmult : ∃ e : ℕ, 0 < e ∧ b 1 = e • a
  · obtain ⟨e, he_pos, hb1_eq⟩ := hmult
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with rfl | he_gt1
    · left
      have hb1_a : b 1 = a := by simpa using hb1_eq
      have hb2_a : b 2 = a := hlast.trans hb1_a
      have hs1 : s 1 = 2 • a := by rw [hs_succ 0, hs0, hb1_a, two_nsmul]
      have hs2 : s 2 = 3 • a := by rw [hs_succ 1, hs1, hb2_a, ← succ_nsmul]
      have hA_range : A = (Finset.range 4).image fun i ↦ (0 : G) + i • a := by
        have hIcc02 : Finset.Icc 0 2 = {0, 1, 2} := by decide
        have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
        change A = insert 0 ((Finset.Icc 0 2).image s) at hA
        rw [hA, hIcc02, hr4]
        ext z
        simp [hs0, hs1, hs2]
      have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
      have hinj : Function.Injective fun i : ℕ ↦ (0 : G) + i • a := by
        simpa using IsAddTorsionFree.nsmul_left_injective ha.ne'
      have hcardA : #A = 4 := by
        rw [hA_range, card_image_of_injective _ hinj, card_range]
      exact isArithProg_iff.mpr ⟨hcardA, 0, a, hA_range⟩
    · exact Or.inr (sub_one_le_card_nontrivialSumset_top3_eq_nsmul hh ha he_gt1 hb1_eq
        hu₀ hu₁ hu₂ htopB)
  · push Not at hmult
    exact Or.inr (sub_one_le_card_nontrivialSumset_top3_ne_nsmul hh ha hb1 hmult
      hu₀ hu₁ hu₂ htopB)

private lemma isArithProg_succ_of_isArithProg_prefix
    {k : ℕ} (hk : 4 ≤ k) {a : G} (ha : 0 < a)
    {b : ℕ → G} (hb_k2 : ∀ i ∈ Finset.Icc 1 (k - 2), 0 < b i) (hlast : b (k - 1) = b (k - 2))
    {A B : Finset G}
    (hA : A = insert 0 ((Finset.Icc 0 (k - 1)).image fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i))
    (hB : B = insert 0 ((Finset.Icc 0 (k - 2)).image fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i))
    (hB_ap : IsArithProg k B) :
    IsArithProg (k + 1) A := by
  let s : ℕ → G := fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i
  have hs0 : s 0 = a := by simp [s]
  have hs_succ : ∀ j : ℕ, s (j + 1) = s j + b (j + 1) := fun j ↦ by
    simp only [s, sum_Icc_one_succ, add_assoc]
  change A = insert 0 ((Finset.Icc 0 (k - 1)).image s) at hA
  change B = insert 0 ((Finset.Icc 0 (k - 2)).image s) at hB
  obtain ⟨a₀, d, hd_pos, hB_range⟩ := hB_ap.exists_pos_step (by omega)
  let f₁ : Fin k → G := fun r ↦ if r.1 = 0 then 0 else s (r.1 - 1)
  let f₂ : Fin k → G := fun r ↦ a₀ + r.1 • d
  have hf₁_mono : StrictMono f₁ := by
    intro u v huv
    dsimp only [f₁]
    split_ifs with hu0 hv0
    · omega
    · exact partialSum_pos ha hb_k2 (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    · omega
    · exact partialSum_strictMonoOn hb_k2 ⟨Nat.zero_le _, by omega⟩
        ⟨Nat.zero_le _, by omega⟩ (by omega)
  have hf₂_mono : StrictMono f₂ := fun u v huv ↦
    add_lt_add_right (nsmul_strictMono_right hd_pos huv) a₀
  have him₁ : Finset.univ.image f₁ = B := by
    rw [hB]
    ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_Icc]
    constructor
    · rintro ⟨r, rfl⟩
      dsimp only [f₁]
      split_ifs with hr0
      · exact Or.inl rfl
      · exact Or.inr ⟨r.1 - 1, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [f₁]⟩
      · exact ⟨⟨j + 1, by omega⟩, by simp [f₁]⟩
  have him₂ : Finset.univ.image f₂ = B := by
    rw [hB_range]
    ext z
    simp only [mem_image, mem_univ, true_and, mem_range, f₂]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, hr⟩, fun ⟨i, hi, hr⟩ ↦ ⟨⟨i, hi⟩, hr⟩⟩
  have hf_eq : f₁ = f₂ :=
    eq_of_strictMono_of_image_univ_eq hf₁_mono hf₂_mono (him₁.trans him₂.symm)
  have ha₀_eq : a₀ = 0 := by
    have h0 := congrFun hf_eq ⟨0, by omega⟩
    simpa [f₁, f₂] using h0.symm
  have hd_eq : d = a := by
    have h1 := congrFun hf_eq ⟨1, by omega⟩
    simpa [f₁, f₂, ha₀_eq, hs0] using h1.symm
  have hs_formula : ∀ j ≤ k - 2, s j = (j + 1) • a := fun j hj ↦ by
    have hj_eq := congrFun hf_eq ⟨j + 1, by omega⟩
    simpa [f₁, f₂, ha₀_eq, hd_eq] using hj_eq
  have hbk2_eq_a : b (k - 2) = a := by
    have h1 := hs_formula (k - 3) (by omega)
    have h2 := hs_formula (k - 2) le_rfl
    have hidx : k - 3 + 1 = k - 2 := by omega
    have hidx2 : k - 2 + 1 = (k - 3 + 1) + 1 := by omega
    have hstep := hs_succ (k - 3)
    rw [hidx, h1, h2, hidx2, succ_nsmul] at hstep
    exact add_left_cancel hstep.symm
  have hbk1_eq_a : b (k - 1) = a := hlast.trans hbk2_eq_a
  have hsk1 : s (k - 1) = k • a := by
    have hidx : k - 2 + 1 = k - 1 := by omega
    have hidx2 : k - 1 + 1 = k := by omega
    rw [← hidx, hs_succ (k - 2), hs_formula (k - 2) le_rfl, hidx, hbk1_eq_a,
      ← succ_nsmul, hidx2]
  have hA_range : A = (Finset.range (k + 1)).image fun i ↦ (0 : G) + i • a := by
    rw [hA]
    ext z
    simp only [mem_insert, mem_image, mem_Icc, mem_range, zero_add]
    constructor
    · rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · rcases lt_or_eq_of_le hj with hj_lt | rfl
        · exact ⟨j + 1, by omega, (hs_formula j (by omega)).symm⟩
        · exact ⟨k, by omega, hsk1.symm⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact Or.inl (by simp)
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
        · refine Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, ?_⟩
          have hi_sub : i - 1 + 1 = i := by omega
          simpa [hi_sub] using hs_formula (i - 1) (by omega)
        · rw [hi_eq]
          exact Or.inr ⟨k - 1, ⟨Nat.zero_le _, le_rfl⟩, hsk1⟩
  have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
  have hinj : Function.Injective fun i : ℕ ↦ (0 : G) + i • a := by
    simpa using IsAddTorsionFree.nsmul_left_injective ha.ne'
  have hcardA : #A = k + 1 := by
    rw [hA_range, card_image_of_injective _ hinj, card_range]
  exact isArithProg_iff.mpr ⟨hcardA, 0, a, hA_range⟩

/-- In an ordered additive abelian group `G`, for every `k ≥ 4`, `1 ≤ h`, `0 < a`, and
`0 < b_1, ..., b_{k-2}` with `b_{k-2} = b_{k-3}`, either
`A = {0, a, a + b_1, ..., a + b_1 + ⋯ + b_{k-2}}` is a `k`-term arithmetic progression or the
prefix `B = {0, a, a + b_1, ..., a + b_1 + ⋯ + b_{k-3}}` has at least `h - 1` nontrivial elements
in `h • B`. -/
theorem isArithProg_or_sub_one_le_card_nontrivialSumset
    {h k : ℕ} (hh : 1 ≤ h) (hk : 4 ≤ k)
    {a : G} (ha : 0 < a)
    {b : ℕ → G} (hb : ∀ i ∈ Finset.Icc 1 (k - 2), 0 < b i) (hlast : b (k - 2) = b (k - 3))
    {A B : Finset G}
    (hA : A = insert 0 ((Finset.Icc 0 (k - 2)).image fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i))
    (hB : B = insert 0 ((Finset.Icc 0 (k - 3)).image fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i)) :
    IsArithProg k A ∨ h - 1 ≤ #(nontrivialSumset h B) := by
  induction k, hk using Nat.le_induction generalizing A B with
  | base =>
    exact isArithProg_or_sub_one_le_card_nontrivialSumset_four hh ha hb hlast hA hB
  | succ k hk ih =>
    let s : ℕ → G := fun j ↦ a + ∑ i ∈ Finset.Icc 1 j, b i
    have hs_succ : ∀ j : ℕ, s (j + 1) = s j + b (j + 1) := fun j ↦ by
      simp only [s, sum_Icc_one_succ, add_assoc]
    have hk_sub1 : k + 1 - 2 = k - 1 := by omega
    have hk_sub2 : k + 1 - 3 = k - 2 := by omega
    rw [hk_sub1] at hb hlast hA
    rw [hk_sub2] at hB
    have hb_k2 : ∀ i ∈ Finset.Icc 1 (k - 2), 0 < b i := fun i hi ↦
      hb i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by omega)⟩)
    let α : ℕ → G := fun i ↦ s (i - 1)
    have hα_pos : ∀ i ∈ Finset.Icc 1 (k - 3), 0 < α i := fun i hi ↦
      partialSum_pos ha hb_k2 (mem_Icc.mpr ⟨Nat.zero_le _, by have := (mem_Icc.mp hi).2; omega⟩)
    have hα_mono : StrictMonoOn α (Set.Icc 1 (k - 3)) := by
      intro i₁ hi₁ i₂ hi₂ hlt
      exact partialSum_strictMonoOn hb_k2
        ⟨Nat.zero_le _, by have := hi₁.2; omega⟩
        ⟨Nat.zero_le _, by have := hi₂.2; omega⟩
        (by have := hi₁.1; omega)
    have hs_k3 : s (k - 3) = α (k - 3) + b (k - 3) := by
      have hidx : k - 4 + 1 = k - 3 := by omega
      have hidx2 : k - 3 - 1 = k - 4 := by omega
      simpa [α, hidx2, hidx] using hs_succ (k - 4)
    have hs_k2 : s (k - 2) = α (k - 3) + b (k - 3) + b (k - 2) := by
      have hidx : k - 3 + 1 = k - 2 := by omega
      rw [← hidx, hs_succ (k - 3), hs_k3]
    have hB_decomp : B = insert 0 ((Finset.Icc 1 (k - 3)).image α ∪
        {α (k - 3) + b (k - 3), α (k - 3) + b (k - 3) + b (k - 2)}) := by
      change B = insert 0 ((Finset.Icc 0 (k - 2)).image s) at hB
      rw [hB]
      ext z
      simp only [mem_insert, mem_union, mem_image, mem_Icc, mem_singleton]
      constructor
      · rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩)
        · exact Or.inl rfl
        · rcases le_or_gt j (k - 4) with hj4 | hj4
          · refine Or.inr (Or.inl ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩)
            simp [α, s]
          · rcases eq_or_lt_of_le (show k - 3 ≤ j by omega) with rfl | hj2
            · exact Or.inr (Or.inr (Or.inl hs_k3))
            · have hj_eq : j = k - 2 := by omega
              subst hj_eq
              exact Or.inr (Or.inr (Or.inr hs_k2))
      · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩ | rfl | rfl)
        · exact Or.inl rfl
        · refine Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, ?_⟩
          rfl
        · exact Or.inr ⟨k - 3, ⟨Nat.zero_le _, by omega⟩, hs_k3⟩
        · exact Or.inr ⟨k - 2, ⟨Nat.zero_le _, le_rfl⟩, hs_k2⟩
    have hb_k3_pos : 0 < b (k - 3) := hb_k2 (k - 3) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hb_k2_pos : 0 < b (k - 2) := hb_k2 (k - 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    by_cases hmult : ∃ e : ℕ, 0 < e ∧ b (k - 2) = e • b (k - 3)
    · obtain ⟨e, he_pos, he_eq⟩ := hmult
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with rfl | he_gt1
      · have hb_eq : b (k - 2) = b (k - 3) := by simpa using he_eq
        let C : Finset G := insert 0 ((Finset.Icc 0 (k - 3)).image s)
        rcases ih hb_k2 hb_eq hB rfl with hB_ap | hC_nt
        · exact Or.inl (isArithProg_succ_of_isArithProg_prefix hk ha hb_k2 hlast hA hB hB_ap)
        · right
          have hk_sub : k - 3 + 1 = k - 2 := by omega
          have hsub := prefix_insert_zero_nontrivialSumset_subset (m := k - 3) (f := s)
            (hk_sub ▸ partialSum_pos ha hb_k2 (mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩))
            (hk_sub ▸ partialSum_strictMonoOn hb_k2) h
          change nontrivialSumset h C ⊆
            nontrivialSumset h (insert 0 ((Finset.Icc 0 (k - 3 + 1)).image s)) at hsub
          rw [hk_sub, ← hB] at hsub
          exact hC_nt.trans (card_le_card hsub)
      · exact Or.inr (sub_one_le_card_nontrivialSumset_of_eq_nsmul hh hk hα_pos hα_mono
          hb_k3_pos he_gt1 he_eq hB_decomp)
    · push Not at hmult
      exact Or.inr (sub_one_le_card_nontrivialSumset_of_forall_ne_nsmul hh hk hα_pos hα_mono
        hb_k3_pos hb_k2_pos hmult hB_decomp)

end OrderedInduction

end NontrivialLowerBounds

/-! ### Section 3: Main missing-interval theorem -/

section MissingIntervalMain

private lemma sum_Icc_sub_telescope {G : Type*} [AddCommGroup G] (a : ℕ → G) (j : ℕ) :
    a 1 + (∑ i ∈ Finset.Icc 1 j, (a (i + 1) - a i)) = a (j + 1) := by
  induction j with
  | zero => simp
  | succ r ih =>
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hnot, ← add_comm (∑ i ∈ Finset.Icc 1 r, _), ← add_assoc, ih]
    abel

private lemma exists_normalized_finset_of_mem_sumsetSizes_ordered {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] {h k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ sumsetSizes G h k) :
    ∃ (A : Finset G) (a : ℕ → G),
      #A = k ∧ #(h • A) = m ∧ (0 : G) ∈ A ∧ a 0 = 0 ∧
      (∀ {i j : ℕ}, i < j → j < k → a i < a j) ∧
      A = (Finset.Icc 0 (k - 1)).image a := by
  obtain ⟨A₀, hcard₀, hsum₀⟩ := mem_sumsetSizes_iff_finset.mp hm
  have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ := A₀.min' hA₀_ne
  let A := A₀.image (· + -x₀)
  have hcardA : #A = k := by
    rw [Finset.card_image_of_injective _ (add_left_injective (-x₀)), hcard₀]
  have hsumA : #(h • A) = m := by
    rw [card_nsmul_image_add_right, hsum₀]
  have h0_mem : (0 : G) ∈ A := by
    refine Finset.mem_image.mpr ⟨x₀, A₀.min'_mem hA₀_ne, ?_⟩
    simp
  have hA_nonneg : ∀ z ∈ A, 0 ≤ z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simpa [sub_eq_add_neg, add_comm] using sub_nonneg.mpr (A₀.min'_le y hy)
  let emb : Fin k ↪o G := A.orderEmbOfFin hcardA
  have hrange : Set.range emb = (A : Set G) := Finset.range_orderEmbOfFin A hcardA
  have hemb0 : emb ⟨0, hk⟩ = 0 := by
    obtain ⟨r, hr⟩ : ∃ r : Fin k, emb r = 0 := by
      rwa [← Set.mem_range, hrange, Finset.mem_coe]
    have hle : emb ⟨0, hk⟩ ≤ 0 := hr ▸ emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le r.1))
    have hge : 0 ≤ emb ⟨0, hk⟩ := hA_nonneg _ (Finset.orderEmbOfFin_mem A hcardA _)
    exact le_antisymm hle hge
  let a : ℕ → G := fun i ↦ if hi : i < k then emb ⟨i, hi⟩ else 0
  have ha0 : a 0 = 0 := by simp [a, hemb0]
  have ha_strict : ∀ {i j : ℕ}, i < j → j < k → a i < a j := by
    intro i j hij hjk
    have hik : i < k := hij.trans hjk
    simp only [a, hik, hjk, ↓reduceDIte]
    exact emb.strictMono hij
  have hA_Icc : A = (Finset.Icc 0 (k - 1)).image a := by
    ext z
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hz
      obtain ⟨r, rfl⟩ : ∃ r : Fin k, emb r = z := by
        rwa [← Set.mem_range, hrange, Finset.mem_coe]
      exact ⟨r.1, ⟨Nat.zero_le _, by omega⟩, by simp [a, r.2]⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      have hik : i < k := by omega
      simp only [a, hik, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem A hcardA ⟨i, hik⟩
  exact ⟨A, a, hcardA, hsumA, h0_mem, ha0, ha_strict, hA_Icc⟩

private lemma image_Icc_eq_insert_zero_union_top2 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 4 ≤ k) {a : ℕ → G} (ha0 : a 0 = 0) :
    (Finset.Icc 0 (k - 1)).image a =
      insert 0 ((Finset.Icc 1 (k - 3)).image a ∪
        {a (k - 3) + (a (k - 2) - a (k - 3)),
          a (k - 3) + (a (k - 2) - a (k - 3)) + (a (k - 1) - a (k - 2))}) := by
  have hak2 : a (k - 2) = a (k - 3) + (a (k - 2) - a (k - 3)) := by abel
  have hak1 : a (k - 1) = a (k - 3) + (a (k - 2) - a (k - 3)) + (a (k - 1) - a (k - 2)) := by
    abel
  rw [← hak1, ← hak2]
  ext z
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact Or.inl ha0
    · rcases le_or_gt i (k - 3) with hik3 | hik3
      · exact Or.inr (Or.inl ⟨i, ⟨hi_pos, hik3⟩, rfl⟩)
      · rcases eq_or_lt_of_le (show k - 2 ≤ i by omega) with rfl | hi_last
        · exact Or.inr (Or.inr (Or.inl rfl))
        · have hi_eq : i = k - 1 := by omega
          subst hi_eq
          exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | ⟨i, ⟨_, hi2⟩, rfl⟩ | rfl | rfl)
    · exact ⟨0, ⟨le_rfl, by omega⟩, ha0⟩
    · exact ⟨i, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · exact ⟨k - 2, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · exact ⟨k - 1, ⟨Nat.zero_le _, le_rfl⟩, rfl⟩

private lemma eq_or_mul_le_of_mem_sumsetSizes_ordered {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] {h k m : ℕ} (hh : 1 ≤ h) (hk : 4 ≤ k)
    (hm : m ∈ sumsetSizes G h k) :
    m = h * k - h + 1 ∨ h * k ≤ m := by
  obtain ⟨A, a, hcardA, hsumA, h0_mem, ha0, ha_strict, hA_Icc⟩ :=
    exists_normalized_finset_of_mem_sumsetSizes_ordered (by omega) hm
  have ha_pos : ∀ i ∈ Finset.Icc 1 (k - 3), 0 < a i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    simpa [ha0] using ha_strict (by omega : 0 < i) (by omega)
  have ha_mono : StrictMonoOn a (Set.Icc 1 (k - 3)) := by
    intro i _ j hj hij
    exact ha_strict hij (by have := hj.2; omega)
  let b_step : G := a (k - 2) - a (k - 3)
  let c_step : G := a (k - 1) - a (k - 2)
  have hb_pos : 0 < b_step := sub_pos.mpr (ha_strict (by omega) (by omega))
  have hc_pos : 0 < c_step := sub_pos.mpr (ha_strict (by omega) (by omega))
  have hA_decomp : A = insert 0 ((Finset.Icc 1 (k - 3)).image a ∪
      {a (k - 3) + b_step, a (k - 3) + b_step + c_step}) :=
    hA_Icc.trans (image_Icc_eq_insert_zero_union_top2 hk ha0)
  have hbound_of_nt : h - 1 ≤ #(nontrivialSumset h A) → h * k ≤ m := by
    intro hnt
    have hA_ne : A.Nonempty := ⟨0, h0_mem⟩
    have hcard_sum := card_nsmul_eq_add_card_nontrivialSumset (h := h) hA_ne
    rw [hsumA, hcardA] at hcard_sum
    have hhk : h ≤ h * k := by
      calc
        h = h * 1 := (Nat.mul_one h).symm
        _ ≤ h * k := Nat.mul_le_mul_left h (by omega)
    omega
  by_cases hmult : ∃ d : ℕ, 0 < d ∧ c_step = d • b_step
  · obtain ⟨d, hd_pos, hcb⟩ := hmult
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd_gt1
    · have hcb_eq : c_step = b_step := by simpa using hcb
      let diff : ℕ → G := fun i ↦ a (i + 1) - a i
      have hdiff_pos : ∀ i ∈ Finset.Icc 1 (k - 2), 0 < diff i := by
        intro i hi
        have hik : i + 1 < k := by have := (Finset.mem_Icc.mp hi).2; omega
        exact sub_pos.mpr (ha_strict (Nat.lt_succ_self i) hik)
      have hdiff_last : diff (k - 2) = diff (k - 3) := by
        have h1 : k - 2 + 1 = k - 1 := by omega
        have h2 : k - 3 + 1 = k - 2 := by omega
        simpa [diff, h1, h2, b_step, c_step] using hcb_eq
      have ha1_pos : 0 < a 1 := ha_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hA_sum : A = insert 0 ((Finset.Icc 0 (k - 2)).image
          fun j ↦ a 1 + ∑ i ∈ Finset.Icc 1 j, diff i) := by
        rw [hA_Icc]
        ext z
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, diff,
          sum_Icc_sub_telescope]
        constructor
        · rintro ⟨i, ⟨_, hi⟩, rfl⟩
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · exact Or.inl ha0
          · refine Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, ?_⟩
            rw [show i - 1 + 1 = i by omega]
        · rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩)
          · exact ⟨0, ⟨le_rfl, by omega⟩, ha0⟩
          · exact ⟨j + 1, ⟨Nat.zero_le _, by omega⟩, rfl⟩
      let B : Finset G := insert 0 ((Finset.Icc 0 (k - 3)).image
        fun j ↦ a 1 + ∑ i ∈ Finset.Icc 1 j, diff i)
      rcases isArithProg_or_sub_one_le_card_nontrivialSumset hh hk ha1_pos hdiff_pos
          hdiff_last hA_sum rfl with hA_ap | hB_nt
      · left
        have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
        rw [← hsumA]
        exact hA_ap.card_nsmul_eq hh (by omega)
      · right
        let fsum : ℕ → G := fun j ↦ a 1 + ∑ i ∈ Finset.Icc 1 j, diff i
        have hf_eq : ∀ j, fsum j = a (j + 1) := fun j ↦ sum_Icc_sub_telescope a j
        have hk_sub : k - 3 + 1 = k - 2 := by omega
        have hf_pos : 0 < fsum (k - 3 + 1) := by
          rw [hf_eq, hk_sub]
          exact ha0 ▸ ha_strict (by omega : 0 < k - 2 + 1) (by omega)
        have hf_mono : StrictMonoOn fsum (Set.Icc 0 (k - 3 + 1)) := by
          intro i _ j hj hij
          rw [hf_eq, hf_eq]
          exact ha_strict (by omega) (by have := hj.2; omega)
        have hsub := prefix_insert_zero_nontrivialSumset_subset hf_pos hf_mono h
        change nontrivialSumset h B ⊆
          nontrivialSumset h (insert 0 ((Finset.Icc 0 (k - 3 + 1)).image fsum)) at hsub
        rw [hk_sub, ← hA_sum] at hsub
        exact hbound_of_nt (hB_nt.trans (Finset.card_le_card hsub))
    · exact Or.inr (hbound_of_nt (sub_one_le_card_nontrivialSumset_of_eq_nsmul
        hh hk ha_pos ha_mono hb_pos hd_gt1 hcb hA_decomp))
  · push Not at hmult
    exact Or.inr (hbound_of_nt (sub_one_le_card_nontrivialSumset_of_forall_ne_nsmul
      hh hk ha_pos ha_mono hb_pos hc_pos hmult hA_decomp))

/-- In any torsion-free additive abelian group `G`, for `1 ≤ h` and `4 ≤ k`, every `h`-fold sumset
size `m ∈ sumsetSizes G h k` satisfies either `m = h * k - h + 1` or `h * k ≤ m`. -/
theorem eq_or_mul_le_of_mem_sumsetSizes {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {h k m : ℕ} (hh : 1 ≤ h) (hk : 4 ≤ k) (hm : m ∈ sumsetSizes G h k) :
    m = h * k - h + 1 ∨ h * k ≤ m := by
  obtain ⟨l, ho⟩ := exists_linearOrder_of_isAddTorsionFree G
  exact @eq_or_mul_le_of_mem_sumsetSizes_ordered G _ l ho h k m hh hk hm

/-- In any torsion-free additive abelian group `G`, for `1 ≤ h` and `4 ≤ k`, the natural-number
interval `Set.Icc (h * k - h + 2) (h * k - 1)` is disjoint from `sumsetSizes G h k`. -/
theorem sumsetSizes_inter_Icc_eq_empty {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {h k : ℕ} (hh : 1 ≤ h) (hk : 4 ≤ k) :
    sumsetSizes G h k ∩ Set.Icc (h * k - h + 2) (h * k - 1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun m ⟨hm, hIcc⟩ ↦ ?_
  obtain ⟨hlo, hhi⟩ := hIcc
  have hhk : 1 ≤ h * k := by
    calc
      1 = 1 * 1 := rfl
      _ ≤ h * k := Nat.mul_le_mul hh (by omega)
  rcases eq_or_mul_le_of_mem_sumsetSizes hh hk hm with rfl | hge <;> omega

/-- In any torsion-free additive abelian group `G`, for every `h : ℕ` and `4 ≤ k`, the integer
interval `[(h : ℤ) * k - h + 2, (h : ℤ) * k - 1]` contains no element cast from
`sumsetSizes G h k`. -/
theorem sumsetSizes_inter_int_Icc_eq_empty {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (h : ℕ) {k : ℕ} (hk : 4 ≤ k) :
    ((Nat.cast : ℕ → ℤ) '' sumsetSizes G h k) ∩
      Set.Icc ((h : ℤ) * k - h + 2) ((h : ℤ) * k - 1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨⟨m, hm, rfl⟩, hlo, hhi⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp at hlo hhi
    omega
  · have hhk : h ≤ h * k := by
      calc
        h = h * 1 := (Nat.mul_one h).symm
        _ ≤ h * k := Nat.mul_le_mul_left h (by omega)
    rcases eq_or_mul_le_of_mem_sumsetSizes hh hk hm with rfl | hge
    · omega
    · have hge_int : (h : ℤ) * k ≤ (m : ℤ) := by exact_mod_cast hge
      omega

end MissingIntervalMain

/-! ### Section 3: Almost-arithmetic progressions and sharpness of interval endpoints -/

section AlmostArithProg

open Finset

private lemma nsmul_image_nsmul_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a : G) (S : Finset ℕ) (h : ℕ) :
    h • S.image (· • a) = (h • S).image (· • a) := by
  induction h with
  | zero => simp [singleton_zero]
  | succ n ih =>
    rw [succ_nsmul, ih, succ_nsmul]
    ext x
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, add_nsmul a u v⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨u • a, ⟨u, hu, rfl⟩, v • a, ⟨v, hv, rfl⟩, (add_nsmul a u v).symm⟩

private lemma nsmul_insert_Icc_nat {h k : ℕ} (hh : 1 ≤ h) (hk : 3 ≤ k) :
    h • insert k (Finset.Icc 0 (k - 2)) = (Finset.Icc 0 (h * k)).erase (h * k - 1) := by
  let J : Finset ℕ := insert k (Finset.Icc 0 (k - 2))
  change h • J = (Finset.Icc 0 (h * k)).erase (h * k - 1)
  induction h, hh using Nat.le_induction with
  | base =>
    ext x
    simp only [J, one_nsmul, Nat.one_mul, mem_insert, mem_Icc, mem_erase, Nat.zero_le, true_and]
    omega
  | succ n hn ih =>
    rw [succ_nsmul, ih]
    have hnk3 : 3 ≤ n * k := by
      calc
        3 = 1 * 3 := rfl
        _ ≤ n * k := Nat.mul_le_mul hn hk
    ext x
    simp only [J, mem_add, mem_erase, mem_Icc, mem_insert, Nat.zero_le, true_and]
    constructor
    · rintro ⟨u, ⟨hu_ne, hu_le⟩, v, hv, rfl⟩
      have hmul : (n + 1) * k = n * k + k := Nat.succ_mul n k
      rcases hv with rfl | hv_le <;> omega
    · rintro ⟨hx_ne, hx_le⟩
      have hmul : (n + 1) * k = n * k + k := Nat.succ_mul n k
      rcases le_or_gt k x with hkx | hxk
      · exact ⟨x - k, ⟨by omega, by omega⟩, k, Or.inl rfl, by omega⟩
      · rcases le_or_gt x (k - 2) with hx2 | hx2
        · exact ⟨0, ⟨by omega, Nat.zero_le _⟩, x, Or.inr hx2, by omega⟩
        · exact ⟨1, ⟨by omega, by omega⟩, k - 2, Or.inr le_rfl, by omega⟩

/-- In any additive abelian group `G` with decidable equality, for `a : G`, `1 ≤ h`, and `3 ≤ k`,
the `h`-fold sumset of `A = {0, a, 2 • a, ..., (k - 2) • a, k • a}` equals the image of
`[0, h * k] \ {h * k - 1}` under `(· • a)`. -/
theorem nsmul_almostArithProg_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a : G) {h k : ℕ} (hh : 1 ≤ h) (hk : 3 ≤ k) {A : Finset G}
    (hA : A = insert (k • a) ((Finset.Icc 0 (k - 2)).image (· • a))) :
    h • A = ((Finset.Icc 0 (h * k)).erase (h * k - 1)).image (· • a) := by
  have hA_img : A = (insert k (Finset.Icc 0 (k - 2))).image (· • a) := by
    rw [hA, image_insert]
  rw [hA_img, nsmul_image_nsmul_eq, nsmul_insert_Icc_nat hh hk]

/-- In an ordered additive abelian group `G`, for `a ≠ 0` and `3 ≤ k`, the set
`A = {0, a, 2 • a, ..., (k - 2) • a, k • a}` has cardinality `k`. -/
theorem card_almostArithProg {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {a : G} (ha : a ≠ 0) {k : ℕ} (hk : 3 ≤ k) {A : Finset G}
    (hA : A = insert (k • a) ((Finset.Icc 0 (k - 2)).image (· • a))) :
    #A = k := by
  have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
  have hinj : Function.Injective (· • a : ℕ → G) := IsAddTorsionFree.nsmul_left_injective ha
  have hA_img : A = (insert k (Finset.Icc 0 (k - 2))).image (· • a) := by
    rw [hA, image_insert]
  have hnot : k ∉ Finset.Icc 0 (k - 2) := by
    simp only [mem_Icc]
    omega
  rw [hA_img, card_image_of_injective _ hinj, card_insert_of_notMem hnot, Nat.card_Icc]
  omega

/-- In an ordered additive abelian group `G`, for `a ≠ 0`, `1 ≤ h`, and `3 ≤ k`, the `h`-fold
sumset of `A = {0, a, 2 • a, ..., (k - 2) • a, k • a}` has cardinality `h * k`. -/
theorem card_nsmul_almostArithProg {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a : G} (ha : a ≠ 0) {h k : ℕ} (hh : 1 ≤ h) (hk : 3 ≤ k)
    {A : Finset G} (hA : A = insert (k • a) ((Finset.Icc 0 (k - 2)).image (· • a))) :
    #(h • A) = h * k := by
  have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
  have hinj : Function.Injective (· • a : ℕ → G) := IsAddTorsionFree.nsmul_left_injective ha
  have hhk : 1 ≤ h * k := by
    calc
      1 = 1 * 1 := rfl
      _ ≤ h * k := Nat.mul_le_mul hh (by omega)
  have hmem : h * k - 1 ∈ Finset.Icc 0 (h * k) := by
    simp only [mem_Icc]
    omega
  rw [nsmul_almostArithProg_eq a hh hk hA, card_image_of_injective _ hinj,
    card_erase_of_mem hmem, Nat.card_Icc]
  omega

end AlmostArithProg

section EndpointAttainment

private lemma mul_mem_sumsetSizes_ordered {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a : G} (ha : a ≠ 0) {h k : ℕ} (hh : 1 ≤ h) (hk : 3 ≤ k) :
    h * k ∈ sumsetSizes G h k :=
  mem_sumsetSizes_iff_finset.mpr
    ⟨insert (k • a) ((Finset.Icc 0 (k - 2)).image (· • a)),
      card_almostArithProg ha hk rfl,
      card_nsmul_almostArithProg ha hh hk rfl⟩

/-- In any torsion-free additive abelian group `G` containing a nonzero element `a ≠ 0`, for
`1 ≤ h` and `3 ≤ k`, the product `h * k` belongs to `sumsetSizes G h k`. -/
theorem mul_mem_sumsetSizes {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {a : G} (ha : a ≠ 0) {h k : ℕ} (hh : 1 ≤ h) (hk : 3 ≤ k) :
    h * k ∈ sumsetSizes G h k := by
  obtain ⟨l, ho⟩ := exists_linearOrder_of_isAddTorsionFree G
  exact @mul_mem_sumsetSizes_ordered G _ l ho a ha h k hh hk

private lemma mul_sub_add_one_mem_sumsetSizes_ordered {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] {a : G} (ha : a ≠ 0) {h k : ℕ} (hh : 1 ≤ h)
    (hk : 1 ≤ k) :
    h * k - h + 1 ∈ sumsetSizes G h k := by
  have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
  let A : Finset G := (Finset.range k).image fun i ↦ (0 : G) + i • a
  have hinj : Function.Injective fun i : ℕ ↦ (0 : G) + i • a := by
    simpa using IsAddTorsionFree.nsmul_left_injective ha
  have hcardA : #A = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hA_ap : IsArithProg k A := isArithProg_iff.mpr ⟨hcardA, 0, a, rfl⟩
  exact mem_sumsetSizes_iff_finset.mpr ⟨A, hcardA, hA_ap.card_nsmul_eq hh hk⟩

/-- In any torsion-free additive abelian group `G` containing a nonzero element `a ≠ 0`, for
`1 ≤ h` and `1 ≤ k`, the minimum size `h * k - h + 1` belongs to `sumsetSizes G h k`. -/
theorem mul_sub_add_one_mem_sumsetSizes {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {a : G} (ha : a ≠ 0) {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    h * k - h + 1 ∈ sumsetSizes G h k := by
  obtain ⟨l, ho⟩ := exists_linearOrder_of_isAddTorsionFree G
  exact @mul_sub_add_one_mem_sumsetSizes_ordered G _ l ho a ha h k hh hk

end EndpointAttainment

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on the rank-2 non-cyclic torsion-free abelian group `ℤ × ℤ` at
`(h, k) = (3, 4)`: both surrounding endpoints `10 = 3 * 4 - 3 + 1` and `12 = 3 * 4` belong to
`sumsetSizes (ℤ × ℤ) 3 4`, while the gap `Set.Icc 11 11` is disjoint from it. -/
theorem sumsetSizes_int_prod_int_three_four_witness :
    10 ∈ sumsetSizes (ℤ × ℤ) 3 4 ∧
      12 ∈ sumsetSizes (ℤ × ℤ) 3 4 ∧
        sumsetSizes (ℤ × ℤ) 3 4 ∩ Set.Icc 11 11 = ∅ := by
  have ha : ((1 : ℤ), (0 : ℤ)) ≠ 0 := by simp
  exact ⟨mul_sub_add_one_mem_sumsetSizes ha (by omega) (by omega),
    mul_mem_sumsetSizes ha (by omega) (by omega),
    sumsetSizes_inter_Icc_eq_empty (h := 3) (k := 4) (by omega) (by omega)⟩

/-- Non-vacuity witness on the rank-2 non-cyclic torsion-free abelian group `ℤ × ℤ` at
`(h, k) = (4, 4)`: both surrounding endpoints `13 = 4 * 4 - 4 + 1` and `16 = 4 * 4` belong to
`sumsetSizes (ℤ × ℤ) 4 4`, while the two-element gap `Set.Icc 14 15` is disjoint from it. -/
theorem sumsetSizes_int_prod_int_four_four_witness :
    13 ∈ sumsetSizes (ℤ × ℤ) 4 4 ∧
      16 ∈ sumsetSizes (ℤ × ℤ) 4 4 ∧
        sumsetSizes (ℤ × ℤ) 4 4 ∩ Set.Icc 14 15 = ∅ := by
  have ha : ((1 : ℤ), (0 : ℤ)) ≠ 0 := by simp
  exact ⟨mul_sub_add_one_mem_sumsetSizes ha (by omega) (by omega),
    mul_mem_sumsetSizes ha (by omega) (by omega),
    sumsetSizes_inter_Icc_eq_empty (h := 4) (k := 4) (by omega) (by omega)⟩

/-- Sharpness of the torsion-free hypothesis: in the finite cyclic group `ZMod 11`, at
`(h, k) = (3, 4)`, the forbidden value `11 ∈ Set.Icc (3 * 4 - 3 + 2) (3 * 4 - 1)` is attained as
`#(3 • {0, 1, 2, 4})`. -/
theorem eleven_mem_sumsetSizes_zmod_eleven_inter_Icc :
    11 ∈ sumsetSizes (ZMod 11) 3 4 ∩ Set.Icc (3 * 4 - 3 + 2) (3 * 4 - 1) := by
  refine ⟨mem_sumsetSizes_iff_finset.mpr ?_, by simp⟩
  let A : Finset (ZMod 11) :=
    insert ((4 : ℕ) • (1 : ZMod 11)) ((Finset.Icc 0 (4 - 2)).image (· • (1 : ZMod 11)))
  refine ⟨A, by decide, ?_⟩
  have hsum := nsmul_almostArithProg_eq (1 : ZMod 11) (h := 3) (k := 4)
    (by omega) (by omega) (A := A) rfl
  have huniv : 3 • A = Finset.univ := by
    rw [hsum]
    refine Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.mem_image.mpr ⟨x.val, ?_, by simp⟩
    have hx : x.val < 11 := x.val_lt
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [huniv, Finset.card_univ, ZMod.card]

/-- Sharpness of `3 ≤ k` in right-endpoint attainment: at `(h, k) = (2, 2)` in `ℤ`, every
`2`-element subset is a `2`-term arithmetic progression whose `2`-fold sumset has size `3`, so
`2 * 2 = 4 ∉ sumsetSizes ℤ 2 2`. -/
theorem four_notMem_sumsetSizes_int_two_two :
    2 * 2 ∉ sumsetSizes ℤ 2 2 := by
  intro hm
  obtain ⟨A, hcardA, hsumA⟩ := mem_sumsetSizes_iff_finset.mp hm
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hcardA
  have hA_ap : IsArithProg 2 ({x, y} : Finset ℤ) := by
    have hr2 : Finset.range 2 = {0, 1} := by decide
    refine isArithProg_iff.mpr ⟨hcardA, x, y - x, ?_⟩
    rw [hr2]
    ext z
    simp
  have hcard3 : #(2 • ({x, y} : Finset ℤ)) = 2 * 2 - 2 + 1 :=
    hA_ap.card_nsmul_eq (by omega) (by omega)
  omega

end Witnesses

end Papers.arxiv_2505_07679
