module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Donsker Kernel Moment Bounds (Proposition 3.1)

Formalization of Proposition 3.1 from Xavier Bardina and
Salim Boukfal, *Weak convergence of stochastic integrals* (`arXiv:2504.00733`):

For any even integer $m \in \mathbb{N}$ and any i.i.d. centered family
$\{Z_k\}_{k \in \mathbb{N}^d}$ with finite $m$-th moment, there exists a positive constant $C > 0$
independent of $n \geq 1$ and $g \in L^2([0, T])$ such that
$$\mathbb{E}\left[\left|\int_{[0, T]} g(u)\,\theta_n(u)\,du\right|^m\right] \leq
  C \left(\int_{[0, T]} g(u)^2\,du\right)^{m / 2}.$$

## Main declarations

* `Papers.arxiv_2504_00733.donskerKernel_integral_eq_sum`,
  `Papers.arxiv_2504_00733.donskerCellIntegral_sq_le`,
  `Papers.arxiv_2504_00733.sum_donskerCellIntegral_sq_le`,
  `Papers.arxiv_2504_00733.donskerKernel_integral_moment_le`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 3.1, Proposition 3.1 (, lines 330–431):
    `donskerKernel_integral_moment_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_00733

/-! ### 1. Block-(2,3) Partitions and Moment Expansion Helpers -/

section MomentHelpers

private lemma exists_block23Partition_of_card_ge_two {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n → 2 ≤ n →
      ∃ P : Finset (Finset α),
        (∀ B ∈ P, B.card = 2 ∨ B.card = 3) ∧
        (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
        P.biUnion id = s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hn
    rcases eq_or_lt_of_le hn with rfl | hn3
    · refine ⟨{s}, fun B hB ↦ Or.inl ((Finset.mem_singleton.mp hB) ▸ hcard), ?_, by simp⟩
      intro B₁ hB₁ B₂ hB₂ hne
      exact absurd ((Finset.mem_singleton.mp hB₁).trans (Finset.mem_singleton.mp hB₂).symm) hne
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · refine ⟨{s}, fun B hB ↦ Or.inr ((Finset.mem_singleton.mp hB) ▸ hcard), ?_, by simp⟩
        intro B₁ hB₁ B₂ hB₂ hne
        exact absurd ((Finset.mem_singleton.mp hB₁).trans (Finset.mem_singleton.mp hB₂).symm) hne
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        let B₀ : Finset α := {a, b}
        have hB₀_card : B₀.card = 2 := Finset.card_pair hba.symm
        have hB₀_sub : B₀ ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hx'
          · exact hxa ▸ ha
          · exact (Finset.mem_singleton.mp hx') ▸ Finset.mem_of_mem_erase hb
        let s' : Finset α := s \ B₀
        have hs'_card : s'.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset hB₀_sub, hcard, hB₀_card]
        obtain ⟨P', hP'_sz, hP'_disj, hP'_union⟩ :=
          ih (n - 2) (by omega) s' hs'_card (by omega)
        refine ⟨insert B₀ P', fun B hB ↦ ?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hB with rfl | hBP'
          · exact Or.inl hB₀_card
          · exact hP'_sz B hBP'
        · have hdisj_B₀ : ∀ B ∈ P', Disjoint B₀ B := fun B hBP' ↦
            Finset.disjoint_left.mpr fun x hxB₀ hxB ↦
              (Finset.mem_sdiff.mp
                (hP'_union ▸ Finset.mem_biUnion.mpr ⟨B, hBP', hxB⟩)).2 hxB₀
          intro B₁ hB₁ B₂ hB₂ hne
          rcases Finset.mem_insert.mp hB₁ with rfl | hB₁' <;>
            rcases Finset.mem_insert.mp hB₂ with rfl | hB₂'
          · exact absurd rfl hne
          · exact hdisj_B₀ B₂ hB₂'
          · exact (hdisj_B₀ B₁ hB₁').symm
          · exact hP'_disj B₁ hB₁' B₂ hB₂' hne
        · rw [Finset.biUnion_insert, hP'_union]; exact Finset.union_sdiff_of_subset hB₀_sub

private abbrev Block23Partition (m : ℕ) :=
  { P : Finset (Finset (Fin m)) //
      (∀ B ∈ P, B.card = 2 ∨ B.card = 3) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      P.biUnion id = Finset.univ }

private lemma exists_block23Partition_const {m : ℕ} {α : Type*}
    (κ : Fin m → α) (hκ : ∀ i : Fin m, ∃ j : Fin m, j ≠ i ∧ κ j = κ i) :
    ∃ P : Block23Partition m, ∀ B ∈ P.1, ∀ i ∈ B, ∀ j ∈ B, κ i = κ j := by
  classical
  let vals : Finset α := Finset.univ.image κ
  let fib (a : α) : Finset (Fin m) := Finset.univ.filter fun i ↦ κ i = a
  have hfib_card (a : α) (ha : a ∈ vals) : 2 ≤ (fib a).card := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hji, hj⟩ := hκ i
    have hsub : ({i, j} : Finset (Fin m)) ⊆ fib (κ i) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxi | hx'
      · rw [hxi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    calc 2 = ({i, j} : Finset (Fin m)).card := (Finset.card_pair hji.symm).symm
      _ ≤ (fib (κ i)).card := Finset.card_le_card hsub
  have hex_part : ∀ a ∈ vals, ∃ Pa : Finset (Finset (Fin m)),
      (∀ B ∈ Pa, B.card = 2 ∨ B.card = 3) ∧
      (∀ B₁ ∈ Pa, ∀ B₂ ∈ Pa, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      Pa.biUnion id = fib a := fun a ha ↦
    exists_block23Partition_of_card_ge_two (fib a).card (fib a) rfl (hfib_card a ha)
  choose Pa hPa_sz hPa_disj hPa_union using hex_part
  let P : Finset (Finset (Fin m)) := vals.attach.biUnion fun a ↦ Pa a.1 a.2
  have hB_mem_fib : ∀ B ∈ P, ∃ (a : α) (ha : a ∈ vals), B ∈ Pa a ha ∧ B ⊆ fib a := by
    intro B hB
    obtain ⟨⟨a, ha⟩, -, hBa⟩ := Finset.mem_biUnion.mp hB
    exact ⟨a, ha, hBa, hPa_union a ha ▸ Finset.subset_biUnion_of_mem id hBa⟩
  have hP_disj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨a₁, ha₁, hBa₁, hsub₁⟩ := hB_mem_fib B₁ hB₁
    obtain ⟨a₂, ha₂, hBa₂, hsub₂⟩ := hB_mem_fib B₂ hB₂
    by_cases ha_eq : a₁ = a₂
    · subst ha_eq; exact hPa_disj a₁ ha₁ B₁ hBa₁ B₂ hBa₂ hne
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact ha_eq (((Finset.mem_filter.mp (hsub₁ hi₁)).2).symm.trans
        (Finset.mem_filter.mp (hsub₂ hi₂)).2)
  have hP_union : P.biUnion id = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    have hki : κ i ∈ vals := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hifib : i ∈ fib (κ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    rw [← hPa_union (κ i) hki] at hifib
    obtain ⟨B, hBa, hiB⟩ := Finset.mem_biUnion.mp hifib
    exact ⟨B, Finset.mem_biUnion.mpr ⟨⟨κ i, hki⟩, Finset.mem_attach _ _, hBa⟩, hiB⟩
  refine ⟨⟨P, fun B hB ↦ by obtain ⟨a, ha, hBa, _⟩ := hB_mem_fib B hB; exact hPa_sz a ha B hBa,
    hP_disj, hP_union⟩, fun B hB i hi j hj ↦ ?_⟩
  obtain ⟨a, _, _, hsub⟩ := hB_mem_fib B hB
  exact ((Finset.mem_filter.mp (hsub hi)).2).trans ((Finset.mem_filter.mp (hsub hj)).2).symm

private lemma sum_biUnion_le_sum_of_nonneg {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (f : ι → Finset β) {g : β → ℝ} (hg : ∀ x ∈ s.biUnion f, 0 ≤ g x) :
    ∑ x ∈ s.biUnion f, g x ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hid := Finset.sum_union_inter (s₁ := f a) (s₂ := t.biUnion f) (f := g)
    have hinter_nn : 0 ≤ ∑ x ∈ f a ∩ t.biUnion f, g x := Finset.sum_nonneg fun x hx ↦
      hg x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
    have ih' := ih fun x hx ↦
      hg x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx)
    linarith

private lemma sum_image_le_sum_of_nonneg {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (f : ι → β) {g : β → ℝ} (hg : ∀ i ∈ s, 0 ≤ g (f i)) :
    ∑ x ∈ s.image f, g x ≤ ∑ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    have ih' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_nn : 0 ≤ g (f a) := hg a (Finset.mem_insert_self a t)
    by_cases hmem : f a ∈ t.image f
    · rw [Finset.insert_eq_of_mem hmem]; linarith
    · rw [Finset.sum_insert hmem]; linarith

private lemma sum_prod_of_no_singleton_le_sum_partitions {m : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset α) {w : α → ℝ} (hw : ∀ k ∈ S, 0 ≤ w k) :
    ∑ κ ∈ (Fintype.piFinset fun _ : Fin m ↦ S).filter (fun κ ↦ ∀ i, ∃ j ≠ i, κ j = κ i),
      ∏ i : Fin m, w (κ i) ≤
      ∑ P : Block23Partition m, ∏ B ∈ P.1, (∑ k ∈ S, w k ^ B.card) := by
  let A : Finset (Fin m → α) :=
    (Fintype.piFinset fun _ : Fin m ↦ S).filter (fun κ ↦ ∀ i, ∃ j ≠ i, κ j = κ i)
  let dom (P : Block23Partition m) : Finset (P.1 → α) := Fintype.piFinset fun _ : P.1 ↦ S
  have hex_block (P : Block23Partition m) (i : Fin m) : ∃ B : P.1, i ∈ B.1 := by
    have hi : i ∈ P.1.biUnion id := by rw [P.2.2.2]; exact Finset.mem_univ i
    obtain ⟨B, hBP, hiB⟩ := Finset.mem_biUnion.mp hi
    exact ⟨⟨B, hBP⟩, hiB⟩
  let lift (P : Block23Partition m) (c : P.1 → α) : Fin m → α :=
    fun i ↦ c (Classical.choose (hex_block P i))
  have hchoose_eq (P : Block23Partition m) {B : P.1} {i : Fin m} (hi : i ∈ B.1) :
      Classical.choose (hex_block P i) = B := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (P.2.2.1 _ (Classical.choose (hex_block P i)).2 _ B.2 (Subtype.coe_ne_coe.mpr hne))
      (Classical.choose_spec (hex_block P i)) hi
  have hA_sub : A ⊆ Finset.univ.biUnion fun P : Block23Partition m ↦ (dom P).image (lift P) := by
    intro κ hκ
    obtain ⟨P, hP_const⟩ := exists_block23Partition_const κ (Finset.mem_filter.mp hκ).2
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ P, Finset.mem_image.mpr ?_⟩
    have hB_ne (B : P.1) : B.1.Nonempty := by
      rcases P.2.1 B.1 B.2 with h2 | h3 <;> exact Finset.card_pos.mp (by omega)
    let c : P.1 → α := fun B ↦ κ (Classical.choose (hB_ne B))
    refine ⟨c, Fintype.mem_piFinset.mpr fun B ↦
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hκ).1 (Classical.choose (hB_ne B)), ?_⟩
    ext i; dsimp only [lift, c]
    let B₀ := Classical.choose (hex_block P i)
    exact hP_const B₀.1 B₀.2 _ (Classical.choose_spec (hB_ne B₀)) i
      (Classical.choose_spec (hex_block P i))
  have hnonneg : ∀ κ ∈ Finset.univ.biUnion fun P : Block23Partition m ↦ (dom P).image (lift P),
      0 ≤ ∏ i : Fin m, w (κ i) := by
    intro κ hκ
    obtain ⟨P, -, hκP⟩ := Finset.mem_biUnion.mp hκ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hκP
    exact Finset.prod_nonneg fun i _ ↦ hw _
      (Fintype.mem_piFinset.mp hc (Classical.choose (hex_block P i)))
  calc ∑ κ ∈ A, ∏ i : Fin m, w (κ i)
      ≤ ∑ κ ∈ Finset.univ.biUnion fun P : Block23Partition m ↦ (dom P).image (lift P),
          ∏ i : Fin m, w (κ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ h _ ↦ hnonneg _ h
    _ ≤ ∑ P : Block23Partition m, ∑ κ ∈ (dom P).image (lift P), ∏ i : Fin m, w (κ i) :=
        sum_biUnion_le_sum_of_nonneg Finset.univ _ hnonneg
    _ ≤ ∑ P : Block23Partition m, ∑ c ∈ dom P, ∏ i : Fin m, w (lift P c i) :=
        Finset.sum_le_sum fun P _ ↦ sum_image_le_sum_of_nonneg (dom P) (lift P) fun c hc ↦
          Finset.prod_nonneg fun i _ ↦ hw _
            (Fintype.mem_piFinset.mp hc (Classical.choose (hex_block P i)))
    _ = ∑ P : Block23Partition m, ∏ B ∈ P.1, (∑ k ∈ S, w k ^ B.card) := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have hprod_eq (c : P.1 → α) :
            ∏ i : Fin m, w (lift P c i) = ∏ B : P.1, w (c B) ^ B.1.card := by
          have huniv :
              (Finset.univ : Finset (Fin m)) = P.1.attach.biUnion (fun B : P.1 ↦ B.1) := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_attach, true_and,
              Subtype.exists, true_iff]
            obtain ⟨B, hiB⟩ := hex_block P i
            exact ⟨B.1, B.2, hiB⟩
          have hdisj_att : (↑P.1.attach : Set P.1).PairwiseDisjoint (fun B : P.1 ↦ B.1) :=
            fun B₁ _ B₂ _ hne ↦ P.2.2.1 _ B₁.2 _ B₂.2 (Subtype.coe_ne_coe.mpr hne)
          conv_lhs => rw [huniv, Finset.prod_biUnion hdisj_att]
          refine Finset.prod_congr rfl fun B _ ↦ ?_
          have h1 : ∏ i ∈ B.1, w (lift P c i) = ∏ _ ∈ B.1, w (c B) :=
            Finset.prod_congr rfl fun i hi ↦ by dsimp only [lift]; rw [hchoose_eq P hi]
          rw [h1, Finset.prod_const]
        simp_rw [hprod_eq]
        rw [← Finset.prod_coe_sort P.1 (fun B ↦ ∑ k ∈ S, w k ^ B.card)]
        simp_rw [← Finset.sum_coe_sort S]
        rw [Fintype.prod_sum]
        symm
        refine Finset.sum_bij (fun (c : P.1 → S) _ ↦ fun B ↦ (c B).1)
          (fun c _ ↦ Fintype.mem_piFinset.mpr fun B ↦ (c B).2)
          (fun c₁ _ c₂ _ heq ↦ funext fun B ↦ Subtype.ext (congrFun heq B))
          (fun c hc ↦ ⟨fun B ↦ ⟨c B, Fintype.mem_piFinset.mp hc B⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)

private lemma prod_block_bound_of_even {m : ℕ} (hm : Even m) {X S₂ S₃ : ℝ}
    (hX : 0 ≤ X) (hS₂_nn : 0 ≤ S₂) (hS₃_nn : 0 ≤ S₃)
    (hS₂ : S₂ ≤ X) (hS₃ : S₃ ≤ Real.sqrt X * X) (P : Block23Partition m) :
    ∏ B ∈ P.1, (if B.card = 2 then S₂ else S₃) ≤ X ^ (m / 2) := by
  let P₂ : Finset (Finset (Fin m)) := P.1.filter fun B ↦ B.card = 2
  let P₃ : Finset (Finset (Fin m)) := P.1.filter fun B ↦ B.card ≠ 2
  have hB3 : ∀ B ∈ P₃, B.card = 3 := fun B hB ↦
    (P.2.1 B (Finset.mem_filter.mp hB).1).resolve_left (Finset.mem_filter.mp hB).2
  have hsum_card : 2 * P₂.card + 3 * P₃.card = m := by
    have htot : ∑ B ∈ P.1, B.card = m := by
      have hcard : (P.1.biUnion fun B ↦ B).card = (Finset.univ : Finset (Fin m)).card :=
        congrArg Finset.card P.2.2.2
      rwa [Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne ↦ P.2.2.1 B₁ hB₁ B₂ hB₂ hne),
        Finset.card_fin] at hcard
    rw [← Finset.sum_filter_add_sum_filter_not P.1 (fun B ↦ B.card = 2)] at htot
    have hs₂ : ∑ B ∈ P₂, B.card = 2 * P₂.card := by
      rw [Finset.sum_congr rfl fun B hB ↦ (Finset.mem_filter.mp hB).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs₃ : ∑ B ∈ P₃, B.card = 3 * P₃.card := by
      rw [Finset.sum_congr rfl fun B hB ↦ hB3 B hB,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs₂, hs₃] at htot; exact htot
  obtain ⟨r, rfl⟩ := hm
  obtain ⟨q, hq⟩ : Even P₃.card := by rw [Nat.even_iff]; omega
  have hdiv : (r + r) / 2 = P₂.card + 3 * q := by omega
  rw [← Finset.prod_filter_mul_prod_filter_not P.1 (fun B ↦ B.card = 2)]
  have hp₂ : ∏ B ∈ P₂, (if B.card = 2 then S₂ else S₃) = S₂ ^ P₂.card := by
    rw [Finset.prod_congr rfl fun B hB ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hB).2 hnot, Finset.prod_const]
  have hp₃ : ∏ B ∈ P₃, (if B.card = 2 then S₂ else S₃) = S₃ ^ P₃.card := by
    rw [Finset.prod_congr rfl fun B hB ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd heq (Finset.mem_filter.mp hB).2, Finset.prod_const]
  rw [hp₂, hp₃, hdiv, pow_add, pow_mul]
  refine mul_le_mul (pow_le_pow_left₀ hS₂_nn hS₂ _) ?_ (pow_nonneg hS₃_nn _) (pow_nonneg hX _)
  calc S₃ ^ P₃.card
      ≤ (Real.sqrt X * X) ^ P₃.card := pow_le_pow_left₀ hS₃_nn hS₃ _
    _ = ((Real.sqrt X * X) ^ 2) ^ q := by rw [hq, ← two_mul, pow_mul]
    _ = (X ^ 3) ^ q := by
        congr 1
        calc (Real.sqrt X * X) ^ 2 = Real.sqrt X ^ 2 * X ^ 2 := by ring
          _ = X * X ^ 2 := by rw [Real.sq_sqrt hX]
          _ = X ^ 3 := by ring

private lemma prod_abs_le_sum_pow {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    ∏ i : Fin m, |x i| ≤ ∑ j : Fin m, |x j| ^ m := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.succ_le_iff.mp hm))
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |x i|) hne
  calc ∏ i : Fin m, |x i|
      ≤ ∏ _ : Fin m, |x j₀| :=
        Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg (x i)) (fun i _ ↦ hj₀ i (Finset.mem_univ i))
    _ = |x j₀| ^ m := by simp
    _ ≤ ∑ j : Fin m, |x j| ^ m :=
        Finset.single_le_sum (s := Finset.univ)
          (fun j _ ↦ pow_nonneg (abs_nonneg (x j)) m) (Finset.mem_univ j₀)

private lemma integral_prod_eq_zero_of_singleton {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : (Fin d → ℕ) → Ω → ℝ}
    (hm : 1 ≤ m) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hmean : ∫ ω, Z 0 ω ∂P = 0)
    (hmom : MemLp (Z 0) m P) (κ : Fin m → (Fin d → ℕ))
    (hsing : ∃ i₀ : Fin m, ∀ j : Fin m, j ≠ i₀ → κ j ≠ κ i₀) :
    ∫ ω, ∏ i : Fin m, Z (κ i) ω ∂P = 0 := by
  obtain ⟨i₀, hi₀⟩ := hsing
  let k₀ : Fin d → ℕ := κ i₀
  let rest : Finset (Fin m) := Finset.univ.erase i₀
  let K : Finset (Fin d → ℕ) := rest.image κ
  have hk₀_notMem : k₀ ∉ K := by
    intro hmem
    obtain ⟨j, hj_rest, hj_eq⟩ := Finset.mem_image.mp hmem
    exact hi₀ j (Finset.ne_of_mem_erase hj_rest) hj_eq
  let c (k : Fin d → ℕ) : ℕ := (rest.filter fun j ↦ κ j = k).card
  have hprod_rest (ω : Ω) : ∏ k ∈ K, Z k ω ^ c k = ∏ j ∈ rest, Z (κ j) ω := by
    dsimp only [K, c]
    rw [← Finset.prod_fiberwise_of_maps_to (g := κ) (t := rest.image κ)
      (fun j hj ↦ Finset.mem_image.mpr ⟨j, hj, rfl⟩)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  have hprod_split (ω : Ω) :
      ∏ i : Fin m, Z (κ i) ω = (∏ k ∈ K, Z k ω ^ c k) * Z k₀ ω := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Z (κ i) ω) (Finset.mem_univ i₀), mul_comm,
      hprod_rest]
  have hZk_aem (k : Fin d → ℕ) : AEMeasurable (Z k) P := (hident k).aemeasurable_fst
  let p (k : Fin d → ℕ) : ℕ := if k = k₀ then 1 else c k
  have hindep_pow : iIndepFun (fun k ω ↦ Z k ω ^ p k) P :=
    (hindep.comp₀ (fun k x ↦ x ^ p k) hZk_aem
      fun k ↦ (continuous_pow (p k)).aemeasurable).congr fun _ ↦ .of_forall fun _ ↦ rfl
  have hindep_prod : IndepFun (∏ k ∈ K, fun ω ↦ Z k ω ^ p k) (fun ω ↦ Z k₀ ω ^ p k₀) P :=
    hindep_pow.indepFun_finsetProd_of_notMem₀
      (fun k ↦ (hZk_aem k).pow_const (p k)) hk₀_notMem
  have hleft_eq : (∏ k ∈ K, fun ω ↦ Z k ω ^ p k) = fun ω ↦ ∏ k ∈ K, Z k ω ^ c k := by
    ext ω; rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [p, show k ≠ k₀ from fun h ↦ hk₀_notMem (h ▸ hk)]
  have hright_eq : (fun ω ↦ Z k₀ ω ^ p k₀) = Z k₀ := by ext ω; simp [p]
  rw [hleft_eq, hright_eq] at hindep_prod
  have hint_Zk₀ : Integrable (Z k₀) P :=
    (hident k₀).integrable_iff.mpr (hmom.integrable (Nat.one_le_cast.mpr hm))
  have hint_rest : Integrable (fun ω ↦ ∏ k ∈ K, Z k ω ^ c k) P := by
    simp_rw [hprod_rest]
    have haesm : AEStronglyMeasurable (fun ω ↦ ∏ j ∈ rest, Z (κ j) ω) P :=
      Finset.aestronglyMeasurable_fun_prod rest fun j _ ↦ (hZk_aem (κ j)).aestronglyMeasurable
    have hmom_pow : Integrable (fun ω ↦ |Z 0 ω| ^ m) P := by
      simpa [Real.norm_eq_abs] using hmom.integrable_norm_pow (by omega)
    have hdom : Integrable (fun ω ↦ 1 + ∑ j ∈ rest, (1 + |Z (κ j) ω| ^ m)) P :=
      (integrable_const (1 : ℝ)).add (integrable_finsetSum _ fun j _ ↦
        (integrable_const (1 : ℝ)).add
          (((hident (κ j)).comp ((continuous_abs.pow m).measurable)).integrable_iff.mpr hmom_pow))
    refine hdom.mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hrest_empty : rest = ∅ := by ext j; simp [rest, Subsingleton.elim j i₀]
      simp [hrest_empty]
    · have hrest_card : rest.card = m - 1 := by
        simp [rest, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
        Finset.exists_max_image rest (fun j ↦ |Z (κ j) ω|) (Finset.card_pos.mp (by omega))
      have hsub_pow : ∏ j ∈ rest, |Z (κ j) ω| ≤ ∑ j ∈ rest, |Z (κ j) ω| ^ (m - 1) := by
        calc ∏ j ∈ rest, |Z (κ j) ω|
            ≤ ∏ _ ∈ rest, |Z (κ j₀) ω| :=
              Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg (Z (κ j) ω)) (fun j hj ↦ hj₀_max j hj)
          _ = |Z (κ j₀) ω| ^ (m - 1) := by rw [Finset.prod_const, hrest_card]
          _ ≤ ∑ j ∈ rest, |Z (κ j) ω| ^ (m - 1) :=
              Finset.single_le_sum (s := rest) (f := fun j ↦ |Z (κ j) ω| ^ (m - 1))
                (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hj₀_mem
      have hsum_le :
          ∑ j ∈ rest, |Z (κ j) ω| ^ (m - 1) ≤ ∑ j ∈ rest, (1 + |Z (κ j) ω| ^ m) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases le_or_gt |Z (κ j) ω| 1 with hle1 | hgt1
        · have : |Z (κ j) ω| ^ (m - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hle1
          linarith [pow_nonneg (abs_nonneg (Z (κ j) ω)) m]
        · have : |Z (κ j) ω| ^ (m - 1) ≤ |Z (κ j) ω| ^ m :=
            pow_le_pow_right₀ hgt1.le (Nat.sub_le m 1)
          linarith
      linarith
  simp_rw [hprod_split]
  rw [hindep_prod.integral_fun_mul_eq_mul_integral
    hint_rest.aestronglyMeasurable hint_Zk₀.aestronglyMeasurable,
    (hident k₀).integral_eq, hmean, mul_zero]

private lemma abs_integral_prod_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : (Fin d → ℕ) → Ω → ℝ}
    (hm : 1 ≤ m) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmom : MemLp (Z 0) m P) (κ : Fin m → (Fin d → ℕ)) :
    |∫ ω, ∏ i : Fin m, Z (κ i) ω ∂P| ≤ (m : ℝ) * ∫ ω, |Z 0 ω| ^ m ∂P := by
  have hmom_pow : Integrable (fun ω ↦ |Z 0 ω| ^ m) P := by
    simpa [Real.norm_eq_abs] using hmom.integrable_norm_pow (by omega)
  have hterm_int (j : Fin m) : Integrable (fun ω ↦ |Z (κ j) ω| ^ m) P :=
    ((hident (κ j)).comp ((continuous_abs.pow m).measurable)).integrable_iff.mpr hmom_pow
  have hdom : Integrable (fun ω ↦ ∑ j : Fin m, |Z (κ j) ω| ^ m) P :=
    integrable_finsetSum _ fun j _ ↦ hterm_int j
  have haesm : AEStronglyMeasurable (fun ω ↦ ∏ i : Fin m, Z (κ i) ω) P :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
      (hident (κ i)).aemeasurable_fst.aestronglyMeasurable
  have hint : Integrable (fun ω ↦ ∏ i : Fin m, Z (κ i) ω) P :=
    hdom.mono' haesm (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact prod_abs_le_sum_pow hm fun i ↦ Z (κ i) ω)
  calc |∫ ω, ∏ i : Fin m, Z (κ i) ω ∂P|
      ≤ ∫ ω, |∏ i : Fin m, Z (κ i) ω| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := P) (fun ω ↦ ∏ i : Fin m, Z (κ i) ω)
    _ ≤ ∫ ω, ∑ j : Fin m, |Z (κ j) ω| ^ m ∂P := by
        refine integral_mono hint.norm hdom fun ω ↦ ?_
        rw [Finset.abs_prod]; exact prod_abs_le_sum_pow hm fun i ↦ Z (κ i) ω
    _ = ∑ j : Fin m, ∫ ω, |Z (κ j) ω| ^ m ∂P := integral_finsetSum _ fun j _ ↦ hterm_int j
    _ = ∑ _ : Fin m, ∫ ω, |Z 0 ω| ^ m ∂P := Finset.sum_congr rfl fun j _ ↦
        ((hident (κ j)).comp ((continuous_abs.pow m).measurable)).integral_eq
    _ = (m : ℝ) * ∫ ω, |Z 0 ω| ^ m ∂P := by simp

private def scaledUnitCube {d : ℕ} (n : ℕ) (k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {u | (n : ℝ) • u ∈ unitCube k}

private lemma measurableSet_scaledUnitCube {d : ℕ} (n : ℕ) (k : Fin d → ℕ) :
    MeasurableSet (scaledUnitCube n k) := by
  have hcont : Continuous fun u : Fin d → ℝ ↦ (n : ℝ) • u := by fun_prop
  exact hcont.measurable (measurableSet_unitCube k)

private lemma indicator_unitCube_smul {d : ℕ} (n : ℕ) (k : Fin d → ℕ) (u : Fin d → ℝ) :
    (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) =
      (scaledUnitCube n k).indicator (fun _ ↦ (1 : ℝ)) u := by
  by_cases hu : u ∈ scaledUnitCube n k
  · have hnu : (n : ℝ) • u ∈ unitCube k := hu
    rw [Set.indicator_of_mem hnu, Set.indicator_of_mem hu]
  · have hnu : (n : ℝ) • u ∉ unitCube k := hu
    rw [Set.indicator_of_notMem hnu, Set.indicator_of_notMem hu]

private lemma disjoint_scaledUnitCube {d : ℕ} (n : ℕ) {k₁ k₂ : Fin d → ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (scaledUnitCube n k₁) (scaledUnitCube n k₂) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  apply hne
  ext i
  have h1 := hu₁ i (Set.mem_univ i)
  have h2 := hu₂ i (Set.mem_univ i)
  have hle1 : k₁ i ≤ k₂ i := Nat.lt_succ_iff.mp (by exact_mod_cast h1.1.trans_lt h2.2)
  have hle2 : k₂ i ≤ k₁ i := Nat.lt_succ_iff.mp (by exact_mod_cast h2.1.trans_lt h1.2)
  exact le_antisymm hle1 hle2

private lemma boxMeasure_real_scaledUnitCube_le {d : ℕ} (T : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin d → ℕ) :
    (boxMeasure T).real (scaledUnitCube n k) ≤ ((n : ℝ)⁻¹) ^ d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : scaledUnitCube n k =
      Set.univ.pi fun i : Fin d ↦ Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n) := by
    ext u
    simp only [scaledUnitCube, unitCube_def, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ico,
      Pi.smul_apply, smul_eq_mul, div_le_iff₀' hn_pos, lt_div_iff₀' hn_pos]
  have hvol : volume (scaledUnitCube n k) = ENNReal.ofReal (((n : ℝ)⁻¹) ^ d) := by
    rw [hset]
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have hcoord (i : Fin d) :
        volume (Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n)) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
      rw [Real.volume_Ico]
      congr 1; field_simp [hn_pos.ne']; ring
    simp_rw [hcoord, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hle : boxMeasure T (scaledUnitCube n k) ≤ ENNReal.ofReal (((n : ℝ)⁻¹) ^ d) := by
    rw [boxMeasure_def, ← hvol]; exact Measure.restrict_apply_le _ _
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end MomentHelpers

/-! ### 2. Proposition 3.1: Moment Bounds for Donsker Kernel Integrals -/

section DonskerMoments

/-- Expansion of the integral $\int_{[0, T]} g(u)\,\theta_n(u, \omega)\,du$ as a finite linear
combination of $Z_k(\omega)$ over $k \in \mathrm{boxIndexSet}\;n\;T$. -/
theorem donskerKernel_integral_eq_sum {d : ℕ} {Ω : Type*} (T : Fin d → ℝ)
    (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) {g : (Fin d → ℝ) → ℝ}
    (hg : MemLp g 2 (boxMeasure T)) (ω : Ω) :
    (∫ u in paramBox T, g u * donskerKernel T Z n u ω) =
      ∑ k ∈ boxIndexSet n T,
        ((n : ℝ) ^ ((d : ℝ) / 2) *
          ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) *
        Z k ω := by
  have hg1 : Integrable g (boxMeasure T) := hg.integrable one_le_two
  have hint_ind (k : Fin d → ℕ) :
      Integrable (fun u ↦ g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u))
        (boxMeasure T) := by
    have heq : (fun u ↦ g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) =
        (scaledUnitCube n k).indicator g := by
      ext u; rw [indicator_unitCube_smul]
      by_cases hu : u ∈ scaledUnitCube n k <;> simp [hu]
    rw [heq]; exact hg1.indicator (measurableSet_scaledUnitCube n k)
  rw [← boxMeasure_def]
  have hrew : (fun u ↦ g u * donskerKernel T Z n u ω) =
      fun u ↦ ∑ k ∈ boxIndexSet n T,
        ((n : ℝ) ^ ((d : ℝ) / 2) * Z k ω) *
          (g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) := by
    ext u; rw [donskerKernel_def, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hrew, integral_finsetSum (boxIndexSet n T)
    (f := fun k u ↦ ((n : ℝ) ^ ((d : ℝ) / 2) * Z k ω) *
      (g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)))
    fun k _ ↦ (hint_ind k).const_mul ((n : ℝ) ^ ((d : ℝ) / 2) * Z k ω)]
  congr 1; ext k
  rw [integral_const_mul]; ring

/-- Cell-wise Cauchy–Schwarz bound for the Donsker projection coefficients of $g \in L^2([0, T])$:
for $n \geq 1$,
$$\left(n^{d/2} \int_{[0, T]} g(u) \mathbf{1}_{[k, k+1)}(n u)\,du\right)^2 \leq
  \int_{[0, T]} \mathbf{1}_{[k, k+1)}(n u) g(u)^2\,du.$$ -/
theorem donskerCellIntegral_sq_le {d : ℕ} (T : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin d → ℕ) {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (boxMeasure T)) :
    ((n : ℝ) ^ ((d : ℝ) / 2) *
      ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) ^ 2 ≤
      ∫ u in paramBox T,
        (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 := by
  rw [← boxMeasure_def]
  let E : Set (Fin d → ℝ) := scaledUnitCube n k
  have hE : MeasurableSet E := measurableSet_scaledUnitCube n k
  have hgE : MemLp (E.indicator g) 2 (boxMeasure T) := hg.indicator hE.nullMeasurableSet
  let f₁ : Lp ℝ 2 (boxMeasure T) :=
    indicatorConstLp 2 hE (measure_ne_top (boxMeasure T) _) (1 : ℝ)
  let f₂ : Lp ℝ 2 (boxMeasure T) := hgE.toLp (E.indicator g)
  have hf₁_coe : ⇑f₁ =ᵐ[boxMeasure T] E.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have hf₂_coe : ⇑f₂ =ᵐ[boxMeasure T] E.indicator g := hgE.coeFn_toLp
  have hinner_eq :
      inner ℝ f₁ f₂ =
        ∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) ∂boxMeasure T := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₁_coe, hf₂_coe] with u hu₁ hu₂
    rw [hu₁, hu₂, RCLike.inner_apply, conj_trivial, indicator_unitCube_smul]
    by_cases hmem : u ∈ E <;> simp [E, hmem]
  have hf₁_norm_sq : ‖f₁‖ ^ 2 = (boxMeasure T).real E := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr :
        (fun u ↦ inner ℝ (f₁ u) (f₁ u)) =ᵐ[boxMeasure T] E.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hf₁_coe] with u hu
      rw [hu, RCLike.inner_apply, conj_trivial]
      by_cases hmem : u ∈ E <;> simp [E, hmem]
    rw [integral_congr_ae hcongr, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have hf₂_norm_sq :
      ‖f₂‖ ^ 2 =
        ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₂_coe] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial, indicator_unitCube_smul]
    by_cases hmem : u ∈ E <;> simp [E, hmem, sq]
  have hcs :
      (∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) ∂boxMeasure T) ^ 2 ≤
        (boxMeasure T).real E *
          ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T := by
    rw [← hinner_eq, ← hf₁_norm_sq, ← hf₂_norm_sq, ← mul_pow, ← sq_abs (inner ℝ f₁ f₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f₁ f₂) 2
  have hpow_n : ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (n : ℝ) ^ d := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((d : ℝ) / 2)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n), Nat.cast_ofNat,
      div_mul_cancel₀ (d : ℝ) two_ne_zero, Real.rpow_natCast]
  have hmeas_le : (n : ℝ) ^ d * (boxMeasure T).real E ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (boxMeasure_real_scaledUnitCube_le T hn k)
      (pow_nonneg (Nat.cast_nonneg n) d)
    have hcancel : (n : ℝ) ^ d * ((n : ℝ)⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_pow]
    exact h1.trans_eq hcancel
  have hrhs_nn :
      0 ≤ ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T :=
    integral_nonneg fun _ ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
  calc ((n : ℝ) ^ ((d : ℝ) / 2) *
        ∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ))
          ((n : ℝ) • u) ∂boxMeasure T) ^ 2
      = (n : ℝ) ^ d *
          (∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ))
            ((n : ℝ) • u) ∂boxMeasure T) ^ 2 := by
        rw [mul_pow, hpow_n]
    _ ≤ (n : ℝ) ^ d * ((boxMeasure T).real E *
          ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T) :=
        mul_le_mul_of_nonneg_left hcs (pow_nonneg (Nat.cast_nonneg n) d)
    _ = ((n : ℝ) ^ d * (boxMeasure T).real E) *
          ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T := by
        ring
    _ ≤ 1 *
          ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T :=
        mul_le_mul_of_nonneg_right hmeas_le hrhs_nn
    _ = _ := one_mul _

/-- Parseval-type $L^2$ bound for the Donsker cell projections of $g \in L^2([0, T])$:
$$\sum_{k \in \mathrm{boxIndexSet}\;n\;T}
  \left(n^{d/2} \int_{[0, T]} g(u)\mathbf{1}_{[k, k+1)}(n u)\,du\right)^2 \leq
  \int_{[0, T]} g(u)^2\,du.$$ -/
theorem sum_donskerCellIntegral_sq_le {d : ℕ} (T : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (boxMeasure T)) :
    ∑ k ∈ boxIndexSet n T,
      ((n : ℝ) ^ ((d : ℝ) / 2) *
        ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) ^ 2 ≤
      ∫ u in paramBox T, g u ^ 2 := by
  have hint_sq : Integrable (fun u ↦ g u ^ 2) (boxMeasure T) := hg.integrable_sq
  have hint_term (k : Fin d → ℕ) :
      Integrable (fun u ↦ (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2)
        (boxMeasure T) := by
    have heq : (fun u ↦ (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2) =
        (scaledUnitCube n k).indicator (fun u ↦ g u ^ 2) := by
      ext u; rw [indicator_unitCube_smul]
      by_cases hu : u ∈ scaledUnitCube n k <;> simp [hu]
    rw [heq]; exact hint_sq.indicator (measurableSet_scaledUnitCube n k)
  calc ∑ k ∈ boxIndexSet n T,
        ((n : ℝ) ^ ((d : ℝ) / 2) *
          ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) ^ 2
      ≤ ∑ k ∈ boxIndexSet n T,
          ∫ u in paramBox T, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ donskerCellIntegral_sq_le T hn k hg
    _ = ∫ u in paramBox T,
          ∑ k ∈ boxIndexSet n T,
            (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 := by
        rw [← boxMeasure_def, integral_finsetSum _ fun k _ ↦ hint_term k]
    _ ≤ ∫ u in paramBox T, g u ^ 2 := by
        rw [← boxMeasure_def]
        refine integral_mono (integrable_finsetSum _ fun k _ ↦ hint_term k) hint_sq fun u ↦ ?_
        rw [← Finset.sum_mul]
        have hsum_ind :
            ∑ k ∈ boxIndexSet n T,
              (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) ≤ 1 := by
          simp_rw [indicator_unitCube_smul]
          by_cases hex : ∃ k ∈ boxIndexSet n T, u ∈ scaledUnitCube n k
          · obtain ⟨k₀, hk₀, huk₀⟩ := hex
            rw [Finset.sum_eq_single k₀]
            · simp [huk₀]
            · intro k _ hkne
              have hnot : u ∉ scaledUnitCube n k := fun huk ↦
                Set.disjoint_left.mp (disjoint_scaledUnitCube n hkne.symm) huk₀ huk
              simp [hnot]
            · intro hnot; exact absurd hk₀ hnot
          · push Not at hex
            rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _]
            exact zero_le_one
        exact mul_le_of_le_one_left (sq_nonneg _) hsum_ind

/-- **Proposition 3.1** ( of `arXiv:2504.00733`):
for any even integer $m \in \mathbb{N}$ and any i.i.d. centered family
$\{Z_k\}_{k \in \mathbb{N}^d}$ with finite $m$-th moment, there exists a positive constant $C > 0$
independent of $n \geq 1$ and $g \in L^2([0, T])$ such that
$$\mathbb{E}\left[\left|\int_{[0, T]} g(u)\,\theta_n(u)\,du\right|^m\right] \leq
  C \left(\int_{[0, T]} g(u)^2\,du\right)^{m / 2}.$$ -/
theorem donskerKernel_integral_moment_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Fin d → ℝ}
    {Z : (Fin d → ℕ) → Ω → ℝ} (hm : Even m)
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hmom : MemLp (Z 0) m P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g : (Fin d → ℝ) → ℝ, MemLp g 2 (boxMeasure T) →
      ∫ ω, |∫ u in paramBox T, g u * donskerKernel T Z n u ω| ^ m ∂P ≤
        C * (∫ u in paramBox T, g u ^ 2) ^ (m / 2) := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let M : ℝ := ∫ ω, |Z 0 ω| ^ m ∂P
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m
  let C : ℝ := (Fintype.card (Block23Partition m) : ℝ) * (m : ℝ) * M + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (Fintype.card (Block23Partition m) : ℝ) * (m : ℝ) * M := by positivity
    linarith
  refine ⟨C, hC_pos, fun n hn g hg ↦ ?_⟩
  let S : Finset (Fin d → ℕ) := boxIndexSet n T
  let I (k : Fin d → ℕ) : ℝ :=
    (n : ℝ) ^ ((d : ℝ) / 2) *
      ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)
  let X : ℝ := ∫ u in paramBox T, g u ^ 2
  have hX_nn : 0 ≤ X := integral_nonneg fun _ ↦ sq_nonneg _
  let dom : Finset (Fin m → (Fin d → ℕ)) := Fintype.piFinset fun _ : Fin m ↦ S
  let A : Finset (Fin m → (Fin d → ℕ)) :=
    dom.filter fun κ ↦ ∀ i : Fin m, ∃ j : Fin m, j ≠ i ∧ κ j = κ i
  have hmom_pow : Integrable (fun ω ↦ |Z 0 ω| ^ m) P := by
    simpa [Real.norm_eq_abs] using hmom.integrable_norm_pow (by omega)
  have hint_prod (κ : Fin m → (Fin d → ℕ)) :
      Integrable (fun ω ↦ ∏ i : Fin m, Z (κ i) ω) P := by
    have hdom : Integrable (fun ω ↦ ∑ j : Fin m, |Z (κ j) ω| ^ m) P :=
      integrable_finsetSum _ fun j _ ↦
        ((hident (κ j)).comp ((continuous_abs.pow m).measurable)).integrable_iff.mpr hmom_pow
    have haesm : AEStronglyMeasurable (fun ω ↦ ∏ i : Fin m, Z (κ i) ω) P :=
      Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
        (hident (κ i)).aemeasurable_fst.aestronglyMeasurable
    exact hdom.mono' haesm (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact prod_abs_le_sum_pow hm_pos fun i ↦ Z (κ i) ω)
  have hexpand (ω : Ω) :
      |∫ u in paramBox T, g u * donskerKernel T Z n u ω| ^ m =
        ∑ κ ∈ dom, (∏ i : Fin m, I (κ i)) * (∏ i : Fin m, Z (κ i) ω) := by
    rw [hm.pow_abs, donskerKernel_integral_eq_sum T Z n hg ω]
    have hpow_sum :
        (∑ k ∈ S, I k * Z k ω) ^ m =
          ∑ κ ∈ dom, ∏ i : Fin m, (I (κ i) * Z (κ i) ω) := by
      have hcard : (∑ k ∈ S, I k * Z k ω) ^ m =
          ∏ _ : Fin m, ∑ k ∈ S, I k * Z k ω := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [hcard, Finset.prod_univ_sum]
    change (∑ k ∈ S, I k * Z k ω) ^ m = _
    rw [hpow_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun κ _ ↦ (hint_prod κ).const_mul _]
  simp_rw [integral_const_mul]
  rw [← Finset.sum_filter_add_sum_filter_not dom
    (fun κ ↦ ∀ i : Fin m, ∃ j : Fin m, j ≠ i ∧ κ j = κ i)]
  have hvanish :
      ∑ κ ∈ dom.filter (fun κ ↦ ¬ ∀ i : Fin m, ∃ j : Fin m, j ≠ i ∧ κ j = κ i),
        (∏ i : Fin m, I (κ i)) * ∫ ω, ∏ i : Fin m, Z (κ i) ω ∂P = 0 := by
    refine Finset.sum_eq_zero fun κ hκ ↦ ?_
    have hnot := (Finset.mem_filter.mp hκ).2
    push Not at hnot
    rw [integral_prod_eq_zero_of_singleton hm_pos hindep hident hmean hmom κ hnot, mul_zero]
  rw [hvanish, add_zero]
  let S₂ : ℝ := ∑ k ∈ S, |I k| ^ 2
  let S₃ : ℝ := ∑ k ∈ S, |I k| ^ 3
  have hS₂_le : S₂ ≤ X := by
    dsimp only [S₂, X]; simp_rw [sq_abs]; exact sum_donskerCellIntegral_sq_le T hn hg
  have hS₃_le : S₃ ≤ Real.sqrt X * X := by
    have hsingle (k : Fin d → ℕ) (hk : k ∈ S) : |I k| ≤ Real.sqrt X := by
      have hsq : |I k| ^ 2 ≤ X :=
        (Finset.single_le_sum (f := fun j ↦ |I j| ^ 2) (fun _ _ ↦ sq_nonneg _) hk).trans hS₂_le
      rw [← Real.sqrt_sq (abs_nonneg (I k))]; exact Real.sqrt_le_sqrt hsq
    calc S₃ = ∑ k ∈ S, |I k| * |I k| ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ k ∈ S, Real.sqrt X * |I k| ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hsingle k hk) (sq_nonneg _)
      _ = Real.sqrt X * S₂ := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt X * X := mul_le_mul_of_nonneg_left hS₂_le (Real.sqrt_nonneg _)
  have hpart_bound (Ppart : Block23Partition m) :
      ∏ B ∈ Ppart.1, (∑ k ∈ S, |I k| ^ B.card) ≤ X ^ (m / 2) := by
    have heq :
        ∏ B ∈ Ppart.1, (∑ k ∈ S, |I k| ^ B.card) =
          ∏ B ∈ Ppart.1, (if B.card = 2 then S₂ else S₃) := by
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      rcases Ppart.2.1 B hB with h2 | h3
      · simp [h2, S₂]
      · simp [h3, S₃]
    rw [heq]
    exact prod_block_bound_of_even hm hX_nn
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) hS₂_le hS₃_le Ppart
  calc ∑ κ ∈ A, (∏ i : Fin m, I (κ i)) * ∫ ω, ∏ i : Fin m, Z (κ i) ω ∂P
      ≤ ∑ κ ∈ A, |(∏ i : Fin m, I (κ i)) * ∫ ω, ∏ i : Fin m, Z (κ i) ω ∂P| :=
        Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ ∑ κ ∈ A, (∏ i : Fin m, |I (κ i)|) * ((m : ℝ) * M) := by
        refine Finset.sum_le_sum fun κ _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (abs_integral_prod_le hm_pos hident hmom κ)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = ((m : ℝ) * M) * ∑ κ ∈ A, ∏ i : Fin m, |I (κ i)| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ((m : ℝ) * M) *
          ∑ Ppart : Block23Partition m, ∏ B ∈ Ppart.1, (∑ k ∈ S, |I k| ^ B.card) :=
        mul_le_mul_of_nonneg_left
          (sum_prod_of_no_singleton_le_sum_partitions S fun _ _ ↦ abs_nonneg _) (by positivity)
    _ ≤ ((m : ℝ) * M) * ∑ _ : Block23Partition m, X ^ (m / 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun Ppart _ ↦ hpart_bound Ppart) (by positivity)
    _ = ((Fintype.card (Block23Partition m) : ℝ) * (m : ℝ) * M) * X ^ (m / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ C * X ^ (m / 2) := by dsimp only [C]; nlinarith [pow_nonneg hX_nn (m / 2)]

end DonskerMoments

end Papers.arxiv_2504_00733
