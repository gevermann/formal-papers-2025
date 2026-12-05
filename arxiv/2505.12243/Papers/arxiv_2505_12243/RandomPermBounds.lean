module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Adler, Richard M. Karp, Sheldon M.
   Ross, "Improved Bounds on the Probability of a Union and on the Number of Events that Occur",
   arXiv:2505.12243 (v1), https://arxiv.org/abs/2505.12243v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Papers.arxiv_2505_12243.TailBounds

/-!
# Random-Permutation Bonferroni Bounds for $P(X \ge 1)$ (`arXiv:2505.12243v1` Section 3.1)

Formalizes Subsection 3.1 ("An Improved Bound of $P(X \ge 1)$") of Ilan Adler, Richard M. Karp,
and Sheldon M. Ross, *Improved Bounds on the Probability of a Union and on the Number of Events that
Occur* (`arXiv:2505.12243v1`):

- `eq:r1_permu`: the $i = 1$ specialization of `eq:r_max` giving
  $\mathbb{E}[\binom{X-1}{k}] \ge \sum_{r_1 < \cdots < r_k} \max_{r > r_k} P(A_{r_1} \cdots
  A_{r_k} A_r)$, invariant under arbitrary renumberings $A_{\sigma(i)}$ of the events.
- `lem:perm` (Lemma 4): for distinct indices $i_1, \ldots, i_k, j_1, \ldots, j_s \in \alpha$
  with $k \ge 1$ and $s \ge 1$ in a finite linear order $\alpha$, the probability under
  `Equiv.Perm.uniformMeasure α` that $j_s$ is the unique element among $\{j_1, \ldots, j_s\}$
  following all of $i_1, \ldots, i_k$ in the random permutation equals $\frac{k}{(k+s)(k+s-1)}$.
- `lem:w_bound` (Lemma 5): averaging the renumbered inequality (`eq:r1_permu`) over a uniform
  random permutation yields $\mathbb{E}[\binom{X-1}{k}] \ge \mathrm{avgPermTailBound}\,P\,A\,k$.
- `thm:av_perm` (Theorem 5): improved lower (`k` even) and upper (`k` odd) bounds on $P(X \ge 1)$.

## Main declarations

- `Papers.arxiv_2505_12243.expected_sub_one_choose_ge_max_tail`
- `Papers.arxiv_2505_12243.perm_unique_last_after_all_prob`
- `Papers.arxiv_2505_12243.tailMaxInterSum_comp_perm_eq`
- `Papers.arxiv_2505_12243.expected_tailMaxInterSum_comp_perm_eq`
- `Papers.arxiv_2505_12243.unsummed_eq_r2_counterexample`
- `Papers.arxiv_2505_12243.expected_sub_one_choose_ge_avgPermTailBound`
- `Papers.arxiv_2505_12243.bonferroni_avgPerm_lower`
- `Papers.arxiv_2505_12243.bonferroni_avgPerm_upper`

## Source correspondence

- `eq:r1_permu` (`main.tex:216-221`): `expected_sub_one_choose_ge_max_tail`
- `lem:perm` (`main.tex:225-228`): `perm_unique_last_after_all_prob`
- `lem:w_bound` (`main.tex:234-238`): `expected_sub_one_choose_ge_avgPermTailBound`
- `thm:av_perm` (`main.tex:258-262`): `bonferroni_avgPerm_lower`, `bonferroni_avgPerm_upper`

## Formalization Notes

- Proof of Lemma 5 (`main.tex:246`, Eq. `(r2)`): the printed identity equates the expectation for a
  single $k$-tuple $(i_1 < \cdots < i_k)$ to the average over all $(r_1 < \cdots < r_k)$; this
  equality holds after summing over all $i_1 < \cdots < i_k$, formalized in
  `tailMaxInterSum_comp_perm_eq` and `expected_tailMaxInterSum_comp_perm_eq`, while
  `unsummed_eq_r2_counterexample` exhibits the failure of the un-summed single-tuple equation.
  See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_12243

section EqR1AndPermLemma

/-- **Equation (`eq:r1_permu`)** (`main.tex:216-221`): Specialization of `eq:r_max` to `i = 1`,
valid for any permutation reindexing $B_a = A_{\sigma(a)}$ of the events when `1 ≤ k`:
$$\mathbb{E}\!\left[\binom{X-1}{k}\right] \ge \sum_{|R| = k} \max_{t : \forall r \in R,\, r < t}
  P\!\left(\Bigl(\bigcap_{r \in R} A_{\sigma(r)}\Bigr) \cap A_{\sigma(t)}\right).$$ -/
theorem expected_sub_one_choose_ge_max_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n)) :
    tailMaxInterSum P (A ∘ σ) k 1 ≤
      ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P := by
  have hX : ∀ ω, eventCount (A ∘ σ) ω = eventCount A ω := fun ω ↦ by
    simp only [eventCount_apply]
    refine Fintype.sum_equiv σ _ _ fun a ↦ rfl
  have hAσ : ∀ a, MeasurableSet ((A ∘ σ) a) := fun a ↦ hA (σ a)
  have hbound := expected_sub_choose_ge_tailMaxInterSum (P := P) hAσ (k := k) (i := 1)
    (le_refl 1) hk
  simp only [Nat.add_sub_cancel, hX] at hbound
  exact hbound

private lemma exists_argmax_of_set_le_perm {α : Type*} {S : Finset α}
    (hS : S.Nonempty) (p : Equiv.Perm α) [LinearOrder α] :
    ∃ m ∈ S, ∀ x ∈ S, p.symm x ≤ p.symm m :=
  Finset.exists_max_image S (fun x ↦ p.symm x) hS

private lemma perm_piece_card_eq {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (S : Finset α) {a b c d : α} (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
    (hcS : c ∈ S) (hdS : d ∈ S) (hcd : c ≠ d) :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦
        (∀ x ∈ S, x ≠ b → σ.symm x < σ.symm b) ∧
        (∀ x ∈ S, x ≠ b → x ≠ a → σ.symm x < σ.symm a)).card =
      (Finset.univ.filter fun σ : Equiv.Perm α ↦
        (∀ x ∈ S, x ≠ d → σ.symm x < σ.symm d) ∧
        (∀ x ∈ S, x ≠ d → x ≠ c → σ.symm x < σ.symm c)).card := by
  let τ₁ : Equiv.Perm α := Equiv.swap a c
  have hτ₁S : ∀ x, τ₁ x ∈ S ↔ x ∈ S := fun x ↦ by
    simp only [τ₁, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ b) d
  have hτ₁bS : τ₁ b ∈ S := (hτ₁S b).mpr hbS
  have hτ₂S : ∀ x, τ₂ x ∈ S ↔ x ∈ S := fun x ↦ by
    simp only [τ₂, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  let τ : Equiv.Perm α := τ₂ * τ₁
  have hτa : τ a = c := by
    have hne1 : c ≠ τ₁ b := by
      intro h
      apply hab
      have h1 : τ₁ a = c := Equiv.swap_apply_left a c
      exact τ₁.injective (h1.trans h)
    have hne2 : c ≠ d := hcd
    change τ₂ (τ₁ a) = c
    have h1 : τ₁ a = c := Equiv.swap_apply_left a c
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hτb : τ b = d := by
    change τ₂ (τ₁ b) = d
    exact Equiv.swap_apply_left (τ₁ b) d
  have hτS : ∀ x, τ x ∈ S ↔ x ∈ S := fun x ↦ (hτ₂S (τ₁ x)).trans (hτ₁S x)
  have hτ_invS : ∀ x, τ⁻¹ x ∈ S ↔ x ∈ S := fun x ↦ by
    have := hτS (τ⁻¹ x)
    simpa using this.symm
  have hsymm_mul : ∀ x : α, ∀ σ : Equiv.Perm α, (τ * σ).symm x = σ.symm (τ⁻¹ x) :=
    fun _ _ ↦ rfl
  have hsymm_inv_mul : ∀ x : α, ∀ σ : Equiv.Perm α, (τ⁻¹ * σ).symm x = σ.symm (τ x) :=
    fun x σ ↦ by
      change (τ⁻¹ * σ)⁻¹ x = σ⁻¹ (τ x)
      simp [mul_inv_rev]
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨fun x hx hxd ↦ ?_, fun x hx hxd hxc ↦ ?_⟩
    · rw [hsymm_mul, hsymm_mul]
      have hne : τ⁻¹ x ≠ b := fun h ↦
        hxd ((Equiv.apply_symm_apply τ x).symm.trans ((congrArg τ h).trans hτb))
      have hlt := hσ.1 (τ⁻¹ x) ((hτ_invS x).mpr hx) hne
      simpa [← hτb] using hlt
    · rw [hsymm_mul, hsymm_mul]
      have hne1 : τ⁻¹ x ≠ b := fun h ↦
        hxd ((Equiv.apply_symm_apply τ x).symm.trans ((congrArg τ h).trans hτb))
      have hne2 : τ⁻¹ x ≠ a := fun h ↦
        hxc ((Equiv.apply_symm_apply τ x).symm.trans ((congrArg τ h).trans hτa))
      have hlt := hσ.2 (τ⁻¹ x) ((hτ_invS x).mpr hx) hne1 hne2
      simpa [← hτa] using hlt
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨fun x hx hxb ↦ ?_, fun x hx hxb hxa ↦ ?_⟩
    · rw [hsymm_inv_mul, hsymm_inv_mul, hτb]
      exact hσ.1 (τ x) ((hτS x).mpr hx) fun h ↦ hxb (τ.injective (h.trans hτb.symm))
    · rw [hsymm_inv_mul, hsymm_inv_mul, hτa]
      exact hσ.2 (τ x) ((hτS x).mpr hx)
        (fun h ↦ hxb (τ.injective (h.trans hτb.symm)))
        (fun h ↦ hxa (τ.injective (h.trans hτa.symm)))

private def permTopPairPiece {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (S : Finset α) (i₀ j₁ : α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ : Equiv.Perm α ↦
    (∀ x ∈ S, x ≠ j₁ → σ.symm x < σ.symm j₁) ∧
    (∀ x ∈ S, x ≠ j₁ → x ≠ i₀ → σ.symm x < σ.symm i₀)

private lemma permTopPairPiece_card_eq {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (S : Finset α) {a b c d : α} (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
    (hcS : c ∈ S) (hdS : d ∈ S) (hcd : c ≠ d) :
    (permTopPairPiece S a b).card = (permTopPairPiece S c d).card :=
  perm_piece_card_eq S haS hbS hab hcS hdS hcd

private lemma permTopPairPiece_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] (S : Finset α) :
    ((S ×ˢ S).filter (fun p : α × α ↦ p.1 ≠ p.2) : Set (α × α)).PairwiseDisjoint
      fun p ↦ permTopPairPiece S p.1 p.2 := by
  intro p hp q hq hpq
  rw [Function.onFun, Finset.disjoint_left]
  intro σ hσp hσq
  simp only [permTopPairPiece, Finset.mem_filter, Finset.mem_univ, true_and] at hσp hσq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
  have hb : p.2 = q.2 := by
    by_contra hne
    exact lt_asymm (hσp.1 q.2 hq.1.2 (Ne.symm hne)) (hσq.1 p.2 hp.1.2 hne)
  have ha : p.1 = q.1 := by
    by_contra hne
    have h1 : σ.symm q.1 < σ.symm p.1 := hσp.2 q.1 hq.1.1 (hb ▸ hq.2) (Ne.symm hne)
    have h2 : σ.symm p.1 < σ.symm q.1 := hσq.2 p.1 hp.1.1 (hb ▸ hp.2) hne
    exact lt_asymm h1 h2
  exact hpq (Prod.ext ha hb)

private lemma perm_univ_eq_disjiUnion_permTopPairPiece {α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] {S : Finset α} (hS2 : 2 ≤ S.card) :
    (Finset.univ : Finset (Equiv.Perm α)) =
      ((S ×ˢ S).filter fun p : α × α ↦ p.1 ≠ p.2).disjiUnion
        (fun p ↦ permTopPairPiece S p.1 p.2) (permTopPairPiece_pairwiseDisjoint S) := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_disjiUnion, true_iff]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hbS, hb_max⟩ := Finset.exists_max_image S (fun x ↦ σ.symm x) hS_ne
  have hSb_ne : (S.erase b).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbS]; omega)
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (S.erase b) (fun x ↦ σ.symm x) hSb_ne
  have haS : a ∈ S := Finset.mem_of_mem_erase ha_mem
  have hab : a ≠ b := (Finset.mem_erase.mp ha_mem).1
  refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hbS⟩, hab⟩, ?_⟩
  simp only [permTopPairPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun x hx hxb ↦ lt_of_le_of_ne (hb_max x hx) fun h ↦ hxb (σ.symm.injective h),
    fun x hx hxb hxa ↦ lt_of_le_of_ne (ha_max x (Finset.mem_erase.mpr ⟨hxb, hx⟩))
      fun h ↦ hxa (σ.symm.injective h)⟩

private lemma mem_unique_last_iff_exists_topPair {α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] {I J : Finset α} (hIJ : Disjoint I J) (hI : 1 ≤ I.card) {j₀ : α}
    (hj₀ : j₀ ∈ J) (σ : Equiv.Perm α) :
    ((∀ i ∈ I, σ.symm i < σ.symm j₀) ∧
        ∀ j ∈ J, (∀ i ∈ I, σ.symm i < σ.symm j) → j = j₀) ↔
      ∃ i₀ ∈ I, σ ∈ permTopPairPiece (I ∪ J) i₀ j₀ := by
  let S : Finset α := I ∪ J
  have hI_sub : I ⊆ S := Finset.subset_union_left
  have hJ_sub : J ⊆ S := Finset.subset_union_right
  simp only [permTopPairPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have hmax_j₀ : ∀ x ∈ S, x ≠ j₀ → σ.symm x < σ.symm j₀ := fun x hx hxj ↦ by
      rcases Finset.mem_union.mp hx with hxI | hxJ
      · exact h1 x hxI
      · by_contra hle
        push Not at hle
        have hlt : σ.symm j₀ < σ.symm x := lt_of_le_of_ne hle
          (fun h ↦ hxj (σ.symm.injective h).symm)
        have hall : ∀ i ∈ I, σ.symm i < σ.symm x := fun i hi ↦ lt_trans (h1 i hi) hlt
        exact hxj (h2 x hxJ hall)
    let S' : Finset α := S.erase j₀
    have hS'_ne : S'.Nonempty := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      exact ⟨i, Finset.mem_erase.mpr ⟨fun hij ↦ (Finset.disjoint_left.mp hIJ hi) (hij ▸ hj₀),
        Finset.mem_union_left J hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image S' (fun x ↦ σ.symm x) hS'_ne
    have hi₀S : i₀ ∈ S := Finset.mem_of_mem_erase hi₀_mem
    have hi₀_ne : i₀ ≠ j₀ := (Finset.mem_erase.mp hi₀_mem).1
    have hi₀I : i₀ ∈ I := by
      rcases Finset.mem_union.mp hi₀S with hi₀I | hi₀J
      · exact hi₀I
      · exfalso
        have hall : ∀ i ∈ I, σ.symm i < σ.symm i₀ := fun i hi ↦ by
          have hi_ne : i ≠ j₀ := fun h ↦ (Finset.disjoint_left.mp hIJ hi) (h ▸ hj₀)
          have hi_mem : i ∈ S' := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_union_left J hi⟩
          have hle := hi₀_max i hi_mem
          have hine : i ≠ i₀ := fun h ↦ by
            subst h
            exact absurd hi (Finset.disjoint_right.mp hIJ hi₀J)
          exact lt_of_le_of_ne hle fun h ↦ hine (σ.symm.injective h)
        exact hi₀_ne (h2 i₀ hi₀J hall)
    refine ⟨i₀, hi₀I, hmax_j₀, fun x hx hxj hxi ↦ ?_⟩
    have hx_mem : x ∈ S' := Finset.mem_erase.mpr ⟨hxj, hx⟩
    exact lt_of_le_of_ne (hi₀_max x hx_mem) fun h ↦ hxi (σ.symm.injective h)
  · rintro ⟨i₀, hi₀I, hmax_j₀, hmax_i₀⟩
    refine ⟨fun i hi ↦ hmax_j₀ i (hI_sub hi)
      (fun h ↦ (Finset.disjoint_left.mp hIJ hi) (h ▸ hj₀)), fun j hj hall ↦ ?_⟩
    by_contra hjj₀
    have hi₀j : i₀ ≠ j := fun h ↦ (Finset.disjoint_left.mp hIJ hi₀I) (h ▸ hj)
    have hj_lt : σ.symm j < σ.symm i₀ := hmax_i₀ j (hJ_sub hj) hjj₀ hi₀j.symm
    exact lt_asymm (hall i₀ hi₀I) hj_lt

attribute [local irreducible] permTopPairPiece

private lemma permTopPairPiece_left_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] {I J : Finset α} (hIJ : Disjoint I J) {j₀ : α} (hj₀ : j₀ ∈ J) :
    (I : Set α).PairwiseDisjoint fun i₀ ↦ permTopPairPiece (I ∪ J) i₀ j₀ := by
  let S : Finset α := I ∪ J
  have hj₀S : j₀ ∈ S := Finset.mem_union_right I hj₀
  have hI_sub : I ⊆ S := Finset.subset_union_left
  have hdisj := permTopPairPiece_pairwiseDisjoint S
  intro a ha b hb hab
  exact hdisj (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI_sub ha, hj₀S⟩,
      fun h : a = j₀ ↦ (Finset.disjoint_left.mp hIJ ha) (h ▸ hj₀)⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI_sub hb, hj₀S⟩,
      fun h : b = j₀ ↦ (Finset.disjoint_left.mp hIJ hb) (h ▸ hj₀)⟩)
    (fun (h : (a, j₀) = (b, j₀)) ↦ hab (congrArg Prod.fst h))

private lemma card_permTopPairPiece_disjiUnion {α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] {I J : Finset α} (hIJ : Disjoint I J) (hI : 1 ≤ I.card) {j₀ : α}
    (hj₀ : j₀ ∈ J) :
    ((I.disjiUnion (fun i₀ ↦ permTopPairPiece (I ∪ J) i₀ j₀)
        (permTopPairPiece_left_pairwiseDisjoint hIJ hj₀)).card : ℝ) /
      ((Fintype.card α).factorial : ℝ) =
    (I.card : ℝ) / (((I.card : ℝ) + (J.card : ℝ)) * ((I.card : ℝ) + (J.card : ℝ) - 1)) := by
  let S : Finset α := I ∪ J
  have hS_card : S.card = I.card + J.card := Finset.card_union_of_disjoint hIJ
  have hj₀S : j₀ ∈ S := Finset.mem_union_right I hj₀
  have hI_sub : I ⊆ S := Finset.subset_union_left
  have hS2 : 2 ≤ S.card := by
    have : 1 ≤ J.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
    omega
  let pairs : Finset (α × α) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  have huniv := perm_univ_eq_disjiUnion_permTopPairPiece hS2
  obtain ⟨a₀, ha₀I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have ha₀S : a₀ ∈ S := hI_sub ha₀I
  have ha₀j₀ : a₀ ≠ j₀ := fun h ↦ (Finset.disjoint_left.mp hIJ ha₀I) (h ▸ hj₀)
  have hpiece_const : ∀ p ∈ pairs,
      (permTopPairPiece S p.1 p.2).card = (permTopPairPiece S a₀ j₀).card := fun p hp ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    exact permTopPairPiece_card_eq S hp.1.1 hp.1.2 hp.2 ha₀S hj₀S ha₀j₀
  have hfact : (Fintype.card α).factorial =
      pairs.card * (permTopPairPiece S a₀ j₀).card := by
    rw [← Fintype.card_perm, ← Finset.card_univ, huniv, Finset.card_disjiUnion,
      Finset.sum_congr rfl hpiece_const, Finset.sum_const, smul_eq_mul]
  have hpairs_card : pairs.card = S.card * (S.card - 1) := by
    have heq : pairs = S.offDiag := by
      ext p
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, and_assoc]
    rw [heq, Finset.offDiag_card]
    have hmul : S.card * (S.card - 1) + S.card = S.card * S.card := by
      cases hc : S.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    omega
  have hE_card : (I.disjiUnion (fun i₀ ↦ permTopPairPiece S i₀ j₀)
      (permTopPairPiece_left_pairwiseDisjoint hIJ hj₀)).card =
      I.card * (permTopPairPiece S a₀ j₀).card := by
    rw [Finset.card_disjiUnion]
    have hc : ∀ i₀ ∈ I,
        (permTopPairPiece S i₀ j₀).card = (permTopPairPiece S a₀ j₀).card := fun i₀ hi₀ ↦
      permTopPairPiece_card_eq S (hI_sub hi₀) hj₀S
        (fun h ↦ (Finset.disjoint_left.mp hIJ hi₀) (h ▸ hj₀)) ha₀S hj₀S ha₀j₀
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  generalize hc : (permTopPairPiece S a₀ j₀).card = c at hfact hE_card
  rw [hE_card, hfact, hpairs_card, hS_card]
  have hpiece_pos : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfact
    exact Nat.factorial_ne_zero _ hfact
  have hpairs_pos : 0 < ((I.card + J.card : ℕ) : ℝ) * ((I.card + J.card - 1 : ℕ) : ℝ) := by
    have hJ : 1 ≤ J.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
    have h1 : 1 ≤ I.card + J.card := by omega
    have h2 : 1 ≤ I.card + J.card - 1 := by omega
    positivity
  push_cast
  have hpiece_posR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpiece_pos)
  have hsubR : (((I.card + J.card - 1 : ℕ) : ℝ)) = (I.card : ℝ) + (J.card : ℝ) - 1 := by
    have hge : 1 ≤ I.card + J.card := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one]
  rw [← hsubR]
  field_simp [hpiece_posR.ne', hpairs_pos.ne']

/-- **Lemma 4** (`lem:perm`, `main.tex:225-228`):
Given disjoint sets of indices `I` of cardinality `k ≥ 1` and `J` of cardinality `s ≥ 1` inside a
finite type `α` (equipped with `MeasurableSpace (Equiv.Perm α)` and `MeasurableSingletonClass`),
together with a distinguished element `j₀ ∈ J`, the probability under `Equiv.Perm.uniformMeasure α`
that `j₀` is the unique element of `J` to follow all of `I` in the random permutation `σ` (where
element `x` appears at position `σ.symm x`) equals $\frac{k}{(k+s)(k+s-1)}$. -/
theorem perm_unique_last_after_all_prob (α : Type*) [Finite α]
    [LinearOrder α] [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    {I J : Finset α} (hIJ : Disjoint I J) (hI : 1 ≤ I.card) {j₀ : α} (hj₀ : j₀ ∈ J) :
    (Equiv.Perm.uniformMeasure α).real
        {σ : Equiv.Perm α | (∀ i ∈ I, σ.symm i < σ.symm j₀) ∧
          ∀ j ∈ J, (∀ i ∈ I, σ.symm i < σ.symm j) → j = j₀} =
      (I.card : ℝ) / (((I.card : ℝ) + (J.card : ℝ)) * ((I.card : ℝ) + (J.card : ℝ) - 1)) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  have hE_eq : {σ : Equiv.Perm α | (∀ i ∈ I, σ.symm i < σ.symm j₀) ∧
        ∀ j ∈ J, (∀ i ∈ I, σ.symm i < σ.symm j) → j = j₀} =
      ((I.disjiUnion (fun i₀ ↦ permTopPairPiece (I ∪ J) i₀ j₀)
          (permTopPairPiece_left_pairwiseDisjoint hIJ hj₀) : Finset (Equiv.Perm α)) :
        Set (Equiv.Perm α)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_disjiUnion]
    exact mem_unique_last_iff_exists_topPair hIJ hI hj₀ σ
  rw [hE_eq, Equiv.Perm.uniformMeasure_real_finset]
  exact card_permTopPairPiece_disjiUnion hIJ hI hj₀

end EqR1AndPermLemma

section Lemma5AndTheorem5

private lemma perm_max_tail_expectation_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (A : Fin n → Set Ω) (R : Finset (Fin n)) (hR_ne : R.Nonempty)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ : Equiv.Perm (Fin n),
        (if h : ((Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r).Nonempty then
          ((Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r).sup' h
            fun r ↦ P.real ((⋂ i ∈ R, A i) ∩ A r)
        else 0) ∂(Equiv.Perm.uniformMeasure (Fin n)) =
      ∑ s : Fin (Fintype.card {j : Fin n // j ∉ R}),
        kthLargestTailInterProb P A R s *
          ((R.card : ℝ) / (((R.card : ℝ) + ((s : ℕ) + 1)) * ((R.card : ℝ) + (s : ℕ)))) := by
  classical
  let m : ℕ := Fintype.card {j : Fin n // j ∉ R}
  let g : {j : Fin n // j ∉ R} → ℝ := fun j ↦ -P.real ((⋂ i ∈ R, A i) ∩ A j.1)
  let e : Fin m ≃ {j : Fin n // j ∉ R} := (Fintype.equivFin {j : Fin n // j ∉ R}).symm
  let π : Equiv.Perm (Fin m) := Tuple.sort (g ∘ e)
  let seq : Fin m → Fin n := fun s ↦ (e (π s)).1
  have hseq_inj : Function.Injective seq := fun s₁ s₂ h ↦ by
    apply π.injective
    apply e.injective
    exact Subtype.ext h
  have hseq_not_mem : ∀ s : Fin m, seq s ∉ R := fun s ↦ (e (π s)).2
  have hseq_surj : ∀ j : Fin n, j ∉ R → ∃ s : Fin m, seq s = j := fun j hj ↦ by
    obtain ⟨s, hs⟩ := π.surjective (e.symm ⟨j, hj⟩)
    exact ⟨s, by simp [seq, hs]⟩
  have hseq_val : ∀ s : Fin m, P.real ((⋂ i ∈ R, A i) ∩ A (seq s)) =
      kthLargestTailInterProb P A R s := fun s ↦ by
    rw [kthLargestTailInterProb_def, Fintype.orderStatistic_eq_of_equiv e.symm,
      TauCeti.orderStatistic_def]
    simp only [g, Function.comp_apply, Equiv.symm_symm, neg_neg, seq, π]
  have hseq_antitone : Antitone (fun s : Fin m ↦ P.real ((⋂ i ∈ R, A i) ∩ A (seq s))) := by
    intro s₁ s₂ hle
    dsimp only
    rw [hseq_val s₂, hseq_val s₁]
    exact kthLargestTailInterProb_antitone P A R hle
  let E (s : Fin m) : Set (Equiv.Perm (Fin n)) :=
    {σ : Equiv.Perm (Fin n) | (∀ i ∈ R, σ.symm i < σ.symm (seq s)) ∧
      ∀ t : Fin m, t ≤ s → (∀ i ∈ R, σ.symm i < σ.symm (seq t)) → t = s}
  have hE_disj : ∀ s₁ s₂ : Fin m, s₁ ≠ s₂ → Disjoint (E s₁) (E s₂) := fun s₁ s₂ hne ↦ by
    rw [Set.disjoint_left]
    intro σ h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hne (h2.2 s₁ hlt.le h1.1)
    · exact hne.symm (h1.2 s₂ hlt.le h2.1)
  have hpoint : ∀ σ : Equiv.Perm (Fin n),
      (if h : ((Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r).Nonempty then
        ((Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r).sup' h
          fun r ↦ P.real ((⋂ i ∈ R, A i) ∩ A r)
      else 0) =
      ∑ s : Fin m, kthLargestTailInterProb P A R s *
        (E s).indicator (1 : Equiv.Perm (Fin n) → ℝ) σ := by
    intro σ
    let Fσ : Finset (Fin n) := (Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r
    by_cases hne : Fσ.Nonempty
    · have hF_s : ∃ s : Fin m, seq s ∈ Fσ := by
        obtain ⟨r, hr⟩ := hne
        have hrR : r ∉ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2
        obtain ⟨s, hs⟩ := hseq_surj r hrR
        exact ⟨s, hs ▸ hr⟩
      let Sidx : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ seq s ∈ Fσ
      have hSidx_ne : Sidx.Nonempty := by
        obtain ⟨s, hs⟩ := hF_s
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      let s₀ : Fin m := Sidx.min' hSidx_ne
      have hs₀_mem : s₀ ∈ Sidx := Finset.min'_mem Sidx hSidx_ne
      have hs₀_F : seq s₀ ∈ Fσ := (Finset.mem_filter.mp hs₀_mem).2
      have hs₀_E : σ ∈ E s₀ := by
        refine ⟨(Finset.mem_filter.mp hs₀_F).2, fun t hts hall ↦ ?_⟩
        have ht_F : seq t ∈ Fσ := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hseq_not_mem t⟩, hall⟩
        have ht_Sidx : t ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_F⟩
        exact le_antisymm hts (Finset.min'_le Sidx t ht_Sidx)
      have hsup_eq : Fσ.sup' hne (fun r ↦ P.real ((⋂ i ∈ R, A i) ∩ A r)) =
          kthLargestTailInterProb P A R s₀ := by
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]
          intro r hr
          have hrR : r ∉ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2
          obtain ⟨t, rfl⟩ := hseq_surj r hrR
          have hs₀_le : s₀ ≤ t :=
            Finset.min'_le Sidx t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
          rw [← hseq_val s₀]
          exact hseq_antitone hs₀_le
        · rw [← hseq_val s₀]
          exact Finset.le_sup' (fun r ↦ P.real ((⋂ i ∈ R, A i) ∩ A r)) hs₀_F
      have hsum_eq : ∑ s : Fin m,
          kthLargestTailInterProb P A R s * (E s).indicator (1 : Equiv.Perm (Fin n) → ℝ) σ =
          kthLargestTailInterProb P A R s₀ := by
        rw [Finset.sum_eq_single s₀]
        · simp [hs₀_E]
        · intro s _ hsne
          have hnot : σ ∉ E s := fun hσ ↦
            Set.disjoint_left.mp (hE_disj s₀ s hsne.symm) hs₀_E hσ
          simp [hnot]
        · intro hs0; exact absurd (Finset.mem_univ s₀) hs0
      split_ifs with h_if
      · exact hsup_eq.trans hsum_eq.symm
      · exact absurd hne h_if
    · have hnot : ∀ s : Fin m, σ ∉ E s := fun s hσ ↦ by
        apply hne
        exact ⟨seq s, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hseq_not_mem s⟩, hσ.1⟩⟩
      split_ifs with h_if
      · exact absurd h_if hne
      · symm
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hnot s]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun s _ ↦ (Equiv.Perm.integrable_uniformMeasure _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (.of_discrete : MeasurableSet _)]
  congr 1
  let J : Finset (Fin n) := (Finset.univ.filter fun t : Fin m ↦ t ≤ s).image seq
  have hRJ : Disjoint R J := by
    rw [Finset.disjoint_left]
    intro r hr hJ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hseq_not_mem t hr
  have hsJ : seq s ∈ J :=
    Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
  have hJ_card : J.card = (s : ℕ) + 1 := by
    rw [Finset.card_image_of_injective _ hseq_inj]
    have hfilt : (Finset.univ.filter fun t : Fin m ↦ t ≤ s) = Finset.Iic s := by ext t; simp
    rw [hfilt, Fin.card_Iic]
  have hE_eq : E s = {σ : Equiv.Perm (Fin n) | (∀ i ∈ R, σ.symm i < σ.symm (seq s)) ∧
      ∀ j ∈ J, (∀ i ∈ R, σ.symm i < σ.symm j) → j = seq s} := by
    ext σ
    simp only [E, Set.mem_ofPred_eq, J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, forall_exists_index, and_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j t hts htj hall ↦ htj ▸ congrArg seq (h2 t hts (htj ▸ hall))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun t hts hall ↦ hseq_inj (h2 (seq t) t hts rfl hall)⟩
  rw [hE_eq, perm_unique_last_after_all_prob (Fin n) hRJ (Finset.card_pos.mpr hR_ne) hsJ, hJ_card]
  push_cast
  ring

/-- **Permutation reindexing of `tailMaxInterSum` at `i = 1`** (`main.tex:241-246`):
For any permutation `σ : Equiv.Perm (Fin n)`, summing `max_{t > max I} P(A_{σ(I)} ∩ A_{σ(t)})`
over all `k`-element sets `I` equals summing `max_{r following all of R} P(A_R ∩ A_r)` over all
`k`-element sets `R = σ(I)`. -/
theorem tailMaxInterSum_comp_perm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (A : Fin n → Set Ω) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    tailMaxInterSum P (A ∘ σ) k 1 =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if h : ((Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r).Nonempty then
          ((Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r).sup' h
            fun r ↦ P.real ((⋂ i ∈ R, A i) ∩ A r)
        else 0 := by
  classical
  rw [tailMaxInterSum_def, Nat.add_sub_cancel]
  refine Finset.sum_bij (fun I _ ↦ I.image σ) ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, hI.2]⟩
  · intro I₁ _ I₂ _ h
    exact Finset.image_injective σ.injective h
  · intro R hR
    rw [Finset.mem_powersetCard] at hR
    refine ⟨R.image σ.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.symm.injective, hR.2]
    · ext a
      simp only [Finset.mem_image]
      exact ⟨fun ⟨b, ⟨c, hc, hbc⟩, hba⟩ ↦ hba ▸ hbc ▸ (by simpa using hc),
        fun ha ↦ ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩⟩
  · intro I _
    let R : Finset (Fin n) := I.image σ
    let S₁ : Finset (Fin n) := Finset.univ.filter fun t ↦ ∀ i ∈ I, i < t
    let S₂ : Finset (Fin n) := (Finset.univ \ R).filter fun r ↦ ∀ i ∈ R, σ.symm i < σ.symm r
    have hbij : ∀ t : Fin n, (t ∈ S₁ ↔ σ t ∈ S₂) := fun t ↦ by
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, R,
        Finset.mem_image]
      constructor
      · intro ht
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, hit⟩
          exact (ht i hi).ne (σ.injective hit)
        · rintro i ⟨a, ha, rfl⟩
          simpa using ht a ha
      · rintro ⟨_, hr⟩ i hi
        have hlt := hr (σ i) ⟨i, hi, rfl⟩
        simpa using hlt
    have hS_ne : (tailTuples I 1).Nonempty ↔ S₂.Nonempty := by
      constructor
      · rintro ⟨T, hT⟩
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (mem_tailTuples_iff.mp hT).2
        subst ht
        have htS₁ : t ∈ S₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_tailTuples_iff.mp hT).1 t (Finset.mem_singleton_self t)⟩
        exact ⟨σ t, (hbij t).mp htS₁⟩
      · rintro ⟨r, hr⟩
        refine ⟨{σ.symm r}, mem_tailTuples_iff.mpr ⟨fun t ht i hi ↦ ?_, Finset.card_singleton _⟩⟩
        rw [Finset.mem_singleton.mp ht]
        exact (Finset.mem_filter.mp ((hbij (σ.symm r)).mpr (by simpa using hr))).2 i hi
    have hprob : ∀ t : Fin n,
        P.real (⋂ a ∈ I ∪ {t}, (A ∘ σ) a) = P.real ((⋂ i ∈ R, A i) ∩ A (σ t)) := fun t ↦ by
      congr 1
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union, Finset.mem_singleton, R,
        Finset.mem_image, Function.comp_apply]
      constructor
      · intro h
        refine ⟨?_, h t (Or.inr rfl)⟩
        rintro b ⟨a, ha, rfl⟩
        exact h a (Or.inl ha)
      · rintro ⟨hR, hσt⟩ a (haI | rfl)
        · exact hR (σ a) ⟨a, haI, rfl⟩
        · exact hσt
    rw [tailMaxInterProb_def]
    split_ifs with h1 h2 h2
    · refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro T hT
        obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (mem_tailTuples_iff.mp hT).2
        have htS₁ : t ∈ S₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_tailTuples_iff.mp hT).1 t (Finset.mem_singleton_self t)⟩
        rw [hprob t]
        exact Finset.le_sup' (fun r ↦ P.real ((⋂ i ∈ R, A i) ∩ A r)) ((hbij t).mp htS₁)
      · rw [Finset.sup'_le_iff]
        intro r hr
        have hr' : r ∈ S₂ := hr
        have hsr : σ.symm r ∈ S₁ := (hbij (σ.symm r)).mpr (by simpa using hr')
        have hT : ({σ.symm r} : Finset (Fin n)) ∈ tailTuples I 1 :=
          mem_tailTuples_iff.mpr ⟨fun t ht i hi ↦ by
            rw [Finset.mem_singleton.mp ht]
            exact (Finset.mem_filter.mp hsr).2 i hi, Finset.card_singleton _⟩
        have hp := hprob (σ.symm r)
        simp only [Equiv.apply_symm_apply] at hp
        rw [← hp]
        exact Finset.le_sup' (fun T ↦ P.real (⋂ a ∈ I ∪ T, (A ∘ σ) a)) hT
    · exact absurd (hS_ne.mp h1) h2
    · exact absurd (hS_ne.mpr h2) h1
    · rfl

/-- **Repaired summed Eq. `(r2)` expectation identity** (`main.tex:246`):
For `1 ≤ k`, averaging `tailMaxInterSum P (A ∘ σ) k 1` over a uniform random permutation
`σ : Equiv.Perm (Fin n)` equals `avgPermTailBound P A k`. -/
theorem expected_tailMaxInterSum_comp_perm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (A : Fin n → Set Ω) {k : ℕ} (hk : 1 ≤ k)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ : Equiv.Perm (Fin n), tailMaxInterSum P (A ∘ σ) k 1
        ∂(Equiv.Perm.uniformMeasure (Fin n)) =
      avgPermTailBound P A k := by
  simp_rw [tailMaxInterSum_comp_perm_eq A k]
  rw [integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _, avgPermTailBound_def]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hR_card : R.card = k := (Finset.mem_powersetCard.mp hR).2
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  rw [perm_max_tail_expectation_eq A R hR_ne, hR_card]

/-- **Counterexample to un-summed Eq. `(r2)`** (`main.tex:246`):
For $n = 2$, $k = 1$ ($1 \le k < n$) on the probability space `Unit` with `Measure.dirac ()`
and $A_0 = A_1 = \mathrm{Set.univ}$, the fixed $1$-tuple $I = \{1\}$ has empty upper tail
`tailTuples {1} 1 = ∅`, so `tailMaxInterProb P (A ∘ σ) {1} 1 = 0` for every permutation `σ`,
whereas the right-hand side of printed Eq. `(r2)` equals
$\frac{1}{\binom{2}{1}}\,\mathrm{avgPermTailBound}\,P\,A\,1 = \frac{1}{2} \neq 0$. -/
theorem unsummed_eq_r2_counterexample :
    ∃ (n k : ℕ) (P : Measure Unit) (_ : IsProbabilityMeasure P) (A : Fin n → Set Unit)
      (I : Finset (Fin n)),
      1 ≤ k ∧ k < n ∧ (∀ a, MeasurableSet (A a)) ∧
      I ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧
      (∀ σ : Equiv.Perm (Fin n), tailMaxInterProb P (A ∘ σ) I 1 = 0) ∧
      (1 / (n.choose k : ℝ)) * avgPermTailBound P A k ≠ 0 := by
  let P : Measure Unit := Measure.dirac ()
  let A : Fin 2 → Set Unit := fun _ ↦ Set.univ
  refine ⟨2, 1, P, inferInstance, A, {1}, le_rfl, by decide, fun _ ↦ MeasurableSet.univ,
    by decide, fun σ ↦ ?_, ?_⟩
  · have hemp : ¬(tailTuples ({1} : Finset (Fin 2)) 1).Nonempty := by
      rintro ⟨T, hT⟩
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (mem_tailTuples_iff.mp hT).2
      have ht : (1 : Fin 2) < t :=
        (mem_tailTuples_iff.mp hT).1 t (Finset.mem_singleton_self t) 1 (Finset.mem_singleton_self 1)
      fin_cases t <;> contradiction
    exact tailMaxInterProb_of_not_nonempty P (A ∘ σ) hemp
  · have hpos : 0 < avgPermTailBound P A 1 := by
      rw [avgPermTailBound_def]
      refine Finset.sum_pos (fun R hR ↦ Finset.sum_pos (fun s _ ↦ mul_pos ?_ (by positivity)) ?_) ?_
      · rw [Finset.mem_powersetCard] at hR
        have hcard : Fintype.card {j : Fin 2 // j ∉ R} = 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR.2]
        rw [kthLargestTailInterProb_def, neg_pos]
        refine (Fintype.orderStatistic_lt_iff s _ 0).mpr ?_
        obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {j : Fin 2 // j ∉ R})
        have hpos_card : 0 < (Finset.univ.filter fun i : {j : Fin 2 // j ∉ R} ↦
            -P.real ((⋂ r ∈ R, A r) ∩ A i.1) < 0).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [P, A]⟩⟩
        have hs0 : (s : ℕ) = 0 := by omega
        omega
      · rw [Finset.mem_powersetCard] at hR
        have hcard : 0 < Fintype.card {j : Fin 2 // j ∉ R} := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR.2]
          decide
        exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hcard)
      · exact ⟨{0}, by decide⟩
    have hchoose : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
    rw [hchoose]
    linarith

/-- **Lemma 5** (`lem:w_bound`, `main.tex:234-238`):
For `1 ≤ k`,
$$\mathbb{E}\!\left[\binom{X-1}{k}\right]
  \ge \sum_{|R| = k} \sum_{s=1}^{n-k} W_s(R) \frac{k}{(k+s)(k+s-1)}.$$ -/
theorem expected_sub_one_choose_ge_avgPermTailBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k : ℕ} (hk : 1 ≤ k) :
    avgPermTailBound P A k ≤ ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hconst : ∫ _σ : Equiv.Perm (Fin n), ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P
      ∂(Equiv.Perm.uniformMeasure (Fin n)) =
      ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P := by
    simp
  rw [← hconst]
  have hpoint_le : ∀ σ : Equiv.Perm (Fin n),
      tailMaxInterSum P (A ∘ σ) k 1 ≤ ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P :=
    fun σ ↦ expected_sub_one_choose_ge_max_tail hA hk σ
  have havg_le : ∫ σ : Equiv.Perm (Fin n), tailMaxInterSum P (A ∘ σ) k 1
      ∂(Equiv.Perm.uniformMeasure (Fin n)) ≤
      ∫ _σ : Equiv.Perm (Fin n), ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P
        ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
    integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) hpoint_le
  exact (expected_tailMaxInterSum_comp_perm_eq A hk).symm.trans_le havg_le

/-- **Theorem 5 (Lower bound, `k` even)** (`thm:av_perm`, `main.tex:258-261`):
For `1 ≤ k` with `k` even,
$$P(X \ge 1) \ge \sum_{j=1}^k (-1)^{j+1} S_j
  + \sum_{|R| = k} \sum_{s=1}^{n-k} W_s(R) \frac{k}{(k+s)(k+s-1)}.$$ -/
theorem bonferroni_avgPerm_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    bonferroniPartialSum P A 1 k + avgPermTailBound P A k ≤
      P.real {ω | 1 ≤ eventCount A ω} := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA (by decide : 0 < 1) hk]
  have hodd : Odd (1 + k) := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m, by omega⟩
  have hpow : (-1 : ℝ) ^ (1 + k + 1) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul]
  have hsum : ∑ i ∈ Finset.Icc 1 1,
      ((k - i).choose (1 - i) : ℝ) *
        ∫ ω, (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) ∂P =
      ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P := by
    simp [Nat.sub_add_cancel hk]
  rw [hsum]
  exact add_le_add le_rfl (expected_sub_one_choose_ge_avgPermTailBound hA hk)

/-- **Theorem 5 (Upper bound, `k` odd)** (`thm:av_perm`, `main.tex:258-262`):
For `1 ≤ k` with `k` odd,
$$P(X \ge 1) \le \sum_{j=1}^k (-1)^{j+1} S_j
  - \sum_{|R| = k} \sum_{s=1}^{n-k} W_s(R) \frac{k}{(k+s)(k+s-1)}.$$ -/
theorem bonferroni_avgPerm_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {A : Fin n → Set Ω} (hA : ∀ a, MeasurableSet (A a))
    {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    P.real {ω | 1 ≤ eventCount A ω} ≤
      bonferroniPartialSum P A 1 k - avgPermTailBound P A k := by
  rw [prob_eventCount_ge_eq_partial_add_remainder hA (by decide : 0 < 1) hk]
  have heven : Even (1 + k) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m + 1, by omega⟩
  have hpow : (-1 : ℝ) ^ (1 + k + 1) = -1 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, neg_one_mul, sub_eq_add_neg]
  have hsum : ∑ i ∈ Finset.Icc 1 1,
      ((k - i).choose (1 - i) : ℝ) *
        ∫ ω, (Nat.choose (eventCount A ω - i) (k - i + 1) : ℝ) ∂P =
      ∫ ω, (Nat.choose (eventCount A ω - 1) k : ℝ) ∂P := by
    simp [Nat.sub_add_cancel hk]
  rw [hsum]
  exact add_le_add le_rfl (neg_le_neg (expected_sub_one_choose_ge_avgPermTailBound hA hk))

end Lemma5AndTheorem5

end Papers.arxiv_2505_12243
