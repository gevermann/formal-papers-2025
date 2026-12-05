module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Petrogradsky, "Dice periodic
   groups", arXiv:2504.00838, https://arxiv.org/abs/2504.00838. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00838.Dice.Periodicity
public import Papers.arxiv_2504_00838.Dice.PeriodicSelfSimilar
public import Mathlib.GroupTheory.PGroup

/-!
# Periodic Self-Similar Dice Groups: Combined Corollary and Concrete Witnesses

This module combines the main periodicity and infiniteness theorems for dice groups
(`Papers.arxiv_2504_00838.Dice.Periodicity`) with the periodic self-similar block-grouping
realization (`Papers.arxiv_2504_00838.Dice.PeriodicSelfSimilar`) to obtain the complete
corollary for periodic dice constructions and full intended-domain witnesses (including constant,
oscillating, and mixed-prime infinite periodic self-similar dice groups).

## Main declarations

* `Papers.arxiv_2504_00838.periodic_diceGroup_selfSimilar_and_periodic`: an $M$-periodic dice
  construction having at least one lucky dice roll in its period produces a finitely generated,
  infinite, self-similar, periodic dice group whose element orders are products of primes from the
  period.
* `Papers.arxiv_2504_00838.c3SqDiceGroup_infinite_selfSimilar_pGroup_three`: concrete constant
  $\mathbf{C}_3^2$ witness producing an infinite finitely generated self-similar $3$-group.
* `Papers.arxiv_2504_00838.oscillatingC3DiceGroup_infinite_selfSimilar_pGroup_three`: concrete
  period-$3$ oscillating $\mathbf{C}_3 / \mathbf{C}_3^2$ witness producing an infinite finitely
  generated self-similar $3$-group.
* `Papers.arxiv_2504_00838.multiPrime23DiceGroup_infinite_selfSimilar_periodic`: concrete
  period-$2$ mixed-prime $\{2, 3\}$ witness producing an infinite finitely generated self-similar
  periodic $\{2, 3\}$-group containing elements of order $2$ and elements of order divisible by $3$.

## Source correspondence

Formalizes the combined corollary on periodic constructions and the concrete examples in the final
remark of `dice-3.tex` (`arXiv:2504.00838`, lines 709–732) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### Combined Corollary for Periodic Dice Constructions -/

/-- If a dice construction `R` is $M$-periodic and has at least one lucky dice roll (condition
**D**) at some step `i₀`, then `R.group` is infinite, finitely generated, admits an injective
self-similar realization in the regular rooted tree automorphism group over level-$M$ prefixes, is
periodic, and every element has order a product of primes occurring in the period
`R.periodicPrimeSet M`. -/
theorem periodic_diceGroup_selfSimilar_and_periodic (R : DiceRoll) {M : ℕ}
    (hper : R.IsPeriodic M) {i₀ : ℕ} (hlucky : IsLuckyD R i₀) :
    Infinite R.group ∧
    Group.FG R.group ∧
    (∃ Φ : SphericalTreeAut R.alphabet 0 →* TreeAut (SphericalPrefix R.alphabet 0 M),
      Function.Injective Φ ∧ TreeAut.IsSelfSimilar (R.group.map Φ) ∧
      Nonempty (R.group ≃* R.group.map Φ)) ∧
    IsMulTorsion R.group ∧
    (∀ g : R.group, IsPrimeSetProduct (R.periodicPrimeSet M) (orderOf g)) := by
  have hper_res := diceGroup_periodic R (R.periodicPrimeSet M)
    (fun _ hq ↦ R.prime_of_mem_periodicPrimeSet hq)
    (fun i ↦ R.mem_periodicPrimeSet_of_isPeriodic hper i)
    (R.exists_ge_isLuckyD_of_periodic hper hlucky)
  exact ⟨diceGroup_infinite R, diceGroup_fg R,
    R.exists_selfSimilar_realization_of_isPeriodic hper, hper_res.1, hper_res.2⟩

/-- Variant of `periodic_diceGroup_selfSimilar_and_periodic` taking a lucky step inside the first
period (`i₀ < M`). -/
theorem periodic_diceGroup_selfSimilar_and_periodic_of_lt (R : DiceRoll) {M : ℕ}
    (hper : R.IsPeriodic M) (hstep : ∃ i₀ < M, IsLuckyD R i₀) :
    Infinite R.group ∧
    Group.FG R.group ∧
    (∃ Φ : SphericalTreeAut R.alphabet 0 →* TreeAut (SphericalPrefix R.alphabet 0 M),
      Function.Injective Φ ∧ TreeAut.IsSelfSimilar (R.group.map Φ) ∧
      Nonempty (R.group ≃* R.group.map Φ)) ∧
    IsMulTorsion R.group ∧
    (∀ g : R.group, IsPrimeSetProduct (R.periodicPrimeSet M) (orderOf g)) := by
  rcases hstep with ⟨i₀, _, hlucky⟩
  exact periodic_diceGroup_selfSimilar_and_periodic R hper hlucky

/-! ### Helper: Single-Prime Smoothness Implies `IsPGroup` -/

private lemma isPGroup_of_isPrimeSetProduct_singleton {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (h : ∀ g : G, IsPrimeSetProduct ({p} : Finset ℕ) (orderOf g)) :
    IsPGroup p G := by
  intro g
  have hpP : ∀ r ∈ ({p} : Finset ℕ), r.Prime := fun r hr ↦ by
    rw [Finset.mem_singleton] at hr; exact hr ▸ hp
  rcases (isPrimeSetProduct_iff_exists_multiset hpP (orderOf g)).mp (h g) with ⟨M, hM, hprod⟩
  refine ⟨M.card, ?_⟩
  have hpow_eq : p ^ M.card = orderOf g := by
    rw [← hprod]
    have hM_eq : M = Multiset.replicate M.card p :=
      Multiset.eq_replicate_card.mpr fun r hr ↦ Finset.mem_singleton.mp (hM r hr)
    conv_rhs => rw [hM_eq, Multiset.prod_replicate]
  rw [hpow_eq, pow_orderOf_eq_one]

/-! ### Full Intended-Domain Witnesses -/

/-- The constant $\mathbf{C}_3^2$ dice group is an infinite, finitely generated, self-similar
$3$-group (acting directly on the regular $9$-ary rooted tree `TreeAut (DiceCube 3 2)`). -/
theorem c3SqDiceGroup_infinite_selfSimilar_pGroup_three :
    Infinite c3SqDiceRoll.group ∧
    Group.FG c3SqDiceRoll.group ∧
    TreeAut.IsSelfSimilar
      (c3SqDiceRoll.group.map
        (c3SqDiceRoll.constAutEquiv
          (fun i ↦ (c3SqDiceRoll_p i).trans (c3SqDiceRoll_p 0).symm)
          (fun i ↦ (c3SqDiceRoll_N i).trans (c3SqDiceRoll_N 0).symm) 0).toMonoidHom) ∧
    IsPGroup 3 c3SqDiceRoll.group ∧
    IsMulTorsion c3SqDiceRoll.group := by
  have hper := periodic_diceGroup_selfSimilar_and_periodic c3SqDiceRoll isPeriodic_c3SqDiceRoll
    (isLuckyDDMin_c3SqDiceRoll 0).isLuckyD
  have hP : c3SqDiceRoll.periodicPrimeSet 1 = {3} := by
    rw [DiceRoll.periodicPrimeSet_def]
    simp [c3SqDiceRoll_p]
  have hp3 : IsPGroup 3 c3SqDiceRoll.group := by
    refine isPGroup_of_isPrimeSetProduct_singleton (by decide) fun g ↦ ?_
    have hg := hper.2.2.2.2 g
    rwa [hP] at hg
  have hss := c3SqDiceRoll.isSelfSimilar_const_diceGroup
    (fun i ↦ (c3SqDiceRoll_p i).trans (c3SqDiceRoll_p 0).symm)
    (fun i ↦ (c3SqDiceRoll_N i).trans (c3SqDiceRoll_N 0).symm)
    c3SqDiceRoll_y_const
  exact ⟨hper.1, hper.2.1, hss, hp3, hper.2.2.2.1⟩

/-- The period-$3$ oscillating $\mathbf{C}_3, \mathbf{C}_3^2, \mathbf{C}_3^2$ dice group is an
infinite, finitely generated, self-similar $3$-group with strictly oscillating cube sizes. -/
theorem oscillatingC3DiceGroup_infinite_selfSimilar_pGroup_three :
    Infinite oscillatingC3DiceRoll.group ∧
    Group.FG oscillatingC3DiceRoll.group ∧
    oscillatingC3DiceRoll.N 0 ≠ oscillatingC3DiceRoll.N 1 ∧
    (∃ Φ : SphericalTreeAut oscillatingC3DiceRoll.alphabet 0 →*
        TreeAut (SphericalPrefix oscillatingC3DiceRoll.alphabet 0 3),
      Function.Injective Φ ∧ TreeAut.IsSelfSimilar (oscillatingC3DiceRoll.group.map Φ)) ∧
    IsPGroup 3 oscillatingC3DiceRoll.group ∧
    IsMulTorsion oscillatingC3DiceRoll.group := by
  have hper := periodic_diceGroup_selfSimilar_and_periodic oscillatingC3DiceRoll
    isPeriodic_oscillatingC3DiceRoll isLuckyD_oscillatingC3DiceRoll_one
  have hP : oscillatingC3DiceRoll.periodicPrimeSet 3 = {3} := by
    rw [DiceRoll.periodicPrimeSet_def]
    ext r
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨k, _, rfl⟩; exact oscillatingC3DiceRoll_p k
    · rintro rfl; exact ⟨0, by decide, oscillatingC3DiceRoll_p 0⟩
  have hp3 : IsPGroup 3 oscillatingC3DiceRoll.group := by
    refine isPGroup_of_isPrimeSetProduct_singleton (by decide) fun g ↦ ?_
    have hg := hper.2.2.2.2 g
    rwa [hP] at hg
  rcases hper.2.2.1 with ⟨Φ, hΦ_inj, hΦ_ss, _⟩
  have hosc : oscillatingC3DiceRoll.N 0 ≠ oscillatingC3DiceRoll.N 1 := by
    rw [oscillatingC3DiceRoll_N_zero, oscillatingC3DiceRoll_N_one]; decide
  exact ⟨hper.1, hper.2.1, hosc, ⟨Φ, hΦ_inj, hΦ_ss⟩, hp3, hper.2.2.2.1⟩

/-- The period-$2$ mixed-prime $\{2, 3\}$ dice group is an infinite, finitely generated,
self-similar periodic $\{2, 3\}$-group that genuinely contains both an element of order $2$ and an
element whose order is divisible by $3$. -/
theorem multiPrime23DiceGroup_infinite_selfSimilar_periodic :
    Infinite multiPrime23DiceRoll.group ∧
    Group.FG multiPrime23DiceRoll.group ∧
    (∃ Φ : SphericalTreeAut multiPrime23DiceRoll.alphabet 0 →*
        TreeAut (SphericalPrefix multiPrime23DiceRoll.alphabet 0 2),
      Function.Injective Φ ∧ TreeAut.IsSelfSimilar (multiPrime23DiceRoll.group.map Φ)) ∧
    IsMulTorsion multiPrime23DiceRoll.group ∧
    (∀ g : multiPrime23DiceRoll.group, IsPrimeSetProduct ({2, 3} : Finset ℕ) (orderOf g)) ∧
    (∃ g₂ : multiPrime23DiceRoll.group, orderOf g₂ = 2) ∧
    (∃ g₃ : multiPrime23DiceRoll.group, 3 ∣ orderOf g₃) := by
  have hper := periodic_diceGroup_selfSimilar_and_periodic multiPrime23DiceRoll
    isPeriodic_multiPrime23DiceRoll isLuckyD_multiPrime23DiceRoll_zero
  have hP : multiPrime23DiceRoll.periodicPrimeSet 2 = {2, 3} := by
    rw [DiceRoll.periodicPrimeSet_def]
    ext r
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact Or.inl multiPrime23DiceRoll_p_zero
      · exact Or.inr multiPrime23DiceRoll_p_one
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, multiPrime23DiceRoll_p_zero⟩
      · exact ⟨1, by decide, multiPrime23DiceRoll_p_one⟩
  have hsmooth : ∀ g : multiPrime23DiceRoll.group,
      IsPrimeSetProduct ({2, 3} : Finset ℕ) (orderOf g) := fun g ↦ by
    have hg := hper.2.2.2.2 g
    rwa [hP] at hg
  rcases hper.2.2.1 with ⟨Φ, hΦ_inj, hΦ_ss, _⟩
  have hg₂ : ∃ g₂ : multiPrime23DiceRoll.group, orderOf g₂ = 2 := by
    let j₀ : Fin (multiPrime23DiceRoll.N 0) := ⟨0, multiPrime23DiceRoll.pos_N 0⟩
    refine ⟨⟨multiPrime23DiceRoll.basisAut 0 j₀,
      by rw [DiceRoll.group_def]; exact multiPrime23DiceRoll.basisAut_mem_groupAt 0 j₀⟩, ?_⟩
    rw [Subgroup.orderOf_mk, multiPrime23DiceRoll.orderOf_basisAut 0 j₀,
      multiPrime23DiceRoll_p_zero]
  have hg₃ : ∃ g₃ : multiPrime23DiceRoll.group, 3 ∣ orderOf g₃ := by
    let w₀ : multiPrime23DiceRoll.group :=
      ⟨multiPrime23DiceRoll.directedAut 0,
        by rw [DiceRoll.group_def]; exact multiPrime23DiceRoll.directedAut_mem_groupAt 0⟩
    refine ⟨w₀, ?_⟩
    let j₁ : Fin (multiPrime23DiceRoll.N 1) := ⟨0, multiPrime23DiceRoll.pos_N 1⟩
    have hpow : (multiPrime23DiceRoll.directedAut 0) ^ (orderOf w₀) = 1 := by
      have h1 : w₀ ^ (orderOf w₀) = 1 := pow_orderOf_eq_one w₀
      exact congrArg Subtype.val h1
    have hsec : ((multiPrime23DiceRoll.directedAut 0) ^ (orderOf w₀)).restrictLetter
        (multiPrime23DiceRoll.y 0 j₁) = 1 := by
      rw [hpow, SphericalTreeAut.one_restrictLetter]
    rw [SphericalTreeAut.restrictLetter_pow_of_firstLevelPerm_eq_one
        (multiPrime23DiceRoll.firstLevelPerm_directedAut 0),
      multiPrime23DiceRoll.restrictLetter_directedAut_y 0 j₁] at hsec
    have hdvd : orderOf (multiPrime23DiceRoll.basisAut 1 j₁) ∣ orderOf w₀ :=
      orderOf_dvd_of_pow_eq_one hsec
    rwa [multiPrime23DiceRoll.orderOf_basisAut 1 j₁, multiPrime23DiceRoll_p_one] at hdvd
  exact ⟨hper.1, hper.2.1, ⟨Φ, hΦ_inj, hΦ_ss⟩, hper.2.2.2.1, hsmooth, hg₂, hg₃⟩

end Papers.arxiv_2504_00838
