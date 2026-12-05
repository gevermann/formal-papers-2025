module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Wenjing Liu, "A note on
   Frobenius quotient for prime-power divisor of the exponent of finite groups",
   arXiv:2502.06400, https://arxiv.org/abs/2502.06400. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2502_06400.Defs

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.IndexNormal
import Papers.arxiv_2502_06400.DyadicThreeMetacyclic

/-!
# Formalization Notes: Counterexample and Sharp Repair for Section 3, Case 2(ii)

This module documents and resolves a proof-step discrepancy in Section 3, Case 2(ii) of Shi and Liu
(`main.tex`, line 201, `arXiv:2502.06400`):

> "Let $M$ be a maximal subgroup of $QQ_2$ such that $|QQ_2:M|=3$, then $Q\leq M$. ... Then $M$ is
> the unique maximal subgroup of $QQ_2$ that has index 3. It follows that $N_{QQ_2}(Q)=M$ and then
> $M=Q\times(M\cap Q_2)$ is nilpotent."

In fact, for a fixed Sylow $2$-subgroup $Q \in \mathrm{Syl}_2(G)$, an index-$3$ maximal subgroup
$M < Q Q_2$ need not contain $Q$, need not equal $N_{QQ_2}(Q)$, and need not be the unique
maximal subgroup of $Q Q_2$ of index $3$.

## Main declarations

* `Papers.arxiv_2502_06400.dihedral_three_counterexample`: genuine finite-group counterexample on
  $D_3 \cong S_3$ (`DihedralGroup 3`, order $6$, $\mathrm{mf}_{pp}(D_3) = 2$,
  $Q \in \mathrm{Syl}_2(D_3)$ cyclic non-normal with $|\mathrm{Syl}_2(D_3)| = 3$,
  $Q_2 \in \mathrm{Syl}_3(D_3)$ cyclic normal, $Q \sqcup Q_2 = \top$) exhibiting an index-$3$
  maximal subgroup $M = \langle sr\,1 \rangle$ such that $Q \not\le M$, $M \neq N_{QQ_2}(Q)$, and
  $Q Q_2$ has a second distinct index-$3$ maximal subgroup $M' = Q \neq M$.
* `Papers.arxiv_2502_06400.exists_sylow_le_and_isNilpotent_of_index_three`: sharp repaired
  statement showing that for any finite group $H$ of order $2^m \cdot 3^{m_2}$ ($m, m_2 \ge 1$) with
  cyclic $Q \in \mathrm{Syl}_2(H)$, cyclic normal $Q_2 \in \mathrm{Syl}_3(H)$, and
  $|\mathrm{Syl}_2(H)| = 3$, any index-$3$ subgroup $M \le H$ contains a *conjugate* Sylow
  $2$-subgroup $Q' \in \mathrm{Syl}_2(H)$, satisfies $M = N_H(Q')$ (so
  $M \cap Q_2 = N_H(Q') \cap Q_2$ is the unique maximal subgroup of $Q_2$), and is nilpotent
  (indeed $m_2 = 1$ and $M = Q'$).

## Source correspondence

* `main.tex`, Section 3, Case 2(ii), line 201 (`arXiv:2502.06400`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_06400

/-- Counterexample to the fixed-$Q$ containment, normalizer equality, and uniqueness claim in
Section 3, Case 2(ii) (`main.tex` line 201, `arXiv:2502.06400`): on `DihedralGroup 3` (order
$6$, smallest prime divisor $2$, $\mathrm{mf}_{pp}(D_3) = 2$), there exist a cyclic non-normal
$Q \in \mathrm{Syl}_2(D_3)$ with $|\mathrm{Syl}_2(D_3)| = 3$, a cyclic normal
$Q_2 \in \mathrm{Syl}_3(D_3)$ with $Q \sqcup Q_2 = \top$, and an index-$3$ maximal subgroup
$M < Q \sqcup Q_2$ such that $Q \not\le M$, $M \neq N_{QQ_2}(Q)$, and $Q \sqcup Q_2$ admits a
distinct index-$3$ maximal subgroup $M' \neq M$. -/
theorem dihedral_three_counterexample :
    ∃ (Q : Sylow 2 (DihedralGroup 3)) (Q₂ : Sylow 3 (DihedralGroup 3))
      (M M' : Subgroup (DihedralGroup 3)),
      Nat.card (DihedralGroup 3) = 6 ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card (DihedralGroup 3) → 2 ≤ p) ∧
      maxPrimePowerFrobeniusQuotient (DihedralGroup 3) = 2 ∧
      IsCyclic Q ∧
      ¬ (Q : Subgroup (DihedralGroup 3)).Normal ∧
      Nat.card (Sylow 2 (DihedralGroup 3)) = 3 ∧
      IsCyclic Q₂ ∧
      (Q₂ : Subgroup (DihedralGroup 3)).Normal ∧
      (Q : Subgroup (DihedralGroup 3)) ⊔ (Q₂ : Subgroup (DihedralGroup 3)) = ⊤ ∧
      IsCoatom M ∧ M.index = 3 ∧
      ¬ (Q : Subgroup (DihedralGroup 3)) ≤ M ∧
      M ≠ Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3)) ∧
      IsCoatom M' ∧ M'.index = 3 ∧ M' ≠ M := by
  have hcardD : Nat.card (DihedralGroup 3) = 6 := by
    rw [DihedralGroup.nat_card]
  have ha_ord : orderOf (DihedralGroup.sr 0 : DihedralGroup 3) = 2 := DihedralGroup.orderOf_sr 0
  have hb_ord : orderOf (DihedralGroup.r 1 : DihedralGroup 3) = 3 := DihedralGroup.orderOf_r_one
  have hmax : maxPrimePowerFrobeniusQuotient (DihedralGroup 3) = 2 := by
    have hconj : (DihedralGroup.sr 0 : DihedralGroup 3) * DihedralGroup.r 1 *
        (DihedralGroup.sr 0)⁻¹ =
        (DihedralGroup.r 1) ^ (ZMod.cast ((negOneUnitThree : (ZMod 3)ˣ) : ZMod 3) : ℤ) := by
      rw [val_negOneUnitThree]
      decide
    have hdisj : Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3) ⊓
        Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      have hd1 : Nat.card (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3) ⊓
          Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) :
          Subgroup (DihedralGroup 3)) ∣ 3 := by
        simpa only [Nat.card_zpowers, hb_ord] using
          Subgroup.card_dvd_of_le (inf_le_left :
            Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3) ⊓
              Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) ≤
            Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3))
      have hd2 : Nat.card (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3) ⊓
          Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) :
          Subgroup (DihedralGroup 3)) ∣ 2 := by
        simpa only [Nat.card_zpowers, ha_ord] using
          Subgroup.card_dvd_of_le (inf_le_right :
            Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3) ⊓
              Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) ≤
            Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3))
      exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 2) hd1 hd2
    have hcard_mul : Nat.card (DihedralGroup 3) = 3 * 2 ^ 1 := by
      rw [hcardD]
      norm_num
    let e : DihedralGroup 3 ≃* dyadicThreeMetacyclic 1 le_rfl :=
      (SplitMetacyclicGroup.mulEquivOfOrder (by decide : 3 ≠ 0) (by decide : 2 ^ 1 ≠ 0)
        (negOneUnitThree_pow le_rfl) hb_ord (by simp [ha_ord]) hconj hdisj hcard_mul).symm
    rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e,
      maxPrimePowerFrobeniusQuotient_dyadicThreeMetacyclic]
  have hP2 : IsPGroup 2 (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3)) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, ha_ord, pow_one])
  obtain ⟨Q, hQ_le⟩ := hP2.exists_le_sylow
  have hQ_card : Nat.card Q = 2 := by
    rw [Q.card_eq_multiplicity, hcardD, show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by rfl,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  have hQ_eq : (Q : Subgroup (DihedralGroup 3)) = Subgroup.zpowers (DihedralGroup.sr 0) :=
    (Subgroup.eq_of_le_of_card_ge hQ_le (by rw [Nat.card_zpowers, ha_ord, hQ_card])).symm
  have hP3 : IsPGroup 3 (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 3)) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, hb_ord, pow_one])
  obtain ⟨Q₂, hQ₂_le⟩ := hP3.exists_le_sylow
  have hQ₂_card : Nat.card Q₂ = 3 := by
    rw [Q₂.card_eq_multiplicity, hcardD, show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by rfl,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  have hQ₂_eq : (Q₂ : Subgroup (DihedralGroup 3)) = Subgroup.zpowers (DihedralGroup.r 1) :=
    (Subgroup.eq_of_le_of_card_ge hQ₂_le (by rw [Nat.card_zpowers, hb_ord, hQ₂_card])).symm
  have hQ_cyc : IsCyclic Q := isCyclic_of_surjective
    (MulEquiv.subgroupCongr hQ_eq).symm.toMonoidHom (MulEquiv.subgroupCongr hQ_eq).symm.surjective
  have hQ₂_cyc : IsCyclic Q₂ := isCyclic_of_surjective
    (MulEquiv.subgroupCongr hQ₂_eq).symm.toMonoidHom
    (MulEquiv.subgroupCongr hQ₂_eq).symm.surjective
  have hQ_idx : (Q : Subgroup (DihedralGroup 3)).index = 3 := by
    have hm := (Q : Subgroup (DihedralGroup 3)).card_mul_index
    rw [hQ_card, hcardD] at hm
    omega
  have hQ₂_idx : (Q₂ : Subgroup (DihedralGroup 3)).index = 2 := by
    have hm := (Q₂ : Subgroup (DihedralGroup 3)).card_mul_index
    rw [hQ₂_card, hcardD] at hm
    omega
  have hQ₂_norm : (Q₂ : Subgroup (DihedralGroup 3)).Normal :=
    Subgroup.normal_of_index_eq_two hQ₂_idx
  have hQ_coat : IsCoatom (Q : Subgroup (DihedralGroup 3)) :=
    Subgroup.isCoatom_of_index_prime (by rw [hQ_idx]; exact Nat.prime_three)
  have hnorm_eq_Q :
      Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3)) =
        (Q : Subgroup (DihedralGroup 3)) := by
    rcases eq_or_lt_of_le (Subgroup.le_normalizer :
        (Q : Subgroup (DihedralGroup 3)) ≤
          Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3))) with
      heq | hlt
    · exact heq.symm
    · exfalso
      have htop :
          Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3)) = ⊤ :=
        hQ_coat.2 _ hlt
      have hr1_norm : (DihedralGroup.r 1 : DihedralGroup 3) ∈
          Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3)) :=
        htop ▸ Subgroup.mem_top _
      have hsr0_mem :
          (DihedralGroup.sr 0 : DihedralGroup 3) ∈ (Q : Subgroup (DihedralGroup 3)) := by
        rw [hQ_eq]
        exact Subgroup.mem_zpowers _
      have hconj_mem : DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ ∈
          (Q : Subgroup (DihedralGroup 3)) :=
        (Subgroup.mem_normalizer_iff.mp hr1_norm (DihedralGroup.sr 0)).mp hsr0_mem
      rw [hQ_eq, Subgroup.mem_zpowers_iff] at hconj_mem
      obtain ⟨k, hk⟩ := hconj_mem
      have hk' : (DihedralGroup.sr 0 : DihedralGroup 3) ^ (k % 2) =
          DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ := by
        rw [← hk]
        have h2 : (DihedralGroup.sr 0 : DihedralGroup 3) ^ (2 : ℤ) = 1 := by decide
        have hq : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
        conv_rhs => rw [← hq, zpow_add, zpow_mul, h2, one_zpow, one_mul]
      have h01 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, zpow_zero] at hk'
        exact absurd hk' (by decide)
      · rw [h1, zpow_one] at hk'
        exact absurd hk' (by decide)
  have hQ_not_norm : ¬ (Q : Subgroup (DihedralGroup 3)).Normal := fun hn ↦ by
    have htop := Subgroup.normalizer_eq_top_iff.mpr hn
    rw [hnorm_eq_Q] at htop
    have h1 := hQ_idx
    rw [htop, Subgroup.index_top] at h1
    omega
  have ht3 : Nat.card (Sylow 2 (DihedralGroup 3)) = 3 := by
    rw [Q.card_eq_index_normalizer]
    change (Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) :
      Set (DihedralGroup 3))).index = 3
    rw [hnorm_eq_Q, hQ_idx]
  have hQQ₂_inf : (Q : Subgroup (DihedralGroup 3)) ⊓ (Q₂ : Subgroup (DihedralGroup 3)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_card _).mpr ?_
    have hd1 : Nat.card ((Q : Subgroup (DihedralGroup 3)) ⊓
        (Q₂ : Subgroup (DihedralGroup 3)) : Subgroup (DihedralGroup 3)) ∣ 2 :=
      (Subgroup.card_dvd_of_le (inf_le_left :
        (Q : Subgroup (DihedralGroup 3)) ⊓ (Q₂ : Subgroup (DihedralGroup 3)) ≤
          (Q : Subgroup (DihedralGroup 3)))).trans hQ_card.dvd
    have hd2 : Nat.card ((Q : Subgroup (DihedralGroup 3)) ⊓
        (Q₂ : Subgroup (DihedralGroup 3)) : Subgroup (DihedralGroup 3)) ∣ 3 :=
      (Subgroup.card_dvd_of_le (inf_le_right :
        (Q : Subgroup (DihedralGroup 3)) ⊓ (Q₂ : Subgroup (DihedralGroup 3)) ≤
          (Q₂ : Subgroup (DihedralGroup 3)))).trans hQ₂_card.dvd
    exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 3) hd1 hd2
  have hQQ₂_sup : (Q : Subgroup (DihedralGroup 3)) ⊔ (Q₂ : Subgroup (DihedralGroup 3)) = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    have h1 := Group.card_sup_mul_card_inf_of_normal (Q₂ : Subgroup (DihedralGroup 3))
      (Q : Subgroup (DihedralGroup 3))
    rw [sup_comm, inf_comm, hQQ₂_inf, Subgroup.card_bot, mul_one, hQ_card, hQ₂_card] at h1
    rw [hcardD, h1]
  let M : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr 1)
  have hM_card : Nat.card M = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hM_idx : M.index = 3 := by
    have hm := M.card_mul_index
    rw [hM_card, hcardD] at hm
    omega
  have hM_coat : IsCoatom M :=
    Subgroup.isCoatom_of_index_prime (by rw [hM_idx]; exact Nat.prime_three)
  have hnot_Q_le_M : ¬ (Q : Subgroup (DihedralGroup 3)) ≤ M := by
    intro hle
    have hsr0_M : (DihedralGroup.sr 0 : DihedralGroup 3) ∈ M := hle (by
      rw [hQ_eq]
      exact Subgroup.mem_zpowers _)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hsr0_M
    have hk' : (DihedralGroup.sr 1 : DihedralGroup 3) ^ (k % 2) = DihedralGroup.sr 0 := by
      rw [← hk]
      have h2 : (DihedralGroup.sr 1 : DihedralGroup 3) ^ (2 : ℤ) = 1 := by decide
      have hq : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
      conv_rhs => rw [← hq, zpow_add, zpow_mul, h2, one_zpow, one_mul]
    have h01 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, zpow_zero] at hk'
      exact absurd hk' (by decide)
    · rw [h1, zpow_one] at hk'
      exact absurd hk' (by decide)
  have hM_ne_norm :
      M ≠ Subgroup.normalizer ((Q : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3)) := by
    rw [hnorm_eq_Q]
    intro heq
    exact hnot_Q_le_M heq.ge
  have hQ_ne_M : (Q : Subgroup (DihedralGroup 3)) ≠ M := fun heq ↦ hnot_Q_le_M heq.le
  exact ⟨Q, Q₂, M, (Q : Subgroup (DihedralGroup 3)), hcardD, fun p hp _ ↦ hp.two_le, hmax,
    hQ_cyc, hQ_not_norm, ht3, hQ₂_cyc, hQ₂_norm, hQQ₂_sup, hM_coat, hM_idx, hnot_Q_le_M,
    hM_ne_norm, hQ_coat, hQ_idx, hQ_ne_M⟩

/-- Sharp repair for Section 3, Case 2(ii) (`main.tex` line 201, `arXiv:2502.06400`):
if $H$ has order $2^m \cdot 3^{m_2}$ ($m_2 \ge 1$) with cyclic $Q \in \mathrm{Syl}_2(H)$, cyclic
normal $Q_2 \in \mathrm{Syl}_3(H)$, and $|\mathrm{Syl}_2(H)| = 3$, then any index-$3$ subgroup
$M \le H$ contains a *conjugate* Sylow $2$-subgroup $Q' \in \mathrm{Syl}_2(H)$, satisfies
$M = N_H(Q')$ (so $M \cap Q_2 = N_H(Q') \cap Q_2$ is the unique maximal subgroup of $Q_2$), and
is nilpotent (in fact $m_2 = 1$ and $M = Q'$). -/
theorem exists_sylow_le_and_isNilpotent_of_index_three {H : Type*} [Group H] [Finite H]
    {m m₂ : ℕ} (hm₂ : 1 ≤ m₂) (hcard : Nat.card H = 2 ^ m * 3 ^ m₂)
    (Q : Sylow 2 H) [IsCyclic Q] (Q₂ : Sylow 3 H) [IsCyclic Q₂] [hQ₂_norm : Q₂.Normal]
    (ht3 : Nat.card (Sylow 2 H) = 3) {M : Subgroup H} (hM_idx : M.index = 3) :
    ∃ Q' : Sylow 2 H,
      (Q' : Subgroup H) ≤ M ∧
      M = Subgroup.normalizer ((Q' : Subgroup H) : Set H) ∧
      IsCoatom ((M ⊓ (Q₂ : Subgroup H)).subgroupOf (Q₂ : Subgroup H)) ∧
      Group.IsNilpotent M := by
  have hQ_card : Nat.card Q = 2 ^ m := by
    rw [Q.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero m two_ne_zero)
      (pow_ne_zero m₂ (by decide)), Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp
  have hQ₂_card : Nat.card Q₂ = 3 ^ m₂ := by
    rw [Q₂.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero m two_ne_zero)
      (pow_ne_zero m₂ (by decide)), Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp
  let N : Subgroup H := Subgroup.normalizer ((Q : Subgroup H) : Set H)
  have hN_idx : N.index = 3 := Q.card_eq_index_normalizer.symm.trans ht3
  have hN_card : Nat.card N = 2 ^ m * 3 ^ (m₂ - 1) := by
    have hmul := N.card_mul_index
    rw [hN_idx, hcard,
      show 2 ^ m * 3 ^ m₂ = (2 ^ m * 3 ^ (m₂ - 1)) * 3 by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm₂]] at hmul
    exact Nat.mul_right_cancel (by decide : 0 < 3) hmul
  have hQ₂N_sup : (Q₂ : Subgroup H) ⊔ N = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_)
    have hd2 : 2 ^ m ∣ Nat.card ((Q₂ : Subgroup H) ⊔ N : Subgroup H) :=
      (show 2 ^ m ∣ Nat.card N from hN_card ▸ dvd_mul_right _ _).trans
        (Subgroup.card_dvd_of_le le_sup_right)
    have hd3 : 3 ^ m₂ ∣ Nat.card ((Q₂ : Subgroup H) ⊔ N : Subgroup H) :=
      (show 3 ^ m₂ ∣ Nat.card Q₂ from hQ₂_card ▸ dvd_rfl).trans
        (Subgroup.card_dvd_of_le le_sup_left)
    rw [hcard]
    exact ((by decide : Nat.Coprime 2 3).pow m m₂).mul_dvd_of_dvd_of_dvd hd2 hd3
  have hQ₂N_inf_card : Nat.card ((Q₂ : Subgroup H) ⊓ N : Subgroup H) = 3 ^ (m₂ - 1) := by
    have h1 := Group.card_sup_mul_card_inf_of_normal (Q₂ : Subgroup H) N
    rw [hQ₂N_sup, Subgroup.card_top, hcard, hQ₂_card, hN_card] at h1
    have heq : (2 ^ m * 3 ^ m₂) * Nat.card ((Q₂ : Subgroup H) ⊓ N : Subgroup H) =
        (2 ^ m * 3 ^ m₂) * 3 ^ (m₂ - 1) := h1.trans (by ring)
    exact Nat.mul_left_cancel (mul_pos (pow_pos two_pos m) (pow_pos (by decide : 0 < 3) m₂)) heq
  obtain ⟨a, ha_zpow⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (Q : Subgroup H)).mp inferInstance
  obtain ⟨b, hb_zpow⟩ :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq (Q₂ : Subgroup H)).mp inferInstance
  have ha_ord : orderOf a = 2 ^ m := by rw [← Nat.card_zpowers, ha_zpow, hQ_card]
  have hb_ord : orderOf b = 3 ^ m₂ := by rw [← Nat.card_zpowers, hb_zpow, hQ₂_card]
  have ha_mem_Q : a ∈ (Q : Subgroup H) := ha_zpow ▸ Subgroup.mem_zpowers a
  have hb_mem_Q₂ : b ∈ (Q₂ : Subgroup H) := hb_zpow ▸ Subgroup.mem_zpowers b
  have hb3_mem_Q₂ : b ^ 3 ∈ (Q₂ : Subgroup H) := pow_mem hb_mem_Q₂ 3
  have hb3_ord : orderOf (b ^ 3) = 3 ^ (m₂ - 1) := by
    rw [orderOf_pow' b (by decide), hb_ord,
      Nat.gcd_eq_right (dvd_pow_self 3 (by omega : m₂ ≠ 0)), Nat.pow_div hm₂ (by decide)]
  have hb3_le_inf : Subgroup.zpowers (b ^ 3) ≤ (Q₂ : Subgroup H) ⊓ N := by
    have hsub : (Subgroup.zpowers (b ^ 3)).subgroupOf (Q₂ : Subgroup H) ≤
        ((Q₂ : Subgroup H) ⊓ N).subgroupOf (Q₂ : Subgroup H) := by
      rw [IsCyclic.subgroup_le_iff_card_dvd]
      have hc1 : Nat.card ((Subgroup.zpowers (b ^ 3)).subgroupOf (Q₂ : Subgroup H)) =
          3 ^ (m₂ - 1) := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (Subgroup.zpowers_le.mpr hb3_mem_Q₂)).toEquiv, Nat.card_zpowers, hb3_ord]
      have hc2 : Nat.card (((Q₂ : Subgroup H) ⊓ N).subgroupOf (Q₂ : Subgroup H)) =
          3 ^ (m₂ - 1) := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, hQ₂N_inf_card]
      rw [hc1, hc2]
    intro x hx
    exact hsub (show (⟨x, Subgroup.zpowers_le.mpr hb3_mem_Q₂ hx⟩ : Q₂) ∈
      (Subgroup.zpowers (b ^ 3)).subgroupOf (Q₂ : Subgroup H) from hx)
  have hb3_mem_N : b ^ 3 ∈ N := (hb3_le_inf (Subgroup.mem_zpowers (b ^ 3))).2
  have hb3_comm_a : Commute (b ^ 3) a := by
    have h1 : b ^ 3 * a * (b ^ 3)⁻¹ * a⁻¹ ∈ (Q : Subgroup H) := by
      have hmem := (Subgroup.mem_normalizer_iff.mp hb3_mem_N a).mp ha_mem_Q
      exact (Q : Subgroup H).mul_mem hmem ((Q : Subgroup H).inv_mem ha_mem_Q)
    have h2 : b ^ 3 * a * (b ^ 3)⁻¹ * a⁻¹ ∈ Subgroup.zpowers (b ^ 3) := by
      have hconj_inv : a * (b ^ 3)⁻¹ * a⁻¹ ∈ (Q₂ : Subgroup H) :=
        hQ₂_norm.conj_mem (b ^ 3)⁻¹ (inv_mem hb3_mem_Q₂) a
      have heq : Subgroup.zpowers (a * (b ^ 3)⁻¹ * a⁻¹) = Subgroup.zpowers (b ^ 3) := by
        refine Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq
          (hb_zpow.symm ▸ hconj_inv) (hb_zpow.symm ▸ hb3_mem_Q₂) ?_
        rw [← MulAut.conj_apply a, (MulAut.conj a).orderOf_eq, orderOf_inv]
      have hmem_c : a * (b ^ 3)⁻¹ * a⁻¹ ∈ Subgroup.zpowers (b ^ 3) :=
        heq ▸ Subgroup.mem_zpowers (a * (b ^ 3)⁻¹ * a⁻¹)
      have heq_c : b ^ 3 * a * (b ^ 3)⁻¹ * a⁻¹ = b ^ 3 * (a * (b ^ 3)⁻¹ * a⁻¹) := by group
      rw [heq_c]
      exact (Subgroup.zpowers (b ^ 3)).mul_mem (Subgroup.mem_zpowers (b ^ 3)) hmem_c
    have hinf_bot : Subgroup.zpowers (b ^ 3) ⊓ (Q : Subgroup H) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      have hcop : Nat.Coprime (Nat.card (Subgroup.zpowers (b ^ 3))) (Nat.card Q) := by
        rw [Nat.card_zpowers, hb3_ord, hQ_card]
        exact (by decide : Nat.Coprime 3 2).pow (m₂ - 1) m
      exact Nat.eq_one_of_dvd_coprimes hcop (Subgroup.card_dvd_of_le inf_le_left)
        (Subgroup.card_dvd_of_le inf_le_right)
    have hbot : b ^ 3 * a * (b ^ 3)⁻¹ * a⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hinf_bot ▸ ⟨h2, h1⟩)
    rw [Commute, SemiconjBy]
    calc b ^ 3 * a = (b ^ 3 * a * (b ^ 3)⁻¹ * a⁻¹) * a * b ^ 3 := by group
      _ = 1 * a * b ^ 3 := by rw [hbot]
      _ = a * b ^ 3 := by rw [one_mul]
  have hconj_b_mem : a⁻¹ * b * a ∈ (Q₂ : Subgroup H) := by
    simpa only [inv_inv] using hQ₂_norm.conj_mem b hb_mem_Q₂ a⁻¹
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hb_zpow ▸ hconj_b_mem)
  have hconj_r : a⁻¹ * b * a = b ^ r := hr.symm
  have hdvd_3r : ((3 ^ m₂ : ℕ) : ℤ) ∣ 3 * (r - 1) := by
    have hpow3 : b ^ (3 * r) = b ^ (3 : ℤ) := by
      calc b ^ (3 * r) = b ^ (r * 3) := by rw [mul_comm]
        _ = (b ^ r) ^ (3 : ℤ) := zpow_mul b r 3
        _ = (b ^ r) ^ (3 : ℕ) := zpow_natCast (b ^ r) 3
        _ = (a⁻¹ * b * a) ^ (3 : ℕ) := by rw [hconj_r]
        _ = a⁻¹ * b ^ 3 * a := by
              simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj a⁻¹) b 3).symm
        _ = a⁻¹ * (b ^ 3 * a) := by rw [mul_assoc]
        _ = a⁻¹ * (a * b ^ 3) := by rw [hb3_comm_a.eq]
        _ = b ^ 3 := inv_mul_cancel_left a (b ^ 3)
        _ = b ^ (3 : ℤ) := (zpow_natCast b 3).symm
    have hmod := zpow_eq_zpow_iff_modEq.mp hpow3
    rw [hb_ord, Int.modEq_iff_dvd] at hmod
    have hsub : (3 : ℤ) - 3 * r = -(3 * (r - 1)) := by ring
    rw [hsub] at hmod
    exact Int.dvd_neg.mp hmod
  have hdvd_sq : ((3 ^ m₂ : ℕ) : ℤ) ∣ (r - 1) * (r + 1) := by
    have hpow_2m : b ^ (r ^ (2 ^ m)) = b ^ (1 : ℤ) := by
      have hpow_iter : ∀ k : ℕ, (a⁻¹) ^ k * b * a ^ k = b ^ (r ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc (a⁻¹) ^ (k + 1) * b * a ^ (k + 1)
              = a⁻¹ * ((a⁻¹) ^ k * b * a ^ k) * a := by
                  rw [pow_succ', pow_succ]; group
            _ = a⁻¹ * (b ^ (r ^ k)) * a := by rw [ih]
            _ = (a⁻¹ * b * a) ^ (r ^ k) := by
                  simpa only [MulAut.conj_apply, inv_inv] using
                    map_zpow (MulAut.conj a⁻¹) b (r ^ k)
            _ = (b ^ r) ^ (r ^ k) := by rw [hconj_r]
            _ = b ^ (r * r ^ k) := (zpow_mul b r (r ^ k)).symm
            _ = b ^ (r ^ (k + 1)) := by rw [pow_succ']
      have ha_pow : a ^ (2 ^ m) = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have hainv_pow : (a⁻¹) ^ (2 ^ m) = 1 := by rw [inv_pow, ha_pow, inv_one]
      calc b ^ (r ^ (2 ^ m)) = (a⁻¹) ^ (2 ^ m) * b * a ^ (2 ^ m) := (hpow_iter (2 ^ m)).symm
        _ = 1 * b * 1 := by rw [hainv_pow, ha_pow]
        _ = b ^ (1 : ℤ) := by simp
    have hmod_2m := zpow_eq_zpow_iff_modEq.mp hpow_2m
    rw [hb_ord, Int.modEq_iff_dvd] at hmod_2m
    have hz : NeZero (3 ^ m₂) := ⟨pow_ne_zero m₂ (by decide)⟩
    have hrz : (r : ZMod (3 ^ m₂)) ^ (2 ^ m) = 1 := by
      rw [← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      exact hmod_2m
    have hunit : IsUnit (r : ZMod (3 ^ m₂)) :=
      IsUnit.of_mul_eq_one ((r : ZMod (3 ^ m₂)) ^ (2 ^ m - 1)) (by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m 2 two_pos), hrz])
    obtain ⟨u, hu⟩ := hunit
    have hu_pow : u ^ (2 ^ m) = 1 := by
      apply Units.ext
      push_cast
      rw [hu, hrz]
    have hu_ord_dvd1 : orderOf u ∣ 2 ^ m := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
    have hu_ord_dvd2 : orderOf u ∣ 3 ^ (m₂ - 1) * 2 := by
      have hd := orderOf_dvd_natCard u
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_three hm₂, show 3 - 1 = 2 by rfl] at hd
      exact hd
    have hcop : Nat.Coprime (2 ^ m) (3 ^ (m₂ - 1)) := (by decide : Nat.Coprime 2 3).pow m (m₂ - 1)
    have hu_ord_dvd2' : orderOf u ∣ 2 := by
      have hg : orderOf u ∣ Nat.gcd (2 ^ m) (3 ^ (m₂ - 1) * 2) :=
        Nat.dvd_gcd hu_ord_dvd1 hu_ord_dvd2
      have hgcd : Nat.gcd (2 ^ m) (3 ^ (m₂ - 1) * 2) ∣ 2 := by
        have h1 : Nat.Coprime (Nat.gcd (2 ^ m) (3 ^ (m₂ - 1) * 2)) (3 ^ (m₂ - 1)) :=
          hcop.coprime_dvd_left (Nat.gcd_dvd_left (2 ^ m) (3 ^ (m₂ - 1) * 2))
        exact h1.dvd_of_dvd_mul_left (Nat.gcd_dvd_right (2 ^ m) (3 ^ (m₂ - 1) * 2))
      exact hg.trans hgcd
    have hu_sq : u ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hu_ord_dvd2'
    have hrz_sq : ((r ^ 2 - 1 : ℤ) : ZMod (3 ^ m₂)) = 0 := by
      push_cast
      rw [← hu]
      have hu_val : ((u : ZMod (3 ^ m₂))) ^ 2 = 1 := by simpa using congrArg Units.val hu_sq
      rw [hu_val, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hrz_sq
    rwa [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring] at hrz_sq
  have hnot_dvd : ¬ ((3 ^ m₂ : ℕ) : ℤ) ∣ r - 1 := by
    intro hd
    have hb_eq : b ^ r = b := by
      have hmod : r ≡ (1 : ℤ) [ZMOD ((3 ^ m₂ : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using Int.dvd_neg.mpr hd)
      have hpow_one : b ^ r = b ^ (1 : ℤ) := zpow_eq_zpow_iff_modEq.mpr (hb_ord ▸ hmod)
      simpa only [zpow_one] using hpow_one
    have hab_comm : Commute a b := by
      rw [Commute, SemiconjBy]
      calc a * b = a * (a⁻¹ * b * a) := by rw [hconj_r, hb_eq]
        _ = b * a := by group
    have hcomm_QQ₂ : ∀ x ∈ (Q : Subgroup H), ∀ y ∈ (Q₂ : Subgroup H), Commute x y := by
      intro x hx y hy
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha_zpow.symm ▸ hx)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hb_zpow.symm ▸ hy)
      exact hab_comm.zpow_zpow i j
    have hQ₂_le_N : (Q₂ : Subgroup H) ≤ N := by
      intro y hy
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [(hcomm_QQ₂ x hx y hy).symm.eq, mul_inv_cancel_right]
        exact hx
      · intro hx
        have hc : Commute (y * x * y⁻¹) y := hcomm_QQ₂ (y * x * y⁻¹) hx y hy
        have heq : x = y * x * y⁻¹ := by
          calc x = y⁻¹ * (y * x * y⁻¹) * y := by group
            _ = y⁻¹ * ((y * x * y⁻¹) * y) := by rw [mul_assoc]
            _ = y⁻¹ * (y * (y * x * y⁻¹)) := by rw [hc.eq]
            _ = y * x * y⁻¹ := by group
        exact heq ▸ hx
    have hN_top : N = ⊤ :=
      le_antisymm le_top (hQ₂N_sup ▸ sup_le hQ₂_le_N (le_rfl : N ≤ N))
    rw [hN_top, Subgroup.index_top] at hN_idx
    omega
  have hm₂_eq_1 : m₂ = 1 := by
    by_contra hm₂_ne
    have hm₂_ge2 : 2 ≤ m₂ := by omega
    have hdvd_pred : ((3 ^ (m₂ - 1) : ℕ) : ℤ) ∣ r - 1 := by
      have hpow : (3 ^ m₂ : ℕ) = 3 * 3 ^ (m₂ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm₂]
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat] at hdvd_3r
      exact (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hdvd_3r
    have h3_dvd_sub : (3 : ℤ) ∣ r - 1 :=
      dvd_trans (by exact_mod_cast dvd_pow_self 3 (by omega : m₂ - 1 ≠ 0)) hdvd_pred
    have h3_not_add : ¬ (3 : ℤ) ∣ r + 1 := fun h3a ↦ by
      have h2 : (3 : ℤ) ∣ (r + 1) - (r - 1) := dvd_sub h3a h3_dvd_sub
      rw [show (r + 1) - (r - 1) = (2 : ℤ) by ring] at h2
      omega
    have h3_not_add_nat : ¬ 3 ∣ (r + 1).natAbs := fun h ↦ h3_not_add (Int.natCast_dvd.mpr h)
    have hcop_pow : Nat.Coprime (3 ^ m₂) (r + 1).natAbs :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_add_nat).pow_left m₂
    have hdvd_nat : 3 ^ m₂ ∣ (r - 1).natAbs * (r + 1).natAbs := by
      rw [← Int.natAbs_mul, ← Int.natCast_dvd]
      exact hdvd_sq
    exact hnot_dvd (Int.natCast_dvd.mpr (hcop_pow.dvd_of_dvd_mul_right hdvd_nat))
  have hM_card : Nat.card M = 2 ^ m := by
    have hmul := M.card_mul_index
    rw [hM_idx, hcard, hm₂_eq_1, pow_one] at hmul
    exact Nat.mul_right_cancel (by decide : 0 < 3) hmul
  have hM_pg : IsPGroup 2 M := IsPGroup.of_card hM_card
  obtain ⟨Q', hM_le_Q'⟩ := hM_pg.exists_le_sylow
  have hQ'_card : Nat.card Q' = 2 ^ m := (Nat.card_congr (Q'.equiv Q).toEquiv).trans hQ_card
  have hQ'_eq_M : (Q' : Subgroup H) = M :=
    (Subgroup.eq_of_le_of_card_ge hM_le_Q' (hM_card ▸ hQ'_card.le)).symm
  have hM_le_normQ' : M ≤ Subgroup.normalizer ((Q' : Subgroup H) : Set H) := by
    rw [← hQ'_eq_M]
    exact Subgroup.le_normalizer
  have hnormQ'_idx : (Subgroup.normalizer ((Q' : Subgroup H) : Set H)).index = 3 :=
    Q'.card_eq_index_normalizer.symm.trans ht3
  have hnormQ'_card : Nat.card (Subgroup.normalizer ((Q' : Subgroup H) : Set H)) = 2 ^ m := by
    have hmul := (Subgroup.normalizer ((Q' : Subgroup H) : Set H)).card_mul_index
    rw [hnormQ'_idx, hcard, hm₂_eq_1, pow_one] at hmul
    exact Nat.mul_right_cancel (by decide : 0 < 3) hmul
  have hM_eq_normQ' : M = Subgroup.normalizer ((Q' : Subgroup H) : Set H) :=
    Subgroup.eq_of_le_of_card_ge hM_le_normQ' (hM_card ▸ hnormQ'_card.le)
  have hMQ₂_inf : M ⊓ (Q₂ : Subgroup H) = ⊥ := by
    refine (Subgroup.eq_bot_iff_card _).mpr ?_
    have hcop : Nat.Coprime (Nat.card M) (Nat.card Q₂) := by
      rw [hM_card, hQ₂_card, hm₂_eq_1, pow_one]
      exact (by decide : Nat.Coprime 2 3).pow_left m
    exact Nat.eq_one_of_dvd_coprimes hcop (Subgroup.card_dvd_of_le inf_le_left)
      (Subgroup.card_dvd_of_le inf_le_right)
  have hMQ₂_coat : IsCoatom ((M ⊓ (Q₂ : Subgroup H)).subgroupOf (Q₂ : Subgroup H)) := by
    have hbot : (M ⊓ (Q₂ : Subgroup H)).subgroupOf (Q₂ : Subgroup H) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv, hMQ₂_inf,
        Subgroup.card_bot]
    rw [hbot]
    refine Subgroup.isCoatom_of_index_prime ?_
    rw [Subgroup.index_bot, hQ₂_card, hm₂_eq_1, pow_one]
    exact Nat.prime_three
  exact ⟨Q', hQ'_eq_M.le, hM_eq_normQ', hMQ₂_coat, hM_pg.isNilpotent⟩

end Papers.arxiv_2502_06400

end
