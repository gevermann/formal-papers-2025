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

public import Papers.arxiv_2502_06400.Defs
public import Papers.arxiv_2502_06400.DyadicThreeMetacyclic
public import Papers.arxiv_2502_06400.SylowBound

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Order.MinMax
import PaperLib.GroupTheory.PGroup.OddCyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Papers.arxiv_2502_06400.FamilyEvaluations
import Papers.arxiv_2502_06400.HallReduction

/-!
# Classification of Finite Groups with Prime-Power Frobenius Quotients at Most $q$

This module completes the formalization of Shi and Liu (`main.tex`,
`arXiv:2502.06400`), proving the complete classification of finite groups $G$ satisfying
$\mathrm{mf}_{pp}(G) \le q$ where $q$ is the smallest prime divisor of $|G|$ (Theorem 1), its
three corollaries on $\mathcal{F}_{pp}(G)$ and cyclicity, and concrete `[Nontrivial]` witnesses
realizing every classification branch and sharpness obstruction.

## Main declarations

* `Papers.arxiv_2502_06400.isPGroup_maxPrimePowerFrobeniusQuotient_le_iff`: Case 1
  classification for finite $q$-groups.
* `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_le_minPrime_iff`: Theorem 1, complete
  if-and-only-if classification of finite groups with
  $\mathrm{mf}_{pp}(G) \le q$, where $q$ is the least prime divisor of $|G|$.
* `Papers.arxiv_2502_06400.maxPrimePowerFrobeniusQuotient_le_iff_spectrum_eq`: Corollary 1,
  $\mathrm{mf}_{pp}(G) \le q \iff \mathcal{F}_{pp}(G) = \{1\} \lor
  \mathcal{F}_{pp}(G) = \{1, q\}$.
* `Papers.arxiv_2502_06400.isCyclic_of_maxPrimePowerFrobeniusQuotient_lt`: Corollary 2,
  $\mathrm{mf}_{pp}(G) < q \implies G$ is cyclic.
* `Papers.arxiv_2502_06400.le_of_primePowerFrobeniusSpectrum_eq_pair`: Corollary 3,
  $\mathcal{F}_{pp}(G) = \{1, f\}$ with $f > 1 \implies f \ge q$.
* `Papers.arxiv_2502_06400.witness_cyclic_six`,
  `Papers.arxiv_2502_06400.witness_abelian_nine`,
  `Papers.arxiv_2502_06400.witness_quaternion_prod_five`,
  `Papers.arxiv_2502_06400.witness_modular_two_sixteen`,
  `Papers.arxiv_2502_06400.witness_modular_three_twentyseven`,
  `Papers.arxiv_2502_06400.witness_dyadicThreeMetacyclic_prod_five`,
  `Papers.arxiv_2502_06400.witness_dihedral_eight_sharp`:
  intended-domain branch witnesses and sharpness example.

## Source correspondence

Citing `main.tex` (`arXiv:2502.06400`):

* `\label{th1}` (Theorem 1): `maxPrimePowerFrobeniusQuotient_le_minPrime_iff`.
* `\label{c1}` (Corollary 1): `maxPrimePowerFrobeniusQuotient_le_iff_spectrum_eq`.
* `\label{c2}` (Corollary 2): `isCyclic_of_maxPrimePowerFrobeniusQuotient_lt`.
* `\label{c3}` (Corollary 3): `le_of_primePowerFrobeniusSpectrum_eq_pair`.
* `\label{s3}` (Section 3, Case 1 and Case 2):
  `isPGroup_maxPrimePowerFrobeniusQuotient_le_iff`.

## Formalization Notes

See `Papers/arxiv_2502_06400/Errata.lean` and `README.md#formalization-notes` for a proof-step
note on Section 3 (Case 2, subcase (ii)) concerning maximal subgroups of index $3$ in $Q Q_2$.
Theorem 1 and Corollaries 1–3 hold unconditionally as stated and are proved below using only the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_06400

private lemma sSup_pair_one_eq {q : ℕ} (hq : 1 ≤ q) : sSup ({1, q} : Set ℕ) = q := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.insert_nonempty 1 {q}) ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact hq
    · exact le_rfl
  · refine le_csSup (Set.Finite.bddAbove (by simp)) ?_
    simp

/-! ### 1. Case 1 Classification for Finite $q$-Groups -/

/-- **Case 1 (finite $q$-group classification)**: for a prime $q$ and a finite $q$-group $G$ of
order $q^m$ ($m \ge 1$), $\mathrm{mf}_{pp}(G) \le q$ if and only if $G$ is isomorphic to
$\mathbb{Z}/q^m\mathbb{Z}$, $(\mathbb{Z}/q^{m-1}\mathbb{Z}) \times (\mathbb{Z}/q\mathbb{Z})$
($m \ge 2$), $Q_8$ ($q = 2$, $m = 3$), $\mathrm{Mod}_{2, m-3}$ ($q = 2$, $m \ge 4$), or
$\mathrm{Mod}_{q, m-3}$ ($q > 2$, $m \ge 3$). -/
theorem isPGroup_maxPrimePowerFrobeniusQuotient_le_iff {G : Type*} [Group G] [Finite G]
    {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) (hcard : Nat.card G = q ^ m) :
    maxPrimePowerFrobeniusQuotient G ≤ q ↔
      Nonempty (G ≃* Multiplicative (ZMod (q ^ m))) ∨
      (2 ≤ m ∧ Nonempty (G ≃* Multiplicative (ZMod (q ^ (m - 1))) × Multiplicative (ZMod q))) ∨
      (q = 2 ∧ m = 3 ∧ Nonempty (G ≃* QuaternionGroup 2)) ∨
      (q = 2 ∧ 4 ≤ m ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (m - 3))) ∨
      (2 < q ∧ 3 ≤ m ∧ Nonempty (G ≃* ModularMaximalCyclicGroup q (m - 3))) := by
  have : Fact q.Prime := ⟨hq⟩
  have hzp : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
  constructor
  · intro hle
    by_cases hcyc : IsCyclic G
    · left
      exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans (mulEquivOfCyclicCardEq
        (by rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))⟩
    · have hm2 : 2 ≤ m := IsPGroup.two_le_of_card_prime_pow_not_isCyclic hq hcard hcyc
      have hG : IsPGroup q G := IsPGroup.of_card hcard
      have : Group.IsNilpotent G := hG.isNilpotent
      obtain ⟨g, hg⟩ := Group.exists_orderOf_eq_exponent_of_finite_of_isNilpotent G
      have hne_card : Monoid.exponent G ≠ q ^ m := fun heq ↦
        hcyc (isCyclic_of_orderOf_eq_card g (hg.trans (heq.trans hcard.symm)))
      have hexp_dvd : Monoid.exponent G ∣ q ^ m := hcard ▸ Group.exponent_dvd_nat_card
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hq).mp hexp_dvd
      have hr_lt : r < m := lt_of_le_of_ne hr_le fun hrm ↦ hne_card (hr_eq.trans (by rw [hrm]))
      have hcard_gt : 1 < Nat.card G := by
        rw [hcard]
        exact one_lt_pow₀ hq.one_lt (by omega)
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hcard_gt
      have hexp_gt : 1 < Monoid.exponent G := Monoid.one_lt_exponent
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero] at hr_eq
        omega
      have hexp_pp : IsPrimePow (Monoid.exponent G) := by
        rw [hr_eq]
        exact hq.isPrimePow.pow (by omega)
      have hle_exp : Monoid.exponentType G (Monoid.exponent G) ≤ q * Monoid.exponent G :=
        exponentType_le_mul_of_maxPrimePower_le (Or.inr hexp_pp) dvd_rfl hle
      have hcard_eq_expType : Nat.card G = Monoid.exponentType G (Monoid.exponent G) := by
        rw [Monoid.exponentType_def]
        have huniv : Monoid.powSolSet (Monoid.exponent G) G = Set.univ := by
          ext x
          simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
          exact Monoid.pow_exponent_eq_one x
        rw [huniv]
        exact (Nat.card_congr (Equiv.Set.univ G)).symm
      rw [← hcard_eq_expType, hcard, hr_eq, ← pow_succ'] at hle_exp
      have hm_le_r1 : m ≤ r + 1 := (Nat.pow_le_pow_iff_right hq.one_lt).mp hle_exp
      have hr_eq_pred : r = m - 1 := by omega
      have hexp_eq : Monoid.exponent G = q ^ (m - 1) := by rw [hr_eq, hr_eq_pred]
      obtain ⟨A, hA_cyc, hA_idx⟩ :=
        IsPGroup.exists_isCyclic_index_eq_prime_of_exponent_eq hq hcard hcyc hexp_eq
      rcases IsPGroup.nonempty_mulEquiv_of_card_prime_pow_of_index_eq hq hcard hcyc hA_idx with
        ⟨_, ⟨e⟩⟩ | ⟨hq2, hm3, ⟨e⟩⟩ | ⟨rfl, hm4, ⟨e⟩⟩ | ⟨rfl, hm3, ⟨e⟩⟩ |
          ⟨rfl, hm3, ⟨e⟩⟩ | ⟨rfl, hm4, ⟨e⟩⟩
      · right; left
        exact ⟨hm2, ⟨e.trans MulEquiv.prodComm⟩⟩
      · right; right; right; right
        exact ⟨Nat.lt_of_le_of_ne hq.two_le hq2.symm, hm3, ⟨e⟩⟩
      · right; right; right; left
        exact ⟨rfl, hm4, ⟨e⟩⟩
      · exfalso
        have h2m : 2 ≤ m - 1 := by omega
        have hlt := mulEquiv_maxPrimePowerFrobeniusQuotient_eq e ▸
          dihedral_two_lt_maxPrimePowerFrobeniusQuotient_two_pow h2m
        omega
      · by_cases hm3_eq : m = 3
        · subst hm3_eq
          right; right; left
          exact ⟨rfl, rfl, ⟨e⟩⟩
        · exfalso
          have h2m : 2 ≤ m - 2 := by omega
          have hlt := mulEquiv_maxPrimePowerFrobeniusQuotient_eq e ▸
            quaternion_two_lt_maxPrimePowerFrobeniusQuotient_two_pow h2m
          omega
      · exfalso
        have hlt := mulEquiv_maxPrimePowerFrobeniusQuotient_eq e ▸
          semidihedral_two_lt_maxPrimePowerFrobeniusQuotient (m - 4)
        omega
  · rintro (h | ⟨hm2, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, hm4, h⟩ | ⟨hq2, hm3, h⟩)
    · obtain ⟨e⟩ := h
      rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e, maxPrimePowerFrobeniusQuotient_of_isCyclic]
      exact hq.one_le
    · obtain ⟨e⟩ := h
      rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e,
        maxPrimePowerFrobeniusQuotient_multiplicative_zmod_pow_prod hq hm2]
    · obtain ⟨e⟩ := h
      rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e,
        quaternion_maxPrimePowerFrobeniusQuotient_two]
    · obtain ⟨e⟩ := h
      rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e,
        modular_maxPrimePowerFrobeniusQuotient_eq Nat.prime_two (Or.inr (by omega))]
    · obtain ⟨e⟩ := h
      rw [mulEquiv_maxPrimePowerFrobeniusQuotient_eq e,
        modular_maxPrimePowerFrobeniusQuotient_eq hq (Or.inl hq2.ne')]

/-! ### 2. Main Theorem and Corollaries -/

/-- **Theorem 1**: let $G$ be a finite group, $q$ the smallest prime divisor of
$|G|$, and $Q \in \mathrm{Syl}_q(G)$. Then $\mathrm{mf}_{pp}(G) \le q$ if and only if either:
1. $G = Q \times R$ where $R$ is a cyclic normal $q'$-Hall subgroup of $G$ and $Q$ is isomorphic to
   $C_{q^m}$ ($m \ge 1$), $C_{q^{m-1}} \times C_q$ ($m \ge 2$), $Q_8$ ($q = 2$, $m = 3$),
   $\mathrm{Mod}_{2, m-3}$ ($q = 2$, $m \ge 4$), or $\mathrm{Mod}_{q, m-3}$ ($q > 2$, $m \ge 3$); or
2. $G \simeq^* (C_3 \rtimes C_{2^m}) \times C_t$ with $m \ge 1$, $t \ge 1$, and $\gcd(t, 6) = 1$
   (forcing $q = 2$). -/
theorem maxPrimePowerFrobeniusQuotient_le_minPrime_iff {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (hq_min : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → q ≤ p) (Q : Sylow q G) :
    maxPrimePowerFrobeniusQuotient G ≤ q ↔
      (∃ R : Subgroup G,
        (Q : Subgroup G).Normal ∧ R.Normal ∧ (Q : Subgroup G).IsComplement' R ∧
        IsCyclic R ∧ Nat.Coprime (Nat.card R) q ∧
        ∃ m : ℕ, 1 ≤ m ∧ Nat.card Q = q ^ m ∧
          (Nonempty (Q ≃* Multiplicative (ZMod (q ^ m))) ∨
           (2 ≤ m ∧
             Nonempty (Q ≃* Multiplicative (ZMod (q ^ (m - 1))) × Multiplicative (ZMod q))) ∨
           (q = 2 ∧ m = 3 ∧ Nonempty (Q ≃* QuaternionGroup 2)) ∨
           (q = 2 ∧ 4 ≤ m ∧ Nonempty (Q ≃* ModularMaximalCyclicGroup 2 (m - 3))) ∨
           (2 < q ∧ 3 ≤ m ∧ Nonempty (Q ≃* ModularMaximalCyclicGroup q (m - 3)))))
      ∨
      (∃ (m : ℕ) (hm : 1 ≤ m) (t : ℕ), 1 ≤ t ∧ Nat.Coprime t 6 ∧
        Nonempty (G ≃* dyadicThreeMetacyclic m hm × Multiplicative (ZMod t))) := by
  have : Fact q.Prime := ⟨hq⟩
  set m : ℕ := (Nat.card G).factorization q
  have hm : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hq Nat.card_pos.ne' hq_dvd
  have hQ_card : Nat.card Q = q ^ m := Q.card_eq_multiplicity
  constructor
  · intro hle
    obtain ⟨R, hR_norm, hR_cyc, hR_pi, _, hR_fac_in, hR_fac_out⟩ :=
      exists_normal_hall_piSubgroup_of_forall_sylow_normal {p : ℕ | p ≠ q}
        (fun p hp hp_dvd hpq P ↦
          (sylow_isCyclic_and_normal_of_lt hp hp_dvd
            (Nat.lt_of_le_of_ne (hq_min p hp hp_dvd) hpq.symm) hle P).2)
        (fun p hp hp_dvd hpq P ↦
          (sylow_isCyclic_and_normal_of_lt hp hp_dvd
            (Nat.lt_of_le_of_ne (hq_min p hp hp_dvd) hpq.symm) hle P).1)
    have hR_cop : Nat.Coprime (Nat.card R) q := coprime_of_not_mem_prime hq hR_pi
    have hQR_card : Nat.card Q * Nat.card R = Nat.card G :=
      card_mul_card_hall_eq hq Q hR_fac_in (hR_fac_out q (by simp))
    have hQR_cop : Nat.Coprime (Nat.card Q) (Nat.card R) := by
      rw [hQ_card]
      exact hR_cop.symm.pow_left m
    have hQR_compl : (Q : Subgroup G).IsComplement' R :=
      Subgroup.isComplement'_of_coprime hQR_card hQR_cop
    by_cases hQ_cyc : IsCyclic Q
    · by_cases hQ_norm : (Q : Subgroup G).Normal
      · left
        have : NeZero (q ^ m) := ⟨pow_ne_zero m hq.ne_zero⟩
        have hQ_equiv : Q ≃* Multiplicative (ZMod (q ^ m)) :=
          (zmodCyclicMulEquiv hQ_cyc).symm.trans
            (mulEquivOfCyclicCardEq
              (by rw [hQ_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))
        exact ⟨R, hQ_norm, hR_norm, hQR_compl, hR_cyc, hR_cop, m, hm, hQ_card, Or.inl ⟨hQ_equiv⟩⟩
      · right
        have hQ_dvd_exp : Nat.card Q ∣ Monoid.exponent G := by
          rw [← IsCyclic.exponent_eq_card (α := Q)]
          exact Monoid.exponent_dvd_of_monoidHom Q.toSubgroup.subtype
            Q.toSubgroup.subtype_injective
        have hQ_pp : IsPrimePow (Nat.card Q) := by
          rw [hQ_card]
          exact hq.isPrimePow.pow (by omega)
        have hle_Q : Monoid.exponentType G (Nat.card Q) ≤ q * Nat.card Q :=
          exponentType_le_mul_of_maxPrimePower_le (Or.inr hQ_pp) hQ_dvd_exp hle
        obtain ⟨hq2, _, _⟩ :=
          sylow_eq_two_and_card_sylow_eq_three_of_not_normal hq hq_dvd hq_min Q hQ_norm hle_Q
        subst hq2
        exact nonNormal_sylow_two_three_structure hq_min Q hQ_norm hle
    · left
      have hm2 : 2 ≤ m := IsPGroup.two_le_of_card_prime_pow_not_isCyclic hq hQ_card hQ_cyc
      obtain ⟨hQ_pp, hQ_exp_dvd⟩ := sylow_isPrimePow_exponent_and_dvd hq hq_dvd Q
      have hle_exp : Monoid.exponentType G (Monoid.exponent Q) ≤ q * Monoid.exponent Q :=
        exponentType_le_mul_of_maxPrimePower_le (Or.inr hQ_pp) hQ_exp_dvd hle
      have hQ_sub_sol : (Q : Set G) ⊆ Monoid.powSolSet (Monoid.exponent Q) G := fun x hx ↦ by
        rw [Monoid.mem_powSolSet_iff]
        exact Subgroup.pow_exponent_eq_one hx
      have hcard_le_exp : Nat.card Q ≤ Monoid.exponentType G (Monoid.exponent Q) := by
        let _ := Fintype.ofFinite G
        rw [Monoid.exponentType_def, Nat.card_coe_set_eq]
        change Nat.card ((Q : Subgroup G) : Set G) ≤ _
        rw [Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hQ_sub_sol (Set.toFinite _)
      have hexp_dvd_Q : Monoid.exponent Q ∣ q ^ m := hQ_card ▸ Group.exponent_dvd_nat_card
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hq).mp hexp_dvd_Q
      have : Group.IsNilpotent Q := Q.isPGroup.isNilpotent
      obtain ⟨g, hg⟩ := Group.exists_orderOf_eq_exponent_of_finite_of_isNilpotent Q
      have hr_lt : r < m := lt_of_le_of_ne hr_le fun hrm ↦
        hQ_cyc (isCyclic_of_orderOf_eq_card g (hg.trans (hr_eq.trans (by rw [hrm, hQ_card]))))
      have hcard_le_mul : q ^ m ≤ q * q ^ r := by
        simpa only [hQ_card, hr_eq] using hcard_le_exp.trans hle_exp
      rw [← pow_succ'] at hcard_le_mul
      have hm_le_r1 : m ≤ r + 1 := (Nat.pow_le_pow_iff_right hq.one_lt).mp hcard_le_mul
      have hr_pred : r = m - 1 := by omega
      have hQ_card_mul : Nat.card Q = q * Monoid.exponent Q := by
        rw [hQ_card, hr_eq, hr_pred, ← pow_succ', Nat.sub_add_cancel hm]
      have hQ_norm : (Q : Subgroup G).Normal :=
        sylow_normal_of_card_eq_prime_mul_exponent_of_exponentType_le hq Q hQ_card_mul hle_exp
      have hmax_eq : maxPrimePowerFrobeniusQuotient G = maxPrimePowerFrobeniusQuotient Q :=
        maxPrimePowerFrobeniusQuotient_of_normal_isComplement_isCyclic hQR_compl hQR_cop
      have hQ_class :=
        (isPGroup_maxPrimePowerFrobeniusQuotient_le_iff hq hm hQ_card).mp (hmax_eq ▸ hle)
      exact ⟨R, hQ_norm, hR_norm, hQR_compl, hR_cyc, hR_cop, m, hm, hQ_card, hQ_class⟩
  · rintro (⟨R, hQn, hRn, hcompl, hRc, hRcop, m', hm', hQ_card', hQ_shape⟩ |
      ⟨m', hm', t, ht1, ht_cop6, ⟨e⟩⟩)
    · have hQR_cop : Nat.Coprime (Nat.card Q) (Nat.card R) := by
        rw [hQ_card']
        exact hRcop.symm.pow_left m'
      rw [maxPrimePowerFrobeniusQuotient_of_normal_isComplement_isCyclic hcompl hQR_cop]
      exact (isPGroup_maxPrimePowerFrobeniusQuotient_le_iff hq hm' hQ_card').mpr hQ_shape
    · obtain ⟨hq2, _, hmax⟩ :=
        dyadicThreeMetacyclic_prod_zmod_props hq hq_min hm' ht1 ht_cop6 e
      rw [hq2, hmax]

/-- **Corollary 1**: for a finite group $G$ and the smallest prime divisor $q$ of
$|G|$, $\mathrm{mf}_{pp}(G) \le q$ if and only if $\mathcal{F}_{pp}(G) = \{1\}$ or
$\mathcal{F}_{pp}(G) = \{1, q\}$. -/
theorem maxPrimePowerFrobeniusQuotient_le_iff_spectrum_eq {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (hq_min : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → q ≤ p) :
    maxPrimePowerFrobeniusQuotient G ≤ q ↔
      primePowerFrobeniusSpectrum G = {1} ∨ primePowerFrobeniusSpectrum G = {1, q} := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro hle
    obtain Q : Sylow q G := Classical.arbitrary ..
    rcases (maxPrimePowerFrobeniusQuotient_le_minPrime_iff hq hq_dvd hq_min Q).mp hle with
      ⟨R, hQn, hRn, hcompl, hRc, hRcop, m, _, hQ_card, hQ_shape⟩ |
      ⟨m, hm, t, ht1, ht_cop6, ⟨e⟩⟩
    · have hQR_cop : Nat.Coprime (Nat.card Q) (Nat.card R) := by
        rw [hQ_card]
        exact hRcop.symm.pow_left m
      have hspec_eq := primePowerFrobeniusSpectrum_of_normal_isComplement_isCyclic hcompl hQR_cop
      rcases hQ_shape with h | ⟨hm2, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, hm4, h⟩ | ⟨hq2, hm3, h⟩
      · obtain ⟨eQ⟩ := h
        left
        have : IsCyclic Q := isCyclic_of_surjective eQ.symm eQ.symm.surjective
        rw [hspec_eq, primePowerFrobeniusSpectrum_of_isCyclic]
      · obtain ⟨eQ⟩ := h
        right
        rw [hspec_eq, mulEquiv_primePowerFrobeniusSpectrum_eq eQ,
          primePowerFrobeniusSpectrum_multiplicative_zmod_pow_prod hq hm2]
      · obtain ⟨eQ⟩ := h
        right
        rw [hspec_eq, mulEquiv_primePowerFrobeniusSpectrum_eq eQ,
          quaternion_primePowerFrobeniusSpectrum_two]
      · obtain ⟨eQ⟩ := h
        right
        rw [hspec_eq, mulEquiv_primePowerFrobeniusSpectrum_eq eQ,
          modular_primePowerFrobeniusSpectrum_eq Nat.prime_two (Or.inr (by omega))]
      · obtain ⟨eQ⟩ := h
        right
        rw [hspec_eq, mulEquiv_primePowerFrobeniusSpectrum_eq eQ,
          modular_primePowerFrobeniusSpectrum_eq hq (Or.inl hq2.ne')]
    · right
      obtain ⟨hq2, hspec, _⟩ :=
        dyadicThreeMetacyclic_prod_zmod_props hq hq_min hm ht1 ht_cop6 e
      rw [hq2, hspec]
  · rintro (hspec | hspec)
    · rw [maxPrimePowerFrobeniusQuotient_def, hspec, csSup_singleton]
      exact hq.one_le
    · rw [maxPrimePowerFrobeniusQuotient_def, hspec, sSup_pair_one_eq hq.one_le]

/-- **Corollary 2**: if $G$ is finite, $q$ is the smallest prime divisor of $|G|$,
and $\mathrm{mf}_{pp}(G) < q$, then $G$ is cyclic. -/
theorem isCyclic_of_maxPrimePowerFrobeniusQuotient_lt {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (hq_min : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → q ≤ p)
    (hlt : maxPrimePowerFrobeniusQuotient G < q) :
    IsCyclic G := by
  have : Fact q.Prime := ⟨hq⟩
  obtain Q : Sylow q G := Classical.arbitrary ..
  rcases (maxPrimePowerFrobeniusQuotient_le_minPrime_iff hq hq_dvd hq_min Q).mp hlt.le with
    ⟨R, hQn, hRn, hcompl, hRc, hRcop, m, _, hQ_card, hQ_shape⟩ |
    ⟨m, hm, t, ht1, ht_cop6, ⟨e⟩⟩
  · have hQR_cop : Nat.Coprime (Nat.card Q) (Nat.card R) := by
      rw [hQ_card]
      exact hRcop.symm.pow_left m
    have hmax_eq := maxPrimePowerFrobeniusQuotient_of_normal_isComplement_isCyclic hcompl hQR_cop
    rcases hQ_shape with h | ⟨hm2, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, hm4, h⟩ | ⟨hq2, hm3, h⟩
    · obtain ⟨eQ⟩ := h
      have : IsCyclic Q := isCyclic_of_surjective eQ.symm eQ.symm.surjective
      have hprod_cyc : IsCyclic (Q × R) := Group.isCyclic_prod_iff.mpr ⟨‹_›, hRc, hQR_cop⟩
      exact isCyclic_of_surjective (Subgroup.mulEquivProdOfNormalIsComplement hcompl)
        (Subgroup.mulEquivProdOfNormalIsComplement hcompl).surjective
    · obtain ⟨eQ⟩ := h
      rw [hmax_eq, mulEquiv_maxPrimePowerFrobeniusQuotient_eq eQ,
        maxPrimePowerFrobeniusQuotient_multiplicative_zmod_pow_prod hq hm2] at hlt
      exact absurd hlt (lt_irrefl q)
    · obtain ⟨eQ⟩ := h
      rw [hmax_eq, mulEquiv_maxPrimePowerFrobeniusQuotient_eq eQ,
        quaternion_maxPrimePowerFrobeniusQuotient_two] at hlt
      exact absurd hlt (lt_irrefl 2)
    · obtain ⟨eQ⟩ := h
      rw [hmax_eq, mulEquiv_maxPrimePowerFrobeniusQuotient_eq eQ,
        modular_maxPrimePowerFrobeniusQuotient_eq Nat.prime_two (Or.inr (by omega))] at hlt
      exact absurd hlt (lt_irrefl 2)
    · obtain ⟨eQ⟩ := h
      rw [hmax_eq, mulEquiv_maxPrimePowerFrobeniusQuotient_eq eQ,
        modular_maxPrimePowerFrobeniusQuotient_eq hq (Or.inl hq2.ne')] at hlt
      exact absurd hlt (lt_irrefl q)
  · exfalso
    obtain ⟨hq2, _, hmax⟩ :=
      dyadicThreeMetacyclic_prod_zmod_props hq hq_min hm ht1 ht_cop6 e
    rw [hq2, hmax] at hlt
    exact absurd hlt (lt_irrefl 2)

/-- **Corollary 3**: if $G$ is finite, $q$ is the smallest prime divisor of $|G|$,
and $\mathcal{F}_{pp}(G) = \{1, f\}$ with $f > 1$, then $f \ge q$. -/
theorem le_of_primePowerFrobeniusSpectrum_eq_pair {G : Type*} [Group G] [Finite G]
    {q f : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (hq_min : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → q ≤ p)
    (hf : 1 < f) (hspec : primePowerFrobeniusSpectrum G = {1, f}) :
    q ≤ f := by
  by_contra hlt
  have hfq : f < q := Nat.lt_of_not_le hlt
  have hmax : maxPrimePowerFrobeniusQuotient G = f := by
    rw [maxPrimePowerFrobeniusQuotient_def, hspec, sSup_pair_one_eq hf.le]
  have hcyc : IsCyclic G :=
    isCyclic_of_maxPrimePowerFrobeniusQuotient_lt hq hq_dvd hq_min (hmax ▸ hfq)
  have h1 : primePowerFrobeniusSpectrum G = {1} := primePowerFrobeniusSpectrum_of_isCyclic G
  have hf_mem : f ∈ ({1} : Set ℕ) := by
    rw [← h1, hspec]
    simp
  rw [Set.mem_singleton_iff] at hf_mem
  omega

/-! ### 3. Intended-Domain Branch Witnesses and Sharpness Example -/

/-- Branch witness (1a): the cyclic group $C_6$ (`Multiplicative (ZMod 6)`) has least prime
divisor $2$, $\mathcal{F}_{pp}(C_6) = \{1\}$, and $\mathrm{mf}_{pp}(C_6) = 1 < 2$. -/
theorem witness_cyclic_six :
    Nontrivial (Multiplicative (ZMod 6)) ∧
      Nat.card (Multiplicative (ZMod 6)) = 6 ∧
      primePowerFrobeniusSpectrum (Multiplicative (ZMod 6)) = {1} ∧
      maxPrimePowerFrobeniusQuotient (Multiplicative (ZMod 6)) = 1 := by
  refine ⟨⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩, ?_,
    primePowerFrobeniusSpectrum_of_isCyclic _, maxPrimePowerFrobeniusQuotient_of_isCyclic _⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Branch witness (1b): $C_3 \times C_3$ has order $9$, least prime divisor $3$,
$\mathcal{F}_{pp}(C_3 \times C_3) = \{1, 3\}$, and $\mathrm{mf}_{pp}(C_3 \times C_3) = 3$. -/
theorem witness_abelian_nine :
    Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ∧
      Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 9 ∧
      primePowerFrobeniusSpectrum (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = {1, 3} ∧
      maxPrimePowerFrobeniusQuotient (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 9 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨⟨⟨1, (Multiplicative.ofAdd 1, 1), by decide⟩⟩, hcard,
    by simpa using primePowerFrobeniusSpectrum_multiplicative_zmod_prod Nat.prime_three le_rfl,
    by simpa using maxPrimePowerFrobeniusQuotient_multiplicative_zmod_prod Nat.prime_three le_rfl⟩

/-- Branch witness (1c): $Q_8 \times C_5$ has order $40$, least prime divisor $2$,
$\mathcal{F}_{pp}(Q_8 \times C_5) = \{1, 2\}$, and $\mathrm{mf}_{pp}(Q_8 \times C_5) = 2$. -/
theorem witness_quaternion_prod_five :
    Nontrivial (QuaternionGroup 2 × Multiplicative (ZMod 5)) ∧
      Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 5)) = 40 ∧
      primePowerFrobeniusSpectrum (QuaternionGroup 2 × Multiplicative (ZMod 5)) = {1, 2} ∧
      maxPrimePowerFrobeniusQuotient (QuaternionGroup 2 × Multiplicative (ZMod 5)) = 2 := by
  have hcardQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hcop : Nat.Coprime (Nat.card (QuaternionGroup 2)) (Nat.card (Multiplicative (ZMod 5))) := by
    rw [hcardQ, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  have hcard : Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 5)) = 40 := by
    rw [Nat.card_prod, hcardQ, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨⟨⟨1, (QuaternionGroup.a 1, 1), fun h ↦ by cases congrArg Prod.fst h⟩⟩, hcard, ?_, ?_⟩
  · rw [primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic hcop,
      quaternion_primePowerFrobeniusSpectrum_two]
  · rw [maxPrimePowerFrobeniusQuotient_prod_of_coprime_isCyclic hcop,
      quaternion_maxPrimePowerFrobeniusQuotient_two]

/-- Branch witness (1d): $\mathrm{Mod}_{2, 1}$ has order $16$, least prime divisor $2$,
$\mathcal{F}_{pp}(\mathrm{Mod}_{2, 1}) = \{1, 2\}$, and
$\mathrm{mf}_{pp}(\mathrm{Mod}_{2, 1}) = 2$. -/
theorem witness_modular_two_sixteen :
    Nontrivial (ModularMaximalCyclicGroup 2 1) ∧
      Nat.card (ModularMaximalCyclicGroup 2 1) = 16 ∧
      primePowerFrobeniusSpectrum (ModularMaximalCyclicGroup 2 1) = {1, 2} ∧
      maxPrimePowerFrobeniusQuotient (ModularMaximalCyclicGroup 2 1) = 2 :=
  ⟨⟨⟨1, SplitMetacyclicGroup.s _ _ _ _, fun h ↦
      absurd (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h :
        (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1)) (by decide)⟩⟩,
    ModularMaximalCyclicGroup.nat_card_two_one,
    modular_primePowerFrobeniusSpectrum_eq Nat.prime_two (Or.inr le_rfl),
    modular_maxPrimePowerFrobeniusQuotient_eq Nat.prime_two (Or.inr le_rfl)⟩

/-- Branch witness (1e): $\mathrm{Mod}_{3, 0}$ has order $27$, least prime divisor $3$,
$\mathcal{F}_{pp}(\mathrm{Mod}_{3, 0}) = \{1, 3\}$, and
$\mathrm{mf}_{pp}(\mathrm{Mod}_{3, 0}) = 3$. -/
theorem witness_modular_three_twentyseven :
    Nontrivial (ModularMaximalCyclicGroup 3 0) ∧
      Nat.card (ModularMaximalCyclicGroup 3 0) = 27 ∧
      primePowerFrobeniusSpectrum (ModularMaximalCyclicGroup 3 0) = {1, 3} ∧
      maxPrimePowerFrobeniusQuotient (ModularMaximalCyclicGroup 3 0) = 3 :=
  ⟨⟨⟨1, SplitMetacyclicGroup.s _ _ _ _, fun h ↦
      absurd (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h :
        (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1)) (by decide)⟩⟩,
    ModularMaximalCyclicGroup.nat_card_three_zero,
    modular_primePowerFrobeniusSpectrum_eq Nat.prime_three (Or.inl (by decide)),
    modular_maxPrimePowerFrobeniusQuotient_eq Nat.prime_three (Or.inl (by decide))⟩

/-- Branch witness (2) and joint intended-domain inhabitation: $(C_3 \rtimes C_2) \times C_5$
has order $30$, is non-nilpotent, satisfies all hypotheses of Theorem 1 with $q = 2$, and has
$\mathcal{F}_{pp} = \{1, 2\}$ and $\mathrm{mf}_{pp} = 2$. -/
theorem witness_dyadicThreeMetacyclic_prod_five :
    Nontrivial (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) ∧
      Nat.card (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) = 30 ∧
      ¬ Group.IsNilpotent (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) ∧
      (2 : ℕ).Prime ∧
      2 ∣ Nat.card (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) ∧
      (∀ p : ℕ, p.Prime →
        p ∣ Nat.card (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) → 2 ≤ p) ∧
      primePowerFrobeniusSpectrum (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) =
        {1, 2} ∧
      maxPrimePowerFrobeniusQuotient (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) =
        2 := by
  have hcop : Nat.Coprime (Nat.card (dyadicThreeMetacyclic 1 le_rfl))
      (Nat.card (Multiplicative (ZMod 5))) := by
    rw [natCard_dyadicThreeMetacyclic 1 le_rfl, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  have hcard : Nat.card (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) = 30 := by
    rw [Nat.card_prod, natCard_dyadicThreeMetacyclic 1 le_rfl,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have hnn : ¬ Group.IsNilpotent (dyadicThreeMetacyclic 1 le_rfl × Multiplicative (ZMod 5)) := by
    intro hnil
    have hnil1 : Group.IsNilpotent (dyadicThreeMetacyclic 1 le_rfl) :=
      Subgroup.isNilpotent_of_ker_le_center
        (MonoidHom.inl (dyadicThreeMetacyclic 1 le_rfl) (Multiplicative (ZMod 5)))
        fun x hx ↦ by
          simp only [MonoidHom.mem_ker, MonoidHom.inl_apply, Prod.mk_eq_one] at hx
          rw [hx.1]
          exact Subgroup.one_mem _
    exact not_isNilpotent_dyadicThreeMetacyclic 1 le_rfl hnil1
  refine ⟨⟨⟨1, (SplitMetacyclicGroup.s _ _ _ _, 1), fun h ↦
      absurd (Multiplicative.ofAdd.injective (congrArg (fun p ↦ SemidirectProduct.right p.1) h :
        (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1)) (by decide)⟩⟩,
    hcard, hnn, Nat.prime_two, hcard ▸ (by decide : 2 ∣ 30), fun p hp _ ↦ hp.two_le, ?_, ?_⟩
  · rw [primePowerFrobeniusSpectrum_prod_of_coprime_isCyclic hcop,
      primePowerFrobeniusSpectrum_dyadicThreeMetacyclic 1 le_rfl]
  · rw [maxPrimePowerFrobeniusQuotient_prod_of_coprime_isCyclic hcop,
      maxPrimePowerFrobeniusQuotient_dyadicThreeMetacyclic 1 le_rfl]

/-- Sharpness obstruction: $D_4$ (`DihedralGroup 4`) has order $8$ and a cyclic maximal
subgroup of order $4$, yet fails $\mathrm{mf}_{pp}(D_4) \le 2$. -/
theorem witness_dihedral_eight_sharp :
    Nontrivial (DihedralGroup 4) ∧
      Nat.card (DihedralGroup 4) = 8 ∧
      2 < maxPrimePowerFrobeniusQuotient (DihedralGroup 4) := by
  have hcard : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  exact ⟨⟨⟨DihedralGroup.r 0, DihedralGroup.r 1, by decide⟩⟩, hcard,
    by simpa using dihedral_two_lt_maxPrimePowerFrobeniusQuotient_two_pow (k := 2) le_rfl⟩

end Papers.arxiv_2502_06400

end
