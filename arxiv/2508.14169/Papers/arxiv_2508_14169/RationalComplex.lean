module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2508_14169.CentralizerAndNormal
public import Papers.arxiv_2508_14169.Defs
public import Papers.arxiv_2508_14169.RationalWedderburn

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cyclic Subgroup Class Difference and Rational vs. Complex Group Algebras

This module finishes Section 4 of Margolis and Sakurai (`arXiv:2508.14169v1`) under standard Lean
axioms, proving the exact difference between the numbers of conjugacy classes of cyclic subgroups
of $H(n, m, \ell)$ and $G(n, m, \ell)$ for $2 \le \ell < m < n$ and deducing that their complex
group algebras are isomorphic whereas their rational group algebras (and the groups themselves)
are not:

1. **Inside-centralizer inclusion-exclusion**: for $\Gamma \in \{G, H\}$, the contribution of
   $C_\Gamma(\Gamma')$ to $|\mathcal{C}(\Gamma)|$ equals
   $\frac{1}{2}(|\mathcal{C}(C_\Gamma(\Gamma'))| + |\mathcal{C}(Z(\Gamma))| +
   |\mathcal{C}(\Omega_2(\Gamma : \Gamma'))| -
   |\mathcal{C}(\Omega_2(\Gamma : \Gamma') \cap Z(\Gamma))|)$.
2. **Outside-centralizer conjugacy and element orders**: every element outside $C_\Gamma(\Gamma')$
   satisfies $[\Gamma : N_\Gamma(\langle g \rangle)] = 2^\ell$, giving outside contributions
   $2^m + (n - m)2^{m - 1}$ for $G$ and $2^m$ for $H$.
3. **Exact cyclic-subgroup conjugacy class difference**:
   $|\mathcal{C}(H)| - |\mathcal{C}(G)| = (n - m) 2^{m - 1} (2^{\ell - 1} - 1) > 0$.
4. **Complex isomorphism vs. rational and group non-isomorphism**:
   $\mathbb{C}[G] \simeq_{\mathbb{C}} \mathbb{C}[H]$, while $\mathbb{Q}[G] \not\simeq \mathbb{Q}[H]$
   (both as rings and as $\mathbb{Q}$-algebras) and $G \not\simeq H$.

## Main declarations

* `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_groupH_eq_add`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_groupG_lt_groupH`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_groupH_sub_groupG`,
  `Papers.arxiv_2508_14169.card_cyclicSubgroupConjClasses_groupH_sub_groupG_int`
* `Papers.arxiv_2508_14169.nonempty_complex_algEquiv_groupG_groupH`,
  `Papers.arxiv_2508_14169.isEmpty_rat_ringEquiv_groupG_groupH`,
  `Papers.arxiv_2508_14169.isEmpty_rat_algEquiv_groupG_groupH`,
  `Papers.arxiv_2508_14169.complex_algEquiv_and_not_rat_algEquiv`,
  `Papers.arxiv_2508_14169.isEmpty_mulEquiv_groupG_groupH`

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`; `\label{lem:diff}`,
  lines 1205–1353; `\label{prop:unit}`, lines 1060–1066 and 1355–1373; non-isomorphism
  $G \not\simeq H$, line 209).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2508_14169

/-! ### 1. Cyclic-Term Transport and Inside-Maximal-Abelian Inclusion-Exclusion -/

section InsideCentralizer

private noncomputable def cycTerm {Γ : Type*} [Group Γ] (g : Γ) : ℚ :=
  (1 / ((Subgroup.normalizer (Subgroup.zpowers g : Set Γ)).index : ℚ)) *
    (1 / (Nat.totient (orderOf g) : ℚ))

private lemma cycTerm_equiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (e : Γ₁ ≃* Γ₂) (g : Γ₁) :
    cycTerm (e g) = cycTerm g := by
  have hmem : ∀ x : Γ₁, e x ∈ Subgroup.zpowers (e g) ↔ x ∈ Subgroup.zpowers g := fun x ↦ by
    rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by rw [map_zpow]; exact hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, map_zpow]⟩⟩
  have hmap : Subgroup.normalizer (Subgroup.zpowers (e g) : Set Γ₂) =
      (Subgroup.normalizer (Subgroup.zpowers g : Set Γ₁)).map (e : Γ₁ →* Γ₂) := by
    ext y
    rw [show (e : Γ₁ →* Γ₂) = e.toMonoidHom from rfl, Subgroup.mem_map_equiv,
      Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
    refine e.symm.forall_congr_left.trans (forall_congr' fun x ↦ ?_)
    change (e x ∈ Subgroup.zpowers (e g) ↔ y * e x * y⁻¹ ∈ Subgroup.zpowers (e g)) ↔ _
    have hconj : y * e x * y⁻¹ = e (e.symm y * x * (e.symm y)⁻¹) := by
      simp [map_mul, map_inv]
    rw [hconj, hmem, hmem]
  rw [cycTerm, cycTerm, hmap, Subgroup.index_map_equiv _ e, MulEquiv.orderOf_eq e g]

private lemma normalizer_eq_top_iff_normal {Γ : Type*} [Group Γ] (K : Subgroup Γ) :
    Subgroup.normalizer (K : Set Γ) = ⊤ ↔ K.Normal := by
  refine ⟨fun htop ↦ ⟨fun k hk x ↦
      (Subgroup.mem_normalizer_iff.mp (htop ▸ Subgroup.mem_top x) k).mp hk⟩,
    fun hNorm ↦ eq_top_iff.mpr fun x _ ↦ Subgroup.mem_normalizer_iff.mpr fun k ↦
      ⟨fun hk ↦ hNorm.conj_mem k hk x,
       fun hk ↦ by simpa [mul_assoc] using hNorm.conj_mem (x * k * x⁻¹) hk x⁻¹⟩⟩

private lemma sum_totient_inv_subgroup {Γ : Type*} [Group Γ] [Fintype Γ]
    (C K : Subgroup Γ) [IsMulCommutative C] [DecidablePred (· ∈ C)] [DecidablePred (· ∈ K)]
    (hKC : K ≤ C) :
    (∑ g ∈ Finset.univ.filter (· ∈ C),
        if g ∈ K then (1 / (Nat.totient (orderOf g) : ℚ)) else 0) =
      (Nat.card (CyclicSubgroupConjClasses K) : ℚ) := by
  let _ : IsMulCommutative K :=
    ⟨⟨fun a b ↦ Subtype.ext <| by
      change (a.1 * b.1 : Γ) = b.1 * a.1
      exact congrArg Subtype.val (mul_comm' (⟨a.1, hKC a.2⟩ : C) ⟨b.1, hKC b.2⟩)⟩⟩
  let _ : Fintype K := Fintype.ofFinite K
  rw [← Finset.sum_filter, Finset.filter_filter,
    Finset.filter_congr (q := (· ∈ K)) (fun g _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hKC h, h⟩⟩),
    card_cyclicSubgroupConjClasses_comm_eq_sum]
  refine (Finset.sum_bij (fun (k : K) _ ↦ (k : Γ))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ ?_)).symm
  rw [Subgroup.orderOf_coe]

private lemma sum_cycTerm_inside_centralizer {Γ : Type*} [Group Γ] [Fintype Γ]
    (hC_comm : IsMulCommutative (Subgroup.centralizer (_root_.commutator Γ : Set Γ)))
    (hC_idx : (Subgroup.centralizer (_root_.commutator Γ : Set Γ)).index = 2)
    (hΩC : omegaRel 2 Γ (_root_.commutator Γ) ≤
      Subgroup.centralizer (_root_.commutator Γ : Set Γ))
    (hnorm : ∀ (K : Subgroup Γ) [IsCyclic K],
      K ≤ Subgroup.centralizer (_root_.commutator Γ : Set Γ) →
        (K.Normal ↔ K ≤ Subgroup.center Γ ∨ K ≤ omegaRel 2 Γ (_root_.commutator Γ)))
    [DecidablePred (· ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ))] :
    (∑ g ∈ Finset.univ.filter (· ∈ Subgroup.centralizer (_root_.commutator Γ : Set Γ)),
        cycTerm g) =
      (1 / 2 : ℚ) *
        ((Nat.card (CyclicSubgroupConjClasses
            (Subgroup.centralizer (_root_.commutator Γ : Set Γ))) : ℚ) +
          (Nat.card (CyclicSubgroupConjClasses (Subgroup.center Γ)) : ℚ) +
          (Nat.card (CyclicSubgroupConjClasses (omegaRel 2 Γ (_root_.commutator Γ))) : ℚ) -
          (Nat.card (CyclicSubgroupConjClasses
            ((omegaRel 2 Γ (_root_.commutator Γ) ⊓ Subgroup.center Γ : Subgroup Γ))) : ℚ)) := by
  classical
  let C := Subgroup.centralizer (_root_.commutator Γ : Set Γ)
  let Z := Subgroup.center Γ
  let Ω := omegaRel 2 Γ (_root_.commutator Γ)
  let _ := hC_comm
  have hZC : Z ≤ C := Subgroup.center_le_centralizer (_root_.commutator Γ : Set Γ)
  have hInfC : (Ω ⊓ Z : Subgroup Γ) ≤ C := inf_le_of_left_le hΩC
  have hpt : ∀ g ∈ Finset.univ.filter (· ∈ C),
      cycTerm g = (1 / 2 : ℚ) *
        ((if g ∈ C then (1 / (Nat.totient (orderOf g) : ℚ)) else 0) +
         (if g ∈ Z then (1 / (Nat.totient (orderOf g) : ℚ)) else 0) +
         (if g ∈ Ω then (1 / (Nat.totient (orderOf g) : ℚ)) else 0) -
         (if g ∈ (Ω ⊓ Z : Subgroup Γ) then (1 / (Nat.totient (orderOf g) : ℚ)) else 0)) := by
    intro g hg_mem
    have hgC : g ∈ C := (Finset.mem_filter.mp hg_mem).2
    let N := Subgroup.normalizer (Subgroup.zpowers g : Set Γ)
    have hCN : C ≤ N := fun c hc ↦ Subgroup.mem_normalizer_iff.mpr fun k ↦ by
      constructor <;> intro hk
      · have hcomm : c * k = k * c :=
          congrArg Subtype.val (mul_comm' (⟨c, hc⟩ : C) ⟨k, Subgroup.zpowers_le.mpr hgC hk⟩)
        rw [hcomm, mul_inv_cancel_right]; exact hk
      · have hcomm : c⁻¹ * (c * k * c⁻¹) = (c * k * c⁻¹) * c⁻¹ :=
          congrArg Subtype.val
            (mul_comm' (⟨c⁻¹, C.inv_mem hc⟩ : C) ⟨c * k * c⁻¹, Subgroup.zpowers_le.mpr hgC hk⟩)
        rw [show k = c⁻¹ * (c * k * c⁻¹) * c by group, hcomm]
        simpa [mul_assoc] using hk
    have hmul := Subgroup.relIndex_mul_index hCN
    rw [hC_idx] at hmul
    have hN_ne0 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hN_le2 : N.index ≤ 2 := Nat.le_of_dvd (by decide) ⟨C.relIndex N, by linarith⟩
    have hN1_iff : N.index = 1 ↔ g ∈ Z ∨ g ∈ Ω := by
      rw [Subgroup.index_eq_one, normalizer_eq_top_iff_normal,
        hnorm (Subgroup.zpowers g) (Subgroup.zpowers_le.mpr hgC),
        Subgroup.zpowers_le, Subgroup.zpowers_le]
    have hInf_iff : g ∈ (Ω ⊓ Z : Subgroup Γ) ↔ g ∈ Ω ∧ g ∈ Z := Subgroup.mem_inf
    by_cases hZ : g ∈ Z <;> by_cases hΩ : g ∈ Ω
    · have hidx1 : N.index = 1 := hN1_iff.mpr (Or.inl hZ)
      simp only [cycTerm, N, hidx1, hgC, hZ, hΩ, hInf_iff, and_self, ↓reduceIte, Nat.cast_one]
      ring
    · have hidx1 : N.index = 1 := hN1_iff.mpr (Or.inl hZ)
      simp only [cycTerm, N, hidx1, hgC, hZ, hΩ, hInf_iff, false_and, ↓reduceIte, Nat.cast_one]
      ring
    · have hidx1 : N.index = 1 := hN1_iff.mpr (Or.inr hΩ)
      simp only [cycTerm, N, hidx1, hgC, hZ, hΩ, hInf_iff, and_false, ↓reduceIte, Nat.cast_one]
      ring
    · have hnot1 : N.index ≠ 1 := fun h1 ↦ (by tauto : ¬ (g ∈ Z ∨ g ∈ Ω)) (hN1_iff.mp h1)
      have hidx2 : N.index = 2 := by omega
      simp only [cycTerm, N, hidx2, hgC, hZ, hΩ, hInf_iff, and_self, ↓reduceIte, Nat.cast_ofNat]
      ring
  have hfilter_eq : Finset.univ.filter (fun g : Γ ↦ decide (g ∈ C)) =
      Finset.univ.filter (· ∈ C) := Finset.filter_congr fun _ _ ↦ decide_eq_true_iff
  rw [← hfilter_eq] at hpt ⊢
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 := sum_totient_inv_subgroup C C le_rfl
  have h2 := sum_totient_inv_subgroup C Z hZC
  have h3 := sum_totient_inv_subgroup C Ω hΩC
  have h4 := sum_totient_inv_subgroup C (Ω ⊓ Z) hInfC
  simpa only [← hfilter_eq] using
    congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4

end InsideCentralizer

/-! ### 2. Parity, `ZMod`, and Element-Order Helpers for Outside-Centralizer Calculations -/

section OutsideHelpers

private lemma even_val_add_zmod {k : ℕ} (hk : 1 ≤ k) (a b : ZMod (2 ^ k)) :
    Even (a + b).val ↔ (Even a.val ↔ Even b.val) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rw [ZMod.val_add, Nat.even_iff, Nat.mod_mod_of_dvd _ h2, ← Nat.even_iff, Nat.even_add]

private lemma even_val_natCast_zmod {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Even (t : ZMod (2 ^ k)).val ↔ Even t := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rw [ZMod.val_natCast, Nat.even_iff, Nat.mod_mod_of_dvd _ h2, ← Nat.even_iff]

private lemma card_filter_even_zmod {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun x : ZMod (2 ^ k) ↦ Even x.val)).card = 2 ^ (k - 1) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [← Finset.card_fin (2 ^ (k - 1))]
  refine (Finset.card_bij (fun (q : Fin (2 ^ (k - 1))) _ ↦ ((2 * q.1 : ℕ) : ZMod (2 ^ k)))
    (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun x hx ↦ ?_)).symm
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨q.1, by ring⟩
  · have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  · rcases (Finset.mem_filter.mp hx).2 with ⟨q, hq⟩
    have hlt : q < 2 ^ (k - 1) := by have := ZMod.val_lt x; omega
    refine ⟨⟨q, hlt⟩, Finset.mem_univ _, ?_⟩
    rw [show 2 * q = x.val by omega, ZMod.natCast_zmod_val]

private lemma card_filter_not_even_zmod {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun x : ZMod (2 ^ k) ↦ ¬ Even x.val)).card = 2 ^ (k - 1) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [← Finset.card_fin (2 ^ (k - 1))]
  refine (Finset.card_bij (fun (q : Fin (2 ^ (k - 1))) _ ↦ ((2 * q.1 + 1 : ℕ) : ZMod (2 ^ k)))
    (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun x hx ↦ ?_)).symm
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.not_even_iff_odd]
    exact ⟨q.1, rfl⟩
  · have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  · have hodd : Odd x.val := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hx).2
    rcases hodd with ⟨q, hq⟩
    have hlt : q < 2 ^ (k - 1) := by have := ZMod.val_lt x; omega
    refine ⟨⟨q, hlt⟩, Finset.mem_univ _, ?_⟩
    rw [← hq, ZMod.natCast_zmod_val]

private lemma half_pow_nsmul_ne_zero_of_not_even {k : ℕ} (hk : 1 ≤ k) {x : ZMod (2 ^ k)}
    (hx : ¬ Even x.val) : (2 ^ (k - 1)) • x ≠ 0 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  intro h0
  rw [nsmul_eq_mul, show ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) * x =
    ((2 ^ (k - 1) * x.val : ℕ) : ZMod (2 ^ k)) by simp] at h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  have hdvd : 2 ^ (k - 1) * 2 ∣ 2 ^ (k - 1) * x.val := hpow ▸ Nat.dvd_of_mod_eq_zero hv
  exact hx (even_iff_two_dvd.mpr
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) (k - 1)) hdvd))

private lemma orderOf_eq_two_pow_of_pow_eq_one_of_pow_ne_one {Γ : Type*} [Group Γ]
    {k : ℕ} (hk : 1 ≤ k) {g : Γ} (h1 : g ^ (2 ^ k) = 1) (h2 : g ^ (2 ^ (k - 1)) ≠ 1) :
    orderOf g = 2 ^ k := by
  obtain ⟨r, hr, hord⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h1)
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact hord
  · exfalso; apply h2
    rw [← orderOf_dvd_iff_pow_eq_one, hord]
    exact Nat.pow_dvd_pow 2 (by omega)

private lemma exists_nat_pow_zpowers {Γ : Type*} [Group Γ] [Finite Γ] {u d : Γ}
    (hd : d ∈ Subgroup.zpowers u) : ∃ t : ℕ, u ^ t = d := by
  rcases hd with ⟨k, rfl⟩
  have hpos : 0 < orderOf u := orderOf_pos u
  refine ⟨(k % (orderOf u : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hpos.ne')),
    zpow_mod_orderOf]

private lemma totient_two_pow_rat {k : ℕ} (hk : 1 ≤ k) :
    (Nat.totient (2 ^ k) : ℚ) = (2 : ℚ) ^ (k - 1) := by
  rw [Nat.totient_prime_pow Nat.prime_two hk]
  simp

private def modelGEquivProd (n m ℓ : ℕ) :
    ModelG n m ℓ ≃ ZMod (2 ^ n) × ZMod (2 ^ m) × ZMod (2 ^ ℓ) where
  toFun u := (u.xExp, u.yExp, u.zExp)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def modelHEquivProd (n m ℓ : ℕ) :
    ModelH n m ℓ ≃ ZMod (2 ^ n) × ZMod (2 ^ m) × ZMod (2 ^ ℓ) where
  toFun u := (u.aExp, u.bExp, u.cExp)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OutsideHelpers

/-! ### 3. Outside $C_G(G')$: Normalizer Index, Element Orders, and Sum -/

section OutsideGroupG

private lemma sq_modelG_of_not_iff_even {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ModelG n m ℓ} (hpar : ¬ (Even u.xExp.val ↔ Even u.yExp.val)) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    u ^ 2 = ⟨u.xExp + u.xExp, u.yExp + u.yExp, 0⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [sq, mul_modelG_apply hn hm]
  ext
  · rfl
  · rfl
  · simp only [modelGMul_zExp, zmodParitySign_def, parityBit_def]
    by_cases hx : Even u.xExp.val <;> by_cases hy : Even u.yExp.val
    · exact absurd (iff_of_true hx hy) hpar
    · simp [hx, hy]
    · simp [hx, hy]
    · exact absurd (iff_of_false hx hy) hpar

private lemma sq_pow_modelG_of_not_iff_even {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ModelG n m ℓ} (hpar : ¬ (Even u.xExp.val ↔ Even u.yExp.val)) (q : ℕ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (u ^ 2) ^ q = ⟨(2 * q) • u.xExp, (2 * q) • u.yExp, 0⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  induction q with
  | zero => simp; rfl
  | succ q ih =>
    rw [pow_succ, ih, sq_modelG_of_not_iff_even hn hm hpar, mul_modelG_apply hn hm]
    have hx_ev : Even (u.xExp + u.xExp).val := by rw [even_val_add_zmod hn]
    ext
    · simp only [modelGMul_xExp]; rw [Nat.mul_add, mul_one, add_nsmul, two_nsmul]
    · simp only [modelGMul_yExp]; rw [Nat.mul_add, mul_one, add_nsmul, two_nsmul]
    · simp [modelGMul_zExp, parityBit_def, hx_ev]

private lemma zpowers_inter_commutator_trivial_modelG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u d : ModelG n m ℓ} (hpar : ¬ (Even u.xExp.val ↔ Even u.yExp.val)) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    d ∈ Subgroup.zpowers u → d.xExp = 0 → d.yExp = 0 → d = 1 := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  have : Finite (ModelG n m ℓ) := (Equiv.finite_iff (equivModelG hn hm).toEquiv).mp inferInstance
  intro hd hdx hdy
  obtain ⟨t, rfl⟩ := exists_nat_pow_zpowers hd
  rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, rfl⟩
  · rw [hq, ← two_mul, pow_mul, sq_pow_modelG_of_not_iff_even hn hm hpar q] at hdx hdy ⊢
    ext
    · exact hdx
    · exact hdy
    · rfl
  · rw [pow_add, pow_one, pow_mul, sq_pow_modelG_of_not_iff_even hn hm hpar q,
      mul_modelG_apply hn hm] at hdx hdy
    simp only [modelGMul_xExp, modelGMul_yExp] at hdx hdy
    have hx_ev : Even ((2 * q) • u.xExp).val := by
      rw [mul_nsmul', two_nsmul, even_val_add_zmod hn]
    have hy_ev : Even ((2 * q) • u.yExp).val := by
      rw [mul_nsmul', two_nsmul, even_val_add_zmod hm]
    have hux : Even u.xExp.val := by
      have h0 : Even ((2 * q) • u.xExp + u.xExp).val := by rw [hdx]; simp
      rwa [even_val_add_zmod hn, iff_true_left hx_ev] at h0
    have huy : Even u.yExp.val := by
      have h0 : Even ((2 * q) • u.yExp + u.yExp).val := by rw [hdy]; simp
      rwa [even_val_add_zmod hm, iff_true_left hy_ev] at h0
    exact absurd (iff_of_true hux huy) hpar

private lemma conj_coords_modelG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v u : ModelG n m ℓ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (v * u * v⁻¹).xExp = u.xExp ∧ (v * u * v⁻¹).yExp = u.yExp := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  set w := v * u * v⁻¹
  have heq : w * v = v * u := by simp [w, mul_assoc]
  have hx := congrArg ModelG.xExp heq
  have hy := congrArg ModelG.yExp heq
  rw [mul_modelG_apply hn hm, mul_modelG_apply hn hm] at hx hy
  simp only [modelGMul_xExp, modelGMul_yExp] at hx hy
  exact ⟨add_right_cancel (hx.trans (add_comm _ _)), add_right_cancel (hy.trans (add_comm _ _))⟩

private lemma normalizer_zpowers_index_modelG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ModelG n m ℓ} (hpar : ¬ (Even u.xExp.val ↔ Even u.yExp.val)) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (Subgroup.normalizer (Subgroup.zpowers u : Set (ModelG n m ℓ))).index = 2 ^ ℓ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  let N := Subgroup.normalizer (Subgroup.zpowers u : Set (ModelG n m ℓ))
  have hmemN : ∀ v : ModelG n m ℓ, v ∈ N ↔ v * u * v⁻¹ = u := fun v ↦ by
    rw [Subgroup.mem_normalizer_iff]
    refine ⟨fun hv ↦ ?_, fun hvu x ↦ ?_⟩
    · have hw : v * u * v⁻¹ ∈ Subgroup.zpowers u := (hv u).mp (Subgroup.mem_zpowers u)
      have hc := conj_coords_modelG hn hm v u
      let d := u⁻¹ * (v * u * v⁻¹)
      have hud : u * d = v * u * v⁻¹ := by simp [d]
      have hdx : d.xExp = 0 := by
        have h := congrArg ModelG.xExp hud
        rw [mul_modelG_apply hn hm, modelGMul_xExp, hc.1] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      have hdy : d.yExp = 0 := by
        have h := congrArg ModelG.yExp hud
        rw [mul_modelG_apply hn hm, modelGMul_yExp, hc.2] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      have hd1 : d = 1 := zpowers_inter_commutator_trivial_modelG hn hm hpar
        ((Subgroup.zpowers u).mul_mem ((Subgroup.zpowers u).inv_mem (Subgroup.mem_zpowers u)) hw)
        hdx hdy
      rw [← hud, hd1, mul_one]
    · have hconj : (MulAut.conj v : ModelG n m ℓ →* ModelG n m ℓ) u = u := hvu
      have hconj_inv : (MulAut.conj v⁻¹ : ModelG n m ℓ →* ModelG n m ℓ) u = u := by
        change v⁻¹ * u * (v⁻¹)⁻¹ = u
        calc v⁻¹ * u * (v⁻¹)⁻¹ = v⁻¹ * u * v := by rw [inv_inv]
          _ = v⁻¹ * (v * u * v⁻¹) * v := by rw [hvu]
          _ = u := by simp [mul_assoc]
      rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
      · calc u ^ k = ((MulAut.conj v : ModelG n m ℓ →* ModelG n m ℓ) u) ^ k := by rw [hconj]
          _ = v * u ^ k * v⁻¹ := (map_zpow (MulAut.conj v) u k).symm
          _ = v * x * v⁻¹ := by rw [hk]
      · calc u ^ k = ((MulAut.conj v⁻¹ : ModelG n m ℓ →* ModelG n m ℓ) u) ^ k := by rw [hconj_inv]
          _ = v⁻¹ * (u ^ k) * (v⁻¹)⁻¹ := (map_zpow (MulAut.conj v⁻¹) u k).symm
          _ = v⁻¹ * (v * x * v⁻¹) * v := by rw [hk, inv_inv]
          _ = x := by simp [mul_assoc]
  let w₀ : ModelG n m ℓ := ⟨1, 1, 0⟩
  let γ : ModelG n m ℓ := ⟨0, 0, 1⟩
  have hw₀_u : w₀ * u * w₀⁻¹ = u * γ := by
    rw [mul_inv_eq_iff_eq_mul]
    rw [mul_modelG_apply hn hm, mul_modelG_apply hn hm, mul_modelG_apply hn hm]
    ext
    · simp [w₀, γ, add_comm]
    · simp [w₀, γ, add_comm]
    · simp only [w₀, γ, modelGMul_zExp, parityBit_one hn, parityBit_one hm, zmodParitySign_one hn,
        zmodParitySign_one hm, zmodParitySign_def, parityBit_def]
      by_cases hx : Even u.xExp.val <;> by_cases hy : Even u.yExp.val
      · exact absurd (iff_of_true hx hy) hpar
      · simp [hx, hy]
      · simp [hx, hy]; ring
      · exact absurd (iff_of_false hx hy) hpar
  have hw₀_γ : w₀ * γ * w₀⁻¹ = γ := by
    rw [mul_inv_eq_iff_eq_mul, mul_modelG_apply hn hm, mul_modelG_apply hn hm]
    ext <;> simp [w₀, γ, zmodParitySign_one hn, zmodParitySign_one hm]
  have hw₀_pow : ∀ k : ℕ, (w₀ ^ k) * u * (w₀ ^ k)⁻¹ = u * γ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : w₀ ^ (k + 1) * u * (w₀ ^ (k + 1))⁻¹ =
          w₀ * (w₀ ^ k * u * (w₀ ^ k)⁻¹) * w₀⁻¹ := by rw [pow_succ']; group
      have hcγ : ∀ t : ℕ, w₀ * γ ^ t * w₀⁻¹ = γ ^ t := fun t ↦ by
        simpa [MulAut.conj_apply] using
          (map_pow (MulAut.conj w₀) γ t).trans (congrArg (· ^ t) hw₀_γ)
      rw [hstep, ih, show w₀ * (u * γ ^ k) * w₀⁻¹ =
        (w₀ * u * w₀⁻¹) * (w₀ * γ ^ k * w₀⁻¹) by group, hw₀_u, hcγ k, mul_assoc, ← pow_succ']
  let f : ModelG n m ℓ ⧸ N → ZMod (2 ^ ℓ) :=
    Quotient.lift (fun v : ModelG n m ℓ ↦ (v * u * v⁻¹).zExp) fun v₁ v₂ hrel ↦ by
      have hmem : v₁⁻¹ * v₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
      rw [hmemN] at hmem
      have heq : v₂ * u * v₂⁻¹ = v₁ * u * v₁⁻¹ := by
        calc v₂ * u * v₂⁻¹ = v₁ * ((v₁⁻¹ * v₂) * u * (v₁⁻¹ * v₂)⁻¹) * v₁⁻¹ := by group
          _ = v₁ * u * v₁⁻¹ := by rw [hmem]
      exact congrArg ModelG.zExp heq.symm
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂
      refine Quotient.inductionOn₂' q₁ q₂ fun v₁ v₂ hfv ↦ ?_
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, hmemN]
      have hc1 := conj_coords_modelG hn hm v₁ u
      have hc2 := conj_coords_modelG hn hm v₂ u
      have heq : v₂ * u * v₂⁻¹ = v₁ * u * v₁⁻¹ :=
        ModelG.ext (hc2.1.trans hc1.1.symm) (hc2.2.trans hc1.2.symm) hfv.symm
      calc (v₁⁻¹ * v₂) * u * (v₁⁻¹ * v₂)⁻¹ = v₁⁻¹ * (v₂ * u * v₂⁻¹) * v₁ := by group
        _ = v₁⁻¹ * (v₁ * u * v₁⁻¹) * v₁ := by rw [heq]
        _ = u := by group
    · intro z
      have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
      refine ⟨QuotientGroup.mk (w₀ ^ (z - u.zExp).val), ?_⟩
      change ((w₀ ^ (z - u.zExp).val) * u * (w₀ ^ (z - u.zExp).val)⁻¹).zExp = z
      rw [hw₀_pow, pow_modelGZ hn hm, mul_modelG_apply hn hm]
      simp
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_zmod]

private lemma orderOf_modelG_not_even_x {n m ℓ : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    {u : ModelG n m ℓ} (hx : ¬ Even u.xExp.val) (hy : Even u.yExp.val) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) (by omega) hm
    orderOf u = 2 ^ n := by
  have hn : 1 ≤ n := by omega
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  have hpar : ¬ (Even u.xExp.val ↔ Even u.yExp.val) := fun h ↦ hx (h.mpr hy)
  refine orderOf_eq_two_pow_of_pow_eq_one_of_pow_ne_one hn ?_ ?_
  · have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hy0 : ((2 ^ n : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [show 2 ^ n = 2 ^ m * 2 ^ (n - m) by rw [← pow_add]; congr 1; omega,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hpow, pow_mul, sq_pow_modelG_of_not_iff_even hn hm hpar (2 ^ (n - 1)), ← hpow]
    change (⟨_, _, 0⟩ : ModelG n m ℓ) = ⟨0, 0, 0⟩
    ext
    · simp [nsmul_eq_mul]
    · change (2 ^ n) • u.yExp = 0; rw [nsmul_eq_mul, hy0, zero_mul]
    · rfl
  · let projX : ModelG n m ℓ →* Multiplicative (ZMod (2 ^ n)) :=
      { toFun := fun w ↦ Multiplicative.ofAdd w.xExp, map_one' := rfl
        map_mul' := fun _ _ ↦ by rw [mul_modelG_apply hn hm, modelGMul_xExp, ofAdd_add] }
    intro h1
    have hp := congrArg (Multiplicative.toAdd ∘ projX) h1
    simp only [Function.comp_apply, map_pow, map_one, toAdd_pow, toAdd_one] at hp
    exact half_pow_nsmul_ne_zero_of_not_even hn hx hp

private lemma orderOf_modelG_even_x {n m ℓ : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    (i : Multiplicative (ZMod (2 ^ (n - 1)))) {y : ZMod (2 ^ m)} (hy : ¬ Even y.val)
    (z : ZMod (2 ^ ℓ)) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) (by omega) hm
    orderOf (⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩ : ModelG n m ℓ) =
      Nat.lcm (2 ^ m) (orderOf i) := by
  have hn : 1 ≤ n := by omega
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have hcard_i : Fintype.card (Multiplicative (ZMod (2 ^ (n - 1)))) = 2 ^ (n - 1) := by
    rw [Fintype.card_multiplicative, ZMod.card]
  obtain ⟨r, hr, hord_i⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_card.trans (dvd_of_eq hcard_i))
  rw [hord_i]
  have hlcm : Nat.lcm (2 ^ m) (2 ^ r) = 2 ^ max m r := by
    rcases le_total m r with hmr | hrm
    · rw [max_eq_right hmr, Nat.lcm_eq_right (Nat.pow_dvd_pow 2 hmr)]
    · rw [max_eq_left hrm, Nat.lcm_eq_left (Nat.pow_dvd_pow 2 hrm)]
  rw [hlcm]
  set u : ModelG n m ℓ := ⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩
  have hux_ev : Even u.xExp.val := by
    change Even (((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)).val)
    rw [even_val_natCast_zmod hn]; exact ⟨i.toAdd.val, by ring⟩
  have hpar : ¬ (Even u.xExp.val ↔ Even u.yExp.val) := fun h ↦ hy (h.mp hux_ev)
  set k := max m r
  have hk1 : 1 ≤ k := le_trans hm (le_max_left m r)
  refine orderOf_eq_two_pow_of_pow_eq_one_of_pow_ne_one hk1 ?_ ?_
  · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have hy0 : ((2 ^ k : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [show 2 ^ k = 2 ^ m * 2 ^ (k - m) by
        rw [← pow_add]; congr 1; have := le_max_left m r; omega,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hpow, pow_mul, sq_pow_modelG_of_not_iff_even hn hm hpar (2 ^ (k - 1)), ← hpow]
    change (⟨_, _, 0⟩ : ModelG n m ℓ) = ⟨0, 0, 0⟩
    ext
    · have hi_pow : i ^ (2 ^ k) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hord_i ▸ Nat.pow_dvd_pow 2 (le_max_right m r))
      have hi_add : (2 ^ k) • i.toAdd = 0 := by simpa [toAdd_pow] using congrArg (·.toAdd) hi_pow
      rw [nsmul_eq_mul] at hi_add
      have hv := congrArg ZMod.val hi_add
      rw [show ((2 ^ k : ℕ) : ZMod (2 ^ (n - 1))) * i.toAdd =
        ((2 ^ k * i.toAdd.val : ℕ) : ZMod (2 ^ (n - 1))) by simp,
        ZMod.val_natCast, ZMod.val_zero] at hv
      rcases Nat.dvd_of_mod_eq_zero hv with ⟨c, hc⟩
      have hmul_eq : 2 ^ k * (2 * i.toAdd.val) = 2 ^ n * c := by
        have hn_pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        calc 2 ^ k * (2 * i.toAdd.val) = 2 * (2 ^ k * i.toAdd.val) := by ring
          _ = 2 * (2 ^ (n - 1) * c) := by rw [hc]
          _ = 2 ^ n * c := by rw [← mul_assoc, ← hn_pow]
      change (2 ^ k) • ((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)) = 0
      rw [nsmul_eq_mul, show ((2 ^ k : ℕ) : ZMod (2 ^ n)) * ((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)) =
        ((2 ^ k * (2 * i.toAdd.val) : ℕ) : ZMod (2 ^ n)) by push_cast; rfl,
        hmul_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · change (2 ^ k) • u.yExp = 0; rw [nsmul_eq_mul, hy0, zero_mul]
    · rfl
  · rcases le_or_gt r m with hrm | hmr
    · have hkm : k = m := max_eq_left hrm
      rw [hkm]
      let projY : ModelG n m ℓ →* Multiplicative (ZMod (2 ^ m)) :=
        { toFun := fun w ↦ Multiplicative.ofAdd w.yExp, map_one' := rfl
          map_mul' := fun _ _ ↦ by rw [mul_modelG_apply hn hm, modelGMul_yExp, ofAdd_add] }
      intro h1
      have hp := congrArg (Multiplicative.toAdd ∘ projY) h1
      simp only [Function.comp_apply, map_pow, map_one, toAdd_pow, toAdd_one] at hp
      exact half_pow_nsmul_ne_zero_of_not_even hm hy hp
    · have hkr : k = r := max_eq_right hmr.le
      rw [hkr]
      let projX : ModelG n m ℓ →* Multiplicative (ZMod (2 ^ n)) :=
        { toFun := fun w ↦ Multiplicative.ofAdd w.xExp, map_one' := rfl
          map_mul' := fun _ _ ↦ by rw [mul_modelG_apply hn hm, modelGMul_xExp, ofAdd_add] }
      intro h1
      have hp := congrArg (Multiplicative.toAdd ∘ projX) h1
      simp only [Function.comp_apply, map_pow, map_one, toAdd_pow, toAdd_one] at hp
      change (2 ^ (r - 1)) • ((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)) = 0 at hp
      rw [nsmul_eq_mul,
        show ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ n)) * ((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)) =
          ((2 * (2 ^ (r - 1) * i.toAdd.val) : ℕ) : ZMod (2 ^ n)) by push_cast; ring] at hp
      have hv := congrArg ZMod.val hp
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      have hn_pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have hdvd : 2 ^ (n - 1) ∣ 2 ^ (r - 1) * i.toAdd.val :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hn_pow ▸ Nat.dvd_of_mod_eq_zero hv)
      have hi_pow1 : i ^ (2 ^ (r - 1)) = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul,
          show ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ (n - 1))) * i.toAdd =
            ((2 ^ (r - 1) * i.toAdd.val : ℕ) : ZMod (2 ^ (n - 1))) by simp]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hdvd_ord := orderOf_dvd_of_pow_eq_one hi_pow1
      rw [hord_i] at hdvd_ord
      exact absurd (Nat.le_of_dvd (pow_pos (by decide) _) hdvd_ord)
        (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : r - 1 < r)))

private lemma sum_zmod_two_pow_orderOf {a : ℕ} [NeZero (2 ^ a)] (f : ℕ → ℚ) :
    (∑ i : Multiplicative (ZMod (2 ^ a)), f (orderOf i)) =
      ∑ r ∈ Finset.range (a + 1), (Nat.totient (2 ^ r) : ℚ) * f (2 ^ r) := by
  classical
  have hcard : Fintype.card (Multiplicative (ZMod (2 ^ a))) = 2 ^ a := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hexp : ∀ i : Multiplicative (ZMod (2 ^ a)),
      orderOf i = 2 ^ Nat.log 2 (orderOf i) ∧ Nat.log 2 (orderOf i) ≤ a := fun i ↦ by
    obtain ⟨r, hr, hord⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_card.trans (dvd_of_eq hcard))
    rw [hord, Nat.log_pow (by decide : 1 < 2)]
    exact ⟨rfl, hr⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ Nat.log 2 (orderOf i))
    (fun i _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hexp i).2))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hra : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfib : Finset.univ.filter
      (fun i : Multiplicative (ZMod (2 ^ a)) ↦ Nat.log 2 (orderOf i) = r) =
      Finset.univ.filter (fun i ↦ orderOf i = 2 ^ r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ (hexp i).1, fun h ↦ by rw [h, Nat.log_pow (by decide : 1 < 2)]⟩
  rw [hfib, Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hdvd : 2 ^ r ∣ Fintype.card (Multiplicative (ZMod (2 ^ a))) :=
    (Nat.pow_dvd_pow 2 hra).trans (dvd_of_eq hcard.symm)
  exact_mod_cast IsCyclic.card_orderOf_eq_totient hdvd

private lemma sum_totient_two_pow_range (a : ℕ) :
    (∑ r ∈ Finset.range (a + 1), (Nat.totient (2 ^ r) : ℚ)) = (2 : ℚ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, totient_two_pow_rat (Nat.succ_pos a), Nat.succ_sub_one,
      pow_succ]
    ring

private lemma sum_cycTerm_outside_groupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) [Fintype (GroupG n m ℓ)]
    [DecidablePred
      (· ∈ Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ)))] :
    (∑ g ∈ Finset.univ.filter
        (· ∉ Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))),
        cycTerm g) =
      (2 : ℚ) ^ m + ((n - m : ℕ) : ℚ) * (2 : ℚ) ^ (m - 1) := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  let _ : Fintype (ModelG n m ℓ) := Fintype.ofEquiv _ (modelGEquivProd n m ℓ).symm
  rw [Finset.sum_filter, ← (equivModelG hn hm).symm.toEquiv.sum_comp]
  change (∑ u : ModelG n m ℓ,
      if (equivModelG hn hm).symm u ∉
          Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))
      then cycTerm ((equivModelG hn hm).symm u) else 0) = _
  have hstep1 : (∑ u : ModelG n m ℓ,
      if (equivModelG hn hm).symm u ∉
          Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))
      then cycTerm ((equivModelG hn hm).symm u) else 0) =
      ∑ x : ZMod (2 ^ n), ∑ y : ZMod (2 ^ m), ∑ z : ZMod (2 ^ ℓ),
        if ¬ (Even x.val ↔ Even y.val) then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0 := by
    have hcongr : ∀ u : ModelG n m ℓ,
        (if (equivModelG hn hm).symm u ∉
            Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))
          then cycTerm ((equivModelG hn hm).symm u) else 0) =
        if ¬ (Even u.xExp.val ↔ Even u.yExp.val) then cycTerm u else 0 := fun u ↦ by
      refine ite_congr (propext (not_congr ?_))
        (fun _ ↦ cycTerm_equiv (equivModelG hn hm).symm u) (fun _ ↦ rfl)
      rw [mem_centralizer_commutator_groupG_iff hℓ hn hm, (equivModelG hn hm).apply_symm_apply]
    rw [Fintype.sum_congr _ _ hcongr, ← (modelGEquivProd n m ℓ).symm.sum_comp,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rfl
  rw [hstep1]
  have hsplit : ∀ (x : ZMod (2 ^ n)) (y : ZMod (2 ^ m)) (z : ZMod (2 ^ ℓ)),
      (if ¬ (Even x.val ↔ Even y.val) then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) =
        (if ¬ Even x.val ∧ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) +
        (if Even x.val ∧ ¬ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) := by
    intro x y z
    by_cases hx : Even x.val <;> by_cases hy : Even y.val <;> simp [hx, hy]
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Contribution of `S_x`: `¬ Even x.val ∧ Even y.val`.
  have hSx : (∑ x : ZMod (2 ^ n), ∑ y : ZMod (2 ^ m), ∑ z : ZMod (2 ^ ℓ),
      if ¬ Even x.val ∧ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) =
      (2 : ℚ) ^ (m - 1) := by
    have hpt : ∀ (x : ZMod (2 ^ n)) (y : ZMod (2 ^ m)),
        (∑ z : ZMod (2 ^ ℓ),
          if ¬ Even x.val ∧ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) =
          (if ¬ Even x.val then (1 : ℚ) else 0) *
            ((if Even y.val then (1 : ℚ) else 0) * (1 / ((2 : ℚ) ^ (n - 1)))) := by
      intro x y
      have h2l : (2 : ℚ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
      by_cases hx : ¬ Even x.val <;> by_cases hy : Even y.val
      · have hpar : ¬ (Even x.val ↔ Even y.val) := fun h ↦ hx (h.mpr hy)
        have hz : ∀ z : ZMod (2 ^ ℓ),
            (if ¬ Even x.val ∧ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) =
              (1 / ((2 : ℚ) ^ ℓ)) * (1 / ((2 : ℚ) ^ (n - 1))) := fun z ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h, cycTerm,
            normalizer_zpowers_index_modelG hn hm (u := ⟨x, y, z⟩) hpar,
            orderOf_modelG_not_even_x hmn hm (u := ⟨x, y, z⟩) hx hy, totient_two_pow_rat hn]
          push_cast; rfl
        rw [Fintype.sum_congr _ _ hz, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h, one_mul, one_mul]
        field_simp [h2l]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    have h2n : (2 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole,
      card_filter_even_zmod hm, card_filter_not_even_zmod hn, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h2n]
  -- Contribution of `S_y`: `Even x.val ∧ ¬ Even y.val`.
  have hSy : (∑ x : ZMod (2 ^ n), ∑ y : ZMod (2 ^ m), ∑ z : ZMod (2 ^ ℓ),
      if Even x.val ∧ ¬ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) =
      (2 : ℚ) ^ m + ((n - 1 - m : ℕ) : ℚ) * (2 : ℚ) ^ (m - 1) := by
    have hfilter_x : (∑ x : ZMod (2 ^ n), ∑ y : ZMod (2 ^ m), ∑ z : ZMod (2 ^ ℓ),
        if Even x.val ∧ ¬ Even y.val then cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) ↦ Even x.val),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ m) ↦ ¬ Even y.val),
            ∑ z : ZMod (2 ^ ℓ), cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : Even x.val
      · simp only [hx, true_and, ↓reduceIte]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : ¬ Even y.val <;> simp [hy]
      · simp [hx]
    rw [hfilter_x]
    have hbij_x : (∑ i : Multiplicative (ZMod (2 ^ (n - 1))),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ m) ↦ ¬ Even y.val),
          ∑ z : ZMod (2 ^ ℓ),
            cycTerm (⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩ : ModelG n m ℓ)) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) ↦ Even x.val),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ m) ↦ ¬ Even y.val),
            ∑ z : ZMod (2 ^ ℓ), cycTerm (⟨x, y, z⟩ : ModelG n m ℓ) := by
      have hn_pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      refine Finset.sum_bij
        (fun (i : Multiplicative (ZMod (2 ^ (n - 1)))) _ ↦ ((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [even_val_natCast_zmod hn]; exact ⟨i.toAdd.val, by ring⟩⟩)
        (fun i₁ _ i₂ _ h ↦ by
          have hv := congrArg ZMod.val h
          have h1 : 2 * i₁.toAdd.val < 2 ^ n := by have := ZMod.val_lt i₁.toAdd; omega
          have h2 : 2 * i₂.toAdd.val < 2 ^ n := by have := ZMod.val_lt i₂.toAdd; omega
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
          exact Multiplicative.toAdd.injective (ZMod.val_injective _ (by omega)))
        (fun x hx ↦ by
          rcases (Finset.mem_filter.mp hx).2 with ⟨q, hq⟩
          have hq_lt : q < 2 ^ (n - 1) := by have := ZMod.val_lt x; omega
          refine ⟨Multiplicative.ofAdd (q : ZMod (2 ^ (n - 1))), Finset.mem_univ _, ?_⟩
          rw [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt,
            show 2 * q = x.val by omega, ZMod.natCast_zmod_val])
        (fun _ _ ↦ rfl)
    rw [← hbij_x]
    have hinner : ∀ i : Multiplicative (ZMod (2 ^ (n - 1))),
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ m) ↦ ¬ Even y.val),
          ∑ z : ZMod (2 ^ ℓ),
            cycTerm (⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩ : ModelG n m ℓ)) =
          (2 : ℚ) ^ (m - 1) * (1 / (Nat.totient (Nat.lcm (2 ^ m) (orderOf i)) : ℚ)) := by
      intro i
      have hcongr_y : ∀ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ m) ↦ ¬ Even y.val),
          (∑ z : ZMod (2 ^ ℓ),
            cycTerm (⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩ : ModelG n m ℓ)) =
            1 / (Nat.totient (Nat.lcm (2 ^ m) (orderOf i)) : ℚ) := by
        intro y hy
        have hy_odd : ¬ Even y.val := (Finset.mem_filter.mp hy).2
        have hx_ev : Even (((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)).val) := by
          rw [even_val_natCast_zmod hn]; exact ⟨i.toAdd.val, by ring⟩
        have hpar_y : ¬ (Even (((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)).val) ↔ Even y.val) :=
          fun h ↦ hy_odd (h.mp hx_ev)
        have hcongr_z : ∀ z : ZMod (2 ^ ℓ),
            cycTerm (⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩ : ModelG n m ℓ) =
              (1 / ((2 : ℚ) ^ ℓ)) *
                (1 / (Nat.totient (Nat.lcm (2 ^ m) (orderOf i)) : ℚ)) := fun z ↦ by
          rw [cycTerm,
            normalizer_zpowers_index_modelG hn hm
              (u := ⟨((2 * i.toAdd.val : ℕ) : ZMod (2 ^ n)), y, z⟩) hpar_y,
            orderOf_modelG_even_x hmn hm i hy_odd z]
          push_cast
          rfl
        rw [Fintype.sum_congr _ _ hcongr_z, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2l : (2 : ℚ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
        field_simp [h2l]
      rw [Finset.sum_congr rfl hcongr_y, Finset.sum_const, card_filter_not_even_zmod hm,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [sum_zmod_two_pow_orderOf (a := n - 1)
      (fun d ↦ 1 / (Nat.totient (Nat.lcm (2 ^ m) d) : ℚ)),
      show n - 1 + 1 = (m + 1) + (n - 1 - m) by omega, Finset.sum_range_add]
    have hlow : (∑ r ∈ Finset.range (m + 1),
        (Nat.totient (2 ^ r) : ℚ) * (1 / (Nat.totient (Nat.lcm (2 ^ m) (2 ^ r)) : ℚ))) = 2 := by
      have hc : ∀ r ∈ Finset.range (m + 1),
          (Nat.totient (2 ^ r) : ℚ) * (1 / (Nat.totient (Nat.lcm (2 ^ m) (2 ^ r)) : ℚ)) =
            (Nat.totient (2 ^ r) : ℚ) * (1 / ((2 : ℚ) ^ (m - 1))) := fun r hr ↦ by
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Nat.lcm_eq_left (Nat.pow_dvd_pow 2 hrm), totient_two_pow_rat hm]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, sum_totient_two_pow_range m,
        show (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']]
      have h2m : (2 : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) (by norm_num)
      field_simp [h2m]
    have hhigh : (∑ s ∈ Finset.range (n - 1 - m),
        (Nat.totient (2 ^ (m + 1 + s)) : ℚ) *
          (1 / (Nat.totient (Nat.lcm (2 ^ m) (2 ^ (m + 1 + s))) : ℚ))) =
        ((n - 1 - m : ℕ) : ℚ) := by
      have hc : ∀ s ∈ Finset.range (n - 1 - m),
          (Nat.totient (2 ^ (m + 1 + s)) : ℚ) *
            (1 / (Nat.totient (Nat.lcm (2 ^ m) (2 ^ (m + 1 + s))) : ℚ)) = 1 := fun s _ ↦ by
        rw [Nat.lcm_eq_right (Nat.pow_dvd_pow 2 (by omega : m ≤ m + 1 + s))]
        have hne : (Nat.totient (2 ^ (m + 1 + s)) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos (by decide) _)).ne'
        field_simp [hne]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hlow, hhigh, show (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']]
    ring
  rw [hSx, hSy, show ((n - m : ℕ) : ℚ) = 1 + ((n - 1 - m : ℕ) : ℚ) by
    rw [show n - m = 1 + (n - 1 - m) by omega]; push_cast; rfl]
  ring

end OutsideGroupG

/-! ### 4. Outside $C_H(H')$: Normalizer Index, Uniform Order $2^n$, and Sum -/

section OutsideGroupH

private lemma sq_modelH_of_not_iff_even {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ModelH n m ℓ} (hpar : ¬ (Even u.aExp.val ↔ Even u.bExp.val)) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    Even (u ^ 2).aExp.val ∧ Even (u ^ 2).bExp.val ∧ (u ^ 2).cExp = 0 := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  rw [sq, mul_modelH_apply hn hm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [modelHMul_aExp]
    have ha2 : Even (u.aExp + u.aExp).val := by rw [even_val_add_zmod hn]
    exact (even_val_add_zmod hn _ _).mpr
      (iff_of_true ha2 (even_val_modelHCarry hn hm u.bExp u.bExp))
  · simp only [modelHMul_bExp]; rw [even_val_add_zmod hm]
  · simp only [modelHMul_cExp, zmodParitySign_def, parityBit_def]
    by_cases ha : Even u.aExp.val <;> by_cases hb : Even u.bExp.val
    · exact absurd (iff_of_true ha hb) hpar
    · simp [ha, hb]
    · simp [ha, hb]
    · exact absurd (iff_of_false ha hb) hpar

private lemma sq_pow_modelH_of_not_iff_even {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ModelH n m ℓ} (hpar : ¬ (Even u.aExp.val ↔ Even u.bExp.val)) (q : ℕ) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    Even ((u ^ 2) ^ q).aExp.val ∧ Even ((u ^ 2) ^ q).bExp.val ∧ ((u ^ 2) ^ q).cExp = 0 := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  induction q with
  | zero =>
    change Even (0 : ZMod (2 ^ n)).val ∧ Even (0 : ZMod (2 ^ m)).val ∧ (0 : ZMod (2 ^ ℓ)) = 0
    simp
  | succ q ih =>
    obtain ⟨ha1, hb1, hc1⟩ := ih
    obtain ⟨ha2, hb2, hc2⟩ := sq_modelH_of_not_iff_even hn hm hpar
    rw [pow_succ, mul_modelH_apply hn hm]
    refine ⟨?_, ?_, ?_⟩
    · simp only [modelHMul_aExp]
      have ha12 : Even (((u ^ 2) ^ q).aExp + (u ^ 2).aExp).val :=
        (even_val_add_zmod hn _ _).mpr (iff_of_true ha1 ha2)
      exact (even_val_add_zmod hn _ _).mpr
        (iff_of_true ha12 (even_val_modelHCarry hn hm _ _))
    · simp only [modelHMul_bExp]
      exact (even_val_add_zmod hm _ _).mpr (iff_of_true hb1 hb2)
    · simp [modelHMul_cExp, hc1, hc2, parityBit_def, ha2]

private lemma zpowers_inter_commutator_trivial_modelH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u d : ModelH n m ℓ} (hpar : ¬ (Even u.aExp.val ↔ Even u.bExp.val)) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    d ∈ Subgroup.zpowers u → d.aExp = 0 → d.bExp = 0 → d = 1 := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  have : Finite (ModelH n m ℓ) := (Equiv.finite_iff (equivModelH hn hm).toEquiv).mp inferInstance
  intro hd hda hdb
  obtain ⟨t, rfl⟩ := exists_nat_pow_zpowers hd
  rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, rfl⟩
  · obtain ⟨-, -, hc0⟩ := sq_pow_modelH_of_not_iff_even hn hm hpar q
    rw [hq, ← two_mul, pow_mul] at hda hdb ⊢
    ext
    · exact hda
    · exact hdb
    · exact hc0
  · obtain ⟨ha_ev, hb_ev, -⟩ := sq_pow_modelH_of_not_iff_even hn hm hpar q
    rw [pow_add, pow_one, pow_mul, mul_modelH_apply hn hm] at hda hdb
    simp only [modelHMul_aExp, modelHMul_bExp] at hda hdb
    have hua : Even u.aExp.val := by
      have h0 : Even ((((u ^ 2) ^ q).aExp + u.aExp) +
          modelHCarry n m ((u ^ 2) ^ q).bExp u.bExp).val := by rw [hda]; simp
      rw [even_val_add_zmod hn, iff_true_right (even_val_modelHCarry hn hm _ _),
        even_val_add_zmod hn, iff_true_left ha_ev] at h0
      exact h0
    have hub : Even u.bExp.val := by
      have h0 : Even (((u ^ 2) ^ q).bExp + u.bExp).val := by rw [hdb]; simp
      rwa [even_val_add_zmod hm, iff_true_left hb_ev] at h0
    exact absurd (iff_of_true hua hub) hpar

private lemma conj_coords_modelH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v u : ModelH n m ℓ) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (v * u * v⁻¹).aExp = u.aExp ∧ (v * u * v⁻¹).bExp = u.bExp := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  set w := v * u * v⁻¹
  have heq : w * v = v * u := by simp [w, mul_assoc]
  have hb := congrArg ModelH.bExp heq
  rw [mul_modelH_apply hn hm, mul_modelH_apply hn hm] at hb
  simp only [modelHMul_bExp] at hb
  have hb_eq : w.bExp = u.bExp := add_right_cancel (hb.trans (add_comm _ _))
  have ha := congrArg ModelH.aExp heq
  rw [mul_modelH_apply hn hm, mul_modelH_apply hn hm] at ha
  simp only [modelHMul_aExp, hb_eq] at ha
  have hcarry_comm : modelHCarry n m u.bExp v.bExp = modelHCarry n m v.bExp u.bExp := by
    simp only [modelHCarry_def, add_comm u.bExp.val v.bExp.val]
  rw [hcarry_comm] at ha
  refine ⟨?_, hb_eq⟩
  calc w.aExp
      = w.aExp + v.aExp + modelHCarry n m v.bExp u.bExp -
          (v.aExp + modelHCarry n m v.bExp u.bExp) := by ring
    _ = v.aExp + u.aExp + modelHCarry n m v.bExp u.bExp -
          (v.aExp + modelHCarry n m v.bExp u.bExp) := by rw [ha]
    _ = u.aExp := by ring

private lemma normalizer_zpowers_index_modelH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ModelH n m ℓ} (hpar : ¬ (Even u.aExp.val ↔ Even u.bExp.val)) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (Subgroup.normalizer (Subgroup.zpowers u : Set (ModelH n m ℓ))).index = 2 ^ ℓ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  let N := Subgroup.normalizer (Subgroup.zpowers u : Set (ModelH n m ℓ))
  have hmemN : ∀ v : ModelH n m ℓ, v ∈ N ↔ v * u * v⁻¹ = u := fun v ↦ by
    rw [Subgroup.mem_normalizer_iff]
    refine ⟨fun hv ↦ ?_, fun hvu x ↦ ?_⟩
    · have hw : v * u * v⁻¹ ∈ Subgroup.zpowers u := (hv u).mp (Subgroup.mem_zpowers u)
      have hc := conj_coords_modelH hn hm v u
      let d := u⁻¹ * (v * u * v⁻¹)
      have hud : u * d = v * u * v⁻¹ := by simp [d]
      have hdb : d.bExp = 0 := by
        have h := congrArg ModelH.bExp hud
        rw [mul_modelH_apply hn hm, modelHMul_bExp, hc.2] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      have hda : d.aExp = 0 := by
        have h := congrArg ModelH.aExp hud
        rw [mul_modelH_apply hn hm, modelHMul_aExp, hdb, modelHCarry_zero_right, add_zero,
          hc.1] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      have hd1 : d = 1 := zpowers_inter_commutator_trivial_modelH hn hm hpar
        ((Subgroup.zpowers u).mul_mem ((Subgroup.zpowers u).inv_mem (Subgroup.mem_zpowers u)) hw)
        hda hdb
      rw [← hud, hd1, mul_one]
    · have hconj : (MulAut.conj v : ModelH n m ℓ →* ModelH n m ℓ) u = u := hvu
      have hconj_inv : (MulAut.conj v⁻¹ : ModelH n m ℓ →* ModelH n m ℓ) u = u := by
        change v⁻¹ * u * (v⁻¹)⁻¹ = u
        calc v⁻¹ * u * (v⁻¹)⁻¹ = v⁻¹ * u * v := by rw [inv_inv]
          _ = v⁻¹ * (v * u * v⁻¹) * v := by rw [hvu]
          _ = u := by simp [mul_assoc]
      rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
      · calc u ^ k = ((MulAut.conj v : ModelH n m ℓ →* ModelH n m ℓ) u) ^ k := by rw [hconj]
          _ = v * u ^ k * v⁻¹ := (map_zpow (MulAut.conj v) u k).symm
          _ = v * x * v⁻¹ := by rw [hk]
      · calc u ^ k = ((MulAut.conj v⁻¹ : ModelH n m ℓ →* ModelH n m ℓ) u) ^ k := by rw [hconj_inv]
          _ = v⁻¹ * (u ^ k) * (v⁻¹)⁻¹ := (map_zpow (MulAut.conj v⁻¹) u k).symm
          _ = v⁻¹ * (v * x * v⁻¹) * v := by rw [hk, inv_inv]
          _ = x := by simp [mul_assoc]
  let w₀ : ModelH n m ℓ := ⟨1, 1, 0⟩
  let γ : ModelH n m ℓ := ⟨0, 0, 1⟩
  have hw₀_u : w₀ * u * w₀⁻¹ = u * γ := by
    rw [mul_inv_eq_iff_eq_mul]
    rw [mul_modelH_apply hn hm, mul_modelH_apply hn hm, mul_modelH_apply hn hm]
    ext
    · simp only [w₀, γ, modelHMul_aExp, modelHMul_bExp, add_zero, modelHCarry_zero_right]
      rw [show modelHCarry n m 1 u.bExp = modelHCarry n m u.bExp 1 by
        simp only [modelHCarry_def, add_comm]]
      ring
    · simp [w₀, γ, add_comm]
    · simp only [w₀, γ, modelHMul_cExp, parityBit_one hn, parityBit_one hm, zmodParitySign_one hn,
        zmodParitySign_one hm, zmodParitySign_def, parityBit_def]
      by_cases ha : Even u.aExp.val <;> by_cases hb : Even u.bExp.val
      · exact absurd (iff_of_true ha hb) hpar
      · simp [ha, hb]
      · simp [ha, hb]; ring
      · exact absurd (iff_of_false ha hb) hpar
  have hw₀_γ : w₀ * γ * w₀⁻¹ = γ := by
    rw [mul_inv_eq_iff_eq_mul, mul_modelH_apply hn hm, mul_modelH_apply hn hm]
    ext <;> simp [w₀, γ, zmodParitySign_one hn, zmodParitySign_one hm]
  have hw₀_pow : ∀ k : ℕ, (w₀ ^ k) * u * (w₀ ^ k)⁻¹ = u * γ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : w₀ ^ (k + 1) * u * (w₀ ^ (k + 1))⁻¹ =
          w₀ * (w₀ ^ k * u * (w₀ ^ k)⁻¹) * w₀⁻¹ := by rw [pow_succ']; group
      have hcγ : ∀ t : ℕ, w₀ * γ ^ t * w₀⁻¹ = γ ^ t := fun t ↦ by
        simpa [MulAut.conj_apply] using
          (map_pow (MulAut.conj w₀) γ t).trans (congrArg (· ^ t) hw₀_γ)
      rw [hstep, ih, show w₀ * (u * γ ^ k) * w₀⁻¹ =
        (w₀ * u * w₀⁻¹) * (w₀ * γ ^ k * w₀⁻¹) by group, hw₀_u, hcγ k, mul_assoc, ← pow_succ']
  let f : ModelH n m ℓ ⧸ N → ZMod (2 ^ ℓ) :=
    Quotient.lift (fun v : ModelH n m ℓ ↦ (v * u * v⁻¹).cExp) fun v₁ v₂ hrel ↦ by
      have hmem : v₁⁻¹ * v₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
      rw [hmemN] at hmem
      have heq : v₂ * u * v₂⁻¹ = v₁ * u * v₁⁻¹ := by
        calc v₂ * u * v₂⁻¹ = v₁ * ((v₁⁻¹ * v₂) * u * (v₁⁻¹ * v₂)⁻¹) * v₁⁻¹ := by group
          _ = v₁ * u * v₁⁻¹ := by rw [hmem]
      exact congrArg ModelH.cExp heq.symm
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂
      refine Quotient.inductionOn₂' q₁ q₂ fun v₁ v₂ hfv ↦ ?_
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, hmemN]
      have hc1 := conj_coords_modelH hn hm v₁ u
      have hc2 := conj_coords_modelH hn hm v₂ u
      have heq : v₂ * u * v₂⁻¹ = v₁ * u * v₁⁻¹ :=
        ModelH.ext (hc2.1.trans hc1.1.symm) (hc2.2.trans hc1.2.symm) hfv.symm
      calc (v₁⁻¹ * v₂) * u * (v₁⁻¹ * v₂)⁻¹ = v₁⁻¹ * (v₂ * u * v₂⁻¹) * v₁ := by group
        _ = v₁⁻¹ * (v₁ * u * v₁⁻¹) * v₁ := by rw [heq]
        _ = u := by group
    · intro z
      have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
      refine ⟨QuotientGroup.mk (w₀ ^ (z - u.cExp).val), ?_⟩
      change ((w₀ ^ (z - u.cExp).val) * u * (w₀ ^ (z - u.cExp).val)⁻¹).cExp = z
      rw [hw₀_pow, pow_modelHC hn hm, mul_modelH_apply hn hm]
      simp
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_zmod]

private lemma orderOf_modelH_outside {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n)
    {u : ModelH n m ℓ} (hpar : ¬ (Even u.aExp.val ↔ Even u.bExp.val)) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) (by omega) (by omega)
    orderOf u = 2 ^ n := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  dsimp only
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  refine orderOf_eq_two_pow_of_pow_eq_one_of_pow_ne_one hn ?_ ?_
  · let g := (equivModelH hn hm).symm u
    have hsq_ev := sq_modelH_of_not_iff_even hn hm hpar
    have hg2C : g ^ 2 ∈
        Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)) := by
      rw [mem_centralizer_commutator_groupH_iff hℓ hn hm, map_pow,
        (equivModelH hn hm).apply_symm_apply]
      exact iff_of_true hsq_ev.1 hsq_ev.2.1
    let eC := centralizerCommutatorGroupHEquiv hℓ hℓm hmn
    let w := eC ⟨g ^ 2, hg2C⟩
    have hm0 : ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [show 2 ^ (n - 1) = 2 ^ m * 2 ^ (n - 1 - m) by rw [← pow_add]; congr 1; omega,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hℓ0 : ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ ℓ)) = 0 := by
      rw [show 2 ^ (n - 1) = 2 ^ ℓ * 2 ^ (n - 1 - ℓ) by rw [← pow_add]; congr 1; omega,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hw_pow : w ^ (2 ^ (n - 1)) = 1 := by
      ext
      · change (2 ^ (n - 1)) • w.1.toAdd = 0; simp [nsmul_eq_mul]
      · change (2 ^ (n - 1)) • w.2.1.toAdd = 0
        rw [nsmul_eq_mul, hm0, zero_mul]
      · change (2 ^ (n - 1)) • w.2.2.toAdd = 0
        rw [nsmul_eq_mul, hℓ0, zero_mul]
    have hg2_pow : (⟨g ^ 2, hg2C⟩ :
        Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))) ^
          (2 ^ (n - 1)) = 1 :=
      eC.injective (by rw [map_pow, hw_pow, map_one])
    have hg_pow : g ^ (2 ^ n) = 1 := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      rw [hpow, pow_mul]
      exact congrArg Subtype.val hg2_pow
    simpa [g, map_pow] using congrArg (equivModelH hn hm) hg_pow
  · let ψ : ModelH n m ℓ →* Multiplicative (ZMod (2 ^ n)) :=
      { toFun := fun w ↦ Multiplicative.ofAdd (w.aExp + (w.bExp.val : ZMod (2 ^ n)))
        map_one' := by
          change Multiplicative.ofAdd ((0 : ZMod (2 ^ n)) + ((0 : ZMod (2 ^ m)).val : ZMod (2 ^ n)))
            = 1
          simp
        map_mul' := fun w₁ w₂ ↦ by
          rw [mul_modelH_apply hn hm, ← ofAdd_add]
          congr 1
          simp only [modelHMul_aExp, modelHMul_bExp, modelHCarry_def, ZMod.val_add]
          have h1 := ZMod.val_lt w₁.bExp
          have h2 := ZMod.val_lt w₂.bExp
          split_ifs with hge
          · have hmod : (w₁.bExp.val + w₂.bExp.val) % 2 ^ m =
                w₁.bExp.val + w₂.bExp.val - 2 ^ m := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, Nat.cast_sub hge]
            push_cast; ring
          · rw [Nat.mod_eq_of_lt (by omega)]
            push_cast; ring }
    intro h1
    have hp := congrArg (Multiplicative.toAdd ∘ ψ) h1
    simp only [Function.comp_apply, map_pow, map_one, toAdd_pow, toAdd_one] at hp
    have hnot_ev : ¬ Even (u.aExp + (u.bExp.val : ZMod (2 ^ n))).val := by
      rw [even_val_add_zmod hn, even_val_natCast_zmod hn]
      exact hpar
    exact half_pow_nsmul_ne_zero_of_not_even hn hnot_ev hp

private lemma sum_cycTerm_outside_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) [Fintype (GroupH n m ℓ)]
    [DecidablePred
      (· ∈ Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ)))] :
    (∑ g ∈ Finset.univ.filter
        (· ∉ Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))),
        cycTerm g) =
      (2 : ℚ) ^ m := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ (by decide)⟩
  let _ : Fintype (ModelH n m ℓ) := Fintype.ofEquiv _ (modelHEquivProd n m ℓ).symm
  rw [Finset.sum_filter, ← (equivModelH hn hm).symm.toEquiv.sum_comp]
  change (∑ u : ModelH n m ℓ,
      if (equivModelH hn hm).symm u ∉
          Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))
      then cycTerm ((equivModelH hn hm).symm u) else 0) = _
  have hstep1 : (∑ u : ModelH n m ℓ,
      if (equivModelH hn hm).symm u ∉
          Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))
      then cycTerm ((equivModelH hn hm).symm u) else 0) =
      ∑ a : ZMod (2 ^ n), ∑ b : ZMod (2 ^ m), ∑ c : ZMod (2 ^ ℓ),
        if ¬ (Even a.val ↔ Even b.val) then cycTerm (⟨a, b, c⟩ : ModelH n m ℓ) else 0 := by
    have hcongr : ∀ u : ModelH n m ℓ,
        (if (equivModelH hn hm).symm u ∉
            Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))
          then cycTerm ((equivModelH hn hm).symm u) else 0) =
        if ¬ (Even u.aExp.val ↔ Even u.bExp.val) then cycTerm u else 0 := fun u ↦ by
      refine ite_congr (propext (not_congr ?_))
        (fun _ ↦ cycTerm_equiv (equivModelH hn hm).symm u) (fun _ ↦ rfl)
      rw [mem_centralizer_commutator_groupH_iff hℓ hn hm, (equivModelH hn hm).apply_symm_apply]
    rw [Fintype.sum_congr _ _ hcongr, ← (modelHEquivProd n m ℓ).symm.sum_comp,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rfl
  rw [hstep1]
  have hpt : ∀ (a : ZMod (2 ^ n)) (b : ZMod (2 ^ m)),
      (∑ c : ZMod (2 ^ ℓ),
        if ¬ (Even a.val ↔ Even b.val) then cycTerm (⟨a, b, c⟩ : ModelH n m ℓ) else 0) =
        (if ¬ Even a.val then (1 : ℚ) else 0) *
          ((if Even b.val then (1 : ℚ) else 0) * (1 / ((2 : ℚ) ^ (n - 1)))) +
        (if Even a.val then (1 : ℚ) else 0) *
          ((if ¬ Even b.val then (1 : ℚ) else 0) * (1 / ((2 : ℚ) ^ (n - 1)))) :=
    fun a b ↦ by
      have h2l : (2 : ℚ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
      by_cases ha : Even a.val <;> by_cases hb : Even b.val
      · simp [ha, hb]
      · have hpar : ¬ (Even a.val ↔ Even b.val) := by simp [ha, hb]
        have hc : ∀ c : ZMod (2 ^ ℓ),
            (if ¬ (Even a.val ↔ Even b.val) then cycTerm (⟨a, b, c⟩ : ModelH n m ℓ) else 0) =
              (1 / ((2 : ℚ) ^ ℓ)) * (1 / ((2 : ℚ) ^ (n - 1))) := fun c ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h, cycTerm,
            normalizer_zpowers_index_modelH hn hm (u := ⟨a, b, c⟩) hpar,
            orderOf_modelH_outside hℓ hℓm hmn (u := ⟨a, b, c⟩) hpar, totient_two_pow_rat hn]
          push_cast; rfl
        rw [Fintype.sum_congr _ _ hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        simp only [ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_mul, zero_add,
          one_mul]
        field_simp [h2l]
      · have hpar : ¬ (Even a.val ↔ Even b.val) := by simp [ha, hb]
        have hc : ∀ c : ZMod (2 ^ ℓ),
            (if ¬ (Even a.val ↔ Even b.val) then cycTerm (⟨a, b, c⟩ : ModelH n m ℓ) else 0) =
              (1 / ((2 : ℚ) ^ ℓ)) * (1 / ((2 : ℚ) ^ (n - 1))) := fun c ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h, cycTerm,
            normalizer_zpowers_index_modelH hn hm (u := ⟨a, b, c⟩) hpar,
            orderOf_modelH_outside hℓ hℓm hmn (u := ⟨a, b, c⟩) hpar, totient_two_pow_rat hn]
          push_cast; rfl
        rw [Fintype.sum_congr _ _ hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        simp only [ha, hb, not_false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
        field_simp [h2l]
      · simp [ha, hb]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole,
    card_filter_even_zmod hm, card_filter_not_even_zmod hm, card_filter_even_zmod hn,
    card_filter_not_even_zmod hn, Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (2 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
  have hm_pow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hm_pow]
  field_simp [h2n]
  ring

end OutsideGroupH

/-! ### 5. Exact Difference $|\mathcal{C}(H)| - |\mathcal{C}(G)|$ and Group-Algebra Consequences -/

section MainResults

private lemma card_cyclicSubgroupConjClasses_diff_rat {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (Nat.card (CyclicSubgroupConjClasses (GroupH n m ℓ)) : ℚ) -
        (Nat.card (CyclicSubgroupConjClasses (GroupG n m ℓ)) : ℚ) =
      ((n - m : ℕ) : ℚ) * (2 : ℚ) ^ (m - 1) * ((2 : ℚ) ^ (ℓ - 1) - 1) := by
  classical
  let _ : Fintype (GroupG n m ℓ) := Fintype.ofFinite _
  let _ : Fintype (GroupH n m ℓ) := Fintype.ofFinite _
  let CG := Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))
  let CH := Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))
  have hG_tot : (Nat.card (CyclicSubgroupConjClasses (GroupG n m ℓ)) : ℚ) =
      (∑ g ∈ Finset.univ.filter (· ∈ CG), cycTerm g) +
        (∑ g ∈ Finset.univ.filter (· ∉ CG), cycTerm g) := by
    rw [card_cyclicSubgroupConjClasses_eq_sum]
    change (∑ g : GroupG n m ℓ, cycTerm g) = _
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ CG) cycTerm).symm
  have hH_tot : (Nat.card (CyclicSubgroupConjClasses (GroupH n m ℓ)) : ℚ) =
      (∑ h ∈ Finset.univ.filter (· ∈ CH), cycTerm h) +
        (∑ h ∈ Finset.univ.filter (· ∉ CH), cycTerm h) := by
    rw [card_cyclicSubgroupConjClasses_eq_sum]
    change (∑ h : GroupH n m ℓ, cycTerm h) = _
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ CH) cycTerm).symm
  have hG_in := sum_cycTerm_inside_centralizer
    (isMulCommutative_centralizer_commutator_groupG hℓ hℓm hmn)
    (index_centralizer_commutator_groupG hℓ hℓm hmn)
    (omegaRel_commutator_le_centralizer_groupG hℓ hℓm hmn)
    (fun K _ hK ↦ normal_iff_le_center_or_le_omegaRel_groupG hℓ hℓm hmn K hK)
  have hH_in := sum_cycTerm_inside_centralizer
    (isMulCommutative_centralizer_commutator_groupH hℓ hℓm hmn)
    (index_centralizer_commutator_groupH hℓ hℓm hmn)
    (omegaRel_commutator_le_centralizer_groupH hℓ hℓm hmn)
    (fun K _ hK ↦ normal_iff_le_center_or_le_omegaRel_groupH hℓ hℓm hmn K hK)
  have hG_out := sum_cycTerm_outside_groupG hℓ hℓm hmn
  have hH_out := sum_cycTerm_outside_groupH hℓ hℓm hmn
  have hZ_eq :=
    card_cyclicSubgroupConjClasses_eq_of_mulEquiv (centerGroupGEquivCenterGroupH hℓ hℓm hmn)
  have hΩ_eq :=
    card_cyclicSubgroupConjClasses_eq_of_mulEquiv (omegaRelCommutatorGroupGEquivGroupH hℓ hℓm hmn)
  have hInf_eq :=
    card_cyclicSubgroupConjClasses_eq_of_mulEquiv (omegaRelInfCenterGroupGEquivGroupH hℓ hℓm hmn)
  have hCG_eq :=
    card_cyclicSubgroupConjClasses_eq_of_mulEquiv (centralizerCommutatorGroupGEquiv hℓ hℓm hmn)
  have hCH_eq :=
    card_cyclicSubgroupConjClasses_eq_of_mulEquiv (centralizerCommutatorGroupHEquiv hℓ hℓm hmn)
  rw [hH_tot, hG_tot, hH_in, hG_in, hH_out, hG_out, hZ_eq, hΩ_eq, hInf_eq, hCG_eq, hCH_eq]
  have hCH_ab := card_cyclicSubgroupConjClasses_prod_three_rat
    (p := 2) (n := n - 1) (m := m) (ℓ := ℓ) Nat.prime_two (by omega) (by omega)
  have hCG_ab := card_cyclicSubgroupConjClasses_prod_three_rat
    (p := 2) (n := n) (m := m - 1) (ℓ := ℓ) Nat.prime_two (by omega) (by omega)
  change (1 / 2 : ℚ) * ((Nat.card (CyclicSubgroupConjClasses
      (Multiplicative (ZMod (2 ^ (n - 1))) × Multiplicative (ZMod (2 ^ m)) ×
        Multiplicative (ZMod (2 ^ ℓ)))) : ℚ) + _ + _ - _) + _ -
    ((1 / 2 : ℚ) * ((Nat.card (CyclicSubgroupConjClasses
      (Multiplicative (ZMod (2 ^ n)) × Multiplicative (ZMod (2 ^ (m - 1))) ×
        Multiplicative (ZMod (2 ^ ℓ)))) : ℚ) + _ + _ - _) + _) = _
  rw [hCH_ab, hCG_ab]
  obtain ⟨d, hd⟩ : ∃ d, n = m + 1 + d := ⟨n - m - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, m = ℓ + 1 + e := ⟨m - ℓ - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, ℓ = f + 2 := ⟨ℓ - 2, by omega⟩
  subst hd; subst he; subst hf
  simp only [show f + 2 + 1 + e + 1 + d - 1 - (f + 2 + 1 + e) = d by omega,
    show f + 2 + 1 + e + 1 + d - (f + 2 + 1 + e) = d + 1 by omega,
    show f + 2 + 1 + e - 1 = f + 2 + e by omega,
    show f + 2 + 1 + e + 1 + d - (f + 2 + e) = d + 2 by omega,
    show f + 2 + 1 + e - (f + 2) = e + 1 by omega,
    show f + 2 + e - (f + 2) = e by omega,
    show f + 2 - 1 = f + 1 by omega, two_mul]
  push_cast [pow_add, pow_succ]
  norm_num
  ring

/-- Exact additive relation between the numbers of conjugacy classes of cyclic subgroups of
$H(n, m, \ell)$ and $G(n, m, \ell)$ when $2 \le \ell < m < n$:
$|\mathcal{C}(H)| = |\mathcal{C}(G)| + (n - m) 2^{m - 1} (2^{\ell - 1} - 1)$. -/
theorem card_cyclicSubgroupConjClasses_groupH_eq_add {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Nat.card (CyclicSubgroupConjClasses (GroupH n m ℓ)) =
      Nat.card (CyclicSubgroupConjClasses (GroupG n m ℓ)) +
        (n - m) * 2 ^ (m - 1) * (2 ^ (ℓ - 1) - 1) := by
  apply Nat.cast_injective (R := ℚ)
  have hdiff := card_cyclicSubgroupConjClasses_diff_rat hℓ hℓm hmn
  have h1le : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow (ℓ - 1) 2 (by decide)
  push_cast [Nat.cast_sub h1le]
  linarith

/-- Strict inequality $|\mathcal{C}(G(n, m, \ell))| < |\mathcal{C}(H(n, m, \ell))|$ when
$2 \le \ell < m < n$. -/
theorem card_cyclicSubgroupConjClasses_groupG_lt_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Nat.card (CyclicSubgroupConjClasses (GroupG n m ℓ)) <
      Nat.card (CyclicSubgroupConjClasses (GroupH n m ℓ)) := by
  rw [card_cyclicSubgroupConjClasses_groupH_eq_add hℓ hℓm hmn]
  have hnm : 0 < n - m := by omega
  have hm_pos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
  have hℓ_gt1 : 1 < 2 ^ (ℓ - 1) :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod_pos : 0 < (n - m) * 2 ^ (m - 1) * (2 ^ (ℓ - 1) - 1) :=
    Nat.mul_pos (Nat.mul_pos hnm hm_pos) (by omega)
  omega

/-- Natural-number difference formula
$|\mathcal{C}(H(n, m, \ell))| - |\mathcal{C}(G(n, m, \ell))| =
(n - m) 2^{m - 1} (2^{\ell - 1} - 1)$ when $2 \le \ell < m < n$. -/
theorem card_cyclicSubgroupConjClasses_groupH_sub_groupG {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Nat.card (CyclicSubgroupConjClasses (GroupH n m ℓ)) -
        Nat.card (CyclicSubgroupConjClasses (GroupG n m ℓ)) =
      (n - m) * 2 ^ (m - 1) * (2 ^ (ℓ - 1) - 1) := by
  rw [card_cyclicSubgroupConjClasses_groupH_eq_add hℓ hℓm hmn, Nat.add_sub_cancel_left]

/-- Signed integer difference formula
$|\mathcal{C}(H(n, m, \ell))| - |\mathcal{C}(G(n, m, \ell))| =
(n - m) 2^{m - 1} (2^{\ell - 1} - 1)$ in $\mathbb{Z}$ when $2 \le \ell < m < n$. -/
theorem card_cyclicSubgroupConjClasses_groupH_sub_groupG_int {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    (Nat.card (CyclicSubgroupConjClasses (GroupH n m ℓ)) : ℤ) -
        (Nat.card (CyclicSubgroupConjClasses (GroupG n m ℓ)) : ℤ) =
      ((n - m : ℕ) : ℤ) * 2 ^ (m - 1) * (2 ^ (ℓ - 1) - 1) := by
  rw [card_cyclicSubgroupConjClasses_groupH_eq_add hℓ hℓm hmn]
  have h1le : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow (ℓ - 1) 2 (by decide)
  push_cast [Int.ofNat_sub h1le]
  ring

/-- The complex group algebras $\mathbb{C}[G(n, m, \ell)]$ and $\mathbb{C}[H(n, m, \ell)]$ are
isomorphic as $\mathbb{C}$-algebras when $2 \le \ell < m < n$. -/
theorem nonempty_complex_algEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Nonempty (MonoidAlgebra ℂ (GroupG n m ℓ) ≃ₐ[ℂ] MonoidAlgebra ℂ (GroupH n m ℓ)) := by
  let CG := Subgroup.centralizer (_root_.commutator (GroupG n m ℓ) : Set (GroupG n m ℓ))
  let CH := Subgroup.centralizer (_root_.commutator (GroupH n m ℓ) : Set (GroupH n m ℓ))
  let _ : IsMulCommutative CG := isMulCommutative_centralizer_commutator_groupG hℓ hℓm hmn
  let _ : IsMulCommutative CH := isMulCommutative_centralizer_commutator_groupH hℓ hℓm hmn
  exact nonempty_complex_algEquiv_of_abelian_index_two
    ((natCard_groupG (by omega) (by omega)).trans (natCard_groupH (by omega) (by omega)).symm)
    ((index_commutator_groupG hℓ hℓm hmn).trans (index_commutator_groupH hℓ hℓm hmn).symm)
    CG (index_centralizer_commutator_groupG hℓ hℓm hmn)
    CH (index_centralizer_commutator_groupH hℓ hℓm hmn)

/-- The rational group algebras $\mathbb{Q}[G(n, m, \ell)]$ and $\mathbb{Q}[H(n, m, \ell)]$ are
not ring-isomorphic when $2 \le \ell < m < n$. -/
theorem isEmpty_rat_ringEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    IsEmpty (MonoidAlgebra ℚ (GroupG n m ℓ) ≃+* MonoidAlgebra ℚ (GroupH n m ℓ)) :=
  ⟨fun e ↦ (card_cyclicSubgroupConjClasses_groupG_lt_groupH hℓ hℓm hmn).ne
    (card_cyclicSubgroupConjClasses_eq_of_rat_ringEquiv e)⟩

/-- Negated `Nonempty` form of ring non-isomorphism between $\mathbb{Q}[G(n, m, \ell)]$ and
$\mathbb{Q}[H(n, m, \ell)]$ when $2 \le \ell < m < n$. -/
theorem not_nonempty_rat_ringEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ¬ Nonempty (MonoidAlgebra ℚ (GroupG n m ℓ) ≃+* MonoidAlgebra ℚ (GroupH n m ℓ)) :=
  fun ⟨e⟩ ↦ (isEmpty_rat_ringEquiv_groupG_groupH hℓ hℓm hmn).false e

/-- The rational group algebras $\mathbb{Q}[G(n, m, \ell)]$ and $\mathbb{Q}[H(n, m, \ell)]$ are
not isomorphic as $\mathbb{Q}$-algebras when $2 \le \ell < m < n$. -/
theorem isEmpty_rat_algEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    IsEmpty (MonoidAlgebra ℚ (GroupG n m ℓ) ≃ₐ[ℚ] MonoidAlgebra ℚ (GroupH n m ℓ)) :=
  ⟨fun e ↦ (isEmpty_rat_ringEquiv_groupG_groupH hℓ hℓm hmn).false e.toRingEquiv⟩

/-- Negated `Nonempty` form of $\mathbb{Q}$-algebra non-isomorphism between
$\mathbb{Q}[G(n, m, \ell)]$ and $\mathbb{Q}[H(n, m, \ell)]$ when $2 \le \ell < m < n$. -/
theorem not_nonempty_rat_algEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ¬ Nonempty (MonoidAlgebra ℚ (GroupG n m ℓ) ≃ₐ[ℚ] MonoidAlgebra ℚ (GroupH n m ℓ)) :=
  fun ⟨e⟩ ↦ (isEmpty_rat_algEquiv_groupG_groupH hℓ hℓm hmn).false e

/-- Combined statement over characteristic-zero fields: when $2 \le \ell < m < n$,
$\mathbb{C}[G(n, m, \ell)] \simeq_{\mathbb{C}} \mathbb{C}[H(n, m, \ell)]$, whereas
$\mathbb{Q}[G(n, m, \ell)] \not\simeq_{\mathbb{Q}} \mathbb{Q}[H(n, m, \ell)]$. -/
theorem complex_algEquiv_and_not_rat_algEquiv {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    Nonempty (MonoidAlgebra ℂ (GroupG n m ℓ) ≃ₐ[ℂ] MonoidAlgebra ℂ (GroupH n m ℓ)) ∧
      ¬ Nonempty (MonoidAlgebra ℚ (GroupG n m ℓ) ≃ₐ[ℚ] MonoidAlgebra ℚ (GroupH n m ℓ)) :=
  ⟨nonempty_complex_algEquiv_groupG_groupH hℓ hℓm hmn,
    not_nonempty_rat_algEquiv_groupG_groupH hℓ hℓm hmn⟩

/-- The groups $G(n, m, \ell)$ and $H(n, m, \ell)$ are not isomorphic when $2 \le \ell < m < n$. -/
theorem isEmpty_mulEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    IsEmpty (GroupG n m ℓ ≃* GroupH n m ℓ) :=
  ⟨fun e ↦ (card_cyclicSubgroupConjClasses_groupG_lt_groupH hℓ hℓm hmn).ne
    (card_cyclicSubgroupConjClasses_eq_of_mulEquiv e)⟩

/-- Negated `Nonempty` form of group non-isomorphism $G(n, m, \ell) \not\simeq H(n, m, \ell)$
when $2 \le \ell < m < n$. -/
theorem not_nonempty_mulEquiv_groupG_groupH {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hmn : m < n) :
    ¬ Nonempty (GroupG n m ℓ ≃* GroupH n m ℓ) :=
  fun ⟨e⟩ ↦ (isEmpty_mulEquiv_groupG_groupH hℓ hℓm hmn).false e

end MainResults

end Papers.arxiv_2508_14169
