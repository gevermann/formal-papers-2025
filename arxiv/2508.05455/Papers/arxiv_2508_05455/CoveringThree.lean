module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Rings as unions of
   proper ideals", arXiv:2508.05455 (v2), https://arxiv.org/abs/2508.05455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Prod
public import Papers.arxiv_2508_05455.Families

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Characterization of Rings with Ideal Covering Numbers Three and Matrix Subrings $V, W$

This module proves in Lean with standard axioms the unconditional characterization of associative
(not necessarily commutative or unital) rings `[NonUnitalRing R]` whose two-sided, left, or right
ideal covering number equals `3`, together with the structural and covering properties of the
unital matrix subrings $V \le \mathcal{M}_2(\mathbb{Z}_2)$ and $W \le \mathcal{M}_3(\mathbb{Z}_2)$
from Malcolm Hoong Wai Chen, *Rings as unions of proper ideals* (`arXiv:2508.05455v2`).

## Main declarations

- `Papers.«arxiv-2508.05455».twoSidedIdealCoveringNumber_eq_three_iff`,
  `Papers.«arxiv-2508.05455».leftIdealCoveringNumber_eq_three_iff`,
  `Papers.«arxiv-2508.05455».rightIdealCoveringNumber_eq_three_iff`,
  `Papers.«arxiv-2508.05455».idealCoveringNumbers_eq_three_characterization`: unconditional
  characterization of $\eta(R) = 3$, $\eta_\ell(R) = 3$, and $\eta_r(R) = 3$ for arbitrary
  `[NonUnitalRing R]` in terms of factor rings isomorphic to $X$, $Y$, and $Z$.
- `Papers.«arxiv-2508.05455».subringV`, `Papers.«arxiv-2508.05455».subringW`,
  `Papers.«arxiv-2508.05455».coe_subringV_eq_four_matrices`,
  `Papers.«arxiv-2508.05455».coe_subringW_eq_setOf_subringWMat`,
  `Papers.«arxiv-2508.05455».coveringNumber_subringV`,
  `Papers.«arxiv-2508.05455».coveringNumber_subringW`: the four-element diagonal matrix subring
  $V \le \mathcal{M}_2(\mathbb{Z}_2)$ and eight-element matrix subring
  $W \le \mathcal{M}_3(\mathbb{Z}_2)$, both having subring covering number `3` and left, right,
  and two-sided ideal covering numbers `⊤`.
- `Papers.«arxiv-2508.05455».subringV_prod_subringX_counterexample`,
  `Papers.«arxiv-2508.05455».subringW_prod_subringX_counterexample`: concrete non-unital direct
  product rings $V \times X$ and $W \times X$ admitting factor rings isomorphic to $V$ (resp. $W$),
  possessing no multiplicative identity, and having $\eta = \eta_\ell = \eta_r = 3$.

## Source correspondence

- `rings-unions-of-ideals-v2.tex` (`arXiv:2508.05455v2`):
  - Section 1, Corollary 1.2 (`\label{cor}`, lines 72–84) and Section 2, proof of Corollary 1.2
    (lines 139–154): `twoSidedIdealCoveringNumber_eq_three_iff`,
    `leftIdealCoveringNumber_eq_three_iff`, `rightIdealCoveringNumber_eq_three_iff`, and
    `idealCoveringNumbers_eq_three_characterization`.
  - Section 2, lines 141–142: `subringV`, `coe_subringV_eq_four_matrices`, `card_subringV`,
    `coveringNumber_subringV`, `subringW`, `coe_subringW_eq_setOf_subringWMat`, `card_subringW`,
    and `coveringNumber_subringW`.
  - Section 2, line 146: `subringV_prod_subringX_counterexample` and
    `subringW_prod_subringX_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2508_05455

/-! ### Presentation recognition helpers for four-element quotients -/

private lemma zmod2_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma bijective_of_four_values {α Q : Type*} [AddCommGroup Q] (f : α → Q)
    (u00 u10 u01 u11 : α)
    (hcover_dom : ∀ u : α, u = u00 ∨ u = u10 ∨ u = u01 ∨ u = u11)
    (hf00 : f u00 = 0) (hf10 : ∃ a : Q, f u10 = a ∧ f u01 ≠ 0 ∧ a ≠ 0 ∧ a + f u01 ≠ 0 ∧
      2 • a = 0 ∧ f u11 = a + f u01 ∧ ∀ q : Q, q = 0 ∨ q = a ∨ q = f u01 ∨ q = a + f u01) :
    Function.Bijective f := by
  obtain ⟨a, ha10, hb_ne0, ha_ne0, hab_ne0, h2a, ha11, hexh⟩ := hf10
  set b := f u01
  have ha_neb : a ≠ b := fun h ↦ by
    subst h
    exact hab_ne0 (by rwa [← two_nsmul])
  have ha_neab : a ≠ a + b := fun h ↦ hb_ne0 (left_eq_add.mp h)
  have hb_neab : b ≠ a + b := fun h ↦ ha_ne0 (right_eq_add.mp h)
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun q ↦ ?_⟩
  · rcases hcover_dom u₁ with rfl | rfl | rfl | rfl <;>
      rcases hcover_dom u₂ with rfl | rfl | rfl | rfl
    all_goals try rfl
    · exact (ha_ne0 (hf00.symm.trans hu |>.trans ha10).symm).elim
    · exact (hb_ne0 (hf00.symm.trans hu).symm).elim
    · exact (hab_ne0 (hf00.symm.trans hu |>.trans ha11).symm).elim
    · exact (ha_ne0 (ha10.symm.trans hu |>.trans hf00)).elim
    · exact (ha_neb (ha10.symm.trans hu)).elim
    · exact (ha_neab (ha10.symm.trans hu |>.trans ha11)).elim
    · exact (hb_ne0 (hu.trans hf00)).elim
    · exact (ha_neb (hu.trans ha10).symm).elim
    · exact (hb_neab (hu.trans ha11)).elim
    · exact (hab_ne0 (ha11.symm.trans hu |>.trans hf00)).elim
    · exact (ha_neab (ha11.symm.trans hu |>.trans ha10).symm).elim
    · exact (hb_neab (ha11.symm.trans hu).symm).elim
  · rcases hexh q with rfl | rfl | rfl | rfl
    · exact ⟨u00, hf00⟩
    · exact ⟨u10, ha10⟩
    · exact ⟨u01, rfl⟩
    · exact ⟨u11, ha11⟩

private lemma nonempty_ringEquiv_subringX_of_four_elements {Q : Type*} [NonUnitalRing Q]
    (a b : Q) (h2a : 2 • a = 0) (h2b : 2 • b = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab_ne : a + b ≠ 0)
    (hexh : ∀ q : Q, q = 0 ∨ q = a ∨ q = b ∨ q = a + b)
    (haa : a * a = 0) (hbb : b * b = 0) (hab : a * b = 0) (hba : b * a = 0) :
    Nonempty (Q ≃+* subringX) := by
  have : Fact (1 < 2) := ⟨by decide⟩
  let f : RingR1 2 →ₙ+* Q := ringR1Lift a b h2a h2b haa hbb hab hba
  have hfA : f (r1GenA 2) = a := ringR1Lift_r1GenA a b h2a h2b haa hbb hab hba
  have hfB : f (r1GenB 2) = b := ringR1Lift_r1GenB a b h2a h2b haa hbb hab hba
  have hdom : ∀ u : RingR1 2,
      u = 0 ∨ u = r1GenA 2 ∨ u = r1GenB 2 ∨ u = r1GenA 2 + r1GenB 2 := fun u ↦ by
    rcases zmod2_zero_or_one u.x with hx | hx <;> rcases zmod2_zero_or_one u.y with hy | hy
    · left; ext <;> simp [hx, hy]
    · right; right; left; ext <;> simp [hx, hy]
    · right; left; ext <;> simp [hx, hy]
    · right; right; right; ext <;> simp [hx, hy]
  have hbij : Function.Bijective f :=
    bijective_of_four_values f 0 (r1GenA 2) (r1GenB 2) (r1GenA 2 + r1GenB 2) hdom (map_zero f)
      ⟨a, hfA, by rwa [hfB], ha, by rwa [hfB], h2a, by rw [map_add, hfA, hfB],
        by rwa [hfB]⟩
  exact ⟨(RingEquiv.ofBijective f hbij).symm.trans subringXEquivR1.symm⟩

private lemma nonempty_ringEquiv_subringY_of_four_elements {Q : Type*} [NonUnitalRing Q]
    (a b : Q) (h2a : 2 • a = 0) (h2b : 2 • b = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab_ne : a + b ≠ 0)
    (hexh : ∀ q : Q, q = 0 ∨ q = a ∨ q = b ∨ q = a + b)
    (haa : a * a = a) (hbb : b * b = b) (hab : a * b = b) (hba : b * a = a) :
    Nonempty (Q ≃+* subringY) := by
  have : Fact (1 < 2) := ⟨by decide⟩
  let f : RingR2 2 →ₙ+* Q := ringR2Lift a b h2a h2b haa hbb hab hba
  have hfA : f (r2GenA 2) = a := ringR2Lift_r2GenA a b h2a h2b haa hbb hab hba
  have hfB : f (r2GenB 2) = b := ringR2Lift_r2GenB a b h2a h2b haa hbb hab hba
  have hdom : ∀ u : RingR2 2,
      u = 0 ∨ u = r2GenA 2 ∨ u = r2GenB 2 ∨ u = r2GenA 2 + r2GenB 2 := fun u ↦ by
    rcases zmod2_zero_or_one u.x with hx | hx <;> rcases zmod2_zero_or_one u.y with hy | hy
    · left; ext <;> simp [hx, hy]
    · right; right; left; ext <;> simp [hx, hy]
    · right; left; ext <;> simp [hx, hy]
    · right; right; right; ext <;> simp [hx, hy]
  have hbij : Function.Bijective f :=
    bijective_of_four_values f 0 (r2GenA 2) (r2GenB 2) (r2GenA 2 + r2GenB 2) hdom (map_zero f)
      ⟨a, hfA, by rwa [hfB], ha, by rwa [hfB], h2a, by rw [map_add, hfA, hfB],
        by rwa [hfB]⟩
  exact ⟨(RingEquiv.ofBijective f hbij).symm.trans subringYEquivR2.symm⟩

/-! ### Small `ZMod 2 × ZMod 2` combinatorics helpers for Scorza's decomposition -/

private lemma zmod2_prod_mem_zmultiples {v p : ZMod 2 × ZMod 2} :
    p ∈ AddSubgroup.zmultiples v ↔ p = 0 ∨ p = v := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hp ↦ ⟨0, by simp [hp]⟩) (fun hp ↦ ⟨1, by simp [hp]⟩)⟩
  rintro ⟨k, rfl⟩
  have h2v : (2 : ℤ) • v = 0 := by ext <;> exact CharTwo.two_nsmul _
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, mul_comm, mul_zsmul, h2v, zsmul_zero]
  · right; rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, h2v, zsmul_zero, zero_add]

private lemma zmod2_prod_exhaust :
    ∀ {p₁ p₂ : ZMod 2 × ZMod 2}, p₁ ≠ 0 → p₂ ≠ 0 → p₁ + p₂ ≠ 0 →
      ∀ q : ZMod 2 × ZMod 2, q = 0 ∨ q = p₁ ∨ q = p₂ ∨ q = p₁ + p₂ := by
  decide

private lemma zmod2_prod_dichotomy :
    ∀ {u v : ZMod 2 × ZMod 2},
      (u = 0 ∨ u = (1, 0)) → (v = 0 ∨ v = (0, 1)) → (u + v = 0 ∨ u + v = (1, 1)) →
      (u = 0 ∧ v = 0) ∨ (u = (1, 0) ∧ v = (0, 1)) := by
  decide

private lemma zmod2_prod_shift_01 :
    ∀ {p : ZMod 2 × ZMod 2}, ¬ (p = 0 ∨ p = (1, 0)) →
      p - (0, 1) = 0 ∨ p - (0, 1) = (1, 0) := by
  decide

/-! ### Unconditional characterization of rings with ideal covering numbers three -/

/-- For every associative non-unital ring `R`, the two-sided ideal covering number of `R` equals
`3` if and only if `R` admits a two-sided ideal `I` whose factor ring `R ⧸ I` is isomorphic to
`subringX`. -/
theorem twoSidedIdealCoveringNumber_eq_three_iff {R : Type*} [NonUnitalRing R] :
    TwoSidedIdeal.coveringNumber R = 3 ↔
      ∃ I : TwoSidedIdeal R, Nonempty ((R ⧸ I) ≃+* subringX) := by
  constructor
  · intro h3
    obtain ⟨J, hproper, hcov⟩ := TwoSidedIdeal.exists_cover_of_coveringNumber_eq_nat (n := 3) h3
    let J₀ := J 0
    let J₁ := J 1
    let J₂ := J 2
    let I : TwoSidedIdeal R := J₀ ⊓ J₁ ⊓ J₂
    let H₀ := J₀.toAddSubgroup
    let H₁ := J₁.toAddSubgroup
    let H₂ := J₂.toAddSubgroup
    have hH₀ : H₀ ≠ ⊤ := fun h ↦ hproper 0 (eq_top_iff.mpr fun x _ ↦
      TwoSidedIdeal.mem_toAddSubgroup.mp (show x ∈ H₀ from h ▸ AddSubgroup.mem_top x))
    have hH₁ : H₁ ≠ ⊤ := fun h ↦ hproper 1 (eq_top_iff.mpr fun x _ ↦
      TwoSidedIdeal.mem_toAddSubgroup.mp (show x ∈ H₁ from h ▸ AddSubgroup.mem_top x))
    have hH₂ : H₂ ≠ ⊤ := fun h ↦ hproper 2 (eq_top_iff.mpr fun x _ ↦
      TwoSidedIdeal.mem_toAddSubgroup.mp (show x ∈ H₂ from h ▸ AddSubgroup.mem_top x))
    have hcov3 : (H₀ : Set R) ∪ (H₁ : Set R) ∪ (H₂ : Set R) = Set.univ := by
      ext x; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    set K : AddSubgroup R := H₀ ⊓ H₁ ⊓ H₂
    have hmem_IK : ∀ x : R, x ∈ I ↔ x ∈ K := fun x ↦ by
      simp [I, K, H₀, H₁, H₂, TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_toAddSubgroup]
    obtain ⟨h01, h02, h12⟩ :=
      AddSubgroup.inf_eq_inf_inf_of_union_three_eq_univ hH₀ hH₁ hH₂ hcov3
    obtain ⟨_, a, b, ha0, haK, hb1, hbK, hab2, habK, e, he_a, he_b, he_ab, -⟩ :=
      AddSubgroup.exists_addEquiv_quotient_inf_inf_of_union_three_eq_univ hH₀ hH₁ hH₂ hcov3
    let ψ : R →+ ZMod 2 × ZMod 2 := e.toAddMonoidHom.comp (QuotientAddGroup.mk' K)
    have hψ_zero : ∀ x : R, ψ x = 0 ↔ x ∈ I := fun x ↦ by
      rw [hmem_IK]
      change e (QuotientAddGroup.mk' K x) = 0 ↔ x ∈ K
      rw [map_eq_zero_iff e e.injective, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hψ_eq : ∀ x y : R, ψ x = ψ y ↔ x - y ∈ I := fun x y ↦ by
      rw [← sub_eq_zero, ← map_sub, hψ_zero]
    have h2_mem : ∀ x : R, 2 • x ∈ I := fun x ↦
      (hmem_IK _).mpr (AddSubgroup.two_nsmul_mem_inf_inf_of_union_three_eq_univ hH₀ hH₁ hH₂ hcov3 x)
    have hab_I : a * b ∈ I := (hmem_IK _).mpr <| by
      change a * b ∈ H₀ ⊓ H₁ ⊓ H₂; rw [← h01]
      exact ⟨J₀.mul_mem_right a b ha0, J₁.mul_mem_left a b hb1⟩
    have hba_I : b * a ∈ I := (hmem_IK _).mpr <| by
      change b * a ∈ H₀ ⊓ H₁ ⊓ H₂; rw [← h01]
      exact ⟨J₀.mul_mem_left b a ha0, J₁.mul_mem_right b a hb1⟩
    have haab_I : a * (a + b) ∈ I := (hmem_IK _).mpr <| by
      change a * (a + b) ∈ H₀ ⊓ H₁ ⊓ H₂; rw [← h02]
      exact ⟨J₀.mul_mem_right a (a + b) ha0, J₂.mul_mem_left a (a + b) hab2⟩
    have haa_I : a * a ∈ I := by
      have h : a * (a + b) - a * b = a * a := by rw [mul_add, add_sub_cancel_right]
      exact h ▸ I.sub_mem haab_I hab_I
    have habb_I : (a + b) * b ∈ I := (hmem_IK _).mpr <| by
      change (a + b) * b ∈ H₀ ⊓ H₁ ⊓ H₂; rw [← h12]
      exact ⟨J₁.mul_mem_left (a + b) b hb1, J₂.mul_mem_right (a + b) b hab2⟩
    have hbb_I : b * b ∈ I := by
      have h : (a + b) * b - a * b = b * b := by rw [add_mul, add_sub_cancel_left]
      exact h ▸ I.sub_mem habb_I hab_I
    let π := TwoSidedIdeal.Quotient.mk I
    refine ⟨I, nonempty_ringEquiv_subringX_of_four_elements (π a) (π b)
      (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact h2_mem a)
      (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact h2_mem b)
      (fun h ↦ haK ((hmem_IK a).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h)))
      (fun h ↦ hbK ((hmem_IK b).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h)))
      (fun h ↦ habK ((hmem_IK (a + b)).mp
        (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (by rwa [← map_add] at h))))
      (fun q ↦ ?_)
      (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact haa_I)
      (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hbb_I)
      (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hab_I)
      (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hba_I)⟩
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    have hψa : ψ a = (1, 0) := he_a
    have hψb : ψ b = (0, 1) := he_b
    have hψab : ψ a + ψ b = (1, 1) := by rw [← map_add]; exact he_ab
    rcases zmod2_prod_exhaust (p₁ := ψ a) (p₂ := ψ b) (by rw [hψa]; decide)
        (by rw [hψb]; decide) (by rw [hψab]; decide) (ψ x) with h0 | h1 | h2 | h3'
    · exact Or.inl (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ((hψ_zero x).mp h0))
    · exact Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr ((hψ_eq x a).mp h1)))
    · exact Or.inr (Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr ((hψ_eq x b).mp h2))))
    · rw [← map_add] at h3'
      exact Or.inr (Or.inr (Or.inr
        ((TwoSidedIdeal.Quotient.eq.mpr ((hψ_eq x (a + b)).mp h3')).trans (map_add π a b))))
  · rintro ⟨I, ⟨e⟩⟩
    refine le_antisymm ?_ (NonUnitalSubring.three_le_idealCoveringNumbers R).2.2
    calc TwoSidedIdeal.coveringNumber R
        ≤ TwoSidedIdeal.coveringNumber (R ⧸ I) :=
          (NonUnitalSubring.coveringNumbers_le_quotient I).2.2.2
      _ = TwoSidedIdeal.coveringNumber subringX := e.twoSidedIdealCoveringNumber_eq
      _ = 3 := twoSidedIdealCoveringNumber_subringX

/-- For every associative non-unital ring `R`, the left ideal covering number of `R` equals `3` if
and only if `R` admits a two-sided ideal `I` whose factor ring `R ⧸ I` is isomorphic to either
`subringX` or `subringY`. -/
theorem leftIdealCoveringNumber_eq_three_iff {R : Type*} [NonUnitalRing R] :
    NonUnitalSubring.leftIdealCoveringNumber R = 3 ↔
      ∃ I : TwoSidedIdeal R,
        Nonempty ((R ⧸ I) ≃+* subringX) ∨ Nonempty ((R ⧸ I) ≃+* subringY) := by
  constructor
  · intro h3
    obtain ⟨L, hproper, hcov⟩ :=
      NonUnitalSubring.exists_cover_of_leftIdealCoveringNumber_eq_nat (n := 3) h3
    let L₀ := L 0
    let L₁ := L 1
    let L₂ := L 2
    have hL₀_left : L₀.IsLeftIdeal := (hproper 0).1
    have hL₁_left : L₁.IsLeftIdeal := (hproper 1).1
    have hL₂_left : L₂.IsLeftIdeal := (hproper 2).1
    let K_sub : NonUnitalSubring R := L₀ ⊓ L₁ ⊓ L₂
    have hK_left : K_sub.IsLeftIdeal := fun r x hx ↦
      ⟨⟨hL₀_left hx.1.1, hL₁_left hx.1.2⟩, hL₂_left hx.2⟩
    let H₀ := L₀.toAddSubgroup
    let H₁ := L₁.toAddSubgroup
    let H₂ := L₂.toAddSubgroup
    have hH₀ : H₀ ≠ ⊤ := fun h ↦ (hproper 0).2 (NonUnitalSubring.toAddSubgroup_injective h)
    have hH₁ : H₁ ≠ ⊤ := fun h ↦ (hproper 1).2 (NonUnitalSubring.toAddSubgroup_injective h)
    have hH₂ : H₂ ≠ ⊤ := fun h ↦ (hproper 2).2 (NonUnitalSubring.toAddSubgroup_injective h)
    have hcov3 : (H₀ : Set R) ∪ (H₁ : Set R) ∪ (H₂ : Set R) = Set.univ := by
      ext x; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    let K : AddSubgroup R := H₀ ⊓ H₁ ⊓ H₂
    have hmem_K : ∀ x : R, x ∈ K ↔ x ∈ K_sub := fun _ ↦ Iff.rfl
    obtain ⟨_, a, b, ha0, haK, hb1, hbK, hab2, habK, e, he_a, he_b, he_ab, hH0_eq, hH1_eq,
        hH2_eq⟩ :=
      AddSubgroup.exists_addEquiv_quotient_inf_inf_of_union_three_eq_univ hH₀ hH₁ hH₂ hcov3
    let ψ : R →+ ZMod 2 × ZMod 2 := e.toAddMonoidHom.comp (QuotientAddGroup.mk' K)
    have hψ_zero : ∀ x : R, ψ x = 0 ↔ x ∈ K_sub := fun x ↦ by
      rw [← hmem_K]
      change e (QuotientAddGroup.mk' K x) = 0 ↔ x ∈ K
      rw [map_eq_zero_iff e e.injective, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hψ_eq : ∀ x y : R, ψ x = ψ y ↔ x - y ∈ K_sub := fun x y ↦ by
      rw [← sub_eq_zero, ← map_sub, hψ_zero]
    have hψa : ψ a = (1, 0) := he_a
    have hψb : ψ b = (0, 1) := he_b
    have hψab : ψ (a + b) = (1, 1) := he_ab
    have hmem_L0 : ∀ z : R, z ∈ L₀ ↔ ψ z = 0 ∨ ψ z = (1, 0) := fun z ↦ by
      change z ∈ H₀ ↔ _
      rw [hH0_eq, AddSubgroup.mem_comap, zmod2_prod_mem_zmultiples]
    have hmem_L1 : ∀ z : R, z ∈ L₁ ↔ ψ z = 0 ∨ ψ z = (0, 1) := fun z ↦ by
      change z ∈ H₁ ↔ _
      rw [hH1_eq, AddSubgroup.mem_comap, zmod2_prod_mem_zmultiples]
    have hmem_L2 : ∀ z : R, z ∈ L₂ ↔ ψ z = 0 ∨ ψ z = (1, 1) := fun z ↦ by
      change z ∈ H₂ ↔ _
      rw [hH2_eq, AddSubgroup.mem_comap, zmod2_prod_mem_zmultiples]
    have h2_mem_K : ∀ z : R, 2 • z ∈ K_sub := fun z ↦
      AddSubgroup.two_nsmul_mem_inf_inf_of_union_three_eq_univ hH₀ hH₁ hH₂ hcov3 z
    have hexh_K : ∀ y : R,
        y ∈ K_sub ∨ y - a ∈ K_sub ∨ y - b ∈ K_sub ∨ y - (a + b) ∈ K_sub := fun y ↦ by
      rcases zmod2_prod_exhaust (p₁ := ψ a) (p₂ := ψ b) (by rw [hψa]; decide)
          (by rw [hψb]; decide) (by rw [← map_add, hψab]; decide) (ψ y) with h0 | h1 | h2 | h3'
      · exact Or.inl ((hψ_zero y).mp h0)
      · exact Or.inr (Or.inl ((hψ_eq y a).mp h1))
      · exact Or.inr (Or.inr (Or.inl ((hψ_eq y b).mp h2)))
      · rw [← map_add] at h3'
        exact Or.inr (Or.inr (Or.inr ((hψ_eq y (a + b)).mp h3')))
    -- Left-multiplication dichotomy: every element acts on `R ⧸ K` as `0` or `id`.
    have hdichot : ∀ x : R, (∀ y : R, x * y ∈ K_sub) ∨ (∀ y : R, x * y - y ∈ K_sub) := fun x ↦ by
      have hxa : ψ (x * a) = 0 ∨ ψ (x * a) = (1, 0) := (hmem_L0 _).mp (hL₀_left ha0)
      have hxb : ψ (x * b) = 0 ∨ ψ (x * b) = (0, 1) := (hmem_L1 _).mp (hL₁_left hb1)
      have hxab : ψ (x * a) + ψ (x * b) = 0 ∨ ψ (x * a) + ψ (x * b) = (1, 1) := by
        rw [← map_add, ← mul_add]
        exact (hmem_L2 _).mp (hL₂_left hab2)
      rcases zmod2_prod_dichotomy hxa hxb hxab with ⟨hxa0, hxb0⟩ | ⟨hxa1, hxb1⟩
      · left; intro y
        have ha' : x * a ∈ K_sub := (hψ_zero _).mp hxa0
        have hb' : x * b ∈ K_sub := (hψ_zero _).mp hxb0
        rcases hexh_K y with hy | hya | hyb | hyab
        · exact hK_left hy
        · have : x * (y - a) + x * a = x * y := by rw [mul_sub, sub_add_cancel]
          exact this ▸ K_sub.add_mem (hK_left hya) ha'
        · have : x * (y - b) + x * b = x * y := by rw [mul_sub, sub_add_cancel]
          exact this ▸ K_sub.add_mem (hK_left hyb) hb'
        · have : x * (y - (a + b)) + (x * a + x * b) = x * y := by
            rw [← mul_add, mul_sub, sub_add_cancel]
          exact this ▸ K_sub.add_mem (hK_left hyab) (K_sub.add_mem ha' hb')
      · right; intro y
        have ha' : x * a - a ∈ K_sub := (hψ_eq (x * a) a).mp (hxa1.trans hψa.symm)
        have hb' : x * b - b ∈ K_sub := (hψ_eq (x * b) b).mp (hxb1.trans hψb.symm)
        rcases hexh_K y with hy | hya | hyb | hyab
        · exact K_sub.sub_mem (hK_left hy) hy
        · have : (x * (y - a) - (y - a)) + (x * a - a) = x * y - y := by
            rw [mul_sub]; abel
          exact this ▸ K_sub.add_mem (K_sub.sub_mem (hK_left hya) hya) ha'
        · have : (x * (y - b) - (y - b)) + (x * b - b) = x * y - y := by
            rw [mul_sub]; abel
          exact this ▸ K_sub.add_mem (K_sub.sub_mem (hK_left hyb) hyb) hb'
        · have : (x * (y - (a + b)) - (y - (a + b))) + ((x * a - a) + (x * b - b)) =
              x * y - y := by
            rw [mul_sub, mul_add]; abel
          exact this ▸ K_sub.add_mem (K_sub.sub_mem (hK_left hyab) hyab)
            (K_sub.add_mem ha' hb')
    -- Define the two-sided ideal `M = {x : R | ∀ y : R, x * y ∈ K_sub}`.
    let M : TwoSidedIdeal R :=
      TwoSidedIdeal.mk' {x : R | ∀ y : R, x * y ∈ K_sub}
        (fun y ↦ by rw [zero_mul]; exact K_sub.zero_mem)
        (fun {x₁ x₂} hx₁ hx₂ y ↦ by rw [add_mul]; exact K_sub.add_mem (hx₁ y) (hx₂ y))
        (fun {x} hx y ↦ by rw [neg_mul]; exact K_sub.neg_mem (hx y))
        (fun {r x} hx y ↦ by rw [mul_assoc]; exact hK_left (hx y))
        (fun {x r} hx y ↦ by rw [mul_assoc]; exact hx (r * y))
    have hmem_M : ∀ x : R, x ∈ M ↔ ∀ y : R, x * y ∈ K_sub := fun x ↦
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
    have hnotMem_M : ∀ {x : R}, x ∉ M → ∀ y : R, x * y - y ∈ K_sub := fun {x} hx ↦
      (hdichot x).resolve_left ((hmem_M x).not.mp hx)
    have hsub_mem_M : ∀ {x₁ x₂ : R}, x₁ ∉ M → x₂ ∉ M → x₁ - x₂ ∈ M := fun {x₁ x₂} hx₁ hx₂ ↦
      (hmem_M _).mpr fun y ↦ by
        have : (x₁ * y - y) - (x₂ * y - y) = (x₁ - x₂) * y := by rw [sub_mul]; abel
        exact this ▸ K_sub.sub_mem (hnotMem_M hx₁ y) (hnotMem_M hx₂ y)
    -- Split into the three subcases for `M` and `K_sub`.
    by_cases hallM : ∀ x : R, x ∈ M
    · -- Subcase 1: `M = ⊤`, so `K_sub` is a two-sided ideal with zero quotient multiplication.
      have hK_two : K_sub.IsTwoSidedIdeal :=
        ⟨hK_left, fun r k _ ↦ (hmem_M k).mp (hallM k) r⟩
      let I := TwoSidedIdeal.ofIsTwoSidedIdeal hK_two
      have hmem_I : ∀ z : R, z ∈ I ↔ z ∈ K_sub := fun z ↦ by
        rw [← SetLike.mem_coe, TwoSidedIdeal.coe_ofIsTwoSidedIdeal, SetLike.mem_coe]
      let π := TwoSidedIdeal.Quotient.mk I
      refine ⟨I, Or.inl (nonempty_ringEquiv_subringX_of_four_elements (π a) (π b)
        (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]; exact h2_mem_K a)
        (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]; exact h2_mem_K b)
        (fun h ↦ haK ((hmem_I a).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h)))
        (fun h ↦ hbK ((hmem_I b).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h)))
        (fun h ↦ habK ((hmem_I (a + b)).mp
          (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (by rwa [← map_add] at h))))
        (fun q ↦ ?_)
        (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]
            exact (hmem_M a).mp (hallM a) a)
        (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]
            exact (hmem_M b).mp (hallM b) b)
        (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]
            exact (hmem_M a).mp (hallM a) b)
        (by rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]
            exact (hmem_M b).mp (hallM b) a))⟩
      obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
      rcases hexh_K x with hx | hxa | hxb | hxab
      · exact Or.inl (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ((hmem_I x).mpr hx))
      · exact Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr ((hmem_I _).mpr hxa)))
      · exact Or.inr (Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr ((hmem_I _).mpr hxb))))
      · exact Or.inr (Or.inr (Or.inr
          ((TwoSidedIdeal.Quotient.eq.mpr ((hmem_I _).mpr hxab)).trans (map_add π a b))))
    · push Not at hallM
      obtain ⟨u, huM⟩ := hallM
      by_cases hKM : ∀ k ∈ K_sub, k ∈ M
      · -- Subcase 2: `u ∉ M` and `K_sub ⊆ M`, so `K_sub` is two-sided and `(R ⧸ K_sub) ≃+* Y`.
        have hK_two : K_sub.IsTwoSidedIdeal :=
          ⟨hK_left, fun r k hk ↦ (hmem_M k).mp (hKM k hk) r⟩
        let I := TwoSidedIdeal.ofIsTwoSidedIdeal hK_two
        have hmem_I : ∀ z : R, z ∈ I ↔ z ∈ K_sub := fun z ↦ by
          rw [← SetLike.mem_coe, TwoSidedIdeal.coe_ofIsTwoSidedIdeal, SetLike.mem_coe]
        have ⟨v, hvM, hvK⟩ : ∃ v ∈ M, v ∉ K_sub := by
          by_cases haM : a ∈ M
          · exact ⟨a, haM, haK⟩
          · by_cases hbM : b ∈ M
            · exact ⟨b, hbM, hbK⟩
            · refine ⟨a + b, ?_, habK⟩
              have h2bM : 2 • b ∈ M := hKM _ (h2_mem_K b)
              have heq : (a - b) + 2 • b = a + b := by rw [two_nsmul]; abel
              exact heq ▸ M.add_mem (hsub_mem_M haM hbM) h2bM
        let u₁ := u
        let u₂ := u + v
        have hu₁M : u₁ ∉ M := huM
        have hu₂M : u₂ ∉ M := fun h ↦ huM (by
          have : (u + v) - v = u := add_sub_cancel_right u v
          exact this ▸ M.sub_mem h hvM)
        have hu₁K : u₁ ∉ K_sub := fun h ↦ hu₁M (hKM u₁ h)
        have hu₂K : u₂ ∉ K_sub := fun h ↦ hu₂M (hKM u₂ h)
        have hu₁₂K : u₁ + u₂ ∉ K_sub := fun h ↦ hvK (by
          have heq : (u₁ + u₂) - 2 • u = v := by simp [u₁, u₂, two_nsmul]
          exact heq ▸ K_sub.sub_mem h (h2_mem_K u))
        let π := TwoSidedIdeal.Quotient.mk I
        refine ⟨I, Or.inr (nonempty_ringEquiv_subringY_of_four_elements (π u₁) (π u₂)
          (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]; exact h2_mem_K u₁)
          (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hmem_I]; exact h2_mem_K u₂)
          (fun h ↦ hu₁K ((hmem_I u₁).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h)))
          (fun h ↦ hu₂K ((hmem_I u₂).mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h)))
          (fun h ↦ hu₁₂K ((hmem_I (u₁ + u₂)).mp
            (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (by rwa [← map_add] at h))))
          (fun q ↦ ?_)
          (by rw [← map_mul]; exact TwoSidedIdeal.Quotient.eq.mpr
                ((hmem_I _).mpr (hnotMem_M hu₁M u₁)))
          (by rw [← map_mul]; exact TwoSidedIdeal.Quotient.eq.mpr
                ((hmem_I _).mpr (hnotMem_M hu₂M u₂)))
          (by rw [← map_mul]; exact TwoSidedIdeal.Quotient.eq.mpr
                ((hmem_I _).mpr (hnotMem_M hu₁M u₂)))
          (by rw [← map_mul]; exact TwoSidedIdeal.Quotient.eq.mpr
                ((hmem_I _).mpr (hnotMem_M hu₂M u₁))))⟩
        obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
        have hp₁ : ψ u₁ ≠ 0 := fun h ↦ hu₁K ((hψ_zero u₁).mp h)
        have hp₂ : ψ u₂ ≠ 0 := fun h ↦ hu₂K ((hψ_zero u₂).mp h)
        have hp₁₂ : ψ u₁ + ψ u₂ ≠ 0 := fun h ↦ hu₁₂K ((hψ_zero (u₁ + u₂)).mp (by rwa [map_add]))
        rcases zmod2_prod_exhaust hp₁ hp₂ hp₁₂ (ψ x) with h0 | h1 | h2 | h3'
        · exact Or.inl (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
            ((hmem_I x).mpr ((hψ_zero x).mp h0)))
        · exact Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr
            ((hmem_I _).mpr ((hψ_eq x u₁).mp h1))))
        · exact Or.inr (Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr
            ((hmem_I _).mpr ((hψ_eq x u₂).mp h2)))))
        · rw [← map_add] at h3'
          exact Or.inr (Or.inr (Or.inr
            ((TwoSidedIdeal.Quotient.eq.mpr ((hmem_I _).mpr ((hψ_eq x (u₁ + u₂)).mp h3'))).trans
              (map_add π u₁ u₂))))
      · -- Subcase 3: `∃ e₀ ∈ K_sub, e₀ ∉ M`; take `J = M ∩ L₀`, giving `(R ⧸ J) ≃+* Y`.
        push Not at hKM
        obtain ⟨e₀, he₀K, he₀M⟩ := hKM
        have hM_right_K : ∀ {m : R}, m ∈ M → ∀ r : R, m * r ∈ K_sub ∧ m * r ∈ M :=
          fun {m} hm r ↦ by
            have hmrM : m * r ∈ M := M.mul_mem_right m r hm
            have hmeM : m * e₀ ∈ M := M.mul_mem_right m e₀ hm
            have hmerK : (m * e₀) * r ∈ K_sub := (hmem_M _).mp hmeM r
            have her_sub : r - e₀ * r ∈ K_sub := by
              have : -(e₀ * r - r) = r - e₀ * r := neg_sub (e₀ * r) r
              exact this ▸ K_sub.neg_mem (hnotMem_M he₀M r)
            have hmkK : m * (r - e₀ * r) ∈ K_sub := (hmem_M m).mp hm (r - e₀ * r)
            have heq : (m * e₀) * r + m * (r - e₀ * r) = m * r := by
              rw [mul_assoc, mul_sub, add_sub_cancel]
            exact ⟨heq ▸ K_sub.add_mem hmerK hmkK, hmrM⟩
        let J : TwoSidedIdeal R :=
          TwoSidedIdeal.mk' {x : R | x ∈ M ∧ x ∈ L₀}
            ⟨M.zero_mem, L₀.zero_mem⟩
            (fun hx hy ↦ ⟨M.add_mem hx.1 hy.1, L₀.add_mem hx.2 hy.2⟩)
            (fun hx ↦ ⟨M.neg_mem hx.1, L₀.neg_mem hx.2⟩)
            (fun {r x} hx ↦ ⟨M.mul_mem_left r x hx.1, hL₀_left hx.2⟩)
            (fun {x r} hx ↦ ⟨(hM_right_K hx.1 r).2, (hM_right_K hx.1 r).1.1.1⟩)
        have hmem_J : ∀ x : R, x ∈ J ↔ x ∈ M ∧ x ∈ L₀ := fun x ↦
          TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
        have h2_mem_J : ∀ x : R, 2 • x ∈ J := fun x ↦
          (hmem_J _).mpr ⟨(hmem_M _).mpr fun y ↦ by
            have : (2 • x) * y = 2 • (x * y) := by simp [two_nsmul, add_mul]
            rw [this]; exact h2_mem_K (x * y), (h2_mem_K x).1.1⟩
        classical
        let m₂ : R := if b ∈ M then b else b - e₀
        have hm₂M : m₂ ∈ M := by
          dsimp [m₂]; split_ifs with hbM
          · exact hbM
          · exact hsub_mem_M hbM he₀M
        have hψ_m₂ : ψ m₂ = (0, 1) := by
          have hψe₀ : ψ e₀ = 0 := (hψ_zero e₀).mpr he₀K
          dsimp [m₂]; split_ifs
          · exact hψb
          · rw [map_sub, hψb, hψe₀, sub_zero]
        have hm₂_notL0 : m₂ ∉ L₀ := by
          rw [hmem_L0, hψ_m₂]
          decide
        have he₀_notJ : e₀ ∉ J := fun h ↦ he₀M ((hmem_J e₀).mp h).1
        have hm₂_notJ : m₂ ∉ J := fun h ↦ hm₂_notL0 ((hmem_J m₂).mp h).2
        have hem₂_notJ : e₀ + m₂ ∉ J := fun h ↦ he₀M (by
          have : (e₀ + m₂) - m₂ = e₀ := add_sub_cancel_right e₀ m₂
          exact this ▸ M.sub_mem ((hmem_J _).mp h).1 hm₂M)
        have hee₀_J : e₀ * e₀ - e₀ ∈ J := (hmem_J _).mpr ⟨(hmem_M _).mpr fun y ↦ by
          have heq : (e₀ * e₀ - e₀) * y = e₀ * (e₀ * y - y) := by
            rw [sub_mul, mul_assoc, mul_sub]
          rw [heq]; exact hK_left (hnotMem_M he₀M y), (hnotMem_M he₀M e₀).1.1⟩
        have hem₂_mul_J : e₀ * m₂ - m₂ ∈ J := (hmem_J _).mpr ⟨(hmem_M _).mpr fun y ↦ by
          have heq : (e₀ * m₂ - m₂) * y = e₀ * (m₂ * y) - m₂ * y := by rw [sub_mul, mul_assoc]
          rw [heq]
          have hmyK : m₂ * y ∈ K_sub := (hmem_M m₂).mp hm₂M y
          exact K_sub.sub_mem (hK_left hmyK) hmyK, (hnotMem_M he₀M m₂).1.1⟩
        have hm₂_mul_J : ∀ r : R, m₂ * r ∈ J := fun r ↦
          (hmem_J _).mpr ⟨(hM_right_K hm₂M r).2, (hM_right_K hm₂M r).1.1.1⟩
        let π := TwoSidedIdeal.Quotient.mk J
        have hπ_ee : π e₀ * π e₀ = π e₀ := by
          rw [← map_mul]; exact TwoSidedIdeal.Quotient.eq.mpr hee₀_J
        have hπ_em : π e₀ * π m₂ = π m₂ := by
          rw [← map_mul]; exact TwoSidedIdeal.Quotient.eq.mpr hem₂_mul_J
        have hπ_me : π m₂ * π e₀ = 0 := by
          rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hm₂_mul_J e₀
        have hπ_mm : π m₂ * π m₂ = 0 := by
          rw [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hm₂_mul_J m₂
        have hπ_2e : π e₀ + π e₀ = 0 := by
          rw [← map_add, ← two_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
          exact h2_mem_J e₀
        have hsum_eq_m₂ : π e₀ + π (e₀ + m₂) = π m₂ := by
          rw [map_add, ← add_assoc, hπ_2e, zero_add]
        refine ⟨J, Or.inr (nonempty_ringEquiv_subringY_of_four_elements
          (π e₀) (π (e₀ + m₂))
          (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact h2_mem_J e₀)
          (by rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact h2_mem_J (e₀ + m₂))
          (fun h ↦ he₀_notJ (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h))
          (fun h ↦ hem₂_notJ (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h))
          (by rw [hsum_eq_m₂]; exact fun h ↦ hm₂_notJ (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h))
          (fun q ↦ ?_)
          hπ_ee
          (by rw [map_add, mul_add, add_mul, add_mul, hπ_ee, hπ_em, hπ_me, hπ_mm]; abel)
          (by rw [map_add, mul_add, hπ_ee, hπ_em])
          (by rw [map_add, add_mul, hπ_ee, hπ_me, add_zero]))⟩
        obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J q
        have hz_or : ∀ z : R, z ∈ M → z ∈ J ∨ z - m₂ ∈ J := fun z hzM ↦ by
          by_cases hzL0 : z ∈ L₀
          · exact Or.inl ((hmem_J z).mpr ⟨hzM, hzL0⟩)
          · right
            refine (hmem_J _).mpr ⟨M.sub_mem hzM hm₂M, (hmem_L0 _).mpr ?_⟩
            rw [map_sub, hψ_m₂]
            exact zmod2_prod_shift_01 ((hmem_L0 z).not.mp hzL0)
        by_cases hxM : x ∈ M
        · rcases hz_or x hxM with hxJ | hxmJ
          · exact Or.inl (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hxJ)
          · right; right; right
            rw [hsum_eq_m₂]
            exact TwoSidedIdeal.Quotient.eq.mpr hxmJ
        · rcases hz_or (x - e₀) (hsub_mem_M hxM he₀M) with hxeJ | hxemJ
          · exact Or.inr (Or.inl (TwoSidedIdeal.Quotient.eq.mpr hxeJ))
          · right; right; left
            have heq : (x - e₀) - m₂ = x - (e₀ + m₂) := sub_sub x e₀ m₂
            exact TwoSidedIdeal.Quotient.eq.mpr (heq ▸ hxemJ)
  · rintro ⟨I, hI⟩
    rcases hI with h | h
    · obtain ⟨e⟩ := h
      refine le_antisymm ?_ (NonUnitalSubring.three_le_idealCoveringNumbers R).1
      calc NonUnitalSubring.leftIdealCoveringNumber R
          ≤ NonUnitalSubring.leftIdealCoveringNumber (R ⧸ I) :=
            (NonUnitalSubring.coveringNumbers_le_quotient I).2.1
        _ = NonUnitalSubring.leftIdealCoveringNumber subringX := e.leftIdealCoveringNumber_eq
        _ = 3 := leftIdealCoveringNumber_subringX
    · obtain ⟨e⟩ := h
      refine le_antisymm ?_ (NonUnitalSubring.three_le_idealCoveringNumbers R).1
      calc NonUnitalSubring.leftIdealCoveringNumber R
          ≤ NonUnitalSubring.leftIdealCoveringNumber (R ⧸ I) :=
            (NonUnitalSubring.coveringNumbers_le_quotient I).2.1
        _ = NonUnitalSubring.leftIdealCoveringNumber subringY := e.leftIdealCoveringNumber_eq
        _ = 3 := leftIdealCoveringNumber_subringY

private def subringXMopEquivX : subringXᵐᵒᵖ ≃+* subringX where
  toFun w := MulOpposite.unop w
  invFun u := MulOpposite.op u
  left_inv _ := MulOpposite.op_unop _
  right_inv _ := MulOpposite.unop_op _
  map_mul' w₁ w₂ := by simp [subringX_mul_eq_zero]
  map_add' _ _ := rfl

private def ringEquivOpMop {A B : Type*} [NonUnitalRing A] [NonUnitalRing B] (f : A ≃+* B) :
    Aᵐᵒᵖ ≃+* Bᵐᵒᵖ where
  toFun w := MulOpposite.op (f w.unop)
  invFun z := MulOpposite.op (f.symm z.unop)
  left_inv w := MulOpposite.unop_injective (f.symm_apply_apply w.unop)
  right_inv z := MulOpposite.unop_injective (f.apply_symm_apply z.unop)
  map_mul' w₁ w₂ := MulOpposite.unop_injective (f.map_mul w₂.unop w₁.unop)
  map_add' w₁ w₂ := MulOpposite.unop_injective (f.map_add w₁.unop w₂.unop)

private def subringYMopEquivZ : subringYᵐᵒᵖ ≃+* subringZ :=
  (ringEquivOpMop subringYEquivR2).trans
    ((ringR3EquivOpR2 2).symm.trans subringZEquivR3.symm)

private lemma exists_quotient_op_of_quotient_mop {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (I' : TwoSidedIdeal Rᵐᵒᵖ) (e' : (Rᵐᵒᵖ ⧸ I') ≃+* S) :
    ∃ I : TwoSidedIdeal R, Nonempty ((R ⧸ I) ≃+* Sᵐᵒᵖ) := by
  let q : Rᵐᵒᵖ →ₙ+* S := e'.toNonUnitalRingHom.comp (TwoSidedIdeal.Quotient.mk I')
  let φ : R →ₙ+* Sᵐᵒᵖ :=
    { toFun := fun r ↦ MulOpposite.op (q (MulOpposite.op r))
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by
        change MulOpposite.op (q (MulOpposite.op r₁ + MulOpposite.op r₂)) = _
        rw [map_add, MulOpposite.op_add]
      map_mul' := fun r₁ r₂ ↦ by
        change MulOpposite.op (q (MulOpposite.op r₂ * MulOpposite.op r₁)) = _
        rw [map_mul, MulOpposite.op_mul] }
  have hφ_surj : Function.Surjective φ := fun w ↦ by
    obtain ⟨x, hx⟩ := e'.surjective w.unop
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I' x
    refine ⟨y.unop, ?_⟩
    change MulOpposite.op (e' (TwoSidedIdeal.Quotient.mk I' (MulOpposite.op y.unop))) = w
    rw [MulOpposite.op_unop, hx, MulOpposite.op_unop]
  exact ⟨TwoSidedIdeal.ker φ, ⟨NonUnitalRingHom.quotientKerEquivOfSurjective hφ_surj⟩⟩

/-- For every associative non-unital ring `R`, the right ideal covering number of `R` equals `3` if
and only if `R` admits a two-sided ideal `I` whose factor ring `R ⧸ I` is isomorphic to either
`subringX` or `subringZ`. -/
theorem rightIdealCoveringNumber_eq_three_iff {R : Type*} [NonUnitalRing R] :
    NonUnitalSubring.rightIdealCoveringNumber R = 3 ↔
      ∃ I : TwoSidedIdeal R,
        Nonempty ((R ⧸ I) ≃+* subringX) ∨ Nonempty ((R ⧸ I) ≃+* subringZ) := by
  constructor
  · intro h3
    rw [← NonUnitalSubring.leftIdealCoveringNumber_op] at h3
    obtain ⟨I', hI'⟩ := leftIdealCoveringNumber_eq_three_iff.mp h3
    rcases hI' with h' | h'
    · obtain ⟨e'⟩ := h'
      obtain ⟨I, ⟨e⟩⟩ := exists_quotient_op_of_quotient_mop I' e'
      exact ⟨I, Or.inl ⟨e.trans subringXMopEquivX⟩⟩
    · obtain ⟨e'⟩ := h'
      obtain ⟨I, ⟨e⟩⟩ := exists_quotient_op_of_quotient_mop I' e'
      exact ⟨I, Or.inr ⟨e.trans subringYMopEquivZ⟩⟩
  · rintro ⟨I, hI⟩
    rcases hI with h | h
    · obtain ⟨e⟩ := h
      refine le_antisymm ?_ (NonUnitalSubring.three_le_idealCoveringNumbers R).2.1
      calc NonUnitalSubring.rightIdealCoveringNumber R
          ≤ NonUnitalSubring.rightIdealCoveringNumber (R ⧸ I) :=
            (NonUnitalSubring.coveringNumbers_le_quotient I).2.2.1
        _ = NonUnitalSubring.rightIdealCoveringNumber subringX := e.rightIdealCoveringNumber_eq
        _ = 3 := rightIdealCoveringNumber_subringX
    · obtain ⟨e⟩ := h
      refine le_antisymm ?_ (NonUnitalSubring.three_le_idealCoveringNumbers R).2.1
      calc NonUnitalSubring.rightIdealCoveringNumber R
          ≤ NonUnitalSubring.rightIdealCoveringNumber (R ⧸ I) :=
            (NonUnitalSubring.coveringNumbers_le_quotient I).2.2.1
        _ = NonUnitalSubring.rightIdealCoveringNumber subringZ := e.rightIdealCoveringNumber_eq
        _ = 3 := rightIdealCoveringNumber_subringZ

/-- Combined characterization of associative non-unital rings whose two-sided, left, or right ideal
covering number equals `3`. -/
theorem idealCoveringNumbers_eq_three_characterization (R : Type*) [NonUnitalRing R] :
    (TwoSidedIdeal.coveringNumber R = 3 ↔
        ∃ I : TwoSidedIdeal R, Nonempty ((R ⧸ I) ≃+* subringX)) ∧
      (NonUnitalSubring.leftIdealCoveringNumber R = 3 ↔
        ∃ I : TwoSidedIdeal R,
          Nonempty ((R ⧸ I) ≃+* subringX) ∨ Nonempty ((R ⧸ I) ≃+* subringY)) ∧
      (NonUnitalSubring.rightIdealCoveringNumber R = 3 ↔
        ∃ I : TwoSidedIdeal R,
          Nonempty ((R ⧸ I) ≃+* subringX) ∨ Nonempty ((R ⧸ I) ≃+* subringZ)) :=
  ⟨twoSidedIdealCoveringNumber_eq_three_iff, leftIdealCoveringNumber_eq_three_iff,
    rightIdealCoveringNumber_eq_three_iff⟩

/-! ### Unital matrix subrings $V$ and $W$ -/

/-- The four-element unital subring $V \le \mathcal{M}_2(\mathbb{Z}_2)$ of diagonal $2 \times 2$
matrices over $\mathbb{Z}_2$. -/
def subringV : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {M N} hM hN :=
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hN.1],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.2, hN.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {M N} hM hN := ⟨by simp [hM.1, hN.1], by simp [hM.2, hN.2]⟩
  neg_mem' {M} hM := ⟨by simp [hM.1], by simp [hM.2]⟩

/-- Defining carrier equation for `subringV`. -/
theorem subringV_def :
    (subringV : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = {M | M 0 1 = 0 ∧ M 1 0 = 0} := rfl

@[simp, grind =] theorem mem_subringV_iff {M : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    M ∈ subringV ↔ M 0 1 = 0 ∧ M 1 0 = 0 := Iff.rfl

instance instDecidablePredMemSubringV : DecidablePred (· ∈ subringV) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Explicit four-matrix enumeration of the carrier of `subringV` inside
$\mathcal{M}_2(\mathbb{Z}_2)$. -/
@[simp] theorem coe_subringV_eq_four_matrices :
    (subringV : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      {0,
       Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ZMod 2) else 0),
       Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ZMod 2) else 0),
       Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ZMod 2) else 0)} := by
  ext M
  rw [SetLike.mem_coe, mem_subringV_iff, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h01, h10⟩
    rcases zmod2_zero_or_one (M 0 0) with h00 | h00 <;>
      rcases zmod2_zero_or_one (M 1 1) with h11 | h11
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · right; right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · right; right; right; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Explicit ring isomorphism between `subringV` and `ZMod 2 × ZMod 2` reading off the two diagonal
entries. -/
def subringVEquivProd : subringV ≃+* ZMod 2 × ZMod 2 where
  toFun M := (M.1 0 0, M.1 1 1)
  invFun p :=
    ⟨Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then p.1 else if i = 1 ∧ j = 1 then p.2 else 0,
     by simp [mem_subringV_iff]⟩
  left_inv M := by
    obtain ⟨h01, h10⟩ := mem_subringV_iff.mp M.2
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
  right_inv p := by cases p; simp
  map_mul' M N := by
    obtain ⟨hM01, hM10⟩ := mem_subringV_iff.mp M.2
    obtain ⟨hN01, hN10⟩ := mem_subringV_iff.mp N.2
    ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM10, hN01, hN10]
  map_add' _ _ := rfl

/-- Unfolding equation for `subringVEquivProd`. -/
theorem subringVEquivProd_def :
    subringVEquivProd =
      { toFun := fun M ↦ (M.1 0 0, M.1 1 1)
        invFun := fun p ↦
          ⟨Matrix.of fun i j ↦
            if i = 0 ∧ j = 0 then p.1 else if i = 1 ∧ j = 1 then p.2 else 0,
           by simp [mem_subringV_iff]⟩
        left_inv := subringVEquivProd.left_inv
        right_inv := subringVEquivProd.right_inv
        map_mul' := subringVEquivProd.map_mul'
        map_add' := subringVEquivProd.map_add' } := rfl

@[simp, grind =] theorem subringVEquivProd_apply (M : subringV) :
    subringVEquivProd M = (M.1 0 0, M.1 1 1) := rfl

@[simp, grind =] theorem subringVEquivProd_symm_apply (p : ZMod 2 × ZMod 2) :
    (subringVEquivProd.symm p : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then p.1 else if i = 1 ∧ j = 1 then p.2 else 0 := rfl

/-- `subringV` has Fintype cardinality `4`. -/
theorem card_subringV : Fintype.card subringV = 4 := by
  rw [Fintype.card_congr subringVEquivProd.toEquiv, Fintype.card_prod, ZMod.card]

/-- `subringV` has `Nat.card` equal to `4`. -/
theorem natCard_subringV : Nat.card subringV = 4 := by
  rw [Nat.card_congr subringVEquivProd.toEquiv, Nat.card_prod, Nat.card_zmod]

private def zmod2ProdThreeSubrings : Fin 3 → NonUnitalSubring (ZMod 2 × ZMod 2)
  | 0 =>
    { carrier := {p | p.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} (hx : a.2 = 0) (hy : b.2 = 0) ↦ by
        change a.2 + b.2 = 0; rw [hx, hy, add_zero]
      neg_mem' := fun {a} (hx : a.2 = 0) ↦ by change -a.2 = 0; rw [hx, neg_zero]
      mul_mem' := fun {a b} (hx : a.2 = 0) (_ : b.2 = 0) ↦ by
        change a.2 * b.2 = 0; rw [hx, zero_mul] }
  | 1 =>
    { carrier := {p | p.1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} (hx : a.1 = 0) (hy : b.1 = 0) ↦ by
        change a.1 + b.1 = 0; rw [hx, hy, add_zero]
      neg_mem' := fun {a} (hx : a.1 = 0) ↦ by change -a.1 = 0; rw [hx, neg_zero]
      mul_mem' := fun {a b} (hx : a.1 = 0) (_ : b.1 = 0) ↦ by
        change a.1 * b.1 = 0; rw [hx, zero_mul] }
  | 2 =>
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} (hx : a.1 = a.2) (hy : b.1 = b.2) ↦ by
        change a.1 + b.1 = a.2 + b.2; rw [hx, hy]
      neg_mem' := fun {a} (hx : a.1 = a.2) ↦ by change -a.1 = -a.2; rw [hx]
      mul_mem' := fun {a b} (hx : a.1 = a.2) (hy : b.1 = b.2) ↦ by
        change a.1 * b.1 = a.2 * b.2; rw [hx, hy] }

/-- The non-unital subring covering number of `subringV` is `3`. -/
@[simp] theorem coveringNumber_subringV : NonUnitalSubring.coveringNumber subringV = 3 := by
  rw [subringVEquivProd.nonUnitalSubringCoveringNumber_eq]
  refine le_antisymm ?_ (NonUnitalSubring.three_le_coveringNumber (ZMod 2 × ZMod 2))
  refine NonUnitalSubring.coveringNumber_le_of_cover zmod2ProdThreeSubrings (fun i htop ↦ ?_) ?_
  · fin_cases i <;> dsimp at htop
    · have h : ((0 : ZMod 2), (1 : ZMod 2)) ∈ zmod2ProdThreeSubrings 0 := by rw [htop]; trivial
      exact zero_ne_one h.symm
    · have h : ((1 : ZMod 2), (0 : ZMod 2)) ∈ zmod2ProdThreeSubrings 1 := by rw [htop]; trivial
      exact one_ne_zero h
    · have h : ((1 : ZMod 2), (0 : ZMod 2)) ∈ zmod2ProdThreeSubrings 2 := by rw [htop]; trivial
      exact one_ne_zero h
  · ext ⟨x, y⟩; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    rcases zmod2_zero_or_one x with rfl | rfl <;> rcases zmod2_zero_or_one y with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- Since `subringV` is unital, its left ideal covering number is `⊤`. -/
theorem leftIdealCoveringNumber_subringV :
    NonUnitalSubring.leftIdealCoveringNumber subringV = ⊤ :=
  NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_ring subringV

/-- Since `subringV` is unital, its right ideal covering number is `⊤`. -/
theorem rightIdealCoveringNumber_subringV :
    NonUnitalSubring.rightIdealCoveringNumber subringV = ⊤ :=
  NonUnitalSubring.rightIdealCoveringNumber_eq_top_of_ring subringV

/-- Since `subringV` is unital, its two-sided ideal covering number is `⊤`. -/
theorem twoSidedIdealCoveringNumber_subringV :
    TwoSidedIdeal.coveringNumber subringV = ⊤ :=
  TwoSidedIdeal.coveringNumber_eq_top_of_ring subringV

/-- Explicit $3 \times 3$ matrix over $\mathbb{Z}_2$ of the form
$\begin{pmatrix} a & 0 & 0 \\ b & a & 0 \\ c & 0 & a \end{pmatrix}$. -/
def subringWMat (a b c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    if i = j then a
    else if i = 1 ∧ j = 0 then b
    else if i = 2 ∧ j = 0 then c
    else 0

/-- Definitional unfolding of `subringWMat`. -/
theorem subringWMat_def (a b c : ZMod 2) :
    subringWMat a b c =
      Matrix.of fun i j ↦
        if i = j then a
        else if i = 1 ∧ j = 0 then b
        else if i = 2 ∧ j = 0 then c
        else 0 := rfl

@[simp] theorem subringWMat_zero_zero (a b c : ZMod 2) : subringWMat a b c 0 0 = a := rfl
@[simp] theorem subringWMat_zero_one (a b c : ZMod 2) : subringWMat a b c 0 1 = 0 := rfl
@[simp] theorem subringWMat_zero_two (a b c : ZMod 2) : subringWMat a b c 0 2 = 0 := rfl
@[simp] theorem subringWMat_one_zero (a b c : ZMod 2) : subringWMat a b c 1 0 = b := rfl
@[simp] theorem subringWMat_one_one (a b c : ZMod 2) : subringWMat a b c 1 1 = a := rfl
@[simp] theorem subringWMat_one_two (a b c : ZMod 2) : subringWMat a b c 1 2 = 0 := rfl
@[simp] theorem subringWMat_two_zero (a b c : ZMod 2) : subringWMat a b c 2 0 = c := rfl
@[simp] theorem subringWMat_two_one (a b c : ZMod 2) : subringWMat a b c 2 1 = 0 := rfl
@[simp] theorem subringWMat_two_two (a b c : ZMod 2) : subringWMat a b c 2 2 = a := rfl

/-- The eight-element unital subring $W \le \mathcal{M}_3(\mathbb{Z}_2)$ consisting of matrices of
the form $\begin{pmatrix} a & 0 & 0 \\ b & a & 0 \\ c & 0 & a \end{pmatrix}$ for
$a, b, c \in \mathbb{Z}_2$. -/
def subringW : Subring (Matrix (Fin 3) (Fin 3) (ZMod 2)) where
  carrier :=
    {M | M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  mul_mem' {M N} hM hN := by
    obtain ⟨m01, m02, m12, m21, m11, m22⟩ := hM
    obtain ⟨n01, n02, n12, n21, n11, n22⟩ := hN
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, m01, m02, m12, m21, m11, m22,
        n01, n02, n12, n21, n11, n22]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {M N} hM hN := by
    obtain ⟨m01, m02, m12, m21, m11, m22⟩ := hM
    obtain ⟨n01, n02, n12, n21, n11, n22⟩ := hN
    exact ⟨by simp [m01, n01], by simp [m02, n02], by simp [m12, n12], by simp [m21, n21],
      by simp [m11, n11], by simp [m22, n22]⟩
  neg_mem' {M} hM := by
    obtain ⟨m01, m02, m12, m21, m11, m22⟩ := hM
    exact ⟨by simp [m01], by simp [m02], by simp [m12], by simp [m21],
      by simp [m11], by simp [m22]⟩

/-- Defining carrier equation for `subringW`. -/
theorem subringW_def :
    (subringW : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) =
      {M | M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0} := rfl

@[simp, grind =] theorem mem_subringW_iff {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} :
    M ∈ subringW ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 := Iff.rfl

instance instDecidablePredMemSubringW : DecidablePred (· ∈ subringW) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Characterization of `subringW` as the set of matrices `subringWMat a b c` for
`a, b, c : ZMod 2`. -/
theorem coe_subringW_eq_setOf_subringWMat :
    (subringW : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) =
      {M | ∃ a b c : ZMod 2, M = subringWMat a b c} := by
  ext M
  rw [SetLike.mem_coe, mem_subringW_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h01, h02, h12, h21, h11, h22⟩
    refine ⟨M 0 0, M 1 0, M 2 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h21, h11, h22]
  · rintro ⟨a, b, c, rfl⟩
    simp

/-- Additive equivalence between `subringW` and `ZMod 2 × ZMod 2 × ZMod 2` sending `M` to
`(M 0 0, M 1 0, M 2 0)`. -/
def subringWAddEquiv : subringW ≃+ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun M := (M.1 0 0, M.1 1 0, M.1 2 0)
  invFun p := ⟨subringWMat p.1 p.2.1 p.2.2, by simp⟩
  left_inv M := by
    obtain ⟨h01, h02, h12, h21, h11, h22⟩ := mem_subringW_iff.mp M.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h21, h11, h22]
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_add' _ _ := rfl

/-- Unfolding equation for `subringWAddEquiv`. -/
theorem subringWAddEquiv_def :
    subringWAddEquiv =
      { toFun := fun M ↦ (M.1 0 0, M.1 1 0, M.1 2 0)
        invFun := fun p ↦ ⟨subringWMat p.1 p.2.1 p.2.2, by simp⟩
        left_inv := subringWAddEquiv.left_inv
        right_inv := subringWAddEquiv.right_inv
        map_add' := subringWAddEquiv.map_add' } := rfl

@[simp, grind =] theorem subringWAddEquiv_apply (M : subringW) :
    subringWAddEquiv M = (M.1 0 0, M.1 1 0, M.1 2 0) := rfl

@[simp, grind =] theorem subringWAddEquiv_symm_apply (p : ZMod 2 × ZMod 2 × ZMod 2) :
    (subringWAddEquiv.symm p : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
      subringWMat p.1 p.2.1 p.2.2 := rfl

/-- `subringW` has Fintype cardinality `8`. -/
theorem card_subringW : Fintype.card subringW = 8 := by
  rw [Fintype.card_congr subringWAddEquiv.toEquiv, Fintype.card_prod, Fintype.card_prod, ZMod.card]

/-- `subringW` has `Nat.card` equal to `8`. -/
theorem natCard_subringW : Nat.card subringW = 8 := by
  rw [Nat.card_congr subringWAddEquiv.toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]

private def subringWProj : subringW →ₙ+* Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  subringW.subtype.toNonUnitalRingHom

private def subringWThreeSubrings : Fin 3 → NonUnitalSubring subringW
  | 0 =>
    NonUnitalSubring.comap subringWProj
      { carrier := {M | M 1 0 = 0 ∧ M 1 2 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun {M N} hM hN ↦ ⟨by simp [hM.1, hN.1], by simp [hM.2, hN.2]⟩
        neg_mem' := fun {M} hM ↦ ⟨by simp [hM.1], by simp [hM.2]⟩
        mul_mem' := fun {M N} hM hN ↦
          ⟨by simp [Matrix.mul_apply, Fin.sum_univ_three, hM.1, hM.2, hN.1],
           by simp [Matrix.mul_apply, Fin.sum_univ_three, hM.1, hM.2, hN.2]⟩ }
  | 1 =>
    NonUnitalSubring.comap subringWProj
      { carrier := {M | M 2 0 = 0 ∧ M 2 1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun {M N} hM hN ↦ ⟨by simp [hM.1, hN.1], by simp [hM.2, hN.2]⟩
        neg_mem' := fun {M} hM ↦ ⟨by simp [hM.1], by simp [hM.2]⟩
        mul_mem' := fun {M N} hM hN ↦
          ⟨by simp [Matrix.mul_apply, Fin.sum_univ_three, hM.1, hM.2, hN.1],
           by simp [Matrix.mul_apply, Fin.sum_univ_three, hM.1, hM.2, hN.2]⟩ }
  | 2 =>
    NonUnitalSubring.comap subringWProj
      { carrier := {M | M ∈ subringW ∧ M 1 0 = M 2 0}
        zero_mem' := ⟨subringW.zero_mem, rfl⟩
        add_mem' := fun {M N} hM hN ↦ ⟨subringW.add_mem hM.1 hN.1, by simp [hM.2, hN.2]⟩
        neg_mem' := fun {M} hM ↦ ⟨subringW.neg_mem hM.1, by simp [hM.2]⟩
        mul_mem' := fun {M N} hM hN ↦ ⟨subringW.mul_mem hM.1 hN.1, by
          obtain ⟨_, _, m12, m21, m11, m22⟩ := mem_subringW_iff.mp hM.1
          simp [Matrix.mul_apply, Fin.sum_univ_three, m12, m21, m11, m22, hM.2, hN.2]⟩ }

/-- The non-unital subring covering number of `subringW` is `3`. -/
@[simp] theorem coveringNumber_subringW : NonUnitalSubring.coveringNumber subringW = 3 := by
  refine le_antisymm ?_ (NonUnitalSubring.three_le_coveringNumber subringW)
  refine NonUnitalSubring.coveringNumber_le_of_cover subringWThreeSubrings (fun i htop ↦ ?_) ?_
  · fin_cases i <;> dsimp at htop
    · have h : (⟨subringWMat 0 1 0, by simp⟩ : subringW) ∈ subringWThreeSubrings 0 := by
        rw [htop]; trivial
      exact one_ne_zero h.1
    · have h : (⟨subringWMat 0 0 1, by simp⟩ : subringW) ∈ subringWThreeSubrings 1 := by
        rw [htop]; trivial
      exact one_ne_zero h.1
    · have h : (⟨subringWMat 0 1 0, by simp⟩ : subringW) ∈ subringWThreeSubrings 2 := by
        rw [htop]; trivial
      exact one_ne_zero h.2
  · ext M; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨_, _, m12, m21, _, _⟩ := mem_subringW_iff.mp M.2
    rcases zmod2_zero_or_one (M.1 1 0) with h10 | h10
    · exact ⟨0, h10, m12⟩
    · rcases zmod2_zero_or_one (M.1 2 0) with h20 | h20
      · exact ⟨1, h20, m21⟩
      · exact ⟨2, M.2, h10.trans h20.symm⟩

/-- Since `subringW` is unital, its left ideal covering number is `⊤`. -/
theorem leftIdealCoveringNumber_subringW :
    NonUnitalSubring.leftIdealCoveringNumber subringW = ⊤ :=
  NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_ring subringW

/-- Since `subringW` is unital, its right ideal covering number is `⊤`. -/
theorem rightIdealCoveringNumber_subringW :
    NonUnitalSubring.rightIdealCoveringNumber subringW = ⊤ :=
  NonUnitalSubring.rightIdealCoveringNumber_eq_top_of_ring subringW

/-- Since `subringW` is unital, its two-sided ideal covering number is `⊤`. -/
theorem twoSidedIdealCoveringNumber_subringW :
    TwoSidedIdeal.coveringNumber subringW = ⊤ :=
  TwoSidedIdeal.coveringNumber_eq_top_of_ring subringW

/-! ### Direct product counterexamples $V \times X$ and $W \times X$ -/

private lemma subringX_genA_ne_zero : subringXEquivR1.symm (r1GenA 2) ≠ 0 := fun h ↦ by
  have h1 : r1GenA 2 = 0 := by simpa using congrArg subringXEquivR1 h
  exact one_ne_zero (congrArg RingR1.x h1)

/-- For any associative non-unital ring `S`, `S × subringX` has no left multiplicative identity. -/
theorem not_exists_leftIdentity_prod_subringX (S : Type*) [NonUnitalRing S] :
    ¬ ∃ e : S × subringX, ∀ u : S × subringX, e * u = u := by
  rintro ⟨e, he⟩
  have h := congrArg Prod.snd (he (0, subringXEquivR1.symm (r1GenA 2)))
  simp only [Prod.mul_def, subringX_mul_eq_zero] at h
  exact subringX_genA_ne_zero h.symm

/-- For any associative non-unital ring `S`, `S × subringX` has no right multiplicative identity. -/
theorem not_exists_rightIdentity_prod_subringX (S : Type*) [NonUnitalRing S] :
    ¬ ∃ e : S × subringX, ∀ u : S × subringX, u * e = u := by
  rintro ⟨e, he⟩
  have h := congrArg Prod.snd (he (0, subringXEquivR1.symm (r1GenA 2)))
  simp only [Prod.mul_def, subringX_mul_eq_zero] at h
  exact subringX_genA_ne_zero h.symm

/-- For any associative non-unital ring `S`, `S × subringX` has no two-sided multiplicative
identity. -/
theorem not_exists_mulIdentity_prod_subringX (S : Type*) [NonUnitalRing S] :
    ¬ ∃ e : S × subringX, ∀ u : S × subringX, e * u = u ∧ u * e = u := by
  rintro ⟨e, he⟩
  exact not_exists_leftIdentity_prod_subringX S ⟨e, fun u ↦ (he u).1⟩

private lemma prod_subringX_properties (S : Type*) [NonUnitalRing S] :
    (∃ I : TwoSidedIdeal (S × subringX), Nonempty (((S × subringX) ⧸ I) ≃+* S)) ∧
      (¬ ∃ e : S × subringX, ∀ u : S × subringX, e * u = u ∧ u * e = u) ∧
      TwoSidedIdeal.coveringNumber (S × subringX) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (S × subringX) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (S × subringX) = 3 := by
  let fstHom : S × subringX →ₙ+* S := NonUnitalRingHom.fst S subringX
  have hfst : Function.RightInverse (fun s : S ↦ (s, (0 : subringX))) fstHom := fun _ ↦ rfl
  let sndHom : S × subringX →ₙ+* subringX := NonUnitalRingHom.snd S subringX
  have hsnd_surj : Function.Surjective sndHom := fun x ↦ ⟨(0, x), rfl⟩
  have htwo : TwoSidedIdeal.coveringNumber (S × subringX) = 3 :=
    le_antisymm
      ((TwoSidedIdeal.coveringNumber_le_of_surjective sndHom hsnd_surj).trans_eq
        twoSidedIdealCoveringNumber_subringX)
      (NonUnitalSubring.three_le_idealCoveringNumbers (S × subringX)).2.2
  have hleft : NonUnitalSubring.leftIdealCoveringNumber (S × subringX) = 3 :=
    le_antisymm
      ((NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber
          (S × subringX)).trans_eq htwo)
      (NonUnitalSubring.three_le_idealCoveringNumbers (S × subringX)).1
  have hright : NonUnitalSubring.rightIdealCoveringNumber (S × subringX) = 3 :=
    le_antisymm
      ((NonUnitalSubring.rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber
          (S × subringX)).trans_eq htwo)
      (NonUnitalSubring.three_le_idealCoveringNumbers (S × subringX)).2.1
  exact ⟨⟨TwoSidedIdeal.ker fstHom, ⟨NonUnitalRingHom.quotientKerEquivOfRightInverse hfst⟩⟩,
    not_exists_mulIdentity_prod_subringX S, htwo, hleft, hright⟩

/-- Counterexample on `subringV × subringX` showing that an associative ring can admit a factor
ring isomorphic to the unital ring `subringV` while having no multiplicative identity and being
ideal coverable with two-sided, left, and right ideal covering numbers equal to `3`. -/
theorem subringV_prod_subringX_counterexample :
    (∃ I : TwoSidedIdeal (subringV × subringX),
        Nonempty (((subringV × subringX) ⧸ I) ≃+* subringV)) ∧
      (¬ ∃ e : subringV × subringX, ∀ u : subringV × subringX, e * u = u ∧ u * e = u) ∧
      TwoSidedIdeal.coveringNumber (subringV × subringX) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (subringV × subringX) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (subringV × subringX) = 3 :=
  prod_subringX_properties subringV

/-- Counterexample on `subringW × subringX` showing that an associative ring can admit a factor
ring isomorphic to the unital ring `subringW` while having no multiplicative identity and being
ideal coverable with two-sided, left, and right ideal covering numbers equal to `3`. -/
theorem subringW_prod_subringX_counterexample :
    (∃ I : TwoSidedIdeal (subringW × subringX),
        Nonempty (((subringW × subringX) ⧸ I) ≃+* subringW)) ∧
      (¬ ∃ e : subringW × subringX, ∀ u : subringW × subringX, e * u = u ∧ u * e = u) ∧
      TwoSidedIdeal.coveringNumber (subringW × subringX) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (subringW × subringX) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (subringW × subringX) = 3 :=
  prod_subringX_properties subringW

end Papers.arxiv_2508_05455
