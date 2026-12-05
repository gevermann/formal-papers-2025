module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_13439.ConjugacyRestrictions
public import Papers.arxiv_2511_13439.DicyclicWidth
public import Papers.arxiv_2511_13439.GridPosetDiagrams

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# Six-Class Non-Abelian Hasse Diagrams ($D_{p^2}$, $\mathrm{Dic}_p$, and $F_5$)

Exact transfer system cardinalities and Hasse-diagram shortest-path lengths for the three
non-abelian groups whose subgroup conjugacy posets $\mathrm{Sub}(G)/G$ are order-isomorphic to
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,3$, proved under standard Lean axioms by transporting the
poset-level results of `GridPosetDiagrams` along `TransferSystem.liftOrderIso`:

1. **Dihedral prime-square group $D_{p^2}$ (`p` odd prime)**: `56` transfer systems and shortest
   Hasse-path length `7`.
2. **Dicyclic prime group $\mathrm{Dic}_p$ (`p` odd prime)**: `62` transfer systems and shortest
   Hasse-path length `7`.
3. **Frobenius group $F_5$ (`TauCeti.AffineGroup (ZMod 5)`)**: `59` transfer systems, explicit
   covering chain of length `7`, and shortest Hasse-path length `7 ≠ 8`.

## Main declarations

- `Papers.arxiv_2511_13439.transferSystemDihedralPrimeSqOrderIso`,
  `Papers.arxiv_2511_13439.card_transferSystem_dihedralPrimeSq`,
  `Papers.arxiv_2511_13439.shortestPathLength_dihedralPrimeSq`
- `Papers.arxiv_2511_13439.transferSystemQuaternionPrimeOrderIso`,
  `Papers.arxiv_2511_13439.card_transferSystem_quaternionPrime`,
  `Papers.arxiv_2511_13439.shortestPathLength_quaternionPrime`
- `Papers.arxiv_2511_13439.conjClassF5OrderIso`,
  `Papers.arxiv_2511_13439.transferSystemF5OrderIso`,
  `Papers.arxiv_2511_13439.card_transferSystem_f5`,
  `Papers.arxiv_2511_13439.exists_isHassePath_seven_f5`,
  `Papers.arxiv_2511_13439.shortestPathLength_f5`,
  `Papers.arxiv_2511_13439.shortestPathLength_f5_ne_eight`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2, Section 4, lines 1022, 1032, 1042–1046): cardinalities `56` ($D_{p^2}$),
  `62` ($\mathrm{Dic}_p$), and `59` ($F_5$), and shortest Hasse-path lengths `7`.

## Formalization Notes

- In `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex` (Section 4, line 1032,
  arXiv:2511.13439v2), the prose states that a shortest Hasse path from the trivial transfer
  system to the complete transfer system for $F_5$ has length eight (matching the edges drawn in
  `F_5.tex`, where `(33)` and `(40)` are connected to `(39)` and
  `(56)` rather than to their covering elements `(40)` and `(53)`). In
  `TransferSystem (TauCeti.AffineGroup (ZMod 5))` (`59` elements), there is a covering chain of
  length `7` (`(00) → (02) → (04) → (24) → (33) → (40) → (53) → (58)` in `F_5.tex`), established
  in `exists_isHassePath_seven_f5`, `shortestPathLength_f5`, and `shortestPathLength_f5_ne_eight`.
-/

public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

/-! ### 1. Shared Helpers for `ConjClass` Order Isomorphisms and Lifting -/

private def subtypeOrderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {P : α → Prop} {Q : β → Prop} (hPQ : ∀ a, P a ↔ Q (e a)) :
    {a : α // P a} ≃o {b : β // Q b} where
  toFun a := ⟨e a.1, (hPQ a.1).mp a.2⟩
  invFun b := ⟨e.symm b.1, (hPQ (e.symm b.1)).mpr (by simpa using b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_rel_iff' := e.map_rel_iff

private lemma isHassePath_comp_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {n : ℕ} {a b : α} {f : Fin (n + 1) → α} :
    IsHassePath (e a) (e b) (e ∘ f) ↔ IsHassePath a b f := by
  have hcov {x y : α} : e x ⋖ e y ↔ x ⋖ y :=
    ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.lt, fun _ h1 h2 ↦ h.2 (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
      fun h ↦ ⟨e.lt_iff_lt.mpr h.lt, fun _ h1 h2 ↦
        h.2 (by simpa using e.symm.lt_iff_lt.mpr h1) (by simpa using e.symm.lt_iff_lt.mpr h2)⟩⟩
  simp only [isHassePath_iff, Function.comp_apply, e.injective.eq_iff, hcov]

private noncomputable def orderIsoOfSurjLe {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : β → α) (hsurj : Function.Surjective f) (hle : ∀ x y : β, f x ≤ f y ↔ x ≤ y) : α ≃o β :=
  let eqv := Equiv.ofBijective f
    ⟨fun x y h ↦ le_antisymm ((hle x y).mp h.le) ((hle y x).mp h.ge), hsurj⟩
  ⟨eqv.symm, fun {a b} ↦ by
    obtain ⟨x, rfl⟩ := eqv.surjective a; obtain ⟨y, rfl⟩ := eqv.surjective b
    change eqv.symm (eqv x) ≤ eqv.symm (eqv y) ↔ eqv x ≤ eqv y
    rw [eqv.symm_apply_apply, eqv.symm_apply_apply]; exact (hle x y).symm⟩

private lemma orderIsoOfSurjLe_symm_apply {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : β → α) (hsurj : Function.Surjective f) (hle : ∀ x y : β, f x ≤ f y ↔ x ≤ y) (x : β) :
    (orderIsoOfSurjLe f hsurj hle).symm x = f x := rfl

private lemma eq_of_mkConjClass_eq_of_normal {G : Type*} [Group G] {K K' : Subgroup G}
    (hcls : mkConjClass K' = mkConjClass K) {N : Subgroup G} [hN : N.Normal]
    (hKN : mkConjClass K = mkConjClass N) : K = K' := by
  obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hKN.symm
  obtain ⟨g', hg'⟩ := ConjClass.mkConjClass_eq_iff.mp (hcls.trans hKN).symm
  rw [hN.conjAct] at hg hg'; exact hg.symm.trans hg'

private lemma lift_of_nonnormal_cases {G : Type*} [Group G] [Finite G]
    {sub : Fin 2 × Fin 3 → Subgroup G} {e : ConjClass G ≃o Fin 2 × Fin 3}
    (hs : ∀ x, e.symm x = mkConjClass (sub x)) {T : PosetTransferSystem (ConjClass G)}
    (hcase : ∀ ⦃x y : Fin 2 × Fin 3⦄ ⦃K K' H : Subgroup G⦄,
      x < y → ¬ (sub x).Normal → K ≠ K' → K ≤ H → K' ≤ H →
      mkConjClass K = mkConjClass (sub x) → mkConjClass K' = mkConjClass (sub x) →
      mkConjClass H = mkConjClass (sub y) →
      T.rel (mkConjClass (sub x)) (mkConjClass (sub y)) →
      T.rel (mkConjClass (K ⊓ K')) (mkConjClass (sub y))) :
    ∀ ⦃K K' H : Subgroup G⦄,
      T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H → mkConjClass K' = mkConjClass K →
        T.rel (mkConjClass (K ⊓ K')) (mkConjClass H) := by
  intro K K' H hrel hKH hK'H hcls
  by_cases hKK' : K = K'; · subst hKK'; rwa [inf_idem]
  have hcard_eq := ConjClass.card_eq_of_mkConjClass_eq hcls
  have hKH_lt : K < H := lt_of_le_of_ne hKH fun h ↦
    hKK' (by subst h; exact (Subgroup.eq_of_le_of_card_ge hK'H hcard_eq.ge).symm)
  let x := e (mkConjClass K); let y := e (mkConjClass H)
  have hcK : mkConjClass K = mkConjClass (sub x) := by rw [← hs, e.symm_apply_apply]
  have hcH : mkConjClass H = mkConjClass (sub y) := by rw [← hs, e.symm_apply_apply]
  have hxy : x < y := e.lt_iff_lt.mpr (lt_of_le_of_ne ⟨K, H, rfl, rfl, hKH⟩ fun heq ↦
    (Subgroup.card_lt_of_lt hKH_lt).ne (ConjClass.card_eq_of_mkConjClass_eq heq))
  have hnn : ¬ (sub x).Normal := fun hN ↦ hKK' (eq_of_mkConjClass_eq_of_normal hcls hcK)
  rw [hcH]; exact hcase hxy hnn hKK' hKH hK'H hcK (hcls.trans hcK) hcH (hcK ▸ hcH ▸ hrel)

private lemma grid_le_of_pow_mul_pow_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x y : Fin 2 × Fin 3} (hdvd : 2 ^ x.2.1 * p ^ x.1.1 ∣ 2 ^ y.2.1 * p ^ y.1.1) : x ≤ y := by
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ hp2 ((hp.dvd_iff_eq (by decide)).mp hd)
  have h2 := (hcop.pow x.2.1 y.1.1).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hdvd)
  have hp' := (hcop.symm.pow x.1.1 y.2.1).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hdvd)
  exact ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hp',
    (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h2⟩

private lemma not_lt_prod {P : Prop} {a b : Fin 2 × Fin 3} (h : a < b)
    (hne : ¬ (a.1.1 ≤ b.1.1 ∧ a.2.1 ≤ b.2.1 ∧ (a.1.1 ≠ b.1.1 ∨ a.2.1 ≠ b.2.1))) : P :=
  False.elim <| hne ⟨h.le.1, h.le.2, by
    by_contra h'; push Not at h'
    exact h.ne (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))⟩

/-! ### 2. Dihedral Prime-Square Group $D_{p^2}$ (`56` Systems, Shortest Path `7`) -/

section DihedralPrimeSq
open DihedralGroup

private def dp2Sub (p : ℕ) : Fin 2 × Fin 3 → Subgroup (DihedralGroup (p ^ 2))
  | (0, b) => Subgroup.zpowers (r ((p ^ 2 / p ^ b.1 : ℕ) : ZMod (p ^ 2)))
  | (1, b) => dihedralSubgroup (p ^ 2) (p ^ b.1) 0

private lemma dp2Sub_normal_zero (p : ℕ) (b : Fin 3) : (dp2Sub p (0, b)).Normal :=
  ⟨fun x hx g ↦ by
    obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp
      (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _) hx)
    rcases g with a | a
    · rwa [inv_r, r_mul_r, r_mul_r, add_neg_cancel_comm]
    · rw [TauCeti.conj_eq_inv_of_notMem_dihedralRotations (TauCeti.sr_notMem_dihedralRotations a)
        (TauCeti.r_mem_dihedralRotations i)]; exact inv_mem hx⟩

private lemma dp2Sub_inf_rotations {p : ℕ} (hp : p.Prime) (x : Fin 2 × Fin 3) :
    dp2Sub p x ⊓ TauCeti.dihedralRotations (p ^ 2) =
      Subgroup.zpowers (r ((p ^ 2 / p ^ x.2.1 : ℕ) : ZMod (p ^ 2))) :=
  match x with
  | (0, _) => inf_eq_left.mpr (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _))
  | (1, b) => dihedralSubgroup_inf_rotations (pow_pos hp.pos 2)
      (Nat.pow_dvd_pow p (Nat.le_of_lt_succ b.2)) 0

private lemma dp2Rep_surj {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Surjective (fun x : Fin 2 × Fin 3 ↦ mkConjClass (dp2Sub p x)) := fun c ↦ by
  have hm : 0 < p ^ 2 := pow_pos hp.pos 2
  obtain ⟨H, rfl⟩ := ConjClass.exists_rep c
  by_cases hR : H ≤ TauCeti.dihedralRotations (p ^ 2)
  · obtain ⟨hdvd, hHeq⟩ := subgroup_eq_zpowers_r_of_le_rotations hm hR
    obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨(0, ⟨k, Nat.lt_succ_of_le hk⟩), by dsimp [dp2Sub]; rw [← hcard, ← hHeq]⟩
  · let hspec := subgroup_closure_r_sr hm hR
    set d := Nat.card ↥(H ⊓ TauCeti.dihedralRotations (p ^ 2)); have hd : d ∣ p ^ 2 := hspec.1
    obtain ⟨j, -, hHeq⟩ := hspec.2; rw [← dihedralSubgroup_def] at hHeq
    obtain ⟨k, hk, hd_eq⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hodd : Odd (p ^ 2 / d) := (hp.odd_of_ne_two hp2).pow.of_dvd_nat (Nat.div_dvd_of_dvd hd)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (mem_orbit_dihedralSubgroup_of_odd hm hd hodd j 0)
    exact ⟨(1, ⟨k, Nat.lt_succ_of_le hk⟩), by
      dsimp [dp2Sub]; rw [← hd_eq, hHeq, ← hg, ConjClass.mkConjClass_smul]⟩

private lemma dp2Rep_le_iff {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (x y : Fin 2 × Fin 3) : mkConjClass (dp2Sub p x) ≤ mkConjClass (dp2Sub p y) ↔ x ≤ y := by
  have hm : 0 < p ^ 2 := pow_pos hp.pos 2
  have hdvd_b (b : Fin 3) : p ^ b.1 ∣ p ^ 2 := Nat.pow_dvd_pow p (Nat.le_of_lt_succ b.2)
  refine ⟨fun hle ↦ ?_, fun ⟨ha, hb⟩ ↦ ConjClass.mkConjClass_le_iff.mpr ⟨1, ?_⟩⟩
  · obtain ⟨g, hg⟩ := ConjClass.mkConjClass_le_iff.mp hle
    have ha : x.1 ≤ y.1 := by
      match x, y with
      | (0, _), _ => exact Fin.zero_le _
      | (1, _), (1, _) => exact le_rfl
      | (1, b₁), (0, b₂) =>
        exfalso; refine dihedralSubgroup_not_le_rotations (p ^ 2) (p ^ b₁.1) 0 ?_
        have hyR : dp2Sub p (0, b₂) ≤ TauCeti.dihedralRotations (p ^ 2) :=
          Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)
        exact (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := ConjAct.toConjAct g)).mp
          ((hg.trans hyR).trans_eq ((TauCeti.dihedralRotations_normal (p ^ 2)).conjAct _).symm)
    have hsmul_inf : ConjAct.toConjAct g • (dp2Sub p x ⊓ TauCeti.dihedralRotations (p ^ 2)) =
        (ConjAct.toConjAct g • dp2Sub p x) ⊓ TauCeti.dihedralRotations (p ^ 2) := by
      rw [Subgroup.smul_inf, (TauCeti.dihedralRotations_normal (p ^ 2)).conjAct]
    have hcard_dvd := Subgroup.card_dvd_of_le (hsmul_inf ▸ inf_le_inf_right _ hg)
    rw [← Nat.card_congr (Subgroup.equivSMul _ _).toEquiv, dp2Sub_inf_rotations hp,
      dp2Sub_inf_rotations hp, ← dihedralSubgroup_inf_rotations hm (hdvd_b x.2) 0,
      ← dihedralSubgroup_inf_rotations hm (hdvd_b y.2) 0,
      natCard_dihedralSubgroup_inf_rotations hm (hdvd_b x.2) 0,
      natCard_dihedralSubgroup_inf_rotations hm (hdvd_b y.2) 0] at hcard_dvd
    exact ⟨ha, (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hcard_dvd⟩
  · simp only [map_one, one_smul]
    have hpb : p ^ x.2.1 ∣ p ^ y.2.1 := Nat.pow_dvd_pow p hb
    match x, y with
    | (0, b₁), (0, b₂) =>
      exact (zpowers_r_div_le_iff hm (hdvd_b b₁) (hdvd_b b₂)).mpr hpb
    | (0, b₁), (1, b₂) =>
      exact ((zpowers_r_div_le_iff hm (hdvd_b b₁) (hdvd_b b₂)).mpr hpb).trans
        ((dihedralSubgroup_inf_rotations hm (hdvd_b b₂) 0).symm.trans_le inf_le_left)
    | (1, _), (0, _) => simp at ha
    | (1, b₁), (1, b₂) =>
      exact (dihedralSubgroup_le_iff hm (hdvd_b b₁) (hdvd_b b₂) 0 0).mpr ⟨hpb, rfl⟩

private noncomputable def conjClassDihedralPrimeSqOrderIso {p : ℕ} [NeZero (p ^ 2)]
    (hp : p.Prime) (hp2 : p ≠ 2) : ConjClass (DihedralGroup (p ^ 2)) ≃o Fin 2 × Fin 3 :=
  orderIsoOfSurjLe (fun x ↦ mkConjClass (dp2Sub p x)) (dp2Rep_surj hp hp2) (dp2Rep_le_iff hp)

private lemma dp2_lift_iff {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime) (hp2 : p ≠ 2)
    (T : PosetTransferSystem (ConjClass (DihedralGroup (p ^ 2)))) :
    (∀ ⦃K K' H : Subgroup (DihedralGroup (p ^ 2))⦄,
      T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H → mkConjClass K' = mkConjClass K →
        T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)) ↔
      DihedralPrimeSqLiftProp
        (PosetTransferSystem.mapOrderIso (conjClassDihedralPrimeSqOrderIso hp hp2) T) := by
  have hm : 0 < p ^ 2 := pow_pos hp.pos 2
  have hdvd_b (b : Fin 3) : p ^ b.1 ∣ p ^ 2 := Nat.pow_dvd_pow p (Nat.le_of_lt_succ b.2)
  have hs (x : Fin 2 × Fin 3) :
      (conjClassDihedralPrimeSqOrderIso hp hp2).symm x = mkConjClass (dp2Sub p x) :=
    orderIsoOfSurjLe_symm_apply _ _ _ x
  simp only [dihedralPrimeSqLiftProp_iff, PosetTransferSystem.mapOrderIso_apply_rel, hs]
  refine ⟨fun hlift ↦ ?_, fun ⟨h01, h02, h12⟩ ↦ lift_of_nonnormal_cases hs
      fun {x y K K' H} hxy hnn hne _ _ hcK hcK' _ hrel ↦ ?_⟩
  · have hpair {b₁ b₂ : Fin 3} (hb : b₁ < b₂)
        (hr : T.rel (mkConjClass (dp2Sub p (1, b₁))) (mkConjClass (dp2Sub p (1, b₂)))) :
        T.rel (mkConjClass (dp2Sub p (0, b₁))) (mkConjClass (dp2Sub p (1, b₂))) := by
      let sh : ZMod (p ^ 2) := ((p ^ 2 / p ^ b₂.1 : ℕ) : ZMod (p ^ 2))
      let K := dihedralSubgroup (p ^ 2) (p ^ b₁.1) 0
      let K' := dihedralSubgroup (p ^ 2) (p ^ b₁.1) sh
      let H := dihedralSubgroup (p ^ 2) (p ^ b₂.1) 0
      have hKH : K ≤ H := (dihedralSubgroup_le_iff hm (hdvd_b b₁) (hdvd_b b₂) 0 0).mpr
        ⟨Nat.pow_dvd_pow p hb.le, rfl⟩
      have hK'H : K' ≤ H := (dihedralSubgroup_le_iff hm (hdvd_b b₁) (hdvd_b b₂) sh 0).mpr
        ⟨Nat.pow_dvd_pow p hb.le, by
          rw [ZMod.cast_natCast (Nat.div_dvd_of_dvd (hdvd_b b₂)), ZMod.natCast_self,
            ZMod.cast_zero]⟩
      have hodd : Odd (p ^ 2 / p ^ b₁.1) :=
        (hp.odd_of_ne_two hp2).pow.of_dvd_nat (Nat.div_dvd_of_dvd (hdvd_b b₁))
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (mem_orbit_dihedralSubgroup_of_odd hm (hdvd_b b₁) hodd sh 0)
      have hcls : mkConjClass K' = mkConjClass K := by
        dsimp only [K, K']; rw [← hg, ConjClass.mkConjClass_smul]
      have hinf : K ⊓ K' = dp2Sub p (0, b₁) := by
        dsimp only [K, K', dp2Sub]
        rw [dihedralSubgroup_inf_eq_zpowers_of_not_sr_mem hm (hdvd_b b₁) (hdvd_b b₁) fun k hk ↦ ?_,
          Nat.gcd_self]
        have hk1 := (mem_dihedralSubgroup_sr_iff hm (hdvd_b b₁) 0 k).mp hk.1
        have hk2 := (mem_dihedralSubgroup_sr_iff hm (hdvd_b b₁) sh k).mp hk.2
        rw [map_zero] at hk1; rw [hk1, map_natCast, eq_comm, ZMod.natCast_eq_zero_iff] at hk2
        rw [Nat.pow_div (Nat.le_of_lt_succ b₁.2) hp.pos,
          Nat.pow_div (Nat.le_of_lt_succ b₂.2) hp.pos,
          Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hk2; omega
      exact hinf ▸ hlift hr hKH hK'H hcls
    exact ⟨hpair (by decide), hpair (by decide), hpair (by decide)⟩
  · match x, y with
    | (0, b₁), _ => exact absurd (dp2Sub_normal_zero p b₁) hnn
    | (1, _), (0, _) => have h := hxy.le.1; simp at h
    | (1, b₁), (1, b₂) =>
      obtain ⟨g₁, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hcK.symm
      obtain ⟨g₂, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hcK'.symm
      have hj_form (g : DihedralGroup (p ^ 2)) : ∃ j : ZMod (p ^ 2),
          ConjAct.toConjAct g • dp2Sub p (1, b₁) = dihedralSubgroup (p ^ 2) (p ^ b₁.1) j := by
        rcases g with a | a
        exacts [⟨0 - 2 * a, conjAct_r_smul_dihedralSubgroup a 0⟩,
          ⟨2 * a - 0, conjAct_sr_smul_dihedralSubgroup a 0⟩]
      obtain ⟨j₁, hj₁⟩ := hj_form g₁; obtain ⟨j₂, hj₂⟩ := hj_form g₂
      have hinf_eq : (ConjAct.toConjAct g₁ • dp2Sub p (1, b₁)) ⊓
          (ConjAct.toConjAct g₂ • dp2Sub p (1, b₁)) = dp2Sub p (0, b₁) := by
        rw [hj₁, hj₂]
        refine (dihedralSubgroup_inf_eq_zpowers_of_not_sr_mem hm (hdvd_b b₁) (hdvd_b b₁)
          fun k hk ↦ hne ?_).trans (by rw [Nat.gcd_self]; rfl)
        have hk1 := (mem_dihedralSubgroup_sr_iff hm (hdvd_b b₁) j₁ k).mp hk.1
        have hk2 := (mem_dihedralSubgroup_sr_iff hm (hdvd_b b₁) j₂ k).mp hk.2
        have hj12 : (j₁.cast : ZMod (p ^ 2 / p ^ b₁.1)) = j₂.cast := by
          simpa only [ZMod.castHom_apply] using hk1.symm.trans hk2
        rw [hj₁, hj₂]
        exact le_antisymm
          ((dihedralSubgroup_le_iff hm (hdvd_b b₁) (hdvd_b b₁) j₁ j₂).mpr ⟨dvd_rfl, hj12⟩)
          ((dihedralSubgroup_le_iff hm (hdvd_b b₁) (hdvd_b b₁) j₂ j₁).mpr ⟨dvd_rfl, hj12.symm⟩)
      rw [hinf_eq]
      fin_cases b₁ <;> fin_cases b₂
      · exact not_lt_prod hxy (by decide)
      · exact h01 hrel
      · exact h02 hrel
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact h12 hrel
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)

/-- Order isomorphism between `TransferSystem (DihedralGroup (p ^ 2))` (`p` an odd prime) and the
`DihedralPrimeSqLiftProp` subposet of `PosetTransferSystem (Fin 2 × Fin 3)`. -/
noncomputable def transferSystemDihedralPrimeSqOrderIso {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    TransferSystem (DihedralGroup (p ^ 2)) ≃o
      {T : PosetTransferSystem (Fin 2 × Fin 3) // DihedralPrimeSqLiftProp T} :=
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  (TransferSystem.liftOrderIso (isLossless_dihedralGroup (pow_pos hp.pos 2))).trans
    (subtypeOrderIso (PosetTransferSystem.mapOrderIso (conjClassDihedralPrimeSqOrderIso hp hp2))
      (dp2_lift_iff hp hp2))

/-- For any odd prime `p`, `DihedralGroup (p ^ 2)` has `56` transfer systems. -/
theorem card_transferSystem_dihedralPrimeSq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (TransferSystem (DihedralGroup (p ^ 2))) = 56 :=
  (Nat.card_congr (transferSystemDihedralPrimeSqOrderIso hp hp2).toEquiv).trans
    card_posetTransferSystem_dihedralPrimeSqLift

/-- For any odd prime `p`, the shortest Hasse path from `⊥` to `⊤` in
`TransferSystem (DihedralGroup (p ^ 2))` has length `7`. -/
theorem shortestPathLength_dihedralPrimeSq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shortestPathLength (DihedralGroup (p ^ 2)) = 7 := by
  rw [shortestPathLength_def,
    posetShortestPathLength_congr (transferSystemDihedralPrimeSqOrderIso hp hp2),
    posetShortestPathLength_dihedralPrimeSqLift]

end DihedralPrimeSq

/-! ### 3. Dicyclic Prime Group $\mathrm{Dic}_p$ (`62` Systems, Shortest Path `7`) -/

section QuaternionPrime
open QuaternionGroup

private def dicpSub (p : ℕ) : Fin 2 × Fin 3 → Subgroup (QuaternionGroup p)
  | (c, 0) => Subgroup.zpowers (a ((2 * p / p ^ c.1 : ℕ) : ZMod (2 * p)))
  | (c, 1) => Subgroup.zpowers (a ((2 * p / (2 * p ^ c.1) : ℕ) : ZMod (2 * p)))
  | (0, 2) => dicyclicWingSubgroup p 1 0
  | (1, 2) => ⊤

private lemma card_dicpSub {p : ℕ} (hp : p.Prime) (x : Fin 2 × Fin 3) :
    Nat.card (dicpSub p x) = 2 ^ x.2.1 * p ^ x.1.1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < 2 * p := Nat.mul_pos two_pos hp.pos
  have hord {d : ℕ} (hd : d ∣ 2 * p) :
      Nat.card (Subgroup.zpowers (a ((2 * p / d : ℕ) : ZMod (2 * p)) : QuaternionGroup p)) = d := by
    rw [Nat.card_zpowers, ← a_one_pow, orderOf_pow, orderOf_a_one,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hpos.ne']
  have hpa (c : Fin 2) : p ^ c.1 ∣ p := by simpa using Nat.pow_dvd_pow p (Nat.le_of_lt_succ c.2)
  match x with
  | (c, 0) =>
    change Nat.card (Subgroup.zpowers (a ((2 * p / p ^ c.1 : ℕ) : ZMod (2 * p)))) =
      2 ^ 0 * p ^ c.1
    rw [pow_zero, one_mul]; exact hord ((hpa c).trans (dvd_mul_left p 2))
  | (c, 1) =>
    change Nat.card (Subgroup.zpowers (a ((2 * p / (2 * p ^ c.1) : ℕ) : ZMod (2 * p)))) =
      2 ^ 1 * p ^ c.1
    rw [pow_one]; exact hord (mul_dvd_mul_left 2 (hpa c))
  | (0, 2) =>
    change Nat.card (dicyclicWingSubgroup p 1 0) = 2 ^ 2 * p ^ 0
    let S := DihedralGroup.dihedralSubgroup p 1 0
    have hS : Nat.card S = 2 := by
      have hSeq : S = Subgroup.zpowers (DihedralGroup.sr 0) := by
        dsimp only [S]
        rw [DihedralGroup.dihedralSubgroup_def, Nat.div_one, ZMod.natCast_self,
          DihedralGroup.r_zero, Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
      rw [hSeq, Nat.card_zpowers, DihedralGroup.orderOf_sr]
    have hmulD := S.card_mul_index; rw [DihedralGroup.nat_card, hS] at hmulD
    have hSidx : S.index = p := by omega
    have hmulQ := (S.comap (toDihedralHom p)).card_mul_index
    rw [QuaternionGroup.nat_card, S.index_comap_of_surjective (toDihedralHom_surjective p),
      ← dicyclicWingSubgroup_def, hSidx] at hmulQ
    have h4 : Nat.card (dicyclicWingSubgroup p 1 0) = 4 :=
      mul_right_cancel₀ hp.ne_zero (by linarith)
    rw [h4]; norm_num
  | (1, 2) =>
    change Nat.card (⊤ : Subgroup (QuaternionGroup p)) = 2 ^ 2 * p ^ 1
    rw [Subgroup.card_top, QuaternionGroup.nat_card]; ring

private lemma dicpRep_surj {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Surjective (fun x : Fin 2 × Fin 3 ↦ mkConjClass (dicpSub p x)) := fun c ↦ by
  obtain ⟨H, rfl⟩ := ConjClass.exists_rep c
  by_cases hR : H ≤ TauCeti.quaternionRotations p
  · obtain ⟨hdvd, hHeq⟩ := subgroup_eq_zpowers_a_of_le_quaternionRotations hp.pos hR
    obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp hdvd
    rcases Nat.prime_two.eq_one_or_self_of_dvd d₁ hd₁ with rfl | rfl <;>
      rcases hp.eq_one_or_self_of_dvd d₂ hd₂ with rfl | rfl
    · exact ⟨(0, 0), by dsimp [dicpSub]; rw [hHeq, ← hmul]⟩
    · exact ⟨(1, 0), by dsimp [dicpSub]; rw [hHeq, ← hmul, one_mul, pow_one]⟩
    · exact ⟨(0, 1), by dsimp [dicpSub]; rw [hHeq, ← hmul, mul_one]⟩
    · exact ⟨(1, 1), by dsimp [dicpSub]; rw [hHeq, ← hmul, pow_one]⟩
  · have hker := ker_toDihedralHom_le_of_not_le_rotations hR
    have hnotD : ¬ H.map (toDihedralHom p) ≤ TauCeti.dihedralRotations p := by
      simpa using ((nonRotationSubgroupOrderIso p) ⟨H, hR⟩).2
    let hspec := DihedralGroup.subgroup_closure_r_sr hp.pos hnotD
    set d := Nat.card ↥(H.map (toDihedralHom p) ⊓ TauCeti.dihedralRotations p)
    obtain ⟨j, -, hKeq⟩ := hspec.2; rw [← DihedralGroup.dihedralSubgroup_def] at hKeq
    have hHeq : H = (DihedralGroup.dihedralSubgroup p d j).comap (toDihedralHom p) := by
      rw [← hKeq, Subgroup.comap_map_eq_self hker]
    rcases hp.eq_one_or_self_of_dvd d hspec.1 with hd1 | hdp
    · rw [hd1] at hHeq
      obtain ⟨gd, hgd⟩ := MulAction.mem_orbit_iff.mp (mem_orbit_dihedralSubgroup_of_odd hp.pos
        (one_dvd p) (by simpa using hp.odd_of_ne_two hp2) j 0)
      induction gd using ConjAct.rec with | h gd =>
      obtain ⟨g, rfl⟩ := toDihedralHom_surjective p gd
      have hsmul : ConjAct.toConjAct g • dicyclicWingSubgroup p 1 0 = H := by
        rw [hHeq, ← hgd, dicyclicWingSubgroup_def]; ext x
        simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
      exact ⟨(0, 2), by dsimp [dicpSub]; rw [← hsmul, ConjClass.mkConjClass_toConjAct_smul]⟩
    · rw [hdp] at hHeq
      have htopD : DihedralGroup.dihedralSubgroup p p j = ⊤ := eq_top_iff.mpr fun g _ ↦ by
        have hr1 : DihedralGroup.r 1 ∈ DihedralGroup.dihedralSubgroup p p j := by
          have hr := DihedralGroup.r_div_mem_dihedralSubgroup p p j
          rwa [Nat.div_self hp.pos, Nat.cast_one] at hr
        rcases g with i | k
        · exact (by rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast] :
            (DihedralGroup.r 1 : DihedralGroup p) ^ (ZMod.cast i : ℤ) = DihedralGroup.r i) ▸
            zpow_mem hr1 _
        · exact (by rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast,
            DihedralGroup.sr_mul_r, add_sub_cancel] : DihedralGroup.sr j *
            (DihedralGroup.r 1 : DihedralGroup p) ^ (ZMod.cast (k - j) : ℤ) =
            DihedralGroup.sr k) ▸
            mul_mem (DihedralGroup.sr_mem_dihedralSubgroup p p j) (zpow_mem hr1 _)
      exact ⟨(1, 2), by dsimp [dicpSub]; rw [hHeq, htopD, Subgroup.comap_top]⟩

private lemma dicpRep_le_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (x y : Fin 2 × Fin 3) : mkConjClass (dicpSub p x) ≤ mkConjClass (dicpSub p y) ↔ x ≤ y := by
  have hpa (c : Fin 2) : p ^ c.1 ∣ p := by simpa using Nat.pow_dvd_pow p (Nat.le_of_lt_succ c.2)
  refine ⟨fun hle ↦ ?_, fun ⟨ha, hb⟩ ↦ ConjClass.mkConjClass_le_iff.mpr ⟨1, ?_⟩⟩
  · obtain ⟨g, hg⟩ := ConjClass.mkConjClass_le_iff.mp hle
    have hdvd := Subgroup.card_dvd_of_le hg
    rw [← Nat.card_congr (Subgroup.equivSMul _ _).toEquiv, card_dicpSub hp, card_dicpSub hp]
      at hdvd
    exact grid_le_of_pow_mul_pow_dvd hp hp2 hdvd
  · simp only [map_one, one_smul]
    have hpb : p ^ x.1.1 ∣ p ^ y.1.1 := Nat.pow_dvd_pow p ha
    rcases x with ⟨c₁, b₁⟩; rcases y with ⟨c₂, b₂⟩
    fin_cases b₂
    · have hb1 : b₁ = 0 := Fin.ext (Nat.eq_zero_of_le_zero hb)
      subst hb1
      exact (zpowers_a_div_le_iff hp.pos ((hpa c₁).trans (dvd_mul_left p 2))
        ((hpa c₂).trans (dvd_mul_left p 2))).mpr hpb
    · fin_cases b₁
      · exact (zpowers_a_div_le_iff hp.pos ((hpa c₁).trans (dvd_mul_left p 2))
          (mul_dvd_mul_left 2 (hpa c₂))).mpr (hpb.trans (dvd_mul_left _ 2))
      · exact (zpowers_a_div_le_iff hp.pos (mul_dvd_mul_left 2 (hpa c₁))
          (mul_dvd_mul_left 2 (hpa c₂))).mpr (mul_dvd_mul_left 2 hpb)
      · have hb' : 2 ≤ 1 := hb; omega
    · fin_cases c₂
      · have hc1 : c₁ = 0 := Fin.ext (Nat.eq_zero_of_le_zero ha)
        subst hc1
        fin_cases b₁
        · change Subgroup.zpowers (a ((2 * p / p ^ 0 : ℕ) : ZMod (2 * p))) ≤ _
          rw [pow_zero, Nat.div_one, ZMod.natCast_self, a_zero, Subgroup.zpowers_one_eq_bot]
          exact bot_le
        · change Subgroup.zpowers (a ((2 * p / (2 * p ^ 0) : ℕ) : ZMod (2 * p))) ≤
            dicyclicWingSubgroup p 1 0
          rw [pow_zero, mul_one, Nat.mul_div_cancel_left p two_pos, ← ker_toDihedralHom,
            dicyclicWingSubgroup_def]
          exact Subgroup.ker_le_comap _ _
        · exact le_rfl
      · exact le_top

private noncomputable def conjClassQuaternionPrimeOrderIso {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) : ConjClass (QuaternionGroup p) ≃o Fin 2 × Fin 3 :=
  orderIsoOfSurjLe (fun x ↦ mkConjClass (dicpSub p x)) (dicpRep_surj hp hp2)
    (dicpRep_le_iff hp hp2)

private lemma inf_eq_dicpSub_zero_one {p : ℕ} [NeZero p] (hp : p.Prime)
    {K K' : Subgroup (QuaternionGroup p)}
    (hK : mkConjClass K = mkConjClass (dicyclicWingSubgroup p 1 0))
    (hK' : mkConjClass K' = mkConjClass (dicyclicWingSubgroup p 1 0)) (hne : K ≠ K') :
    K ⊓ K' = dicpSub p (0, 1) := by
  have hc01 : dicpSub p (0, 1) = Subgroup.zpowers (a (p : ZMod (2 * p))) := by
    change Subgroup.zpowers (a ((2 * p / (2 * p ^ 0) : ℕ) : ZMod (2 * p))) = _
    rw [pow_zero, mul_one, Nat.mul_div_cancel_left p two_pos]
  have hwing_not_rot : ¬ dicyclicWingSubgroup p 1 0 ≤ TauCeti.quaternionRotations p := fun hle ↦ by
    have hxa : xa (0 : ZMod (2 * p)) ∈ dicyclicWingSubgroup p 1 0 := by
      rw [dicyclicWingSubgroup_def, Subgroup.mem_comap, toDihedralHom_xa]
      simp [DihedralGroup.sr_mem_dihedralSubgroup]
    exact TauCeti.xa_notMem_quaternionRotations 0 (hle hxa)
  have hcard4 (M : Subgroup (QuaternionGroup p))
      (hM : mkConjClass M = mkConjClass (dicyclicWingSubgroup p 1 0)) :
      Nat.card M = 4 ∧ Subgroup.zpowers (a (p : ZMod (2 * p))) ≤ M := by
    have hc : Nat.card M = 4 :=
      (ConjClass.card_eq_of_mkConjClass_eq hM).trans (card_dicpSub hp (0, 2))
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hM.symm
    have hnotR : ¬ M ≤ TauCeti.quaternionRotations p := fun hle ↦ hwing_not_rot <| by
      have h1 : ConjAct.toConjAct g • dicyclicWingSubgroup p 1 0 ≤
          TauCeti.quaternionRotations p := hg ▸ hle
      exact (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := ConjAct.toConjAct g)).mp
        (h1.trans_eq ((TauCeti.quaternionRotations_normal p).conjAct _).symm)
    exact ⟨hc, (ker_toDihedralHom p) ▸ ker_toDihedralHom_le_of_not_le_rotations hnotR⟩
  obtain ⟨hcK, hleK⟩ := hcard4 K hK; obtain ⟨_, hleK'⟩ := hcard4 K' hK'
  have hle_inf : dicpSub p (0, 1) ≤ K ⊓ K' := hc01 ▸ le_inf hleK hleK'
  have hlt_inf : K ⊓ K' < K := lt_of_le_of_ne inf_le_left fun heq ↦
    hne (Subgroup.eq_of_le_of_card_ge (heq.symm.le.trans inf_le_right)
      (ConjClass.card_eq_of_mkConjClass_eq (hK.trans hK'.symm)).ge)
  have hdvd4 : Nat.card ↥(K ⊓ K') ∣ 4 := hcK ▸ Subgroup.card_dvd_of_le inf_le_left
  have hc01_card : Nat.card (dicpSub p (0, 1)) = 2 := by simpa using card_dicpSub hp (0, 1)
  have hge2 : 2 ≤ Nat.card ↥(K ⊓ K') := hc01_card ▸ Subgroup.card_le_of_le hle_inf
  have hlt4 : Nat.card ↥(K ⊓ K') < 4 := hcK ▸ Subgroup.card_lt_of_lt hlt_inf
  have hc2 : Nat.card ↥(K ⊓ K') = 2 :=
    (by decide : ∀ m : Fin 5, m.1 ∣ 4 → 2 ≤ m.1 → m.1 < 4 → m.1 = 2)
      ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd4)⟩ hdvd4 hge2 hlt4
  exact (Subgroup.eq_of_le_of_card_ge hle_inf (by rw [hc01_card, hc2])).symm

private lemma dicp_lift_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (T : PosetTransferSystem (ConjClass (QuaternionGroup p))) :
    (∀ ⦃K K' H : Subgroup (QuaternionGroup p)⦄,
      T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H → mkConjClass K' = mkConjClass K →
        T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)) ↔
      QuaternionPrimeLiftProp
        (PosetTransferSystem.mapOrderIso (conjClassQuaternionPrimeOrderIso hp hp2) T) := by
  have hs (x : Fin 2 × Fin 3) :
      (conjClassQuaternionPrimeOrderIso hp hp2).symm x = mkConjClass (dicpSub p x) :=
    orderIsoOfSurjLe_symm_apply _ _ _ x
  simp only [quaternionPrimeLiftProp_iff, PosetTransferSystem.mapOrderIso_apply_rel, hs]
  refine ⟨fun hlift hrel ↦ ?_, fun hcond ↦ lift_of_nonnormal_cases hs
      fun {x y K K' H} hxy hnn hne _ _ hcK hcK' _ hrel ↦ ?_⟩
  · obtain ⟨gd, hgd⟩ := MulAction.mem_orbit_iff.mp (mem_orbit_dihedralSubgroup_of_odd hp.pos
      (one_dvd p) (by simpa using hp.odd_of_ne_two hp2) (1 : ZMod p) 0)
    induction gd using ConjAct.rec with | h gd =>
    obtain ⟨g, rfl⟩ := toDihedralHom_surjective p gd
    let K := dicyclicWingSubgroup p 1 0; let K' := dicyclicWingSubgroup p 1 1
    have hsmul : ConjAct.toConjAct g • K = K' := by
      dsimp [K, K']
      rw [dicyclicWingSubgroup_def, dicyclicWingSubgroup_def, ← hgd]; ext x
      simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
    have hcls : mkConjClass K' = mkConjClass K := by
      rw [← hsmul, ConjClass.mkConjClass_toConjAct_smul]
    have hne : K ≠ K' := fun heq ↦ by
      have hD := Subgroup.comap_injective (toDihedralHom_surjective p) heq
      have hsr := hD.symm ▸ DihedralGroup.sr_mem_dihedralSubgroup p 1 (1 : ZMod p)
      rw [DihedralGroup.mem_dihedralSubgroup_sr_iff hp.pos (one_dvd p), map_zero] at hsr
      have : Fact (1 < p / 1) := ⟨by rw [Nat.div_one]; exact hp.one_lt⟩
      simp at hsr
    have hinf := inf_eq_dicpSub_zero_one hp rfl hcls hne
    have hres := hlift hrel le_top le_top hcls
    change T.rel (mkConjClass (K ⊓ K')) (mkConjClass (dicpSub p (1, 2))) at hres
    rwa [hinf] at hres
  · match x with
    | (c, 0) | (c, 1) =>
      exact absurd (normal_of_le_quaternionRotations
        (by dsimp [dicpSub]; exact Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)))
        hnn
    | (1, 2) => exact absurd (by dsimp [dicpSub]; infer_instance) hnn
    | (0, 2) =>
      rcases y with ⟨yc, yb⟩
      fin_cases yc <;> fin_cases yb
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · rw [inf_eq_dicpSub_zero_one hp hcK hcK' hne]; exact hcond hrel

/-- Order isomorphism between `TransferSystem (QuaternionGroup p)` (`p` an odd prime) and the
`QuaternionPrimeLiftProp` subposet of `PosetTransferSystem (Fin 2 × Fin 3)`. -/
noncomputable def transferSystemQuaternionPrimeOrderIso {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    TransferSystem (QuaternionGroup p) ≃o
      {T : PosetTransferSystem (Fin 2 × Fin 3) // QuaternionPrimeLiftProp T} :=
  have : NeZero p := ⟨hp.ne_zero⟩
  (TransferSystem.liftOrderIso (isLossless_quaternionGroup hp.pos)).trans
    (subtypeOrderIso (PosetTransferSystem.mapOrderIso (conjClassQuaternionPrimeOrderIso hp hp2))
      (dicp_lift_iff hp hp2))

/-- For any odd prime `p`, `QuaternionGroup p` ($\mathrm{Dic}_p$) has `62` transfer systems. -/
theorem card_transferSystem_quaternionPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (TransferSystem (QuaternionGroup p)) = 62 :=
  (Nat.card_congr (transferSystemQuaternionPrimeOrderIso hp hp2).toEquiv).trans
    card_posetTransferSystem_quaternionPrimeLift

/-- For any odd prime `p`, the shortest Hasse path from `⊥` to `⊤` in
`TransferSystem (QuaternionGroup p)` ($\mathrm{Dic}_p$) has length `7`. -/
theorem shortestPathLength_quaternionPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shortestPathLength (QuaternionGroup p) = 7 := by
  rw [shortestPathLength_def,
    posetShortestPathLength_congr (transferSystemQuaternionPrimeOrderIso hp hp2),
    posetShortestPathLength_quaternionPrimeLift]

end QuaternionPrime

/-! ### 4. Frobenius Group $F_5$ (`59` Systems, Shortest Path `7` vs. `8`) -/

section FrobeniusF5

private def f5D5Subgroup : Subgroup (TauCeti.AffineGroup (ZMod 5)) :=
  (Subgroup.zpowers (-1 : (ZMod 5)ˣ)).comap SemidirectProduct.rightHom

private def f5Sub : Fin 2 × Fin 3 → Subgroup (TauCeti.AffineGroup (ZMod 5))
  | (0, 0) => ⊥ | (0, 1) => f5C2Subgroup | (0, 2) => TauCeti.affineLinearSubgroup (ZMod 5)
  | (1, 0) => TauCeti.affineTranslationSubgroup (ZMod 5) | (1, 1) => f5D5Subgroup | (1, 2) => ⊤

private lemma card_f5_eq : Nat.card (TauCeti.AffineGroup (ZMod 5)) = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [TauCeti.card_affineGroup (ZMod 5), Nat.card_zmod]

private lemma pow_eq_one_of_mem_card {G : Type*} [Group G] {H : Subgroup G} {x : G} {k : ℕ}
    (hx : x ∈ H) (hk : Nat.card H = k) : x ^ k = 1 := by
  obtain ⟨q, hq⟩ := orderOf_dvd_natCard (⟨x, hx⟩ : H)
  exact congrArg Subtype.val
    (by rw [← hk, hq, pow_mul, pow_orderOf_eq_one, one_pow] : (⟨x, hx⟩ : H) ^ k = 1)

private lemma conjAct_smul_zpowers_eq {G : Type*} [Group G] (g x : G) :
    ConjAct.toConjAct g • Subgroup.zpowers x = Subgroup.zpowers (g * x * g⁻¹) := by
  refine (?_ : _ = (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom).trans
    (MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom x)
  ext y; simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, ConjAct.toConjAct_smul_eq_mulAut_conj]

private lemma exists_inl_conj_inr_eq {u : (ZMod 5)ˣ} (hu : (1 - (u : ZMod 5)) ≠ 0)
    {z : TauCeti.AffineGroup (ZMod 5)} (hz : z.right = u) :
    ∃ b : ZMod 5, (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup (ZMod 5)) *
      SemidirectProduct.inr u * (SemidirectProduct.inl (Multiplicative.ofAdd b))⁻¹ = z := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨(1 - (u : ZMod 5))⁻¹ * z.left.toAdd, SemidirectProduct.ext ?_ ?_⟩
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, mul_one, one_mul, map_one, ← map_inv,
      TauCeti.affineAction_apply_toAdd, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    have hcalc : (1 - (u : ZMod 5))⁻¹ * z.left.toAdd +
        (u : ZMod 5) * -((1 - (u : ZMod 5))⁻¹ * z.left.toAdd) =
        (1 - (u : ZMod 5)) * (1 - (u : ZMod 5))⁻¹ * z.left.toAdd := by ring
    rw [hcalc, mul_inv_cancel₀ hu, one_mul]
  · simp [hz]

private lemma card_f5Sub (x : Fin 2 × Fin 3) : Nat.card (f5Sub x) = 2 ^ x.2.1 * 5 ^ x.1.1 := by
  have hZ_ord : orderOf (-1 : (ZMod 5)ˣ) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hU_card : Fintype.card (ZMod 5)ˣ = 4 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  match x with
  | (0, 0) => exact Subgroup.card_bot
  | (0, 1) =>
    change Nat.card f5C2Subgroup = 2; rw [f5C2Subgroup_def, Nat.card_zpowers]
    exact (orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective _).trans hZ_ord
  | (0, 2) =>
    change Nat.card (TauCeti.affineLinearSubgroup (ZMod 5)) = 4
    rw [TauCeti.card_affineLinearSubgroup (ZMod 5), Nat.card_zmod]
  | (1, 0) =>
    change Nat.card (TauCeti.affineTranslationSubgroup (ZMod 5)) = 5
    rw [TauCeti.card_affineTranslationSubgroup (ZMod 5), Nat.card_zmod]
  | (1, 1) =>
    change Nat.card f5D5Subgroup = 10
    let Z := Subgroup.zpowers (-1 : (ZMod 5)ˣ)
    have hmulZ := Z.card_mul_index
    rw [Nat.card_zpowers, hZ_ord, Nat.card_eq_fintype_card, hU_card] at hmulZ
    have hZidx : Z.index = 2 := by omega
    have hsurj : Function.Surjective
        (SemidirectProduct.rightHom : TauCeti.AffineGroup (ZMod 5) →* (ZMod 5)ˣ) :=
      fun u ↦ ⟨(SemidirectProduct.inr u : TauCeti.AffineGroup (ZMod 5)), rfl⟩
    have hmulD := f5D5Subgroup.card_mul_index
    have hidxD : f5D5Subgroup.index = 2 := by
      rw [f5D5Subgroup, Z.index_comap_of_surjective hsurj, hZidx]
    rw [card_f5_eq, hidxD] at hmulD; omega
  | (1, 2) => change Nat.card (⊤ : Subgroup _) = 20; rw [Subgroup.card_top, card_f5_eq]

private lemma f5Rep_surj :
    Function.Surjective (fun x : Fin 2 × Fin 3 ↦ mkConjClass (f5Sub x)) := fun c ↦ by
  obtain ⟨H, rfl⟩ := ConjClass.exists_rep c
  have hdvd : Nat.card H ∣ 20 := card_f5_eq ▸ H.card_subgroup_dvd_card
  have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 5 ∨
      Nat.card H = 10 ∨ Nat.card H = 20 :=
    (by decide : ∀ n : Fin 21, n.1 ∣ 20 →
      n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 4 ∨ n.1 = 5 ∨ n.1 = 10 ∨ n.1 = 20)
      ⟨Nat.card H, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)⟩ hdvd
  rcases hcases with h1 | h2 | h4 | h5 | h10 | h20
  · exact ⟨(0, 0), by dsimp [f5Sub]; rw [(Subgroup.eq_bot_iff_card H).mpr h1]⟩
  · have hHne : H ≠ ⊥ := fun hbot ↦ by rw [hbot, Subgroup.card_bot] at h2; omega
    obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHne
    have hx_ne : x ≠ 1 := fun h ↦ hx1 (Subtype.ext (by simpa using h))
    have hx_sq : x ^ 2 = 1 := pow_eq_one_of_mem_card hx h2
    have hH_eq : Subgroup.zpowers x = H := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr hx) (by rw [Nat.card_zpowers, orderOf_eq_prime hx_sq hx_ne, h2])
    have hxr_sq : x.right ^ 2 = 1 := by
      rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, hx_sq, map_one]
    have hxr : x.right = -1 := by
      rcases (by decide : ∀ u : (ZMod 5)ˣ, u ^ 2 = 1 → u = 1 ∨ u = -1) x.right hxr_sq with
        h1u | hnu
      · exfalso; apply hx_ne
        have hxT := (TauCeti.mem_affineTranslationSubgroup_iff x).mpr h1u
        have hx5 : x ^ 5 = 1 := pow_eq_one_of_mem_card hxT (card_f5Sub (1, 0))
        calc x = (x ^ 2) ^ 2 * x := by rw [hx_sq, one_pow, one_mul]
          _ = x ^ 5 := by group
          _ = 1 := hx5
      · exact hnu
    obtain ⟨b, hb⟩ := exists_inl_conj_inr_eq (by decide : (1 - ((-1 : (ZMod 5)ˣ) : ZMod 5)) ≠ 0) hxr
    have hsmul : ConjAct.toConjAct
        (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup (ZMod 5)) •
        f5C2Subgroup = H := by
      rw [f5C2Subgroup_def, conjAct_smul_zpowers_eq, hb, hH_eq]
    exact ⟨(0, 1), by dsimp [f5Sub]; rw [← hsmul, ConjClass.mkConjClass_toConjAct_smul]⟩
  · have hU4 : Fintype.card (ZMod 5)ˣ = 4 := by decide
    let u₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    have hu₂_ord : orderOf u₂ = 4 := by
      have hdvd4 : orderOf u₂ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
      have hcases4 : orderOf u₂ = 1 ∨ orderOf u₂ = 2 ∨ orderOf u₂ = 4 :=
        (by decide : ∀ m : Fin 5, m.1 ∣ 4 → m.1 = 1 ∨ m.1 = 2 ∨ m.1 = 4)
          ⟨orderOf u₂, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd4)⟩ hdvd4
      rcases hcases4 with h1 | h2 | h4
      · exact absurd (orderOf_eq_one_iff.mp h1) (by decide)
      · exact absurd (h2 ▸ pow_orderOf_eq_one u₂) (by decide)
      · exact h4
    let φ : H →* (ZMod 5)ˣ := SemidirectProduct.rightHom.comp H.subtype
    have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun ⟨z, hz⟩ hφ ↦ by
      have hzT := (TauCeti.mem_affineTranslationSubgroup_iff z).mpr hφ
      exact Subtype.ext ((by rw [pow_eq_one_of_mem_card hz h4, one_mul] : z = z ^ 4 * z).trans
        ((by group : z ^ 4 * z = z ^ 5).trans (pow_eq_one_of_mem_card hzT (card_f5Sub (1, 0)))))
    have hbij : Function.Bijective φ := by
      have : Fintype H := Fintype.ofFinite H
      exact (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hinj, by rw [← Nat.card_eq_fintype_card, h4, hU4]⟩
    obtain ⟨⟨y, hy⟩, hyu⟩ := hbij.2 u₂
    have hyr : y.right = u₂ := hyu
    have hy_ord : orderOf y = 4 := Nat.dvd_antisymm
      (Subgroup.orderOf_mk y hy ▸ h4 ▸ orderOf_dvd_natCard (⟨y, hy⟩ : H))
      (hu₂_ord ▸ hyr ▸ orderOf_map_dvd SemidirectProduct.rightHom y)
    have hH_eq : Subgroup.zpowers y = H := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr hy) (by rw [Nat.card_zpowers, hy_ord, h4])
    have hL_card : Nat.card (TauCeti.affineLinearSubgroup (ZMod 5)) = 4 := card_f5Sub (0, 2)
    have hL_eq : Subgroup.zpowers (SemidirectProduct.inr u₂ : TauCeti.AffineGroup (ZMod 5)) =
        TauCeti.affineLinearSubgroup (ZMod 5) := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr ((TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl))
      (by rw [Nat.card_zpowers, orderOf_injective SemidirectProduct.inr
        SemidirectProduct.inr_injective u₂, hu₂_ord, hL_card])
    obtain ⟨b, hb⟩ := exists_inl_conj_inr_eq (by decide : (1 - (u₂ : ZMod 5)) ≠ 0) hyr
    have hsmul : ConjAct.toConjAct
        (SemidirectProduct.inl (Multiplicative.ofAdd b) : TauCeti.AffineGroup (ZMod 5)) •
        TauCeti.affineLinearSubgroup (ZMod 5) = H := by
      rw [← hL_eq, conjAct_smul_zpowers_eq, hb, hH_eq]
    exact ⟨(0, 2), by dsimp [f5Sub]; rw [← hsmul, ConjClass.mkConjClass_toConjAct_smul]⟩
  · have hle : H ≤ TauCeti.affineTranslationSubgroup (ZMod 5) := fun x hx ↦
      (TauCeti.mem_affineTranslationSubgroup_iff x).mpr
        ((by decide : ∀ u : (ZMod 5)ˣ, u ^ 5 = 1 → u = 1) x.right
          (by rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, pow_eq_one_of_mem_card hx h5,
            map_one]))
    have hT_card : Nat.card (TauCeti.affineTranslationSubgroup (ZMod 5)) = 5 := card_f5Sub (1, 0)
    exact ⟨(1, 0), by
      dsimp [f5Sub]; rw [Subgroup.eq_of_le_of_card_ge hle (by rw [hT_card, h5])]⟩
  · have hle : H ≤ f5D5Subgroup := fun x hx ↦ by
      have hr10 : x.right ^ 10 = 1 := by
        rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, pow_eq_one_of_mem_card hx h10,
          map_one]
      rcases (by decide : ∀ u : (ZMod 5)ˣ, u ^ 10 = 1 → u = 1 ∨ u = -1) x.right hr10 with h1 | hn
      · exact Subgroup.mem_comap.mpr
          ⟨0, by simpa [SemidirectProduct.rightHom_eq_right] using h1.symm⟩
      · exact Subgroup.mem_comap.mpr
          ⟨1, by simpa [SemidirectProduct.rightHom_eq_right] using hn.symm⟩
    have hD_card : Nat.card f5D5Subgroup = 10 := card_f5Sub (1, 1)
    exact ⟨(1, 1), by
      dsimp [f5Sub]; rw [Subgroup.eq_of_le_of_card_ge hle (by rw [hD_card, h10])]⟩
  · exact ⟨(1, 2), by
      dsimp [f5Sub]; rw [Subgroup.eq_top_of_card_eq H (h20.trans card_f5_eq.symm)]⟩

private lemma f5Rep_le_iff (x y : Fin 2 × Fin 3) :
    mkConjClass (f5Sub x) ≤ mkConjClass (f5Sub y) ↔ x ≤ y := by
  refine ⟨fun hle ↦ ?_, fun ⟨ha, hb⟩ ↦ ConjClass.mkConjClass_le_iff.mpr ⟨1, ?_⟩⟩
  · obtain ⟨g, hg⟩ := ConjClass.mkConjClass_le_iff.mp hle
    have hdvd := Subgroup.card_dvd_of_le hg
    rw [← Nat.card_congr (Subgroup.equivSMul _ _).toEquiv, card_f5Sub, card_f5Sub] at hdvd
    exact grid_le_of_pow_mul_pow_dvd (by decide) (by decide) hdvd
  · simp only [map_one, one_smul]
    have hc2_d5 : f5C2Subgroup ≤ f5D5Subgroup :=
      f5C2Subgroup_def ▸ Subgroup.zpowers_le.mpr (Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _))
    have hc5_d5 : TauCeti.affineTranslationSubgroup (ZMod 5) ≤ f5D5Subgroup := fun z hz ↦
      Subgroup.mem_comap.mpr <| by
        rw [SemidirectProduct.rightHom_eq_right,
          (TauCeti.mem_affineTranslationSubgroup_iff z).mp hz]
        exact one_mem _
    rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
    fin_cases xa <;> fin_cases xb <;> fin_cases ya <;> fin_cases yb <;>
      first
      | exact bot_le
      | exact le_top
      | exact le_rfl
      | exact f5C2Subgroup_lt_affineLinearSubgroup.le
      | exact hc2_d5
      | exact hc5_d5
      | (exfalso; exact absurd ha (by decide))
      | (exfalso; exact absurd hb (by decide))

/-- Order isomorphism between `ConjClass (TauCeti.AffineGroup (ZMod 5))` and `Fin 2 × Fin 3`. -/
noncomputable def conjClassF5OrderIso :
    ConjClass (TauCeti.AffineGroup (ZMod 5)) ≃o Fin 2 × Fin 3 :=
  orderIsoOfSurjLe (fun x ↦ mkConjClass (f5Sub x)) f5Rep_surj f5Rep_le_iff

private lemma f5_c4_inf_eq_bot {K K' : Subgroup (TauCeti.AffineGroup (ZMod 5))}
    (hK : mkConjClass K = mkConjClass (TauCeti.affineLinearSubgroup (ZMod 5)))
    (hK' : mkConjClass K' = mkConjClass (TauCeti.affineLinearSubgroup (ZMod 5))) (hne : K ≠ K') :
    K ⊓ K' = ⊥ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let L := TauCeti.affineLinearSubgroup (ZMod 5)
  obtain ⟨g₁, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hK.symm
  obtain ⟨g₂, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hK'.symm
  have hnot : g₂⁻¹ * g₁ ∉ L := fun hmem ↦ hne <| by
    have hfix : ConjAct.toConjAct (g₂⁻¹ * g₁) • L = L :=
      Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hmem)
    rwa [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at hfix
  have hinf0 : (ConjAct.toConjAct (g₂⁻¹ * g₁) • L) ⊓ L = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; rintro x ⟨⟨y, hyL, rfl⟩, hxL⟩
    simp [(TauCeti.isTISubgroup_affineLinearSubgroup (ZMod 5)).eq_one hnot hyL hxL]
  have hsmul : ConjAct.toConjAct g₂ • ((ConjAct.toConjAct (g₂⁻¹ * g₁) • L) ⊓ L) =
      (ConjAct.toConjAct g₁ • L) ⊓ (ConjAct.toConjAct g₂ • L) := by
    rw [Subgroup.smul_inf, ← mul_smul, ← map_mul, mul_inv_cancel_left]
  rw [← hsmul, hinf0, Subgroup.smul_bot]

private lemma f5_lift_iff (T : PosetTransferSystem (ConjClass (TauCeti.AffineGroup (ZMod 5)))) :
    (∀ ⦃K K' H : Subgroup (TauCeti.AffineGroup (ZMod 5))⦄,
      T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H → mkConjClass K' = mkConjClass K →
        T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)) ↔
      F5LiftProp (PosetTransferSystem.mapOrderIso conjClassF5OrderIso T) := by
  have hs (x : Fin 2 × Fin 3) : conjClassF5OrderIso.symm x = mkConjClass (f5Sub x) :=
    orderIsoOfSurjLe_symm_apply _ _ _ x
  simp only [f5LiftProp_iff, PosetTransferSystem.mapOrderIso_apply_rel, hs, f5Sub]
  refine ⟨fun hlift ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ lift_of_nonnormal_cases hs
      fun {x y K K' H} hxy hnn hne hKH hK'H hcK hcK' hcH hrel ↦ ?_⟩
  · let g₁ : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inl (Multiplicative.ofAdd 1)
    have hg₁_D5 : g₁ ∈ f5D5Subgroup := Subgroup.mem_comap.mpr (by simp [g₁])
    have hg₁_not_L : g₁ ∉ TauCeti.affineLinearSubgroup (ZMod 5) := by
      rw [TauCeti.mem_affineLinearSubgroup_iff]; decide
    have hc2_D5 : f5C2Subgroup ≤ f5D5Subgroup :=
      f5C2Subgroup_def ▸ Subgroup.zpowers_le.mpr (Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _))
    have hc2'_D5 : ConjAct.toConjAct g₁ • f5C2Subgroup ≤ f5D5Subgroup :=
      (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg₁_D5)) ▸
        Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hc2_D5
    have hL_ne : TauCeti.affineLinearSubgroup (ZMod 5) ≠
        ConjAct.toConjAct g₁ • TauCeti.affineLinearSubgroup (ZMod 5) := fun heq ↦ hg₁_not_L <| by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      let x₀ : TauCeti.AffineGroup (ZMod 5) := SemidirectProduct.inr (-1 : (ZMod 5)ˣ)
      have hx₀ : x₀ ∈ TauCeti.affineLinearSubgroup (ZMod 5) :=
        (TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl
      have hx1 := (TauCeti.isTISubgroup_affineLinearSubgroup (ZMod 5)).eq_one hg₁_not_L hx₀
        (heq.symm ▸ ⟨x₀, hx₀, rfl⟩)
      have hval : (-1 : ZMod 5) = 1 := by
        simpa [x₀] using congrArg Units.val (congrArg SemidirectProduct.right hx1)
      exact False.elim (by simpa [ZMod.val_one] using congrArg ZMod.val hval)
    have hinf_L := f5_c4_inf_eq_bot rfl (ConjClass.mkConjClass_toConjAct_smul g₁ _) hL_ne
    have hinf_c2 : f5C2Subgroup ⊓ (ConjAct.toConjAct g₁ • f5C2Subgroup) = ⊥ :=
      le_bot_iff.mp ((inf_le_inf f5C2Subgroup_lt_affineLinearSubgroup.le
        (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
          f5C2Subgroup_lt_affineLinearSubgroup.le)).trans hinf_L.le)
    have hcls_c2 := ConjClass.mkConjClass_toConjAct_smul g₁ f5C2Subgroup
    have hcls_L := ConjClass.mkConjClass_toConjAct_smul g₁ (TauCeti.affineLinearSubgroup (ZMod 5))
    exact ⟨fun hr ↦ hinf_c2 ▸ hlift hr hc2_D5 hc2'_D5 hcls_c2,
      fun hr ↦ hinf_c2 ▸ hlift hr le_top le_top hcls_c2,
      fun hr ↦ hinf_L ▸ hlift hr le_top le_top hcls_L⟩
  · match x with
    | (0, 0) | (1, 0) | (1, 2) => exact absurd (by dsimp [f5Sub]; infer_instance) hnn
    | (1, 1) =>
      have hN : f5D5Subgroup.Normal :=
        Subgroup.Normal.comap (inferInstance : (Subgroup.zpowers (-1 : (ZMod 5)ˣ)).Normal)
          SemidirectProduct.rightHom
      exact absurd hN hnn
    | (0, 1) =>
      have hinf_bot : K ⊓ K' = ⊥ := by
        have hc2 : Nat.card K = 2 := by
          simpa using (ConjClass.card_eq_of_mkConjClass_eq hcK).trans (card_f5Sub (0, 1))
        have hc2' : Nat.card K' = 2 := by
          simpa using (ConjClass.card_eq_of_mkConjClass_eq hcK').trans (card_f5Sub (0, 1))
        rcases Nat.prime_two.eq_one_or_self_of_dvd _
            (hc2 ▸ Subgroup.card_dvd_of_le (inf_le_left : K ⊓ K' ≤ K)) with h1_c | h2_c
        · exact (Subgroup.eq_bot_iff_card _).mpr h1_c
        · have heq := Subgroup.eq_of_le_of_card_ge (inf_le_left : K ⊓ K' ≤ K) (by rw [h2_c, hc2])
          exact absurd (Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_right : K ≤ K')
            (by rw [hc2, hc2'])) hne
      rcases y with ⟨ya, yb⟩
      fin_cases ya <;> fin_cases yb
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · obtain ⟨h, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hcH.symm
        obtain ⟨g₁, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hcK.symm
        obtain ⟨g₂, rfl⟩ := ConjClass.mkConjClass_eq_iff.mp hcK'.symm
        obtain ⟨_, -, huniq⟩ := f5_existsUnique_conj_f5C2Subgroup_le h
        exact absurd ((huniq _ ⟨MulAction.mem_orbit _ _, hKH⟩).trans
          (huniq _ ⟨MulAction.mem_orbit _ _, hK'H⟩).symm) hne
      · exact not_lt_prod hxy (by decide)
      · rw [hinf_bot]; exact h1 hrel
      · rw [hinf_bot]; exact h2 hrel
    | (0, 2) =>
      rcases y with ⟨ya, yb⟩
      fin_cases ya <;> fin_cases yb
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · exact not_lt_prod hxy (by decide)
      · rw [f5_c4_inf_eq_bot hcK hcK' hne]; exact h3 hrel

/-- Order isomorphism between `TransferSystem (TauCeti.AffineGroup (ZMod 5))` and the `F5LiftProp`
subposet of `PosetTransferSystem (Fin 2 × Fin 3)`. -/
noncomputable def transferSystemF5OrderIso :
    TransferSystem (TauCeti.AffineGroup (ZMod 5)) ≃o
      {T : PosetTransferSystem (Fin 2 × Fin 3) // F5LiftProp T} :=
  (TransferSystem.liftOrderIso isLossless_f5).trans
    (subtypeOrderIso (PosetTransferSystem.mapOrderIso conjClassF5OrderIso) f5_lift_iff)

/-- The Frobenius group `TauCeti.AffineGroup (ZMod 5)` ($F_5$) has `59` transfer systems. -/
theorem card_transferSystem_f5 :
    Nat.card (TransferSystem (TauCeti.AffineGroup (ZMod 5))) = 59 :=
  (Nat.card_congr transferSystemF5OrderIso.toEquiv).trans card_posetTransferSystem_f5Lift

/-- There exists an explicit Hasse path of length `7` from `⊥` to `⊤` in
`TransferSystem (TauCeti.AffineGroup (ZMod 5))`. -/
theorem exists_isHassePath_seven_f5 :
    ∃ f : Fin (7 + 1) → TransferSystem (TauCeti.AffineGroup (ZMod 5)), IsHassePath ⊥ ⊤ f := by
  obtain ⟨g, hg⟩ := exists_isHassePath_seven_f5Lift
  refine ⟨transferSystemF5OrderIso.symm ∘ g, ?_⟩
  have hcomp := (isHassePath_comp_orderIso transferSystemF5OrderIso.symm).mpr hg
  rwa [OrderIso.map_bot, OrderIso.map_top] at hcomp

/-- The shortest Hasse path from `⊥` to `⊤` in `TransferSystem (TauCeti.AffineGroup (ZMod 5))`
($F_5$) has length `7`. -/
theorem shortestPathLength_f5 : shortestPathLength (TauCeti.AffineGroup (ZMod 5)) = 7 := by
  rw [shortestPathLength_def, posetShortestPathLength_congr transferSystemF5OrderIso,
    posetShortestPathLength_f5Lift]

/-- The shortest Hasse-path length in `TransferSystem (TauCeti.AffineGroup (ZMod 5))` ($F_5$) is
not equal to `8`. -/
theorem shortestPathLength_f5_ne_eight :
    shortestPathLength (TauCeti.AffineGroup (ZMod 5)) ≠ 8 := by
  rw [shortestPathLength_f5]; decide

end FrobeniusF5

end Papers.arxiv_2511_13439
