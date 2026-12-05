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

public import PaperLib.RingTheory.NonUnitalSubring.CoveringReduction
public import Papers.arxiv_2508_05455.CoveringThree

import PaperLib.GroupTheory.PGroup.CoveringNumber
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Coverable Rings of Prime-Square Order and Tables 1 and 2

This module establishes the small-order classification results and Tables 1 and 2 of Section 3 in
Malcolm Hoong Wai Chen, *Rings as unions of proper ideals* (`arXiv:2508.05455v2`), under standard
Lean axioms:

1. **Order `4` classification (`Table 1`, left)**: every subring-coverable associative non-unital
   ring of order `4` is isomorphic to `RingR1 2`, `RingR2 2`, `RingR3 2`, or `ZMod 2 × ZMod 2`
   (matching `subringX`, `subringY`, `subringZ`, and `subringV`).
2. **Odd prime-square classification and order `9` (`Table 1`, right)**: for every odd prime `p`
   (`p ≠ 2`), every subring-coverable associative non-unital ring of order $p^2$ is isomorphic to
   `RingR1 p`, `RingR2 p`, or `RingR3 p`. In particular at `p = 3` (order `9`), the only coverable
   rings are `RingR1 3`, `RingR2 3`, and `RingR3 3`, while `ZMod 3 × ZMod 3` has
   `NonUnitalSubring.coveringNumber = ⊤`.
3. **Exact invariant tables (`Table 1` & `Table 2`)**: exact covering-number tuples
   `(σ, η_ℓ, η_r, η)` for all seven entries of Table 1 (`n = 4, 9`) and concrete order-`8`
   associative non-unital rings realizing all five rows of Table 2.

## Main declarations

- `Papers.«arxiv-2508.05455».ringEquiv_order4_of_isCoverable`
- `Papers.«arxiv-2508.05455».ringEquiv_odd_prime_sq_of_isCoverable`
- `Papers.«arxiv-2508.05455».ringEquiv_order9_of_isCoverable`
- `Papers.«arxiv-2508.05455».table1_order4_profiles`
- `Papers.«arxiv-2508.05455».table1_order9_profiles`
- `Papers.«arxiv-2508.05455».coveringNumber_zmod3_prod_zmod3`
- `Papers.«arxiv-2508.05455».table2_order8_profiles`

## Source correspondence

- `rings-unions-of-ideals-v2.tex` (`arXiv:2508.05455v2`):
  - Section 3, Table 1 (`\label{tb1}`, lines 160–189): `ringEquiv_order4_of_isCoverable`,
    `ringEquiv_odd_prime_sq_of_isCoverable`, `ringEquiv_order9_of_isCoverable`,
    `table1_order4_profiles`, `table1_order9_profiles`, `coveringNumber_zmod3_prod_zmod3`.
  - Section 3, Table 2 (`\label{tb2}`, lines 190–206): `table2_order8_profiles`.
-/

public section

namespace Papers.arxiv_2508_05455

private lemma addEquiv_zmod_prod_of_card_sq {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card R = p ^ 2) (hcov : AddSubgroup.IsCoverable R) :
    Nonempty (R ≃+ ZMod p × ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, ⟨eK⟩⟩ :=
    ((AddSubgroup.isCoverable_tfae_of_card_eq_prime_pow hp hcard).out 1 4).mp hcov
  have hcard_q : Nat.card (R ⧸ K) = p ^ 2 := by
    rw [Nat.card_congr eK.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have hmul : Nat.card K * Nat.card (R ⧸ K) = p ^ 2 := by
    rw [← K.index_eq_card, AddSubgroup.card_mul_index, hcard]
  rw [hcard_q] at hmul
  have hcardK : Nat.card K = 1 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (hmul.trans (one_mul _).symm)
  have hKbot : K = ⊥ := AddSubgroup.card_eq_one.mp hcardK
  let f : R →+ R ⧸ K := QuotientAddGroup.mk' K
  have hfinj : Function.Injective f := by
    rw [← AddMonoidHom.ker_eq_bot_iff, QuotientAddGroup.ker_mk', hKbot]
  exact ⟨(AddEquiv.ofBijective f ⟨hfinj, QuotientAddGroup.mk'_surjective K⟩).trans eK⟩

private lemma isMulClosed_orderPSquareSubgroup_of_isCoverable {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) {a b : R} (hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤)
    (hiso : Nonempty (R ≃+ ZMod p × ZMod p)) (hcov : NonUnitalSubring.IsCoverable R)
    (i : Fin (p + 1)) {x y : R}
    (hx : x ∈ orderPSquareSubgroup p a b i) (hy : y ∈ orderPSquareSubgroup p a b i) :
    x * y ∈ orderPSquareSubgroup p a b i := by
  rw [NonUnitalSubring.isCoverable_iff] at hcov
  obtain ⟨n, S, hproper, hScov⟩ := hcov
  have hneb : orderPSquareSubgroup p a b i ≠ ⊥ := orderPSquareSubgroup_ne_bot hp hgen hiso i
  have ⟨g, hgi, hg0⟩ : ∃ g ∈ orderPSquareSubgroup p a b i, g ≠ 0 := by
    by_contra! hall
    exact hneb (eq_bot_iff.mpr fun z hz ↦ AddSubgroup.mem_bot.mpr (hall z hz))
  obtain ⟨j, hgj⟩ := Set.mem_iUnion.mp (hScov.symm ▸ Set.mem_univ g)
  have hSj_bot : (S j).toAddSubgroup ≠ ⊥ := fun hb ↦ hg0 (AddSubgroup.mem_bot.mp (hb ▸ hgj))
  have hSj_top : (S j).toAddSubgroup ≠ ⊤ :=
    fun ht ↦ hproper j (NonUnitalSubring.toAddSubgroup_injective ht)
  obtain ⟨k, hk⟩ := eq_orderPSquareSubgroup_of_ne_bot_of_ne_top hp hgen hiso hSj_bot hSj_top
  have hik : i = k := by
    by_contra hne
    have hinf := orderPSquareSubgroup_inf_eq_bot hp hgen hiso hne
    have hg_inf : g ∈ orderPSquareSubgroup p a b i ⊓ orderPSquareSubgroup p a b k :=
      ⟨hgi, hk ▸ hgj⟩
    rw [hinf, AddSubgroup.mem_bot] at hg_inf
    exact hg0 hg_inf
  have heq : orderPSquareSubgroup p a b i = (S j).toAddSubgroup := hik ▸ hk.symm
  rw [heq] at hx hy ⊢
  exact (S j).mul_mem hx hy

private lemma zmod_val_nsmul_apply {p : ℕ} [NeZero p] {R : Type*} [AddCommGroup R]
    (e : R ≃+ ZMod p × ZMod p) (c : ZMod p) (r : R) :
    e (c.val • r) = (c * (e r).1, c * (e r).2) := by
  rw [map_nsmul, Prod.smul_mk, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]

private lemma zmod_mul_formula_of_addEquiv {p : ℕ} [NeZero p] {R : Type*} [NonUnitalRing R]
    (e : R ≃+ ZMod p × ZMod p) (u v : R) :
    e (u * v) =
      (((e u).1 * (e v).1 * (e (e.symm (1, 0) * e.symm (1, 0))).1 +
        (e u).1 * (e v).2 * (e (e.symm (1, 0) * e.symm (0, 1))).1 +
        (e u).2 * (e v).1 * (e (e.symm (0, 1) * e.symm (1, 0))).1 +
        (e u).2 * (e v).2 * (e (e.symm (0, 1) * e.symm (0, 1))).1),
       ((e u).1 * (e v).1 * (e (e.symm (1, 0) * e.symm (1, 0))).2 +
        (e u).1 * (e v).2 * (e (e.symm (1, 0) * e.symm (0, 1))).2 +
        (e u).2 * (e v).1 * (e (e.symm (0, 1) * e.symm (1, 0))).2 +
        (e u).2 * (e v).2 * (e (e.symm (0, 1) * e.symm (0, 1))).2)) := by
  set a := e.symm (1, 0); set b := e.symm (0, 1)
  have hu : u = (e u).1.val • a + (e u).2.val • b := by
    apply e.injective
    rw [map_add, zmod_val_nsmul_apply, zmod_val_nsmul_apply]
    simp [a, b]
  have hv : v = (e v).1.val • a + (e v).2.val • b := by
    apply e.injective
    rw [map_add, zmod_val_nsmul_apply, zmod_val_nsmul_apply]
    simp [a, b]
  conv_lhs => rw [hu, hv]
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [map_add, map_add, map_add]
  simp only [zmod_val_nsmul_apply]
  ext <;> simp <;> ring

private lemma line_closure_equations_of_order_sq {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (e : R ≃+ ZMod p × ZMod p) (hcov : NonUnitalSubring.IsCoverable R) :
    let a := e.symm (1, 0)
    let b := e.symm (0, 1)
    (e (a * a)).2 = 0 ∧ (e (b * b)).1 = 0 ∧
      ∀ k : ZMod p, k ≠ 0 →
        (e (a * b)).2 + (e (b * a)).2 + k * (e (b * b)).2 =
          (e (a * a)).1 + k * ((e (a * b)).1 + (e (b * a)).1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  intro a b
  have hgen : AddSubgroup.closure ({a, b} : Set R) = ⊤ := by
    rw [eq_top_iff]; intro r _
    have hr : r = (e r).1.val • a + (e r).2.val • b := by
      apply e.injective; rw [map_add, zmod_val_nsmul_apply, zmod_val_nsmul_apply]; simp [a, b]
    rw [hr]
    exact AddSubgroup.add_mem _
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  have hclosed := isMulClosed_orderPSquareSubgroup_of_isCoverable hp hgen ⟨e⟩ hcov
  have ha0 : a ∈ orderPSquareSubgroup p a b 0 := by
    rw [orderPSquareSubgroup_zero]; exact AddSubgroup.mem_zmultiples a
  have haa : a * a ∈ orderPSquareSubgroup p a b 0 := hclosed 0 ha0 ha0
  rw [orderPSquareSubgroup_zero, AddSubgroup.mem_zmultiples_iff] at haa
  obtain ⟨m, hm⟩ := haa
  have haay : (e (a * a)).2 = 0 := by
    have h1 := congrArg (fun r ↦ (e r).2) hm
    simp [map_zsmul, a] at h1
    exact h1.symm
  have hb_last : b ∈ orderPSquareSubgroup p a b (Fin.last p) := by
    rw [orderPSquareSubgroup_last]; exact AddSubgroup.mem_zmultiples b
  have hbb : b * b ∈ orderPSquareSubgroup p a b (Fin.last p) := hclosed (Fin.last p) hb_last hb_last
  rw [orderPSquareSubgroup_last, AddSubgroup.mem_zmultiples_iff] at hbb
  obtain ⟨m', hm'⟩ := hbb
  have hbbx : (e (b * b)).1 = 0 := by
    have h1 := congrArg (fun r ↦ (e r).1) hm'
    simp [map_zsmul, b] at h1
    exact h1.symm
  refine ⟨haay, hbbx, fun k hk0 ↦ ?_⟩
  let j : Fin p := ⟨k.val, ZMod.val_lt k⟩
  have hajb : a + j.1 • b ∈ orderPSquareSubgroup p a b j.castSucc := by
    rw [orderPSquareSubgroup_castSucc]; exact AddSubgroup.mem_zmultiples _
  have hmul := hclosed j.castSucc hajb hajb
  rw [orderPSquareSubgroup_castSucc, AddSubgroup.mem_zmultiples_iff] at hmul
  obtain ⟨c, hc⟩ := hmul
  have he_lhs : e (a + j.1 • b) = (1, k) := by ext <;> simp [a, b, j]
  have he_c : e (c • (a + j.1 • b)) = ((c : ZMod p), (c : ZMod p) * k) := by
    rw [map_zsmul, zsmul_eq_mul]; ext <;> simp [he_lhs]
  have he_sq := zmod_mul_formula_of_addEquiv e (a + j.1 • b) (a + j.1 • b)
  rw [he_lhs] at he_sq
  have h12 := congrArg e hc
  rw [he_c, he_sq] at h12
  obtain ⟨hx_eq, hy_eq⟩ := Prod.ext_iff.mp h12
  dsimp only [a, b] at haay hbbx ⊢
  simp only [one_mul, mul_one, haay, hbbx, mul_zero, zero_add, add_zero] at hx_eq hy_eq
  have hdiff : k * ((e (e.symm (1, 0) * e.symm (0, 1))).2 +
      (e (e.symm (0, 1) * e.symm (1, 0))).2 + k * (e (e.symm (0, 1) * e.symm (0, 1))).2) =
      k * ((e (e.symm (1, 0) * e.symm (1, 0))).1 + k * ((e (e.symm (1, 0) * e.symm (0, 1))).1 +
        (e (e.symm (0, 1) * e.symm (1, 0))).1)) := by
    linear_combination (norm := ring) -hy_eq + k * hx_eq
  exact mul_left_cancel₀ hk0 hdiff

private lemma zmod_mul_eval {p : ℕ} [NeZero p] {R : Type*} [NonUnitalRing R]
    (e : R ≃+ ZMod p × ZMod p)
    (haay : (e (e.symm (1, 0) * e.symm (1, 0))).2 = 0)
    (hbbx : (e (e.symm (0, 1) * e.symm (0, 1))).1 = 0)
    {x y : R} {x₁ x₂ y₁ y₂ : ZMod p} (hx : e x = (x₁, x₂)) (hy : e y = (y₁, y₂)) :
    e (x * y) =
      (x₁ * y₁ * (e (e.symm (1, 0) * e.symm (1, 0))).1 +
        x₁ * y₂ * (e (e.symm (1, 0) * e.symm (0, 1))).1 +
        x₂ * y₁ * (e (e.symm (0, 1) * e.symm (1, 0))).1,
       x₁ * y₂ * (e (e.symm (1, 0) * e.symm (0, 1))).2 +
        x₂ * y₁ * (e (e.symm (0, 1) * e.symm (1, 0))).2 +
        x₂ * y₂ * (e (e.symm (0, 1) * e.symm (0, 1))).2) := by
  rw [zmod_mul_formula_of_addEquiv e x y, hx, hy, haay, hbbx]
  ext <;> dsimp <;> ring

private lemma assoc_constraints_of_order_sq {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (e : R ≃+ ZMod p × ZMod p)
    (haay : (e (e.symm (1, 0) * e.symm (1, 0))).2 = 0)
    (hbbx : (e (e.symm (0, 1) * e.symm (0, 1))).1 = 0) :
    let a := e.symm (1, 0); let b := e.symm (0, 1)
    let u := (e (a * a)).1; let v := (e (b * b)).2
    let abx := (e (a * b)).1; let aby := (e (a * b)).2
    let bax := (e (b * a)).1; let bay := (e (b * a)).2
    abx * aby = 0 ∧ aby * (u - aby) = 0 ∧
      bax * bay = 0 ∧ bay * (u - bay) = 0 ∧
      abx * (v - abx) = 0 ∧ bax * (v - bax) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro a b u v abx aby bax bay
  have ha_e : e a = (1, 0) := e.apply_symm_apply _
  have hb_e : e b = (0, 1) := e.apply_symm_apply _
  have haa_v : e (a * a) = (u, 0) := Prod.ext rfl haay
  have hbb_v : e (b * b) = (0, v) := Prod.ext hbbx rfl
  have hab_v : e (a * b) = (abx, aby) := rfl
  have hba_v : e (b * a) = (bax, bay) := rfl
  have haab := (zmod_mul_eval e haay hbbx haa_v hb_e).symm.trans
    ((congrArg e (mul_assoc a a b)).trans (zmod_mul_eval e haay hbbx ha_e hab_v))
  have hbaa := (zmod_mul_eval e haay hbbx hba_v ha_e).symm.trans
    ((congrArg e (mul_assoc b a a)).trans (zmod_mul_eval e haay hbbx hb_e haa_v))
  have habb := (zmod_mul_eval e haay hbbx hab_v hb_e).symm.trans
    ((congrArg e (mul_assoc a b b)).trans (zmod_mul_eval e haay hbbx ha_e hbb_v))
  have hbba := (zmod_mul_eval e haay hbbx hbb_v ha_e).symm.trans
    ((congrArg e (mul_assoc b b a)).trans (zmod_mul_eval e haay hbbx hb_e hba_v))
  dsimp only [u, v, abx, aby, bax, bay, a, b]
  simp only [mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] at haab hbaa habb hbba
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp haab
  obtain ⟨h3, h4⟩ := Prod.ext_iff.mp hbaa
  obtain ⟨h5, _⟩ := Prod.ext_iff.mp habb
  obtain ⟨h6, _⟩ := Prod.ext_iff.mp hbba
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination -h4
  · linear_combination -h5
  · linear_combination h6

private def ringEquiv_zeroMul_of_table {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (e : R ≃+ ZMod p × ZMod p)
    (haa : e (e.symm (1, 0) * e.symm (1, 0)) = (0, 0))
    (hbb : e (e.symm (0, 1) * e.symm (0, 1)) = (0, 0))
    (hab : e (e.symm (1, 0) * e.symm (0, 1)) = (0, 0))
    (hba : e (e.symm (0, 1) * e.symm (1, 0)) = (0, 0)) :
    R ≃+* RingR1 p :=
  have : NeZero p := ⟨hp.ne_zero⟩
  { e.trans (ringR1AddEquiv p).symm with
    map_mul' := fun x y ↦ by
      have hmul := zmod_mul_formula_of_addEquiv e x y
      rw [haa, hbb, hab, hba] at hmul
      simp only [mul_zero, add_zero] at hmul
      ext <;> simp [hmul] }

private def ringEquiv_leftLinear_of_table {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (e : R ≃+ ZMod p × ZMod p) {u v : ZMod p} (huv : u ≠ 0 ∨ v ≠ 0)
    (haa : e (e.symm (1, 0) * e.symm (1, 0)) = (u, 0))
    (hbb : e (e.symm (0, 1) * e.symm (0, 1)) = (0, v))
    (hab : e (e.symm (1, 0) * e.symm (0, 1)) = (0, u))
    (hba : e (e.symm (0, 1) * e.symm (1, 0)) = (v, 0)) :
    R ≃+* RingR2 p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hmul : ∀ x y : R, e (x * y) = ((u * (e x).1 + v * (e x).2) * (e y).1,
      (u * (e x).1 + v * (e x).2) * (e y).2) := fun x y ↦ by
    have hz := zmod_mul_formula_of_addEquiv e x y
    rw [haa, hbb, hab, hba] at hz
    rw [hz]; ext <;> dsimp <;> ring
  by_cases hu : u ≠ 0
  · refine
      { toFun := fun r ↦ ⟨u * (e r).1 - (1 - v) * (e r).2, (e r).2⟩
        invFun := fun w ↦ e.symm (u⁻¹ * (w.x + (1 - v) * w.y), w.y)
        left_inv := fun r ↦ by
          apply e.injective; rw [e.apply_symm_apply]; ext <;> simp [field]
        right_inv := fun w ↦ by
          ext <;> simp [e.apply_symm_apply, field]
        map_mul' := fun x y ↦ by
          ext <;> simp only [hmul, RingR2.mul_x, RingR2.mul_y] <;> ring
        map_add' := fun x y ↦ by
          ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add, RingR2.add_x, RingR2.add_y];
            ring }
  · have hv : v ≠ 0 := huv.resolve_left hu
    have hu0 : u = 0 := not_ne_iff.mp hu
    refine
      { toFun := fun r ↦ ⟨v * (e r).2 - (e r).1, (e r).1⟩
        invFun := fun w ↦ e.symm (w.y, v⁻¹ * (w.x + w.y))
        left_inv := fun r ↦ by
          apply e.injective; rw [e.apply_symm_apply]; ext <;> simp [field]
        right_inv := fun w ↦ by
          ext <;> simp [e.apply_symm_apply, field]
        map_mul' := fun x y ↦ by
          ext <;> simp only [hmul, hu0, zero_mul, zero_add, RingR2.mul_x, RingR2.mul_y] <;> ring
        map_add' := fun x y ↦ by
          ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add, RingR2.add_x, RingR2.add_y];
            ring }

private def ringEquiv_rightLinear_of_table {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (e : R ≃+ ZMod p × ZMod p) {u v : ZMod p} (huv : u ≠ 0 ∨ v ≠ 0)
    (haa : e (e.symm (1, 0) * e.symm (1, 0)) = (u, 0))
    (hbb : e (e.symm (0, 1) * e.symm (0, 1)) = (0, v))
    (hab : e (e.symm (1, 0) * e.symm (0, 1)) = (v, 0))
    (hba : e (e.symm (0, 1) * e.symm (1, 0)) = (0, u)) :
    R ≃+* RingR3 p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hmul : ∀ x y : R, e (x * y) = ((e x).1 * (u * (e y).1 + v * (e y).2),
      (e x).2 * (u * (e y).1 + v * (e y).2)) := fun x y ↦ by
    have hz := zmod_mul_formula_of_addEquiv e x y
    rw [haa, hbb, hab, hba] at hz
    rw [hz]; ext <;> dsimp <;> ring
  by_cases hu : u ≠ 0
  · refine
      { toFun := fun r ↦ ⟨u * (e r).1 - (1 - v) * (e r).2, (e r).2⟩
        invFun := fun w ↦ e.symm (u⁻¹ * (w.x + (1 - v) * w.y), w.y)
        left_inv := fun r ↦ by
          apply e.injective; rw [e.apply_symm_apply]; ext <;> simp [field]
        right_inv := fun w ↦ by
          ext <;> simp [e.apply_symm_apply, field]
        map_mul' := fun x y ↦ by
          ext <;> simp only [hmul, RingR3.mul_x, RingR3.mul_y] <;> ring
        map_add' := fun x y ↦ by
          ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add, RingR3.add_x, RingR3.add_y];
            ring }
  · have hv : v ≠ 0 := huv.resolve_left hu
    have hu0 : u = 0 := not_ne_iff.mp hu
    refine
      { toFun := fun r ↦ ⟨v * (e r).2 - (e r).1, (e r).1⟩
        invFun := fun w ↦ e.symm (w.y, v⁻¹ * (w.x + w.y))
        left_inv := fun r ↦ by
          apply e.injective; rw [e.apply_symm_apply]; ext <;> simp [field]
        right_inv := fun w ↦ by
          ext <;> simp [e.apply_symm_apply, field]
        map_mul' := fun x y ↦ by
          ext <;> simp only [hmul, hu0, zero_mul, zero_add, RingR3.mul_x, RingR3.mul_y] <;> ring
        map_add' := fun x y ↦ by
          ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add, RingR3.add_x, RingR3.add_y];
            ring }

private lemma zmod2_dichotomy : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

/-- Complete classification of subring-coverable associative rings of order `4` (Table 1):
every subring-coverable associative non-unital ring of cardinality `4` is isomorphic to
`RingR1 2`, `RingR2 2`, `RingR3 2`, or `ZMod 2 × ZMod 2`. -/
theorem ringEquiv_order4_of_isCoverable {R : Type*} [NonUnitalRing R]
    (hcard : Nat.card R = 4) (hcov : NonUnitalSubring.IsCoverable R) :
    Nonempty (R ≃+* RingR1 2) ∨ Nonempty (R ≃+* RingR2 2) ∨
      Nonempty (R ≃+* RingR3 2) ∨ Nonempty (R ≃+* ZMod 2 × ZMod 2) := by
  have hadd : AddSubgroup.IsCoverable R :=
    AddSubgroup.coveringNumber_ne_top_iff.mp fun htop ↦
      NonUnitalSubring.coveringNumber_ne_top_iff.mpr hcov
        (top_unique (htop ▸ NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber R))
  obtain ⟨e⟩ := addEquiv_zmod_prod_of_card_sq Nat.prime_two (by simpa using hcard) hadd
  obtain ⟨haay, hbbx, hline⟩ := line_closure_equations_of_order_sq Nat.prime_two e hcov
  have h1 := hline 1 one_ne_zero
  simp only [one_mul] at h1
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := assoc_constraints_of_order_sq Nat.prime_two e haay hbbx
  set a := e.symm (1, 0); set b := e.symm (0, 1)
  set u := (e (a * a)).1; set v := (e (b * b)).2
  set abx := (e (a * b)).1; set aby := (e (a * b)).2
  set bax := (e (b * a)).1; set bay := (e (b * a)).2
  rcases zmod2_dichotomy u with hu0 | hu1 <;> rcases zmod2_dichotomy v with hv0 | hv1
  · have haby0 : aby = 0 := by rcases mul_eq_zero.mp hc2 with h | h <;> simp_all
    have hbay0 : bay = 0 := by rcases mul_eq_zero.mp hc4 with h | h <;> simp_all
    have habx0 : abx = 0 := by rcases mul_eq_zero.mp hc5 with h | h <;> simp_all
    have hbax0 : bax = 0 := by rcases mul_eq_zero.mp hc6 with h | h <;> simp_all
    left
    exact ⟨ringEquiv_zeroMul_of_table Nat.prime_two e (Prod.ext hu0 haay) (Prod.ext hbbx hv0)
      (Prod.ext habx0 haby0) (Prod.ext hbax0 hbay0)⟩
  · have haby0 : aby = 0 := by rcases mul_eq_zero.mp hc2 with h | h <;> simp_all
    have hbay0 : bay = 0 := by rcases mul_eq_zero.mp hc4 with h | h <;> simp_all
    rw [hu0, hv1, haby0, hbay0, zero_add, zero_add] at h1
    rcases zmod2_dichotomy abx with habx0 | habx1 <;>
      rcases zmod2_dichotomy bax with hbax0 | hbax1
    · exfalso; simp [habx0, hbax0] at h1
    · right; left
      exact ⟨ringEquiv_leftLinear_of_table (u := 0) (v := 1) Nat.prime_two e (Or.inr one_ne_zero)
        (Prod.ext hu0 haay) (Prod.ext hbbx hv1) (Prod.ext habx0 haby0) (Prod.ext hbax1 hbay0)⟩
    · right; right; left
      exact ⟨ringEquiv_rightLinear_of_table (u := 0) (v := 1) Nat.prime_two e (Or.inr one_ne_zero)
        (Prod.ext hu0 haay) (Prod.ext hbbx hv1) (Prod.ext habx1 haby0) (Prod.ext hbax0 hbay0)⟩
    · exfalso; rw [habx1, hbax1] at h1; revert h1; decide
  · have habx0 : abx = 0 := by rcases mul_eq_zero.mp hc5 with h | h <;> simp_all
    have hbax0 : bax = 0 := by rcases mul_eq_zero.mp hc6 with h | h <;> simp_all
    rw [hu1, hv0, habx0, hbax0, add_zero, add_zero] at h1
    rcases zmod2_dichotomy aby with haby0 | haby1 <;>
      rcases zmod2_dichotomy bay with hbay0 | hbay1
    · exfalso; simp [haby0, hbay0] at h1
    · right; right; left
      exact ⟨ringEquiv_rightLinear_of_table (u := 1) (v := 0) Nat.prime_two e (Or.inl one_ne_zero)
        (Prod.ext hu1 haay) (Prod.ext hbbx hv0) (Prod.ext habx0 haby0) (Prod.ext hbax0 hbay1)⟩
    · right; left
      exact ⟨ringEquiv_leftLinear_of_table (u := 1) (v := 0) Nat.prime_two e (Or.inl one_ne_zero)
        (Prod.ext hu1 haay) (Prod.ext hbbx hv0) (Prod.ext habx0 haby1) (Prod.ext hbax0 hbay0)⟩
    · exfalso; rw [haby1, hbay1] at h1; revert h1; decide
  · have haa1 : e (a * a) = (1, 0) := Prod.ext hu1 haay
    have hbb1 : e (b * b) = (0, 1) := Prod.ext hbbx hv1
    rcases zmod2_dichotomy abx with habx0 | habx1 <;>
      rcases zmod2_dichotomy aby with haby0 | haby1 <;>
      rcases zmod2_dichotomy bax with hbax0 | hbax1 <;>
      rcases zmod2_dichotomy bay with hbay0 | hbay1
    · right; right; right
      have hab_eq : e (a * b) = (0, 0) := Prod.ext habx0 haby0
      have hba_eq : e (b * a) = (0, 0) := Prod.ext hbax0 hbay0
      exact ⟨{ e with
        map_mul' := fun x y ↦ by
          have hz := zmod_mul_formula_of_addEquiv e x y
          rw [haa1, hbb1, hab_eq, hba_eq] at hz
          change e (x * y) = e x * e y
          rw [hz]; ext <;> simp }⟩
    · exfalso; rw [hu1, hv1, habx0, haby0, hbax0, hbay1] at h1; revert h1; decide
    · exfalso; rw [hu1, hv1, habx0, haby0, hbax1, hbay0] at h1; revert h1; decide
    · exfalso; rw [hbax1, hbay1] at hc3; revert hc3; decide
    · exfalso; rw [hu1, hv1, habx0, haby1, hbax0, hbay0] at h1; revert h1; decide
    · right; right; right
      have hab_eq : e (a * b) = (0, 1) := Prod.ext habx0 haby1
      have hba_eq : e (b * a) = (0, 1) := Prod.ext hbax0 hbay1
      refine ⟨{
        toFun := fun r ↦ ((e r).1, (e r).1 + (e r).2)
        invFun := fun p ↦ e.symm (p.1, p.1 + p.2)
        left_inv := fun r ↦ by
          apply e.injective; rw [e.apply_symm_apply]
          ext <;> simp [← add_assoc, zmod2_add_self]
        right_inv := fun p ↦ by
          ext <;> simp [e.apply_symm_apply, ← add_assoc, zmod2_add_self]
        map_mul' := fun x y ↦ by
          have hz := zmod_mul_formula_of_addEquiv e x y
          rw [haa1, hbb1, hab_eq, hba_eq] at hz
          ext <;> simp [hz]; ring
        map_add' := fun x y ↦ by ext <;> simp; ring }⟩
    · right; left
      exact ⟨ringEquiv_leftLinear_of_table (u := 1) (v := 1) Nat.prime_two e (Or.inl one_ne_zero)
        haa1 hbb1 (Prod.ext habx0 haby1) (Prod.ext hbax1 hbay0)⟩
    · exfalso; rw [hbax1, hbay1] at hc3; revert hc3; decide
    · exfalso; rw [hu1, hv1, habx1, haby0, hbax0, hbay0] at h1; revert h1; decide
    · right; right; left
      exact ⟨ringEquiv_rightLinear_of_table (u := 1) (v := 1) Nat.prime_two e (Or.inl one_ne_zero)
        haa1 hbb1 (Prod.ext habx1 haby0) (Prod.ext hbax0 hbay1)⟩
    · right; right; right
      have hab_eq : e (a * b) = (1, 0) := Prod.ext habx1 haby0
      have hba_eq : e (b * a) = (1, 0) := Prod.ext hbax1 hbay0
      refine ⟨{
        toFun := fun r ↦ ((e r).1 + (e r).2, (e r).2)
        invFun := fun p ↦ e.symm (p.1 + p.2, p.2)
        left_inv := fun r ↦ by
          apply e.injective; rw [e.apply_symm_apply]
          ext <;> simp [add_assoc, zmod2_add_self]
        right_inv := fun p ↦ by
          ext <;> simp [e.apply_symm_apply, add_assoc, zmod2_add_self]
        map_mul' := fun x y ↦ by
          have hz := zmod_mul_formula_of_addEquiv e x y
          rw [haa1, hbb1, hab_eq, hba_eq] at hz
          ext <;> simp [hz]; ring
        map_add' := fun x y ↦ by ext <;> simp; ring }⟩
    · exfalso; rw [hbax1, hbay1] at hc3; revert hc3; decide
    · exfalso; rw [habx1, haby1] at hc1; revert hc1; decide
    · exfalso; rw [habx1, haby1] at hc1; revert hc1; decide
    · exfalso; rw [habx1, haby1] at hc1; revert hc1; decide
    · exfalso; rw [habx1, haby1] at hc1; revert hc1; decide

/-- Complete classification of subring-coverable associative rings of odd prime-square order
$p^2$ ($p \ge 3$ prime): every such ring is isomorphic to `RingR1 p`, `RingR2 p`, or `RingR3 p`. -/
theorem ringEquiv_odd_prime_sq_of_isCoverable {R : Type*} [NonUnitalRing R] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card R = p ^ 2)
    (hcov : NonUnitalSubring.IsCoverable R) :
    Nonempty (R ≃+* RingR1 p) ∨ Nonempty (R ≃+* RingR2 p) ∨ Nonempty (R ≃+* RingR3 p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hadd : AddSubgroup.IsCoverable R :=
    AddSubgroup.coveringNumber_ne_top_iff.mp fun htop ↦
      NonUnitalSubring.coveringNumber_ne_top_iff.mpr hcov
        (top_unique (htop ▸ NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber R))
  obtain ⟨e⟩ := addEquiv_zmod_prod_of_card_sq hp hcard hadd
  obtain ⟨haay, hbbx, hline⟩ := line_closure_equations_of_order_sq hp e hcov
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  have h1 := hline 1 one_ne_zero
  have h2 := hline 2 h2ne0
  set a := e.symm (1, 0); set b := e.symm (0, 1)
  set u := (e (a * a)).1; set v := (e (b * b)).2
  set abx := (e (a * b)).1; set aby := (e (a * b)).2
  set bax := (e (b * a)).1; set bay := (e (b * a)).2
  have hv_eq : v = abx + bax := by
    have hd : (2 - 1) * v = (2 - 1) * (abx + bax) := by linear_combination h2 - h1
    ring_nf at hd; exact hd
  have hu_eq : u = aby + bay := by
    have heq : aby + bay + v = u + (abx + bax) := by simpa using h1
    rw [← hv_eq] at heq
    exact add_right_cancel heq.symm
  obtain ⟨hc1, hc2, hc3, hc4, hc5, _⟩ := assoc_constraints_of_order_sq hp e haay hbbx
  by_cases haby0 : aby = 0
  · by_cases hbay0 : bay = 0
    · have hu0 : u = 0 := by rw [hu_eq, haby0, hbay0, add_zero]
      by_cases habx0 : abx = 0
      · have hbax_v : bax = v := by rw [hv_eq, habx0, zero_add]
        by_cases hv0 : v = 0
        · left
          exact ⟨ringEquiv_zeroMul_of_table hp e (Prod.ext hu0 haay) (Prod.ext hbbx hv0)
            (Prod.ext habx0 haby0) (Prod.ext (hbax_v.trans hv0) hbay0)⟩
        · right; left
          exact ⟨ringEquiv_leftLinear_of_table (u := 0) (v := v) hp e (Or.inr hv0)
            (Prod.ext hu0 haay) (Prod.ext hbbx rfl) (Prod.ext habx0 haby0)
            (Prod.ext hbax_v hbay0)⟩
      · have habx_v : abx = v := by
          have := mul_eq_zero.mp hc5 |>.resolve_left habx0
          exact (sub_eq_zero.mp this).symm
        have hbax0 : bax = 0 := by
          have := hv_eq; rw [habx_v] at this; exact add_eq_left.mp this.symm
        have hv0 : v ≠ 0 := habx_v ▸ habx0
        right; right
        exact ⟨ringEquiv_rightLinear_of_table (u := 0) (v := v) hp e (Or.inr hv0)
          (Prod.ext hu0 haay) (Prod.ext hbbx rfl) (Prod.ext habx_v haby0)
          (Prod.ext hbax0 hbay0)⟩
    · have hbay_u : bay = u := by
        have := mul_eq_zero.mp hc4 |>.resolve_left hbay0
        exact (sub_eq_zero.mp this).symm
      have hbax0 : bax = 0 := mul_eq_zero.mp hc3 |>.resolve_right hbay0
      have habx_v : abx = v := by rw [hv_eq, hbax0, add_zero]
      have hu0 : u ≠ 0 := hbay_u ▸ hbay0
      right; right
      exact ⟨ringEquiv_rightLinear_of_table (u := u) (v := v) hp e (Or.inl hu0)
        (Prod.ext rfl haay) (Prod.ext hbbx rfl) (Prod.ext habx_v haby0)
        (Prod.ext hbax0 hbay_u)⟩
  · have haby_u : aby = u := by
      have := mul_eq_zero.mp hc2 |>.resolve_left haby0
      exact (sub_eq_zero.mp this).symm
    have hbay0 : bay = 0 := by
      have := hu_eq; rw [haby_u] at this; exact add_eq_left.mp this.symm
    have habx0 : abx = 0 := mul_eq_zero.mp hc1 |>.resolve_right haby0
    have hbax_v : bax = v := by rw [hv_eq, habx0, zero_add]
    have hu0 : u ≠ 0 := haby_u ▸ haby0
    right; left
    exact ⟨ringEquiv_leftLinear_of_table (u := u) (v := v) hp e (Or.inl hu0)
      (Prod.ext rfl haay) (Prod.ext hbbx rfl) (Prod.ext habx0 haby_u)
      (Prod.ext hbax_v hbay0)⟩

/-- Complete classification of subring-coverable associative rings of order `9` (Table 1):
every subring-coverable ring of order `9` is isomorphic to `RingR1 3`, `RingR2 3`, or `RingR3 3`. -/
theorem ringEquiv_order9_of_isCoverable {R : Type*} [NonUnitalRing R]
    (hcard : Nat.card R = 9) (hcov : NonUnitalSubring.IsCoverable R) :
    Nonempty (R ≃+* RingR1 3) ∨ Nonempty (R ≃+* RingR2 3) ∨ Nonempty (R ≃+* RingR3 3) :=
  ringEquiv_odd_prime_sq_of_isCoverable Nat.prime_three (by decide) (by simpa using hcard) hcov

/-- Table 1 (`n = 4`): exact covering invariants `(σ, η_ℓ, η_r, η)` for the four coverable
isomorphism classes of order `4`. -/
theorem table1_order4_profiles :
    (Nat.card (RingR1 2) = 4 ∧ NonUnitalSubring.coveringNumber (RingR1 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR1 2) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR1 2) = 3 ∧
      TwoSidedIdeal.coveringNumber (RingR1 2) = 3) ∧
    (Nat.card (RingR2 2) = 4 ∧ NonUnitalSubring.coveringNumber (RingR2 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR2 2) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR2 2) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (RingR2 2) = ⊤) ∧
    (Nat.card (RingR3 2) = 4 ∧ NonUnitalSubring.coveringNumber (RingR3 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR3 2) = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR3 2) = 3 ∧
      TwoSidedIdeal.coveringNumber (RingR3 2) = ⊤) ∧
    (Nat.card subringV = 4 ∧ NonUnitalSubring.coveringNumber subringV = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber subringV = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber subringV = ⊤ ∧
      TwoSidedIdeal.coveringNumber subringV = ⊤) := by
  obtain ⟨_, h1s, h1l, h1r, h1t⟩ := idealCoveringNumbers_ringR1 Nat.prime_two
  obtain ⟨_, h2s, h2l, h2r, h2t⟩ := idealCoveringNumbers_ringR2 Nat.prime_two
  obtain ⟨_, h3s, h3l, h3r, h3t⟩ := idealCoveringNumbers_ringR3 Nat.prime_two
  exact ⟨⟨by simp, h1s, h1l, h1r, h1t⟩, ⟨by simp, h2s, h2l, h2r, h2t⟩,
    ⟨by simp, h3s, h3l, h3r, h3t⟩,
    ⟨natCard_subringV, coveringNumber_subringV, leftIdealCoveringNumber_subringV,
      rightIdealCoveringNumber_subringV, twoSidedIdealCoveringNumber_subringV⟩⟩

/-- Table 1 (`n = 9`): exact covering invariants `(σ, η_ℓ, η_r, η)` for the three coverable
isomorphism classes of order `9`: `RingR1 3`, `RingR2 3`, and `RingR3 3`. -/
theorem table1_order9_profiles :
    (Nat.card (RingR1 3) = 9 ∧ NonUnitalSubring.coveringNumber (RingR1 3) = 4 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR1 3) = 4 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR1 3) = 4 ∧
      TwoSidedIdeal.coveringNumber (RingR1 3) = 4) ∧
    (Nat.card (RingR2 3) = 9 ∧ NonUnitalSubring.coveringNumber (RingR2 3) = 4 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR2 3) = 4 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR2 3) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (RingR2 3) = ⊤) ∧
    (Nat.card (RingR3 3) = 9 ∧ NonUnitalSubring.coveringNumber (RingR3 3) = 4 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR3 3) = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR3 3) = 4 ∧
      TwoSidedIdeal.coveringNumber (RingR3 3) = ⊤) := by
  obtain ⟨_, h1s, h1l, h1r, h1t⟩ := idealCoveringNumbers_ringR1 Nat.prime_three
  obtain ⟨_, h2s, h2l, h2r, h2t⟩ := idealCoveringNumbers_ringR2 Nat.prime_three
  obtain ⟨_, h3s, h3l, h3r, h3t⟩ := idealCoveringNumbers_ringR3 Nat.prime_three
  exact ⟨⟨by simp, h1s, h1l, h1r, h1t⟩, ⟨by simp, h2s, h2l, h2r, h2t⟩,
    ⟨by simp, h3s, h3l, h3r, h3t⟩⟩

/-- `ZMod 3 × ZMod 3` is not coverable by proper subrings (`NonUnitalSubring.coveringNumber = ⊤`),
showing why the order-`9` direct product `ZMod 3 × ZMod 3` is absent from Table 1. -/
theorem coveringNumber_zmod3_prod_zmod3 :
    NonUnitalSubring.coveringNumber (ZMod 3 × ZMod 3) = ⊤ := by
  rw [NonUnitalSubring.coveringNumber_eq_top_iff]
  intro hcov
  let a : ZMod 3 × ZMod 3 := (1, 0)
  let b : ZMod 3 × ZMod 3 := (0, 1)
  have hgen : AddSubgroup.closure ({a, b} : Set (ZMod 3 × ZMod 3)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, y⟩ _
    have hx : (x, y) = x.val • a + y.val • b := by
      ext <;> simp [a, b, nsmul_eq_mul]
    rw [hx]
    exact AddSubgroup.add_mem _
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  have hmem : ((1 : ZMod 3), (2 : ZMod 3)) ∈ orderPSquareSubgroup 3 a b 2 := by
    rw [orderPSquareSubgroup_def, ite_eq_left (by decide)]
    refine ⟨1, ?_⟩
    ext <;> simp [a, b]
  have hsq := isMulClosed_orderPSquareSubgroup_of_isCoverable Nat.prime_three hgen
    ⟨AddEquiv.refl _⟩ hcov 2 hmem hmem
  rw [orderPSquareSubgroup_def, ite_eq_left (by decide), AddSubgroup.mem_zmultiples_iff] at hsq
  obtain ⟨k, hk⟩ := hsq
  have hlhs : a + ((2 : Fin 4) : ℕ) • b = ((1 : ZMod 3), (2 : ZMod 3)) := by ext <;> simp [a, b]
  have hmul_eq : ((1 : ZMod 3), (2 : ZMod 3)) * ((1 : ZMod 3), (2 : ZMod 3)) = (1, 1) := by decide
  rw [hlhs, hmul_eq] at hk
  have hk1 : (k : ZMod 3) = 1 := by simpa [zsmul_eq_mul] using (Prod.ext_iff.mp hk).1
  have hk2 : (k : ZMod 3) * 2 = 1 := by simpa [zsmul_eq_mul] using (Prod.ext_iff.mp hk).2
  rw [hk1, one_mul] at hk2
  revert hk2; decide

private lemma fst_surjective {A B : Type*} [NonUnitalRing A] [NonUnitalRing B] :
    Function.Surjective (NonUnitalRingHom.fst A B) := fun x ↦ ⟨(x, 0), rfl⟩

/-- Table 2 (`n = 8`): explicit associative non-unital rings of order `8` realizing all five
covering-number rows `(3, 3, 3, 3)`, `(3, ⊤, ⊤, ⊤)`, `(3, 3, ⊤, ⊤)`, `(3, ⊤, 3, ⊤)`, and
`(3, 3, 3, ⊤)`. -/
theorem table2_order8_profiles :
    (Nat.card (RingR1 2 × ZMod 2) = 8 ∧
      NonUnitalSubring.coveringNumber (RingR1 2 × ZMod 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR1 2 × ZMod 2) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR1 2 × ZMod 2) = 3 ∧
      TwoSidedIdeal.coveringNumber (RingR1 2 × ZMod 2) = 3) ∧
    (Nat.card subringW = 8 ∧
      NonUnitalSubring.coveringNumber subringW = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber subringW = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber subringW = ⊤ ∧
      TwoSidedIdeal.coveringNumber subringW = ⊤) ∧
    (Nat.card (RingR2 2 × ZMod 2) = 8 ∧
      NonUnitalSubring.coveringNumber (RingR2 2 × ZMod 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR2 2 × ZMod 2) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR2 2 × ZMod 2) = ⊤ ∧
      TwoSidedIdeal.coveringNumber (RingR2 2 × ZMod 2) = ⊤) ∧
    (Nat.card (RingR3 2 × ZMod 2) = 8 ∧
      NonUnitalSubring.coveringNumber (RingR3 2 × ZMod 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR3 2 × ZMod 2) = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR3 2 × ZMod 2) = 3 ∧
      TwoSidedIdeal.coveringNumber (RingR3 2 × ZMod 2) = ⊤) ∧
    (Nat.card (RingR4 2) = 8 ∧
      NonUnitalSubring.coveringNumber (RingR4 2) = 3 ∧
      NonUnitalSubring.leftIdealCoveringNumber (RingR4 2) = 3 ∧
      NonUnitalSubring.rightIdealCoveringNumber (RingR4 2) = 3 ∧
      TwoSidedIdeal.coveringNumber (RingR4 2) = ⊤) := by
  have h1_two : TwoSidedIdeal.coveringNumber (RingR1 2 × ZMod 2) = 3 :=
    le_antisymm
      ((TwoSidedIdeal.coveringNumber_le_of_surjective _ fst_surjective).trans_eq
        (twoSidedIdealCoveringNumber_ringR1 Nat.prime_two))
      (NonUnitalSubring.three_le_idealCoveringNumbers _).2.2
  have h1_left : NonUnitalSubring.leftIdealCoveringNumber (RingR1 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber _).trans_eq h1_two)
      (NonUnitalSubring.three_le_idealCoveringNumbers _).1
  have h1_right : NonUnitalSubring.rightIdealCoveringNumber (RingR1 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.rightIdealCoveringNumber_le_twoSidedIdealCoveringNumber _).trans_eq h1_two)
      (NonUnitalSubring.three_le_idealCoveringNumbers _).2.1
  have h1_sub : NonUnitalSubring.coveringNumber (RingR1 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber _).trans_eq h1_left)
      (NonUnitalSubring.three_le_coveringNumber _)
  have h2_id : ∃ e : RingR2 2 × ZMod 2, ∀ u, e * u = u :=
    ⟨(r2GenA 2, 1), fun ⟨u, z⟩ ↦ Prod.ext (by ext <;> simp) (one_mul z)⟩
  obtain ⟨h2_right, h2_two⟩ :=
    NonUnitalSubring.rightIdealCoveringNumber_eq_top_of_exists_left_id h2_id
  have h2_left : NonUnitalSubring.leftIdealCoveringNumber (RingR2 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.leftIdealCoveringNumber_le_of_surjective _ fst_surjective).trans_eq
        (leftIdealCoveringNumber_ringR2 Nat.prime_two))
      (NonUnitalSubring.three_le_idealCoveringNumbers _).1
  have h2_sub : NonUnitalSubring.coveringNumber (RingR2 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber _).trans_eq h2_left)
      (NonUnitalSubring.three_le_coveringNumber _)
  have h3_id : ∃ e : RingR3 2 × ZMod 2, ∀ u, u * e = u :=
    ⟨(r3GenA 2, 1), fun ⟨u, z⟩ ↦ Prod.ext (by ext <;> simp) (mul_one z)⟩
  obtain ⟨h3_left, h3_two⟩ :=
    NonUnitalSubring.leftIdealCoveringNumber_eq_top_of_exists_right_id h3_id
  have h3_right : NonUnitalSubring.rightIdealCoveringNumber (RingR3 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.rightIdealCoveringNumber_le_of_surjective _ fst_surjective).trans_eq
        (rightIdealCoveringNumber_ringR3 Nat.prime_two))
      (NonUnitalSubring.three_le_idealCoveringNumbers _).2.1
  have h3_sub : NonUnitalSubring.coveringNumber (RingR3 2 × ZMod 2) = 3 :=
    le_antisymm
      ((NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber _).trans_eq h3_right)
      (NonUnitalSubring.three_le_coveringNumber _)
  obtain ⟨_, h4_sub, h4_left, h4_right, h4_two⟩ := idealCoveringNumbers_ringR4 Nat.prime_two
  exact ⟨⟨by simp, h1_sub, h1_left, h1_right, h1_two⟩,
    ⟨natCard_subringW, coveringNumber_subringW, leftIdealCoveringNumber_subringW,
      rightIdealCoveringNumber_subringW, twoSidedIdealCoveringNumber_subringW⟩,
    ⟨by simp, h2_sub, h2_left, h2_right, h2_two⟩,
    ⟨by simp, h3_sub, h3_left, h3_right, h3_two⟩,
    ⟨by simp, h4_sub, h4_left, h4_right, h4_two⟩⟩

end Papers.arxiv_2508_05455
