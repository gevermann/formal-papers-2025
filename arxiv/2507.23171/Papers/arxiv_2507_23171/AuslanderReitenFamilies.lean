module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import Papers.arxiv_2507_23171.AuslanderReiten
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.McKaySmallQuivers
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsDihedral
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic

/-!
# Auslander–Reiten Comparisons for Twisted Dihedral Family (`\S 7`, Remark 7.6)

Formalizes Remark 7.6 of Section 7 (`sec:AR`) of José Luis Cisneros-Molina and Meral Tosun,
*"McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under
standard Lean axioms (see `AuslanderReitenTetrahedral.lean` for Lemma 7.8 and Proposition 7.9):

* **Remark 7.6 (Twisted dihedral family)**: `affineDColoring`, explicit quiver isomorphism
  `dihedralShift_equiv_arTwisted` identifying `ShiftVertex (DihedralSmallVertex k r) l`
  (`3 ≤ k`, `1 ≤ r`, `Odd l`) with `[D̃_{2r+3}, 2^{k-2} l]_c` for every bipartite `Bool`-coloring
  `c` of `D̃_{2r+3}`, and composition `smallDihedralTwisted_equiv_arTwisted` on `u2NatRep`.
-/

public section

namespace Papers.arxiv_2507_23171

open Multiplicative (ofAdd toAdd)
open TauCeti (AffineDynkinType DoubledQuiver)

private def qEquivTrans' {A B C : Type*} [Quiver A] [Quiver B] [Quiver C]
    (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B C) : Quiver.Equiv A C where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv {a b} := e₁.homEquiv.trans (e₂.homEquiv (a := e₁.objEquiv a) (b := e₁.objEquiv b))

private def finProdPLiftEquivPLift' {P Q R : Prop} [Decidable P] (h : P ∧ Q ↔ R) :
    (Fin (if P then 1 else 0) × PLift Q) ≃ PLift R where
  toFun x := ⟨h.mp ⟨by
    by_contra hp
    have hzero : (if P then 1 else 0) = 0 := ite_eq_right hp
    exact Fin.elim0 (hzero ▸ x.1), x.2.down⟩⟩
  invFun r := let hpq := h.mpr r.down; (⟨0, by simp [hpq.1]⟩, ⟨hpq.2⟩)
  left_inv x := by
    have hp : P := by
      by_contra hp
      have hzero : (if P then 1 else 0) = 0 := ite_eq_right hp
      exact Fin.elim0 (hzero ▸ x.1)
    refine Prod.ext (Fin.ext ?_) rfl
    have hone : (if P then 1 else 0) = 1 := ite_eq_left hp
    have hlt : x.1.val < 1 := lt_of_lt_of_eq x.1.isLt hone
    change (0 : ℕ) = x.1.val
    omega
  right_inv _ := rfl

private def zmodRingEquivOfEq' {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b :=
  h ▸ RingEquiv.refl (ZMod a)

private lemma zmod_val_mod_two' {n : ℕ} [NeZero n] (hn : 2 ∣ n) (x : ZMod n) :
    x.val % 2 = (ZMod.cast x : ZMod 2).val := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast hn]
  rw [ZMod.val_natCast]

private lemma chinese_fst' {a b : ℕ} (h : Nat.Coprime a b) (x : ZMod (a * b)) :
    (ZMod.chineseRemainder h x).1 = ZMod.cast x := by
  simp [ZMod.chineseRemainder]

private lemma chinese_snd' {a b : ℕ} (h : Nat.Coprime a b) (x : ZMod (a * b)) :
    (ZMod.chineseRemainder h x).2 = ZMod.cast x := by
  simp [ZMod.chineseRemainder]

private lemma zmod_cast_val_mod_eq' {a b : ℕ} [NeZero b] (hab : a ∣ b) (x : ZMod b) :
    (ZMod.cast x : ZMod a).val = x.val % a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast hab, ZMod.val_natCast]

private lemma zmod_two_mul_cast_div2_even' {m : ℕ} (hm : 0 < m) (q : ZMod (2 * m))
    (hq : q.val % 2 = 0) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    ((2 * ((q.val / 2 : ℕ) : ZMod m).val : ℕ) : ZMod (2 * m)) = q := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hlt : q.val / 2 < m := by have := ZMod.val_lt q; omega
  rw [ZMod.val_natCast_of_lt hlt, show 2 * (q.val / 2) = q.val by omega, ZMod.natCast_zmod_val]

private lemma zmod_two_mul_cast_div2_odd' {m : ℕ} (hm : 0 < m) (q : ZMod (2 * m))
    (hq : q.val % 2 = 1) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    ((2 * (((q.val + 1) / 2 : ℕ) : ZMod m).val : ℕ) : ZMod (2 * m)) - 1 = q := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hq_lt : q.val < 2 * m := ZMod.val_lt q
  rcases Nat.lt_or_ge ((q.val + 1) / 2) m with hlt | hge
  · rw [ZMod.val_natCast_of_lt hlt, show 2 * ((q.val + 1) / 2) = q.val + 1 by omega,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.natCast_zmod_val]
  · have hm1 : (q.val + 1) / 2 = m := by omega
    rw [hm1, ZMod.natCast_self, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_sub]
    apply ZMod.val_injective
    have hm2 : (2 * m - 1 : ℕ) < 2 * m := by omega
    have hneg : (-1 : ZMod (2 * m)) = ((2 * m - 1 : ℕ) : ZMod (2 * m)) := by
      have : ((2 * m - 1 : ℕ) : ZMod (2 * m)) + 1 = 0 := by
        rw [← Nat.cast_one (R := ZMod (2 * m)), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
          ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left this).symm
    rw [hneg, ZMod.val_natCast_of_lt hm2]; omega

private lemma zmod_two_mul_even_recover' {m : ℕ} (hm : 0 < m) (x : ZMod m) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    let q : ZMod (2 * m) := ((2 * x.val : ℕ) : ZMod (2 * m))
    q.val % 2 = 0 ∧ ((q.val / 2 : ℕ) : ZMod m) = x := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hx : 2 * x.val < 2 * m := by have := ZMod.val_lt x; omega
  have hv : ((2 * x.val : ℕ) : ZMod (2 * m)).val = 2 * x.val := ZMod.val_natCast_of_lt hx
  refine ⟨by rw [hv]; omega, ?_⟩
  rw [hv, show 2 * x.val / 2 = x.val by omega, ZMod.natCast_zmod_val]

private lemma zmod_two_mul_odd_recover' {m : ℕ} (hm : 0 < m) (x : ZMod m) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    let q : ZMod (2 * m) := ((2 * x.val : ℕ) : ZMod (2 * m)) - 1
    q.val % 2 = 1 ∧ (((q.val + 1) / 2 : ℕ) : ZMod m) = x := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
  · have hx' : x = 0 := by apply ZMod.val_injective; simpa using hx0
    subst hx'
    have hv : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
      have hm2 : (2 * m - 1 : ℕ) < 2 * m := by omega
      have hneg : (-1 : ZMod (2 * m)) = ((2 * m - 1 : ℕ) : ZMod (2 * m)) := by
        have : ((2 * m - 1 : ℕ) : ZMod (2 * m)) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod (2 * m)), ← Nat.cast_add, Nat.sub_add_cancel (by omega),
            ZMod.natCast_self]
        exact (eq_neg_of_add_eq_zero_left this).symm
      rw [hneg, ZMod.val_natCast_of_lt hm2]
    set q : ZMod (2 * m) := ((2 * (0 : ZMod m).val : ℕ) : ZMod (2 * m)) - 1
    have hq_eq : q = (-1 : ZMod (2 * m)) := by simp [q]
    dsimp only
    rw [hq_eq, hv]
    refine ⟨by omega, ?_⟩
    rw [show (2 * m - 1 + 1) / 2 = m by omega, ZMod.natCast_self]
  · have hx_lt : x.val < m := ZMod.val_lt x
    have hq_eq : ((2 * x.val : ℕ) : ZMod (2 * m)) - 1 =
        ((2 * x.val - 1 : ℕ) : ZMod (2 * m)) := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_one (R := ZMod (2 * m)), ← Nat.cast_add,
        Nat.sub_add_cancel (by omega)]
    have hlt : 2 * x.val - 1 < 2 * m := by omega
    have hv : (((2 * x.val : ℕ) : ZMod (2 * m)) - 1).val = 2 * x.val - 1 := by
      rw [hq_eq, ZMod.val_natCast_of_lt hlt]
    dsimp only
    rw [hv]
    refine ⟨by omega, ?_⟩
    rw [show (2 * x.val - 1 + 1) / 2 = x.val by omega, ZMod.natCast_zmod_val]

private lemma zmod_two_mul_add_one_odd' {m : ℕ} (hm : 0 < m) (q : ZMod (2 * m))
    (hq : q.val % 2 = 1) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    (q + 1).val % 2 = 0 ∧
    ((((q + 1).val + 1) / 2 : ℕ) : ZMod m) = (((q.val + 1) / 2 : ℕ) : ZMod m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hq_lt : q.val < 2 * m := ZMod.val_lt q
  rcases Nat.lt_or_ge (q.val + 1) (2 * m) with hlt | hge
  · have hv : (q + 1).val = q.val + 1 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val q, ← Nat.cast_one, ← Nat.cast_add,
        ZMod.val_natCast_of_lt hlt]
    rw [hv]
    refine ⟨by omega, ?_⟩
    rw [show (q.val + 1 + 1) / 2 = (q.val + 1) / 2 by omega]
  · have hqm : q.val + 1 = 2 * m := by omega
    have hq0 : q + 1 = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val q, ← Nat.cast_one, ← Nat.cast_add, hqm,
        ZMod.natCast_self]
    rw [hq0, ZMod.val_zero]
    refine ⟨rfl, ?_⟩
    rw [show (0 + 1) / 2 = 0 by decide, Nat.cast_zero,
      show (q.val + 1) / 2 = m by omega, ZMod.natCast_self]

private lemma zmod_two_mul_add_one_even' {m : ℕ} (hm : 0 < m) (q : ZMod (2 * m))
    (hq : q.val % 2 = 0) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    (q + 1).val % 2 = 1 ∧
    ((((q + 1).val + 1) / 2 : ℕ) : ZMod m) = ((q.val / 2 : ℕ) : ZMod m) + 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hq_lt : q.val < 2 * m := ZMod.val_lt q
  have hlt : q.val + 1 < 2 * m := by omega
  have hv : (q + 1).val = q.val + 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val q, ← Nat.cast_one, ← Nat.cast_add,
      ZMod.val_natCast_of_lt hlt]
  rw [hv]
  refine ⟨by omega, ?_⟩
  rw [show (q.val + 1 + 1) / 2 = q.val / 2 + 1 by omega]; push_cast; rfl

private lemma zmod_two_mul_add_two_mul' {m h : ℕ} (hm : 0 < m) (x : ZMod (2 * m))
    (hx : x.val % 2 = 0) :
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero (2 * m) := ⟨by omega⟩
    (x + ((2 * h : ℕ) : ZMod (2 * m))).val % 2 = 0 ∧
    ((((x + ((2 * h : ℕ) : ZMod (2 * m))).val / 2 : ℕ) : ZMod m) =
      ((x.val / 2 : ℕ) : ZMod m) + (h : ZMod m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hv : (x + ((2 * h : ℕ) : ZMod (2 * m))).val = (x.val + 2 * h) % (2 * m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
  rw [hv]
  have hmod2 : (x.val + 2 * h) % (2 * m) % 2 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    have hd1 : 2 ∣ x.val + 2 * h := by omega
    have hd2 : 2 ∣ 2 * m := ⟨m, rfl⟩
    have hdiv := Nat.div_add_mod (x.val + 2 * h) (2 * m)
    have hd3 : 2 ∣ 2 * m * ((x.val + 2 * h) / (2 * m)) := hd2.mul_right _
    exact (Nat.dvd_add_right hd3).mp (hdiv.symm ▸ hd1)
  refine ⟨hmod2, ?_⟩
  have hmul : 2 * (((x.val + 2 * h) % (2 * m)) / 2) = (x.val + 2 * h) % (2 * m) := by omega
  apply ZMod.val_injective
  have h1 : (((x.val + 2 * h) % (2 * m) / 2 : ℕ) : ZMod m).val =
      ((x.val + 2 * h) % (2 * m) / 2) % m := by rw [ZMod.val_natCast]
  have h2 : (((x.val / 2 : ℕ) : ZMod m) + (h : ZMod m)).val = (x.val / 2 + h) % m := by
    rw [← Nat.cast_add, ZMod.val_natCast]
  rw [h1, h2]
  have hdiv_mod : ((x.val + 2 * h) % (2 * m)) / 2 = (x.val / 2 + h) % m := by
    have heq : x.val + 2 * h = 2 * (x.val / 2 + h) := by omega
    rw [heq, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hdiv_mod, Nat.mod_mod]

/-! ### Section 7.3: Remark 7.6 — Twisted Dihedral Family `[D̃_{2r+3}, 2^{k-2} l]` -/

section Remark76TwistedDihedral

/-- Canonical bipartite `Bool`-coloring of `(AffineDynkinType.D (2 * r + 3)).graph` (`0 ↦ false`,
`1 ↦ true`, ..., `2r ↦ false`, `2r + 1 ↦ true`, `2r + 2 ↦ false`, `2r + 3 ↦ true`). -/
def affineDColoring (r : ℕ) (hr : 1 ≤ r) :
    (AffineDynkinType.D (2 * r + 3)).graph.Coloring Bool :=
  SimpleGraph.Coloring.mk
    (fun i ↦ if (i : ℕ) ≤ 2 * r + 1 then decide ((i : ℕ) % 2 = 1)
      else if (i : ℕ) = 2 * r + 2 then false else true)
    fun {i j} hij ↦ by
      have hi : (i : ℕ) < 2 * r + 4 := lt_of_lt_of_eq i.isLt (AffineDynkinType.nodes_D _)
      have hj : (j : ℕ) < 2 * r + 4 := lt_of_lt_of_eq j.isLt (AffineDynkinType.nodes_D _)
      have h :=
        (AffineDynkinType.graph_D_adj (n := 2 * r + 3) (by omega) (i := i) (j := j)).1 hij
      split_ifs <;> simp <;> omega

private lemma dihedralShift_h2M (k : ℕ) (hk : 3 ≤ k) : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
  rw [show k - 1 = k - 2 + 1 by omega, pow_succ']
private lemma dihedralShift_h4M (k : ℕ) (hk : 3 ≤ k) : 4 * 2 ^ (k - 2) = 2 ^ k := by
  rw [show 4 * 2 ^ (k - 2) = 2 * (2 * 2 ^ (k - 2)) by ring, dihedralShift_h2M k hk,
    ← pow_succ', show k - 1 + 1 = k by omega]
private lemma dihedralShift_h2h (k l : ℕ) (hk : 3 ≤ k) :
    2 * (2 ^ (k - 3) * l) = 2 ^ (k - 2) * l := by
  rw [← mul_assoc, show k - 2 = k - 3 + 1 by omega, pow_succ']
private lemma dihedralShift_hM2 (k : ℕ) (hk : 3 ≤ k) : 2 ∣ 2 ^ (k - 2) :=
  ⟨2 ^ (k - 3), by rw [show k - 2 = k - 3 + 1 by omega, pow_succ']⟩
private lemma dihedralShift_h2m (k l : ℕ) (hk : 3 ≤ k) :
    2 * (2 ^ (k - 2) * l) = 2 ^ (k - 1) * l := by
  rw [← dihedralShift_h2M k hk]; ring

private noncomputable def dihedralShiftCRT (k l : ℕ) (hk : 3 ≤ k) (hodd : Odd l) :
    ZMod (2 * (2 ^ (k - 2) * l)) ≃+* ZMod (2 ^ (k - 1)) × ZMod l :=
  (zmodRingEquivOfEq' (dihedralShift_h2m k l hk)).trans
    (ZMod.chineseRemainder (Nat.Coprime.pow_left (k - 1) hodd.coprime_two_right.symm))

private lemma dihedralShiftCRT_cast (k l : ℕ) (hk : 3 ≤ k) (hodd : Odd l)
    (x : ZMod (2 * (2 ^ (k - 2) * l))) :
    (dihedralShiftCRT k l hk hodd x).1 = ZMod.cast x ∧
    (dihedralShiftCRT k l hk hodd x).2 = ZMod.cast x := by
  have hm_pos : 0 < 2 ^ (k - 2) * l := mul_pos (Nat.two_pow_pos _) hodd.pos
  have : NeZero l := ⟨hodd.pos.ne'⟩
  have : NeZero (2 * (2 ^ (k - 2) * l)) := ⟨by omega⟩
  have : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ (k - 1) * l) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  dsimp [dihedralShiftCRT]; rw [chinese_fst', chinese_snd']
  refine ⟨?_, ?_⟩
  · have : ∀ {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] (z : ZMod a),
        (ZMod.cast (zmodRingEquivOfEq' hab z) : ZMod (2 ^ (k - 1))) = ZMod.cast z := by
      intro a b hab _ _ z; subst hab; rfl
    exact this (dihedralShift_h2m k l hk) x
  · have : ∀ {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] (z : ZMod a),
        (ZMod.cast (zmodRingEquivOfEq' hab z) : ZMod l) = ZMod.cast z := by
      intro a b hab _ _ z; subst hab; rfl
    exact this (dihedralShift_h2m k l hk) x

private lemma dihedralShiftCRT_symm_eq (k l : ℕ) (hk : 3 ≤ k) (hodd : Odd l)
    (x : ZMod (2 * (2 ^ (k - 2) * l))) (a : ZMod (2 ^ (k - 1))) (b : ZMod l) :
    x = (dihedralShiftCRT k l hk hodd).symm (a, b) ↔
      (ZMod.cast x : ZMod (2 ^ (k - 1))) = a ∧ (ZMod.cast x : ZMod l) = b := by
  change x = (dihedralShiftCRT k l hk hodd).toEquiv.symm (a, b) ↔ _
  rw [Equiv.eq_symm_apply]
  change dihedralShiftCRT k l hk hodd x = (a, b) ↔ _
  rw [Prod.ext_iff, (dihedralShiftCRT_cast k l hk hodd x).1,
    (dihedralShiftCRT_cast k l hk hodd x).2]

private lemma dihedralShiftCRT_val_mod2 (k l : ℕ) (hk : 3 ≤ k) (hodd : Odd l)
    (a : ZMod (2 ^ (k - 1))) (y : ZMod l) :
    ((dihedralShiftCRT k l hk hodd).symm (a, y)).val % 2 = a.val % 2 := by
  have hm_pos : 0 < 2 ^ (k - 2) * l := mul_pos (Nat.two_pow_pos _) hodd.pos
  have : NeZero (2 * (2 ^ (k - 2) * l)) := ⟨by omega⟩
  have : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hdvd_2k1_2m : 2 ^ (k - 1) ∣ 2 * (2 ^ (k - 2) * l) := ⟨l, dihedralShift_h2m k l hk⟩
  have hdvd_2_2m : 2 ∣ 2 * (2 ^ (k - 2) * l) := ⟨2 ^ (k - 2) * l, rfl⟩
  have hdvd_2_2k1 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
  have h1 := (dihedralShiftCRT k l hk hodd).apply_symm_apply (a, y)
  rw [Prod.ext_iff, (dihedralShiftCRT_cast k l hk hodd _).1] at h1
  rw [zmod_val_mod_two' hdvd_2_2m, zmod_val_mod_two' hdvd_2_2k1]
  congr 1
  have hcl : ∀ q : ZMod (2 * (2 ^ (k - 2) * l)), (ZMod.cast q : ZMod 2) =
      ZMod.cast (ZMod.cast q : ZMod (2 ^ (k - 1))) := fun q ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val q, ZMod.cast_natCast hdvd_2_2m]
    conv_rhs => rw [← ZMod.natCast_zmod_val q, ZMod.cast_natCast hdvd_2k1_2m,
      ZMod.cast_natCast hdvd_2_2k1]
  rw [hcl, h1.1]

private lemma dihedralShiftCRT_M_zero (k l : ℕ) (hk : 3 ≤ k) (hodd : Odd l) :
    (dihedralShiftCRT k l hk hodd).symm (((2 ^ (k - 2) : ℕ) : ZMod (2 ^ (k - 1))), 0) =
      ((2 ^ (k - 2) * l : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) := by
  have h2M := dihedralShift_h2M k hk
  have hdvd_2k1_2m : 2 ^ (k - 1) ∣ 2 * (2 ^ (k - 2) * l) := ⟨l, dihedralShift_h2m k l hk⟩
  have hdvd_l_2m : l ∣ 2 * (2 ^ (k - 2) * l) :=
    ⟨2 ^ (k - 1), by rw [dihedralShift_h2m k l hk, mul_comm]⟩
  symm; rw [dihedralShiftCRT_symm_eq, ZMod.cast_natCast hdvd_2k1_2m, ZMod.cast_natCast hdvd_l_2m]
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hodd
    rw [show ((2 ^ (k - 2) * l : ℕ) : ZMod (2 ^ (k - 1))) =
        ((2 ^ (k - 2) * (2 * t + 1) : ℕ) : ZMod (2 ^ (k - 1))) by rw [← ht]]
    rw [show 2 ^ (k - 2) * (2 * t + 1) = (2 * 2 ^ (k - 2)) * t + 2 ^ (k - 2) by ring, h2M,
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  · simp

private lemma dihedralShiftCRT_add_one (k l : ℕ) (hk : 3 ≤ k) (hodd : Odd l)
    (a : ZMod (2 ^ (k - 1))) (y : ZMod l) :
    (dihedralShiftCRT k l hk hodd).symm (a + 1, y + 1) =
      (dihedralShiftCRT k l hk hodd).symm (a, y) + 1 := by
  rw [← map_one (dihedralShiftCRT k l hk hodd).symm, ← map_add]; rfl

private noncomputable def dihedralShiftFwd (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l) :
    ShiftVertex (DihedralSmallVertex k r) l →
      ARTwistedVertex (affineDColoring r hr) (2 ^ (k - 2) * l)
  | ⟨.oneDim i, y⟩ =>
    let q₀ : ZMod (2 * (2 ^ (k - 2) * l)) :=
      (dihedralShiftCRT k l hk hodd).symm ((i.val : ZMod (2 ^ (k - 1))), y)
    let hi_hi := i.val / 2 ^ (k - 1)
    if i.val % 2 = 1 then
      ⟨⟨if hi_hi = 0 then 0 else 2 * r + 2, by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩,
        -(((q₀.val + 1) / 2 : ℕ) : ZMod (2 ^ (k - 2) * l))⟩
    else
      ⟨⟨if hi_hi = 0 then 2 * r + 1 else 2 * r + 3,
          by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩,
        -((q₀.val / 2 : ℕ) : ZMod (2 ^ (k - 2) * l)) -
          ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l))⟩
  | ⟨.twoDim t s, y⟩ =>
    let b := (t.val + s.val) % 2
    let q : ZMod (2 * (2 ^ (k - 2) * l)) :=
      (dihedralShiftCRT k l hk hodd).symm (((b * 2 ^ (k - 2) + s.val : ℕ) : ZMod (2 ^ (k - 1))), y)
    ⟨⟨if b = 0 then t.val + 1 else 2 * r - t.val,
        by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩,
      -(((q.val + 1) / 2 : ℕ) : ZMod (2 ^ (k - 2) * l))⟩

private noncomputable def dihedralShiftInv (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l) :
    ARTwistedVertex (affineDColoring r hr) (2 ^ (k - 2) * l) →
      ShiftVertex (DihedralSmallVertex k r) l
  | ⟨node, idx⟩ =>
    let e2 := dihedralShiftCRT k l hk hodd
    let _ : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
    if h0 : node.val = 0 ∨ node.val = 2 * r + 2 then
      let q₀ : ZMod (2 * (2 ^ (k - 2) * l)) :=
        ((2 * (-idx).val : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) - 1
      let p := e2 q₀
      let hi_hi := if node.val = 0 then 0 else 1
      ⟨.oneDim ⟨hi_hi * 2 ^ (k - 1) + p.1.val, by
          have hp1 : p.1.val < 2 ^ (k - 1) := ZMod.val_lt p.1
          have h2 := dihedralShift_h2M k hk
          have h4 := dihedralShift_h4M k hk
          dsimp [hi_hi]; split_ifs <;> omega⟩, p.2⟩
    else if h1 : node.val = 2 * r + 1 ∨ node.val = 2 * r + 3 then
      let q₀ : ZMod (2 * (2 ^ (k - 2) * l)) :=
        ((2 * (-idx - ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l))).val : ℕ) :
          ZMod (2 * (2 ^ (k - 2) * l)))
      let p := e2 q₀
      let hi_hi := if node.val = 2 * r + 1 then 0 else 1
      ⟨.oneDim ⟨hi_hi * 2 ^ (k - 1) + p.1.val, by
          have hp1 : p.1.val < 2 ^ (k - 1) := ZMod.val_lt p.1
          have h2 := dihedralShift_h2M k hk
          have h4 := dihedralShift_h4M k hk
          dsimp [hi_hi]; split_ifs <;> omega⟩, p.2⟩
    else
      let q : ZMod (2 * (2 ^ (k - 2) * l)) :=
        ((2 * (-idx).val : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) -
          (if node.val % 2 = 1 then 0 else 1)
      let p := e2 q
      let b := p.1.val / 2 ^ (k - 2)
      let s := p.1.val % 2 ^ (k - 2)
      let t := if b = 0 then node.val - 1 else 2 * r - node.val
      ⟨.twoDim ⟨t, by
          have hn_lt : node.val < 2 * r + 4 := lt_of_lt_of_eq node.isLt (AffineDynkinType.nodes_D _)
          have hn2r : 1 ≤ node.val ∧ node.val ≤ 2 * r := by omega
          dsimp [t]; split_ifs <;> omega⟩
        ⟨s, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, p.2⟩

private noncomputable def dihedralShiftVertEquiv (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hodd : Odd l) :
    ShiftVertex (DihedralSmallVertex k r) l ≃
      ARTwistedVertex (affineDColoring r hr) (2 ^ (k - 2) * l) :=
  let M := 2 ^ (k - 2)
  let h := 2 ^ (k - 3) * l
  let m := M * l
  let e2 := dihedralShiftCRT k l hk hodd
  have hM_pos : 0 < M := Nat.two_pow_pos _
  have hm_pos : 0 < m := mul_pos hM_pos hodd.pos
  have h2M : 2 * M = 2 ^ (k - 1) := dihedralShift_h2M k hk
  have h4M : 4 * M = 2 ^ k := dihedralShift_h4M k hk
  have hM2 : 2 ∣ M := dihedralShift_hM2 k hk
  have hdvd_2k1_2m : 2 ^ (k - 1) ∣ 2 * m := ⟨l, dihedralShift_h2m k l hk⟩
  have hdvd_2_2k1 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  let _ : NeZero (2 * m) := ⟨by omega⟩
  let _ : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hleft : Function.LeftInverse (dihedralShiftInv k r l hk hr hodd)
      (dihedralShiftFwd k r l hk hr hodd) := by
    rintro ⟨i | ⟨t, s⟩, y⟩
    · dsimp only [dihedralShiftFwd]
      set q₀ : ZMod (2 * m) := e2.symm ((i.val : ZMod (2 ^ (k - 1))), y)
      have hq0_mod : q₀.val % 2 = i.val % 2 := by
        rw [dihedralShiftCRT_val_mod2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd_2_2k1]
      have hdiv_mod : (i.val / 2 ^ (k - 1)) * 2 ^ (k - 1) + (i.val : ZMod (2 ^ (k - 1))).val =
          i.val := by
        rw [ZMod.val_natCast, mul_comm (i.val / 2 ^ (k - 1)), Nat.div_add_mod]
      have hi_div_lt : i.val / 2 ^ (k - 1) < 2 := by
        have hi_lt : i.val < 2 ^ (k - 1) * 2 := by have := i.isLt; omega
        exact Nat.div_lt_of_lt_mul hi_lt
      have hp_eq : e2 q₀ = ((i.val : ZMod (2 ^ (k - 1))), y) := e2.apply_symm_apply _
      rcases Nat.mod_two_eq_zero_or_one i.val with hip | hip
      · have hip1 : i.val % 2 ≠ 1 := by omega
        have hq0_rec : ((2 * (-(-((q₀.val / 2 : ℕ) : ZMod m) - (h : ZMod m)) -
              (h : ZMod m)).val : ℕ) : ZMod (2 * m)) = q₀ := by
          have hid : -(-((q₀.val / 2 : ℕ) : ZMod m) - (h : ZMod m)) - (h : ZMod m) =
              ((q₀.val / 2 : ℕ) : ZMod m) := by ring
          rw [hid]
          exact zmod_two_mul_cast_div2_even' hm_pos q₀ (by omega)
        rw [ite_eq_right hip1]
        have hn0 : ¬((if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3) = 0 ∨
            (if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3) = 2 * r + 2) := by
          push Not; split_ifs <;> omega
        have hn1 : (if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3) = 2 * r + 1 ∨
            (if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3) = 2 * r + 3 := by
          split_ifs <;> simp
        dsimp only [dihedralShiftInv]
        rw [dite_eq_right hn0, dite_eq_left hn1]
        refine ShiftVertex.ext (congrArg DihedralSmallVertex.oneDim (Fin.ext ?_)) ?_
        · dsimp only
          change (if (if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3) = 2 * r + 1 then 0
              else 1) * 2 ^ (k - 1) + (e2 _).1.val = i.val
          rw [hq0_rec, hp_eq]
          dsimp only
          by_cases hq0 : i.val / 2 ^ (k - 1) = 0
          · simp only [hq0, ↓reduceIte, zero_mul, zero_add]
            rw [hq0] at hdiv_mod; simpa using hdiv_mod
          · have hq1 : i.val / 2 ^ (k - 1) = 1 :=
              (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hi_div_lt)).resolve_left hq0
            have hne : 2 * r + 3 ≠ 2 * r + 1 := by omega
            simp only [hq0, ↓reduceIte, hne, one_mul]
            rw [hq1] at hdiv_mod; simpa using hdiv_mod
        · change (e2 _).2 = y
          rw [hq0_rec, hp_eq]
      · have hq0_rec :
            ((2 * (-(-(((q₀.val + 1) / 2 : ℕ) : ZMod m))).val : ℕ) : ZMod (2 * m)) - 1 = q₀ := by
          rw [neg_neg]
          exact zmod_two_mul_cast_div2_odd' hm_pos q₀ (by omega)
        rw [ite_eq_left hip]
        have hn0 : (if i.val / 2 ^ (k - 1) = 0 then 0 else 2 * r + 2) = 0 ∨
            (if i.val / 2 ^ (k - 1) = 0 then 0 else 2 * r + 2) = 2 * r + 2 := by
          split_ifs <;> simp
        dsimp only [dihedralShiftInv]
        rw [dite_eq_left hn0]
        refine ShiftVertex.ext (congrArg DihedralSmallVertex.oneDim (Fin.ext ?_)) ?_
        · dsimp only
          change (if (if i.val / 2 ^ (k - 1) = 0 then 0 else 2 * r + 2) = 0 then 0 else 1) *
              2 ^ (k - 1) + (e2 _).1.val = i.val
          rw [hq0_rec, hp_eq]
          dsimp only
          by_cases hq0 : i.val / 2 ^ (k - 1) = 0
          · simp only [hq0, ↓reduceIte, zero_mul, zero_add]
            rw [hq0] at hdiv_mod; simpa using hdiv_mod
          · have hq1 : i.val / 2 ^ (k - 1) = 1 :=
              (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hi_div_lt)).resolve_left hq0
            have hne : 2 * r + 2 ≠ 0 := by omega
            simp only [hq0, ↓reduceIte, hne, one_mul]
            rw [hq1] at hdiv_mod; simpa using hdiv_mod
        · change (e2 _).2 = y
          rw [hq0_rec, hp_eq]
    · dsimp only [dihedralShiftFwd]
      set b := (t.val + s.val) % 2
      set q : ZMod (2 * m) := e2.symm (((b * M + s.val : ℕ) : ZMod (2 ^ (k - 1))), y)
      have hb_lt : b < 2 := Nat.mod_lt _ (by decide)
      have hb_cases : b = 0 ∨ b = 1 := by omega
      have hbm_lt : b * M + s.val < 2 ^ (k - 1) := by
        have hs : s.val < M := s.isLt
        rw [← h2M]
        rcases hb_cases with hb' | hb' <;> rw [hb'] <;> omega
      have hq_mod : q.val % 2 = s.val % 2 := by
        rw [dihedralShiftCRT_val_mod2, ZMod.val_natCast_of_lt hbm_lt, Nat.add_mod, Nat.mul_mod,
          Nat.mod_eq_zero_of_dvd hM2, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
      have hnode_ge : 1 ≤ if b = 0 then t.val + 1 else 2 * r - t.val := by
        split_ifs <;> omega
      have hnode_le : (if b = 0 then t.val + 1 else 2 * r - t.val) ≤ 2 * r := by
        split_ifs <;> omega
      have hnode_par : (if b = 0 then t.val + 1 else 2 * r - t.val) % 2 = 1 ↔ s.val % 2 = 0 := by
        rcases hb_cases with hb0 | hb1
        · simp only [hb0, ↓reduceIte]
          have : (t.val + s.val) % 2 = 0 := hb0; omega
        · simp only [hb1, one_ne_zero, ↓reduceIte]
          have : (t.val + s.val) % 2 = 1 := hb1; omega
      have hq_rec : ((2 * (-(-(((q.val + 1) / 2 : ℕ) : ZMod m))).val : ℕ) : ZMod (2 * m)) -
          (if (if b = 0 then t.val + 1 else 2 * r - t.val) % 2 = 1 then 0 else 1) = q := by
        rw [neg_neg]
        rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
        · have hnp : (if b = 0 then t.val + 1 else 2 * r - t.val) % 2 = 1 := hnode_par.mpr hs0
          simp only [hnp, ↓reduceIte, sub_zero]
          have hq0 : q.val % 2 = 0 := hq_mod.trans hs0
          have hqdiv : (q.val + 1) / 2 = q.val / 2 := by omega
          rw [hqdiv]; exact zmod_two_mul_cast_div2_even' hm_pos q hq0
        · have hnp : (if b = 0 then t.val + 1 else 2 * r - t.val) % 2 ≠ 1 := by
            rw [ne_eq, hnode_par]; omega
          simp only [hnp, ↓reduceIte]
          exact zmod_two_mul_cast_div2_odd' hm_pos q (hq_mod.trans hs1)
      have hn0 : ¬((if b = 0 then t.val + 1 else 2 * r - t.val) = 0 ∨
          (if b = 0 then t.val + 1 else 2 * r - t.val) = 2 * r + 2) := by omega
      have hn1 : ¬((if b = 0 then t.val + 1 else 2 * r - t.val) = 2 * r + 1 ∨
          (if b = 0 then t.val + 1 else 2 * r - t.val) = 2 * r + 3) := by omega
      dsimp only [dihedralShiftInv]
      rw [dite_eq_right hn0, dite_eq_right hn1]
      have hval1 : (((b * M + s.val : ℕ) : ZMod (2 ^ (k - 1))).val) = b * M + s.val :=
        ZMod.val_natCast_of_lt hbm_lt
      have hs_lt : s.val < M := s.isLt
      have hdiv_b : (b * M + s.val) / M = b := by
        rw [add_comm, mul_comm b M, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hs_lt,
          zero_add]
      have hmod_s : (b * M + s.val) % M = s.val := by
        rw [add_comm, mul_comm b M, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
      refine ShiftVertex.ext (congrArg₂ DihedralSmallVertex.twoDim (Fin.ext ?_) (Fin.ext ?_)) ?_
      · dsimp only
        change (if (e2 _).1.val / M = 0 then _ else _) = t.val
        rw [hq_rec, e2.apply_symm_apply]
        dsimp only
        rw [hval1, hdiv_b]
        rcases hb_cases with hb0 | hb1
        · have hts : (t.val + s.val) % 2 = 0 := hb0
          simp only [hb0, hts, ↓reduceIte]; omega
        · have hts : (t.val + s.val) % 2 = 1 := hb1
          simp only [hb1, hts, one_ne_zero, ↓reduceIte]; omega
      · dsimp only
        change (e2 _).1.val % M = s.val
        rw [hq_rec, e2.apply_symm_apply]
        dsimp only
        rw [hval1, hmod_s]
      · change (e2 _).2 = y
        rw [hq_rec, e2.apply_symm_apply]
  have hright : Function.RightInverse (dihedralShiftInv k r l hk hr hodd)
      (dihedralShiftFwd k r l hk hr hodd) := by
    rintro ⟨node, idx⟩
    dsimp only [dihedralShiftInv]
    by_cases h0 : node.val = 0 ∨ node.val = 2 * r + 2
    · rw [dite_eq_left h0]
      dsimp only [dihedralShiftFwd]
      set q₀ : ZMod (2 * m) := ((2 * (-idx).val : ℕ) : ZMod (2 * m)) - 1
      have hrec := zmod_two_mul_odd_recover' hm_pos (-idx)
      have hq0_mod : q₀.val % 2 = 1 := hrec.1
      have hval_i : ((if node.val = 0 then 0 else 1) * 2 ^ (k - 1) + (e2 q₀).1.val) % 2 = 1 := by
        have h1' : (e2 q₀).1 = ZMod.cast q₀ := (dihedralShiftCRT_cast k l hk hodd q₀).1
        have h2' : (e2 q₀).1.val % 2 = 1 := by
          rw [h1', zmod_cast_val_mod_eq' hdvd_2k1_2m, Nat.mod_mod_of_dvd _ hdvd_2_2k1]
          exact hq0_mod
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd_2_2k1, mul_zero,
          Nat.zero_mod, zero_add, Nat.mod_mod]
        exact h2'
      rw [ite_eq_left (by exact hval_i)]
      have hi_div : ((if node.val = 0 then 0 else 1) * 2 ^ (k - 1) + (e2 q₀).1.val) /
          2 ^ (k - 1) = if node.val = 0 then 0 else 1 := by
        have := ZMod.val_lt (e2 q₀).1
        rw [add_comm, Nat.add_mul_div_right _ _ (NeZero.pos _), Nat.div_eq_of_lt this, zero_add]
      have hi_cast : (((if node.val = 0 then 0 else 1) * 2 ^ (k - 1) + (e2 q₀).1.val : ℕ) :
          ZMod (2 ^ (k - 1))) = (e2 q₀).1 := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
          ZMod.natCast_zmod_val]
      rw [hi_cast, e2.symm_apply_apply]
      ext <;> dsimp
      · rw [hi_div]; rcases h0 with h0' | h0' <;> simp [h0']
      · rw [hrec.2, neg_neg]
    · rw [dite_eq_right h0]
      by_cases h1 : node.val = 2 * r + 1 ∨ node.val = 2 * r + 3
      · rw [dite_eq_left h1]
        dsimp only [dihedralShiftFwd]
        set q₀ : ZMod (2 * m) := ((2 * (-idx - (h : ZMod m)).val : ℕ) : ZMod (2 * m))
        have hrec := zmod_two_mul_even_recover' hm_pos (-idx - (h : ZMod m))
        have hq0_mod : q₀.val % 2 = 0 := hrec.1
        have hval_i : ((if node.val = 2 * r + 1 then 0 else 1) * 2 ^ (k - 1) +
            (e2 q₀).1.val) % 2 = 0 := by
          have h1' : (e2 q₀).1 = ZMod.cast q₀ := (dihedralShiftCRT_cast k l hk hodd q₀).1
          have h2' : (e2 q₀).1.val % 2 = 0 := by
            rw [h1', zmod_cast_val_mod_eq' hdvd_2k1_2m, Nat.mod_mod_of_dvd _ hdvd_2_2k1]
            exact hq0_mod
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd_2_2k1, mul_zero,
            Nat.zero_mod, zero_add, Nat.mod_mod]
          exact h2'
        rw [ite_eq_right (by omega : ((if node.val = 2 * r + 1 then 0 else 1) * 2 ^ (k - 1) +
            (e2 q₀).1.val) % 2 ≠ 1)]
        have hi_div : ((if node.val = 2 * r + 1 then 0 else 1) * 2 ^ (k - 1) +
            (e2 q₀).1.val) / 2 ^ (k - 1) = if node.val = 2 * r + 1 then 0 else 1 := by
          have := ZMod.val_lt (e2 q₀).1
          rw [add_comm, Nat.add_mul_div_right _ _ (NeZero.pos _), Nat.div_eq_of_lt this, zero_add]
        have hi_cast : (((if node.val = 2 * r + 1 then 0 else 1) * 2 ^ (k - 1) +
            (e2 q₀).1.val : ℕ) : ZMod (2 ^ (k - 1))) = (e2 q₀).1 := by
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
            ZMod.natCast_zmod_val]
        rw [hi_cast, e2.symm_apply_apply]
        ext <;> dsimp
        · rw [hi_div]; rcases h1 with h1' | h1' <;> simp [h1']
        · rw [hrec.2]; ring
      · rw [dite_eq_right h1]
        have hn_lt : node.val < 2 * r + 4 :=
          lt_of_lt_of_eq node.isLt (AffineDynkinType.nodes_D _)
        have hn2r : 1 ≤ node.val ∧ node.val ≤ 2 * r := by omega
        dsimp only [dihedralShiftFwd]
        set q : ZMod (2 * m) :=
          ((2 * (-idx).val : ℕ) : ZMod (2 * m)) - (if node.val % 2 = 1 then 0 else 1)
        have hq_mod : q.val % 2 = if node.val % 2 = 1 then 0 else 1 := by
          rcases Nat.mod_two_eq_zero_or_one node.val with hp | hp
          · dsimp only [q]; simp only [hp, zero_ne_one, ↓reduceIte]
            exact (zmod_two_mul_odd_recover' hm_pos (-idx)).1
          · dsimp only [q]; simp only [hp, ↓reduceIte, sub_zero]
            exact (zmod_two_mul_even_recover' hm_pos (-idx)).1
        have hq_idx : (((q.val + 1) / 2 : ℕ) : ZMod m) = -idx := by
          rcases Nat.mod_two_eq_zero_or_one node.val with hp | hp
          · dsimp only [q]; simp only [hp, zero_ne_one, ↓reduceIte]
            exact (zmod_two_mul_odd_recover' hm_pos (-idx)).2
          · dsimp only [q]; simp only [hp, ↓reduceIte, sub_zero]
            have he := zmod_two_mul_even_recover' hm_pos (-idx)
            have hdiv : (((2 * (-idx).val : ℕ) : ZMod (2 * m)).val + 1) / 2 =
                ((2 * (-idx).val : ℕ) : ZMod (2 * m)).val / 2 := by
              have := he.1; omega
            rw [hdiv]; exact he.2
        set b := (e2 q).1.val / M
        set s := (e2 q).1.val % M
        have hb_lt : b < 2 := by
          have hlt : (e2 q).1.val < M * 2 := by have := ZMod.val_lt (e2 q).1; omega
          exact Nat.div_lt_of_lt_mul hlt
        have hb_cases : b = 0 ∨ b = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hb_lt)
        have hs_mod : s % 2 = if node.val % 2 = 1 then 0 else 1 := by
          have h1' : (e2 q).1 = ZMod.cast q := (dihedralShiftCRT_cast k l hk hodd q).1
          have h2' : (e2 q).1.val % 2 = q.val % 2 := by
            rw [h1', zmod_cast_val_mod_eq' hdvd_2k1_2m, Nat.mod_mod_of_dvd _ hdvd_2_2k1]
          have hs' : s % 2 = (e2 q).1.val % 2 := Nat.mod_mod_of_dvd _ hM2
          exact hs'.trans (h2'.trans hq_mod)
        have hb_eq : ((if b = 0 then node.val - 1 else 2 * r - node.val) + s) % 2 = b := by
          rcases Nat.mod_two_eq_zero_or_one node.val with hp | hp
          · simp only [hp, zero_ne_one, ↓reduceIte] at hs_mod
            rcases hb_cases with hb0 | hb1
            · simp only [hb0, ↓reduceIte]; omega
            · simp only [hb1, one_ne_zero, ↓reduceIte]; omega
          · simp only [hp, ↓reduceIte] at hs_mod
            rcases hb_cases with hb0 | hb1
            · simp only [hb0, ↓reduceIte]; omega
            · simp only [hb1, one_ne_zero, ↓reduceIte]; omega
        have hnode_eq : (if ((if b = 0 then node.val - 1 else 2 * r - node.val) + s) % 2 = 0
            then (if b = 0 then node.val - 1 else 2 * r - node.val) + 1
            else 2 * r - (if b = 0 then node.val - 1 else 2 * r - node.val)) = node.val := by
          rw [hb_eq]
          rcases hb_cases with hb0 | hb1
          · simp only [hb0, ↓reduceIte]; omega
          · simp only [hb1, one_ne_zero, ↓reduceIte]; omega
        have hbs_cast : (((((if b = 0 then node.val - 1 else 2 * r - node.val) + s) % 2 * M + s :
            ℕ) : ZMod (2 ^ (k - 1)))) = (e2 q).1 := by
          rw [hb_eq, show b * M + s = (e2 q).1.val by
            dsimp [b, s]; rw [mul_comm, Nat.div_add_mod], ZMod.natCast_zmod_val]
        rw [hbs_cast, e2.symm_apply_apply]
        ext <;> dsimp
        · exact hnode_eq
        · rw [hq_idx, neg_neg]
  { toFun := dihedralShiftFwd k r l hk hr hodd
    invFun := dihedralShiftInv k r l hk hr hodd
    left_inv := hleft
    right_inv := hright }

private lemma dihedralShiftVertEquiv_apply (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (x : ShiftVertex (DihedralSmallVertex k r) l) :
    dihedralShiftVertEquiv k r l hk hr hodd x = dihedralShiftFwd k r l hk hr hodd x := rfl

private lemma dihedralShift_color_twoDim (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (t : Fin (2 * r)) (s : Fin (2 ^ (k - 2))) (y : ZMod l) :
    affineDColoring r hr (dihedralShiftVertEquiv k r l hk hr hodd ⟨.twoDim t s, y⟩).node =
      decide (s.val % 2 = 0) := by
  change (if _ then _ else _) = _
  have hge1 : 1 ≤ if (t.val + s.val) % 2 = 0 then t.val + 1 else 2 * r - t.val := by
    split_ifs <;> omega
  have hle2r : (if (t.val + s.val) % 2 = 0 then t.val + 1 else 2 * r - t.val) ≤ 2 * r := by
    split_ifs <;> omega
  dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]
  split_ifs with hp <;> refine Bool.eq_iff_iff.mpr ?_ <;> simp <;> omega

private lemma dihedralShift_oneDim_shift (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (i : Fin (2 ^ k)) (y : ZMod l) (b : ℕ) (s : Fin (2 ^ (k - 2)))
    (hp : b = 0 ∨ b = 1) (hi_mod : (i.val : ZMod (2 ^ (k - 1))) =
      ((b * 2 ^ (k - 2) + s.val + 1 +
        (if s.val % 2 = 0 then 0 else 2 ^ (k - 2)) : ℕ) : ZMod (2 ^ (k - 1)))) :
    let q₂ : ZMod (2 * (2 ^ (k - 2) * l)) :=
      (dihedralShiftCRT k l hk hodd).symm
        (((b * 2 ^ (k - 2) + s.val : ℕ) : ZMod (2 ^ (k - 1))), y)
    (dihedralShiftVertEquiv k r l hk hr hodd ⟨.oneDim i, y + 1⟩).idx =
      -(((q₂.val + 1) / 2 : ℕ) : ZMod (2 ^ (k - 2) * l)) -
        (if s.val % 2 = 0 then 1 else 0) ∧
    ((s.val % 2 = 0 →
        (dihedralShiftVertEquiv k r l hk hr hodd ⟨.oneDim i, y + 1⟩).node =
          ⟨if i.val / 2 ^ (k - 1) = 0 then 0 else 2 * r + 2,
            by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩) ∧
      (s.val % 2 = 1 →
        (dihedralShiftVertEquiv k r l hk hr hodd ⟨.oneDim i, y + 1⟩).node =
          ⟨if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3,
            by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩)) := by
  intro q₂
  have hm_pos : 0 < 2 ^ (k - 2) * l := mul_pos (Nat.two_pow_pos _) hodd.pos
  have h2M : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := dihedralShift_h2M k hk
  have h2h : 2 * (2 ^ (k - 3) * l) = 2 ^ (k - 2) * l := dihedralShift_h2h k l hk
  have hM_even : 2 ^ (k - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dihedralShift_hM2 k hk)
  have hdvd_2_2k1 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
  let _ : NeZero l := ⟨hodd.pos.ne'⟩
  let _ : NeZero (2 ^ (k - 2) * l) := ⟨hm_pos.ne'⟩
  let _ : NeZero (2 * (2 ^ (k - 2) * l)) := ⟨by omega⟩
  let _ : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hi2 : i.val % 2 = (s.val + 1) % 2 := by
    rw [← Nat.mod_mod_of_dvd i.val hdvd_2_2k1, ← ZMod.val_natCast (n := 2 ^ (k - 1)) i.val,
      hi_mod, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd_2_2k1]
    rcases hp with rfl | rfl <;> split_ifs <;> omega
  have hq2_mod : q₂.val % 2 = s.val % 2 := by
    have hbm : b * 2 ^ (k - 2) + s.val < 2 ^ (k - 1) := by
      have := s.isLt; rcases hp with rfl | rfl <;> omega
    dsimp only [q₂]
    rw [dihedralShiftCRT_val_mod2, ZMod.val_natCast_of_lt hbm]
    rcases hp with rfl | rfl <;> omega
  rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
  · have hi1 : i.val % 2 = 1 := by omega
    have hq₁ : (dihedralShiftCRT k l hk hodd).symm ((i.val : ZMod (2 ^ (k - 1))), y + 1) =
        q₂ + 1 := by
      rw [hi_mod, hs0, ite_eq_left rfl, add_zero, Nat.cast_add, Nat.cast_one,
        dihedralShiftCRT_add_one]
    have hstep := zmod_two_mul_add_one_even' hm_pos q₂ (hq2_mod.trans hs0)
    have hdiv_q : (q₂.val + 1) / 2 = q₂.val / 2 := by omega
    refine ⟨?_, ⟨fun _ ↦ ?_, fun h ↦ by omega⟩⟩
    · dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]
      rw [ite_eq_left hi1]; dsimp only
      rw [hs0, ite_eq_left rfl, hq₁, hstep.2, hdiv_q]; ring
    · dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]; rw [ite_eq_left hi1]
  · have hi0 : i.val % 2 = 0 := by omega
    have hi_ne : i.val % 2 ≠ 1 := by omega
    have hs_ne : s.val % 2 ≠ 0 := by omega
    have hq₁ : (dihedralShiftCRT k l hk hodd).symm ((i.val : ZMod (2 ^ (k - 1))), y + 1) =
        q₂ + 1 + ((2 ^ (k - 2) * l : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) := by
      rw [hi_mod, ite_eq_right hs_ne, ← dihedralShiftCRT_M_zero k l hk hodd]
      dsimp only [q₂]
      rw [← dihedralShiftCRT_add_one k l hk hodd, ← map_add (dihedralShiftCRT k l hk hodd).symm]
      congr 1; refine Prod.ext ?_ (by simp)
      dsimp only [Prod.fst_add]; push_cast; ring
    have hstep1 := zmod_two_mul_add_one_odd' hm_pos q₂ (hq2_mod.trans hs1)
    have hstep2 := zmod_two_mul_add_two_mul' hm_pos (h := 2 ^ (k - 3) * l) (q₂ + 1) hstep1.1
    have hm_2h : ((2 ^ (k - 2) * l : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) =
        ((2 * (2 ^ (k - 3) * l) : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) := by rw [h2h]
    have hq₁_div : (((q₂ + 1 + ((2 ^ (k - 2) * l : ℕ) : ZMod (2 * (2 ^ (k - 2) * l)))).val / 2 :
        ℕ) : ZMod (2 ^ (k - 2) * l)) =
        (((q₂.val + 1) / 2 : ℕ) : ZMod (2 ^ (k - 2) * l)) +
          ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l)) := by
      have heven := hstep1.1
      rw [hm_2h, hstep2.2, show (q₂ + 1).val / 2 = ((q₂ + 1).val + 1) / 2 by omega, hstep1.2]
    have hh2 : ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l)) +
        ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l)) = 0 := by
      rw [← Nat.cast_add, show 2 ^ (k - 3) * l + 2 ^ (k - 3) * l = 2 * (2 ^ (k - 3) * l) by ring,
        h2h, ZMod.natCast_self]
    refine ⟨?_, ⟨fun h ↦ by omega, fun _ ↦ ?_⟩⟩
    · dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]
      rw [ite_eq_right hi_ne]; dsimp only
      rw [ite_eq_right hs_ne, hq₁, hq₁_div]
      linear_combination -hh2
    · dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]; rw [ite_eq_right hi_ne]

private lemma dihedralShift_norm_oneDim (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (i : Fin (2 ^ k)) (y : ZMod l) :
    let hk2 : 2 ≤ k := by omega
    let v₀ : ShiftVertex (DihedralSmallVertex k r) l :=
      ⟨dihedralNormVertex k r hk2 hr 1 (i.val + 1) le_rfl (by omega), y + 1⟩
    let q₀ : ZMod (2 * (2 ^ (k - 2) * l)) :=
      (dihedralShiftCRT k l hk hodd).symm ((i.val : ZMod (2 ^ (k - 1))), y)
    (i.val % 2 = 1 →
      dihedralShiftVertEquiv k r l hk hr hodd v₀ =
        ⟨⟨1, by rw [AffineDynkinType.nodes_D]; omega⟩,
          -(((q₀.val + 1) / 2 : ℕ) : ZMod (2 ^ (k - 2) * l))⟩) ∧
    (i.val % 2 = 0 →
      dihedralShiftVertEquiv k r l hk hr hodd v₀ =
        ⟨⟨2 * r, by rw [AffineDynkinType.nodes_D]; omega⟩,
          -((q₀.val / 2 : ℕ) : ZMod (2 ^ (k - 2) * l)) -
            ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l)) - 1⟩) := by
  intro hk2 v₀ q₀
  have hM_pos : 0 < 2 ^ (k - 2) := Nat.two_pow_pos _
  have hm_pos : 0 < 2 ^ (k - 2) * l := mul_pos hM_pos hodd.pos
  have h2M : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := dihedralShift_h2M k hk
  have h4M : 4 * 2 ^ (k - 2) = 2 ^ k := dihedralShift_h4M k hk
  have h2h : 2 * (2 ^ (k - 3) * l) = 2 ^ (k - 2) * l := dihedralShift_h2h k l hk
  have hM_even : 2 ^ (k - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dihedralShift_hM2 k hk)
  have hdvd_2_2k1 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
  let _ : NeZero l := ⟨hodd.pos.ne'⟩
  let _ : NeZero (2 ^ (k - 2) * l) := ⟨hm_pos.ne'⟩
  let _ : NeZero (2 * (2 ^ (k - 2) * l)) := ⟨by omega⟩
  let _ : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hcases := dihedralSmall_oneDim_target_cases k r hk2 hr i
  have hq0_mod : q₀.val % 2 = i.val % 2 := by
    dsimp only [q₀]
    rw [dihedralShiftCRT_val_mod2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd_2_2k1]
  have hmod_add (a c d : ℕ) (heq : a + d * (2 * 2 ^ (k - 2)) = c) : a ≡ c [MOD 2 ^ (k - 1)] := by
    rw [← h2M]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      have := congrArg (fun n : ℕ ↦ (n : ZMod (2 * 2 ^ (k - 2)))) heq
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using this)
  have haux (t' s' : ℕ) (ht' : t' < 2 * r) (hs' : s' < 2 ^ (k - 2))
      (hv_eq : v₀.fst = .twoDim ⟨t', ht'⟩ ⟨s', hs'⟩)
      (hb_even : i.val % 2 = 1 → (t' + s') % 2 * 2 ^ (k - 2) + s' ≡ i.val + 1 [MOD 2 ^ (k - 1)] ∧
        (if (t' + s') % 2 = 0 then t' + 1 else 2 * r - t') = 1)
      (hb_odd : i.val % 2 = 0 →
        (t' + s') % 2 * 2 ^ (k - 2) + s' ≡ i.val + 1 + 2 ^ (k - 2) [MOD 2 ^ (k - 1)] ∧
        (if (t' + s') % 2 = 0 then t' + 1 else 2 * r - t') = 2 * r) :
      (i.val % 2 = 1 →
        dihedralShiftVertEquiv k r l hk hr hodd v₀ =
          ⟨⟨1, by rw [AffineDynkinType.nodes_D]; omega⟩,
            -(((q₀.val + 1) / 2 : ℕ) : ZMod (2 ^ (k - 2) * l))⟩) ∧
      (i.val % 2 = 0 →
        dihedralShiftVertEquiv k r l hk hr hodd v₀ =
          ⟨⟨2 * r, by rw [AffineDynkinType.nodes_D]; omega⟩,
            -((q₀.val / 2 : ℕ) : ZMod (2 ^ (k - 2) * l)) -
              ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l)) - 1⟩) := by
    have hv₀_eq : v₀ = ⟨.twoDim ⟨t', ht'⟩ ⟨s', hs'⟩, y + 1⟩ := ShiftVertex.ext hv_eq rfl
    refine ⟨fun hi1 ↦ ?_, fun hi0 ↦ ?_⟩
    · obtain ⟨hmod, hnode⟩ := hb_even hi1
      have hq_eq : (dihedralShiftCRT k l hk hodd).symm
          ((((t' + s') % 2 * 2 ^ (k - 2) + s' : ℕ) : ZMod (2 ^ (k - 1))), y + 1) = q₀ + 1 := by
        dsimp only [q₀]; rw [← dihedralShiftCRT_add_one k l hk hodd]
        congr 1; refine Prod.ext ?_ rfl
        have h1 : (((t' + s') % 2 * 2 ^ (k - 2) + s' : ℕ) : ZMod (2 ^ (k - 1))) =
            ((i.val + 1 : ℕ) : ZMod (2 ^ (k - 1))) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        simpa [Nat.cast_add] using h1
      have hstep := zmod_two_mul_add_one_odd' hm_pos q₀ (hq0_mod.trans hi1)
      rw [hv₀_eq]; dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]
      rw [hq_eq, hstep.2]
      exact ARTwistedVertex.ext (Fin.ext hnode) rfl
    · obtain ⟨hmod, hnode⟩ := hb_odd hi0
      have hq_eq : (dihedralShiftCRT k l hk hodd).symm
          ((((t' + s') % 2 * 2 ^ (k - 2) + s' : ℕ) : ZMod (2 ^ (k - 1))), y + 1) =
          q₀ + ((2 * (2 ^ (k - 3) * l) : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) + 1 := by
        have hm_eq : ((2 * (2 ^ (k - 3) * l) : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) =
            ((2 ^ (k - 2) * l : ℕ) : ZMod (2 * (2 ^ (k - 2) * l))) := by rw [h2h]
        rw [hm_eq, ← dihedralShiftCRT_M_zero k l hk hodd, add_comm q₀ _, add_assoc]
        dsimp only [q₀]
        rw [← dihedralShiftCRT_add_one k l hk hodd, ← map_add (dihedralShiftCRT k l hk hodd).symm]
        congr 1; refine Prod.ext ?_ (by simp)
        have h1 : (((t' + s') % 2 * 2 ^ (k - 2) + s' : ℕ) : ZMod (2 ^ (k - 1))) =
            ((i.val + 1 + 2 ^ (k - 2) : ℕ) : ZMod (2 ^ (k - 1))) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        dsimp only [Prod.fst_add]; rw [h1]; push_cast; ring
      have hstep1 := zmod_two_mul_add_two_mul' hm_pos (h := 2 ^ (k - 3) * l) q₀ (hq0_mod.trans hi0)
      have hstep2 := zmod_two_mul_add_one_even' hm_pos
        (q₀ + ((2 * (2 ^ (k - 3) * l) : ℕ) : ZMod (2 * (2 ^ (k - 2) * l)))) hstep1.1
      rw [hv₀_eq]; dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]
      rw [hq_eq, hstep2.2, hstep1.2]
      refine ARTwistedVertex.ext (Fin.ext hnode) ?_; dsimp only; ring
  rcases lt_or_ge (i.val + 1) (2 ^ (k - 2)) with h1 | h1
  · refine haux 0 (i.val + 1) (by omega) h1 (hcases.1 h1) (fun hi1 ↦ ?_) (fun hi0 ↦ ?_)
    · rw [show (0 + (i.val + 1)) % 2 = 0 by omega, zero_mul, zero_add]; exact ⟨rfl, rfl⟩
    · rw [show (0 + (i.val + 1)) % 2 = 1 by omega, one_mul, add_comm]; exact ⟨rfl, by simp⟩
  · rcases lt_or_ge (i.val + 1) (2 * 2 ^ (k - 2)) with h2 | h2
    · let j : Fin (2 ^ (k - 2)) := ⟨i.val + 1 - 2 ^ (k - 2), by omega⟩
      refine haux (2 * r - 1) j.val (by omega) j.isLt (hcases.2.1 j (by dsimp [j]; omega))
        (fun hi1 ↦ ?_) (fun hi0 ↦ ?_)
      · rw [show (2 * r - 1 + j.val) % 2 = 1 by dsimp [j]; omega, one_mul,
          show 2 ^ (k - 2) + j.val = i.val + 1 by dsimp [j]; omega]
        exact ⟨rfl, by simp; omega⟩
      · rw [show (2 * r - 1 + j.val) % 2 = 0 by dsimp [j]; omega, zero_mul, zero_add]
        exact ⟨hmod_add _ _ 1 (by dsimp [j]; omega), by simp; omega⟩
    · rcases lt_or_ge (i.val + 1) (3 * 2 ^ (k - 2)) with h3 | h3
      · let j : Fin (2 ^ (k - 2)) := ⟨i.val + 1 - 2 * 2 ^ (k - 2), by omega⟩
        refine haux 0 j.val (by omega) j.isLt (hcases.2.2.1 j (by dsimp [j]; omega))
          (fun hi1 ↦ ?_) (fun hi0 ↦ ?_)
        · rw [show (0 + j.val) % 2 = 0 by dsimp [j]; omega, zero_mul, zero_add]
          exact ⟨hmod_add _ _ 1 (by dsimp [j]; omega), rfl⟩
        · rw [show (0 + j.val) % 2 = 1 by dsimp [j]; omega, one_mul]
          exact ⟨hmod_add _ _ 1 (by dsimp [j]; omega), by simp⟩
      · have hi_le4 : i.val + 1 ≤ 4 * 2 ^ (k - 2) := by have := i.isLt; omega
        rcases lt_or_eq_of_le hi_le4 with h4 | h4
        · let j : Fin (2 ^ (k - 2)) := ⟨i.val + 1 - 3 * 2 ^ (k - 2), by omega⟩
          refine haux (2 * r - 1) j.val (by omega) j.isLt
            (hcases.2.2.2.1 j (by dsimp [j]; omega)) (fun hi1 ↦ ?_) (fun hi0 ↦ ?_)
          · rw [show (2 * r - 1 + j.val) % 2 = 1 by dsimp [j]; omega, one_mul]
            exact ⟨hmod_add _ _ 1 (by dsimp [j]; omega), by simp; omega⟩
          · rw [show (2 * r - 1 + j.val) % 2 = 0 by dsimp [j]; omega, zero_mul, zero_add]
            exact ⟨hmod_add _ _ 2 (by dsimp [j]; omega), by simp; omega⟩
        · refine haux 0 0 (by omega) hM_pos (hcases.2.2.2.2 (h4.trans h4M))
            (fun _ ↦ ?_) (fun hi0 ↦ absurd hi0 (by omega))
          rw [add_zero, Nat.zero_mod, zero_mul, zero_add]
          exact ⟨hmod_add _ _ 2 (by omega), rfl⟩

private lemma dihedralShift_norm_two (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (t : Fin (2 * r)) (s : Fin (2 ^ (k - 2))) (y : ZMod l)
    (t' : ℕ) (ht1 : 1 ≤ t') (ht2 : t' ≤ 2 * r) (ht_par : t' % 2 = t.val % 2) :
    let hk2 : 2 ≤ k := by omega
    let w : ShiftVertex (DihedralSmallVertex k r) l :=
      ⟨dihedralNormVertex k r hk2 hr t' (s.val + 1) ht1 ht2, y + 1⟩
    let u : ShiftVertex (DihedralSmallVertex k r) l := ⟨.twoDim t s, y⟩
    (dihedralShiftVertEquiv k r l hk hr hodd w).node =
        ⟨if (t.val + s.val) % 2 = 0 then t' else 2 * r + 1 - t',
          by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩ ∧
    (dihedralShiftVertEquiv k r l hk hr hodd w).idx =
      (dihedralShiftVertEquiv k r l hk hr hodd u).idx - (if s.val % 2 = 0 then 1 else 0) := by
  intro hk2 w u
  have hM_pos : 0 < 2 ^ (k - 2) := Nat.two_pow_pos _
  have hm_pos : 0 < 2 ^ (k - 2) * l := mul_pos hM_pos hodd.pos
  have h2M : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := dihedralShift_h2M k hk
  have hM_even : 2 ^ (k - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dihedralShift_hM2 k hk)
  let _ : NeZero l := ⟨hodd.pos.ne'⟩
  let _ : NeZero (2 ^ (k - 2) * l) := ⟨hm_pos.ne'⟩
  let _ : NeZero (2 * (2 ^ (k - 2) * l)) := ⟨by omega⟩
  let _ : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  let b := (t.val + s.val) % 2
  let q : ZMod (2 * (2 ^ (k - 2) * l)) :=
    (dihedralShiftCRT k l hk hodd).symm (((b * 2 ^ (k - 2) + s.val : ℕ) : ZMod (2 ^ (k - 1))), y)
  have hb2 : b = 0 ∨ b = 1 := by dsimp [b]; omega
  have hbm_lt : b * 2 ^ (k - 2) + s.val < 2 ^ (k - 1) := by
    have hs := s.isLt; rcases hb2 with hb' | hb' <;> rw [hb'] <;> omega
  have hq_mod : q.val % 2 = s.val % 2 := by
    dsimp only [q]; rw [dihedralShiftCRT_val_mod2, ZMod.val_natCast_of_lt hbm_lt]
    rcases hb2 with hb' | hb' <;> rw [hb'] <;> omega
  have hw_eq : ∀ (a : ℕ) (ha : a < 2 * r) (c : ℕ) (hc : c < 2 ^ (k - 2))
      (hfeq : w.fst = .twoDim ⟨a, ha⟩ ⟨c, hc⟩)
      (hb_eq : (a + c) % 2 * 2 ^ (k - 2) + c ≡ b * 2 ^ (k - 2) + s.val + 1 [MOD 2 ^ (k - 1)])
      (hn_eq : (if (a + c) % 2 = 0 then a + 1 else 2 * r - a) =
        if b = 0 then t' else 2 * r + 1 - t'),
      (dihedralShiftVertEquiv k r l hk hr hodd w).node =
          ⟨if b = 0 then t' else 2 * r + 1 - t',
            by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩ ∧
      (dihedralShiftVertEquiv k r l hk hr hodd w).idx =
        (dihedralShiftVertEquiv k r l hk hr hodd u).idx - (if s.val % 2 = 0 then 1 else 0) := by
    intro a ha c hc hfeq hb_eq hn_eq
    have hw_p : w = ⟨.twoDim ⟨a, ha⟩ ⟨c, hc⟩, y + 1⟩ := ShiftVertex.ext hfeq rfl
    have hq_next : (dihedralShiftCRT k l hk hodd).symm
        ((((a + c) % 2 * 2 ^ (k - 2) + c : ℕ) : ZMod (2 ^ (k - 1))), y + 1) = q + 1 := by
      dsimp only [q]; rw [← dihedralShiftCRT_add_one k l hk hodd]
      congr 1; refine Prod.ext ?_ rfl
      have := (ZMod.natCast_eq_natCast_iff _ _ (2 ^ (k - 1))).mpr hb_eq
      simpa [Nat.cast_add, Nat.cast_mul] using this
    refine ⟨Fin.ext (by
      rw [hw_p]; dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd]; exact hn_eq), ?_⟩
    rw [hw_p]; dsimp only [dihedralShiftVertEquiv_apply, dihedralShiftFwd, u]
    rw [hq_next]
    rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
    · have hstep := zmod_two_mul_add_one_even' hm_pos q (hq_mod.trans hs0)
      have hqdiv : (q.val + 1) / 2 = q.val / 2 := by omega
      rw [hs0, ite_eq_left rfl, hstep.2, hqdiv]; ring
    · have hstep := zmod_two_mul_add_one_odd' hm_pos q (hq_mod.trans hs1)
      rw [hs1, ite_eq_right (by decide), hstep.2]; ring
  rcases lt_or_eq_of_le (show s.val + 1 ≤ 2 ^ (k - 2) from s.isLt) with hs_lt | hs_eq
  · have hdiv0 : (s.val + 1) / 2 ^ (k - 2) = 0 := Nat.div_eq_of_lt hs_lt
    have hmod0 : (s.val + 1) % 2 ^ (k - 2) = s.val + 1 := Nat.mod_eq_of_lt hs_lt
    have hnorm : w.fst = .twoDim ⟨t' - 1, by omega⟩ ⟨s.val + 1, hs_lt⟩ := by
      dsimp only [w]; rw [dihedralNormVertex_def]
      simp only [hdiv0, Nat.zero_mod, ↓reduceIte, hmod0]
    refine hw_eq (t' - 1) (by omega) (s.val + 1) hs_lt hnorm ?_ ?_
    · rw [show (t' - 1 + (s.val + 1)) % 2 = b by dsimp [b]; omega]; rfl
    · rw [show (t' - 1 + (s.val + 1)) % 2 = b by dsimp [b]; omega]
      rcases hb2 with hb0 | hb1
      · simp only [hb0, ↓reduceIte]; omega
      · simp only [hb1, one_ne_zero, ↓reduceIte]; omega
  · have hdiv1 : (s.val + 1) / 2 ^ (k - 2) = 1 := by rw [hs_eq, Nat.div_self hM_pos]
    have hmod1 : (s.val + 1) % 2 ^ (k - 2) = 0 := by rw [hs_eq, Nat.mod_self]
    have hnorm : w.fst = .twoDim ⟨2 * r - t', by omega⟩ ⟨0, hM_pos⟩ := by
      dsimp only [w]; rw [dihedralNormVertex_def]
      simp only [hdiv1, show 1 % 2 = 1 by decide, one_ne_zero, ↓reduceIte, hmod1]
      exact congrArg₂ DihedralSmallVertex.twoDim (Fin.ext (by simp; omega)) rfl
    have hs_odd : s.val % 2 = 1 := by omega
    refine hw_eq (2 * r - t') (by omega) 0 hM_pos hnorm ?_ ?_
    · have hpar1 : (2 * r - t' + 0) % 2 = t' % 2 := by omega
      have hpar2 : b = (t' + 1) % 2 := by dsimp [b]; omega
      rw [hpar1, add_assoc, hs_eq]
      rcases Nat.mod_two_eq_zero_or_one t' with ht0 | ht1
      · have hb1 : b = 1 := by omega
        rw [ht0, hb1, zero_mul, zero_add, one_mul, ← h2M]
        change 0 % (2 * 2 ^ (k - 2)) = (2 ^ (k - 2) + 2 ^ (k - 2)) % (2 * 2 ^ (k - 2))
        rw [Nat.zero_mod, show 2 ^ (k - 2) + 2 ^ (k - 2) = 2 * 2 ^ (k - 2) by ring, Nat.mod_self]
      · have hb0 : b = 0 := by omega
        rw [ht1, hb0, one_mul, add_zero, zero_mul, zero_add]
    · have hpar1 : (2 * r - t' + 0) % 2 = t' % 2 := by omega
      have hpar2 : b = (t' + 1) % 2 := by dsimp [b]; omega
      rw [hpar1]
      rcases Nat.mod_two_eq_zero_or_one t' with ht0 | ht1
      · rw [ht0, show b = 1 by omega]; simp; omega
      · rw [ht1, show b = 0 by omega]; simp; omega

private lemma dihedralShift_adj_D_iff (r : ℕ) (hr : 1 ≤ r)
    (x y : Fin (AffineDynkinType.D (2 * r + 3)).nodes) :
    (AffineDynkinType.D (2 * r + 3)).graph.Adj x y ↔
      ((x : ℕ) + 1 = (y : ℕ) ∧ (y : ℕ) ≤ 2 * r + 1) ∨
      ((y : ℕ) + 1 = (x : ℕ) ∧ (x : ℕ) ≤ 2 * r + 1) ∨
      ((x : ℕ) = 1 ∧ (y : ℕ) = 2 * r + 2) ∨ ((y : ℕ) = 1 ∧ (x : ℕ) = 2 * r + 2) ∨
      ((x : ℕ) = 2 * r ∧ (y : ℕ) = 2 * r + 3) ∨
      ((y : ℕ) = 2 * r ∧ (x : ℕ) = 2 * r + 3) := by
  simpa using AffineDynkinType.graph_D_adj (n := 2 * r + 3) (by omega) (i := x) (j := y)

private lemma dihedralShift_adj_iff_oneDim (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (i : Fin (2 ^ k)) (y : ZMod l) (v : ShiftVertex (DihedralSmallVertex k r) l) :
    (dihedralSmallAdj k r (by omega) hr (.oneDim i) v.fst ∧ v.snd = y + 1) ↔
      ((AffineDynkinType.D (2 * r + 3)).graph.Adj
          (dihedralShiftVertEquiv k r l hk hr hodd ⟨.oneDim i, y⟩).node
          (dihedralShiftVertEquiv k r l hk hr hodd v).node ∧
        (dihedralShiftVertEquiv k r l hk hr hodd ⟨.oneDim i, y⟩).idx =
          (dihedralShiftVertEquiv k r l hk hr hodd v).idx +
            (if affineDColoring r hr
              (dihedralShiftVertEquiv k r l hk hr hodd ⟨.oneDim i, y⟩).node then 1 else 0)) := by
  have hk2 : 2 ≤ k := by omega
  let eVert := dihedralShiftVertEquiv k r l hk hr hodd
  let v₀ : ShiftVertex (DihedralSmallVertex k r) l :=
    ⟨dihedralNormVertex k r hk2 hr 1 (i.val + 1) le_rfl (by omega), y + 1⟩
  have hv0_p : dihedralSmallAdj k r hk2 hr (.oneDim i) v₀.fst ∧ v₀.snd = y + 1 :=
    ⟨by rw [dihedralSmallAdj_oneDim], rfl⟩
  have he0 := dihedralShift_norm_oneDim k r l hk hr hodd i y
  have hfwd_v0 : (AffineDynkinType.D (2 * r + 3)).graph.Adj (eVert ⟨.oneDim i, y⟩).node
      (eVert v₀).node ∧
      (eVert ⟨.oneDim i, y⟩).idx = (eVert v₀).idx +
        (if affineDColoring r hr (eVert ⟨.oneDim i, y⟩).node then 1 else 0) := by
    rcases Nat.mod_two_eq_zero_or_one i.val with hip | hip
    · have hip1 : i.val % 2 ≠ 1 := by omega
      have hev := he0.2 hip
      have hu_val : (eVert ⟨.oneDim i, y⟩).node.val =
          if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3 := by
        dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]; rw [ite_eq_right hip1]
      have hc_u : affineDColoring r hr (eVert ⟨.oneDim i, y⟩).node = true := by
        change (if (eVert ⟨.oneDim i, y⟩).node.val ≤ 2 * r + 1 then
          decide ((eVert ⟨.oneDim i, y⟩).node.val % 2 = 1)
          else if (eVert ⟨.oneDim i, y⟩).node.val = 2 * r + 2 then false else true) = true
        rw [hu_val]
        by_cases hd : i.val / 2 ^ (k - 1) = 0
        · rw [ite_eq_left hd]; simp [show (2 * r + 1) % 2 = 1 by omega]
        · rw [ite_eq_right hd, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hidx_u : (eVert ⟨.oneDim i, y⟩).idx =
          -(((dihedralShiftCRT k l hk hodd).symm ((i.val : ZMod (2 ^ (k - 1))), y)).val / 2 : ℕ) -
            ((2 ^ (k - 3) * l : ℕ) : ZMod (2 ^ (k - 2) * l)) := by
        dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]; rw [ite_eq_right hip1]
      refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_, ?_⟩
      · have hev_val : (eVert v₀).node.val = 2 * r := congrArg (fun x ↦ x.node.val) hev
        dsimp only [Fin.val_eq_val] at *
        rw [hu_val, hev_val]; split_ifs <;> omega
      · rw [hc_u, ite_eq_left rfl, hidx_u, hev]; dsimp only; ring
    · have hev := he0.1 hip
      have hu_val : (eVert ⟨.oneDim i, y⟩).node.val =
          if i.val / 2 ^ (k - 1) = 0 then 0 else 2 * r + 2 := by
        dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]; rw [ite_eq_left hip]
      have hc_u : affineDColoring r hr (eVert ⟨.oneDim i, y⟩).node = false := by
        change (if (eVert ⟨.oneDim i, y⟩).node.val ≤ 2 * r + 1 then
          decide ((eVert ⟨.oneDim i, y⟩).node.val % 2 = 1)
          else if (eVert ⟨.oneDim i, y⟩).node.val = 2 * r + 2 then false else true) = false
        rw [hu_val]
        by_cases hd : i.val / 2 ^ (k - 1) = 0
        · rw [ite_eq_left hd]; simp
        · rw [ite_eq_right hd, ite_eq_right (by omega), ite_eq_left rfl]
      have hidx_u : (eVert ⟨.oneDim i, y⟩).idx =
          -((((dihedralShiftCRT k l hk hodd).symm ((i.val : ZMod (2 ^ (k - 1))), y)).val + 1) / 2 :
            ℕ) := by
        dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]; rw [ite_eq_left hip]
      refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_, ?_⟩
      · have hev_val : (eVert v₀).node.val = 1 := congrArg (fun x ↦ x.node.val) hev
        rw [hu_val, hev_val]; split_ifs <;> omega
      · rw [hc_u, ite_eq_right (by decide), add_zero, hidx_u, hev]
  constructor
  · rintro ⟨hadj, hys⟩
    rw [dihedralSmallAdj_oneDim] at hadj
    rw [show v = v₀ from ShiftVertex.ext hadj hys]; exact hfwd_v0
  · rintro ⟨hadj, hidx⟩
    change (AffineDynkinType.D (2 * r + 3)).graph.Adj
      (eVert ⟨.oneDim i, y⟩).node (eVert v).node at hadj
    have hD := (dihedralShift_adj_D_iff r hr _ _).mp hadj
    have hev_eq : eVert v = eVert v₀ := by
      ext
      · rcases Nat.mod_two_eq_zero_or_one i.val with hip | hip
        · have hip1 : i.val % 2 ≠ 1 := by omega
          have hev_val : (eVert v₀).node.val = 2 * r := congrArg (fun x ↦ x.node.val) (he0.2 hip)
          have hu_val : (eVert ⟨.oneDim i, y⟩).node.val =
              if i.val / 2 ^ (k - 1) = 0 then 2 * r + 1 else 2 * r + 3 := by
            dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]
            rw [ite_eq_right hip1]
          rw [hu_val] at hD; rw [hev_val]
          by_cases hd : i.val / 2 ^ (k - 1) = 0 <;> simp only [hd, ↓reduceIte] at hD <;> omega
        · have hev_val : (eVert v₀).node.val = 1 := congrArg (fun x ↦ x.node.val) (he0.1 hip)
          have hu_val : (eVert ⟨.oneDim i, y⟩).node.val =
              if i.val / 2 ^ (k - 1) = 0 then 0 else 2 * r + 2 := by
            dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]
            rw [ite_eq_left hip]
          rw [hu_val] at hD; rw [hev_val]
          by_cases hd : i.val / 2 ^ (k - 1) = 0 <;> simp only [hd, ↓reduceIte] at hD <;> omega
      · linear_combination hfwd_v0.2 - hidx
    rw [eVert.injective hev_eq]; exact hv0_p

private lemma dihedralShift_adj_iff_twoDim (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hodd : Odd l)
    (t : Fin (2 * r)) (s : Fin (2 ^ (k - 2))) (y : ZMod l)
    (v : ShiftVertex (DihedralSmallVertex k r) l) :
    (dihedralSmallAdj k r (by omega) hr (.twoDim t s) v.fst ∧ v.snd = y + 1) ↔
      ((AffineDynkinType.D (2 * r + 3)).graph.Adj
          (dihedralShiftVertEquiv k r l hk hr hodd ⟨.twoDim t s, y⟩).node
          (dihedralShiftVertEquiv k r l hk hr hodd v).node ∧
        (dihedralShiftVertEquiv k r l hk hr hodd ⟨.twoDim t s, y⟩).idx =
          (dihedralShiftVertEquiv k r l hk hr hodd v).idx +
            (if affineDColoring r hr
              (dihedralShiftVertEquiv k r l hk hr hodd ⟨.twoDim t s, y⟩).node then 1 else 0)) := by
  have hk2 : 2 ≤ k := by omega
  let eVert := dihedralShiftVertEquiv k r l hk hr hodd
  let M := 2 ^ (k - 2)
  let m := M * l
  let e2 := dihedralShiftCRT k l hk hodd
  have h2M : 2 * M = 2 ^ (k - 1) := dihedralShift_h2M k hk
  have h4M : 4 * M = 2 ^ k := dihedralShift_h4M k hk
  have hM_even : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dihedralShift_hM2 k hk)
  let _ : NeZero (2 ^ (k - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  set b := (t.val + s.val) % 2
  have hb_lt : b < 2 := Nat.mod_lt _ (by decide)
  have hcD := dihedralShift_color_twoDim k r l hk hr hodd t s y
  have hidx_u : (eVert ⟨.twoDim t s, y⟩).idx =
      -((((e2.symm (((b * M + s.val : ℕ) : ZMod (2 ^ (k - 1))), y)).val + 1) / 2 : ℕ) :
        ZMod m) := rfl
  by_cases ht0 : t.val = 0
  · have hb_val : b = s.val % 2 := by dsimp [b]; rw [ht0, zero_add]
    let i₁ : Fin (2 ^ k) := ⟨(s.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let i₂ : Fin (2 ^ k) :=
      ⟨(2 ^ (k - 1) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let v₁ : ShiftVertex (DihedralSmallVertex k r) l := ⟨.oneDim i₁, y + 1⟩
    let v₂ : ShiftVertex (DihedralSmallVertex k r) l := ⟨.oneDim i₂, y + 1⟩
    let v₃ : ShiftVertex (DihedralSmallVertex k r) l :=
      ⟨dihedralNormVertex k r hk2 hr 2 (s.val + 1) (by omega) (by omega), y + 1⟩
    have hs1_lt : s.val + 1 < 2 ^ (k - 1) := by have := s.isLt; omega
    have hi1_val : i₁.val = s.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hi2_val : i₂.val = 2 ^ (k - 1) + (s.val + 1) := Nat.mod_eq_of_lt (by omega)
    have hi1_div : i₁.val / 2 ^ (k - 1) = 0 := by rw [hi1_val]; exact Nat.div_eq_of_lt hs1_lt
    have hi2_div : i₂.val / 2 ^ (k - 1) = 1 := by
      rw [hi2_val, add_comm, Nat.add_div_right _ (NeZero.pos _), Nat.div_eq_of_lt hs1_lt]
    have hi1_mod : (i₁.val : ZMod (2 ^ (k - 1))) =
        ((b * M + s.val + 1 + (if s.val % 2 = 0 then 0 else M) : ℕ) : ZMod (2 ^ (k - 1))) := by
      rw [hi1_val, hb_val]
      rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
      · simp [hs0]
      · simp only [hs1, one_ne_zero, ↓reduceIte, one_mul]; rw [← h2M]
        have := congrArg (fun n : ℕ ↦ (n : ZMod (2 * M))) (show s.val + 1 + 2 * M =
          M + s.val + 1 + M by ring)
        simpa [Nat.cast_add, ZMod.natCast_self] using this
    have hi2_mod : (i₂.val : ZMod (2 ^ (k - 1))) =
        ((b * M + s.val + 1 + (if s.val % 2 = 0 then 0 else M) : ℕ) : ZMod (2 ^ (k - 1))) := by
      rw [hi2_val, Nat.cast_add, ZMod.natCast_self, zero_add, ← hi1_val, hi1_mod]
    have h1 := dihedralShift_oneDim_shift k r l hk hr hodd i₁ y b s (by omega) hi1_mod
    have h2 := dihedralShift_oneDim_shift k r l hk hr hodd i₂ y b s (by omega) hi2_mod
    have h3 := dihedralShift_norm_two k r l hk hr hodd t s y 2 (by omega) (by omega) (by omega)
    have hu_node : (eVert ⟨.twoDim t s, y⟩).node =
        ⟨if b = 0 then 1 else 2 * r, by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩ := by
      dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]
      exact Fin.ext (by dsimp only [Fin.val_mk, b]; split_ifs <;> omega)
    have hu_val : (eVert ⟨.twoDim t s, y⟩).node.val = if b = 0 then 1 else 2 * r :=
      congrArg Fin.val hu_node
    have hfwd123 : ∀ v' ∈ [v₁, v₂, v₃],
        (AffineDynkinType.D (2 * r + 3)).graph.Adj (eVert ⟨.twoDim t s, y⟩).node (eVert v').node ∧
        (eVert ⟨.twoDim t s, y⟩).idx = (eVert v').idx +
          (if affineDColoring r hr (eVert ⟨.twoDim t s, y⟩).node then 1 else 0) := by
      intro v' hv'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
          by rw [hcD, h1.1, hidx_u]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
        rw [hu_node]
        rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
        · rw [h1.2.1 hs0, hi1_div, show b = 0 by omega]; simp
        · rw [h1.2.2 hs1, hi1_div, show b = 1 by omega]; simp
      · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
          by rw [hcD, h2.1, hidx_u]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
        rw [hu_node]
        rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
        · rw [h2.2.1 hs0, hi2_div, show b = 0 by omega]; simp
        · rw [h2.2.2 hs1, hi2_div, show b = 1 by omega]; simp
      · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
          by rw [hcD, h3.2]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
        rw [hu_node, h3.1]; dsimp only [Fin.val_mk]; split_ifs <;> omega
    constructor
    · rintro ⟨hadj, hys⟩
      simp only [dihedralSmallAdj_twoDim, ht0, ↓reduceDIte] at hadj
      rcases hadj with h | h | h
      · rw [show v = v₁ from ShiftVertex.ext h hys]; exact hfwd123 v₁ (by simp)
      · rw [show v = v₂ from ShiftVertex.ext h hys]; exact hfwd123 v₂ (by simp)
      · rw [show v = v₃ from ShiftVertex.ext h hys]; exact hfwd123 v₃ (by simp)
    · rintro ⟨hadj, hidx⟩
      change (AffineDynkinType.D (2 * r + 3)).graph.Adj
        (eVert ⟨.twoDim t s, y⟩).node (eVert v).node at hadj
      have hD := (dihedralShift_adj_D_iff r hr _ _).mp hadj
      rw [hu_val] at hD
      have hmem : eVert v = eVert v₁ ∨ eVert v = eVert v₂ ∨ eVert v = eVert v₃ := by
        have mk (v' : ShiftVertex (DihedralSmallVertex k r) l) (hv' : v' ∈ [v₁, v₂, v₃])
            (hn : (eVert v).node.val = (eVert v').node.val) : eVert v = eVert v' :=
          ARTwistedVertex.ext (Fin.ext hn) (by linear_combination (hfwd123 v' hv').2 - hidx)
        rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
        · have hb0 : b = 0 := by omega
          simp only [hb0, ↓reduceIte] at hD
          rcases (show (eVert v).node.val = 0 ∨ (eVert v).node.val = 2 * r + 2 ∨
              (eVert v).node.val = 2 by omega) with hn | hn | hn
          · exact Or.inl (mk v₁ (by simp) (by rw [h1.2.1 hs0, hi1_div]; simpa using hn))
          · exact Or.inr (Or.inl (mk v₂ (by simp) (by rw [h2.2.1 hs0, hi2_div]; simpa using hn)))
          · exact Or.inr (Or.inr (mk v₃ (by simp)
              (by rw [h3.1]; dsimp only [Fin.val_mk]; rw [ite_eq_left hb0]; exact hn)))
        · have hb1 : b = 1 := by omega
          simp only [hb1, one_ne_zero, ↓reduceIte] at hD
          rcases (show (eVert v).node.val = 2 * r + 1 ∨ (eVert v).node.val = 2 * r + 3 ∨
              (eVert v).node.val = 2 * r - 1 by omega) with hn | hn | hn
          · exact Or.inl (mk v₁ (by simp) (by rw [h1.2.2 hs1, hi1_div]; simpa using hn))
          · exact Or.inr (Or.inl (mk v₂ (by simp) (by rw [h2.2.2 hs1, hi2_div]; simpa using hn)))
          · exact Or.inr (Or.inr (mk v₃ (by simp) (by
              rw [h3.1]; dsimp only [Fin.val_mk]
              rw [ite_eq_right (by omega : (t.val + s.val) % 2 ≠ 0)]; omega)))
      rcases hmem with h | h | h <;> rw [eVert.injective h]
      · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, v₁, i₁], rfl⟩
      · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, v₂, i₂], rfl⟩
      · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, v₃], rfl⟩
  · by_cases htr : t.val + 1 = 2 * r
    · have hb_val : b = (s.val + 1) % 2 := by dsimp [b]; omega
      let i₁ : Fin (2 ^ k) :=
        ⟨(M + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let i₂ : Fin (2 ^ k) :=
        ⟨(2 ^ (k - 1) + M + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let v₁ : ShiftVertex (DihedralSmallVertex k r) l := ⟨.oneDim i₁, y + 1⟩
      let v₂ : ShiftVertex (DihedralSmallVertex k r) l := ⟨.oneDim i₂, y + 1⟩
      let v₃ : ShiftVertex (DihedralSmallVertex k r) l :=
        ⟨dihedralNormVertex k r hk2 hr (2 * r - 1) (s.val + 1) (by omega) (by omega), y + 1⟩
      have hi1_val : i₁.val = M + s.val + 1 := Nat.mod_eq_of_lt (by have := s.isLt; omega)
      have hi1_mod : (i₁.val : ZMod (2 ^ (k - 1))) =
          ((b * M + s.val + 1 + (if s.val % 2 = 0 then 0 else M) : ℕ) : ZMod (2 ^ (k - 1))) := by
        rw [hi1_val, hb_val]
        rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
        · rw [show (s.val + 1) % 2 = 1 by omega]; simp [hs0]
        · rw [show (s.val + 1) % 2 = 0 by omega, ite_eq_right (by omega), zero_mul, zero_add]
          congr 1; ring
      have hi2_mod : (i₂.val : ZMod (2 ^ (k - 1))) =
          ((b * M + s.val + 1 + (if s.val % 2 = 0 then 0 else M) : ℕ) : ZMod (2 ^ (k - 1))) := by
        have hlt_or : 2 ^ (k - 1) + M + (s.val + 1) < 2 ^ k ∨
            2 ^ (k - 1) + M + (s.val + 1) = 2 ^ k := by have := s.isLt; omega
        rcases hlt_or with hlt | heq
        · have hi2_val : i₂.val = 2 ^ (k - 1) + M + (s.val + 1) := Nat.mod_eq_of_lt hlt
          rw [hi2_val, add_assoc, Nat.cast_add, ZMod.natCast_self, zero_add, ← add_assoc,
            ← hi1_val, hi1_mod]
        · have hi2_val : i₂.val = 0 := by simp [i₂, heq]
          have heq_m : s.val + 1 = M := by omega
          rw [hi2_val, Nat.cast_zero, hb_val, show (s.val + 1) % 2 = 0 by omega,
            ite_eq_right (by omega), zero_mul, zero_add, heq_m,
            show M + M = 2 ^ (k - 1) by omega, ZMod.natCast_self]
      have hdiv_lt (hs_lt : s.val + 1 < M) :
          i₁.val / 2 ^ (k - 1) = 0 ∧ i₂.val / 2 ^ (k - 1) = 1 := by
        have hi2_val : i₂.val = 2 ^ (k - 1) + M + (s.val + 1) := Nat.mod_eq_of_lt (by omega)
        rw [hi1_val, hi2_val]
        refine ⟨Nat.div_eq_of_lt (by omega), ?_⟩
        rw [add_assoc, add_comm (2 ^ (k - 1)), Nat.add_div_right _ (NeZero.pos _),
          Nat.div_eq_of_lt (by omega)]
      have hdiv_even (hs0 : s.val % 2 = 0) :
          i₁.val / 2 ^ (k - 1) = 0 ∧ i₂.val / 2 ^ (k - 1) = 1 :=
        hdiv_lt (by have := s.isLt; omega)
      have hdiv_odd (hs1 : s.val % 2 = 1) :
          (i₁.val / 2 ^ (k - 1) = 0 ∧ i₂.val / 2 ^ (k - 1) = 1) ∨
          (i₁.val / 2 ^ (k - 1) = 1 ∧ i₂.val / 2 ^ (k - 1) = 0) := by
        rcases lt_or_eq_of_le (show s.val + 1 ≤ M from s.isLt) with hlt | heq
        · exact Or.inl (hdiv_lt hlt)
        · right
          have hi1_eq : i₁.val = 2 ^ (k - 1) := by rw [hi1_val]; omega
          have hi2_eq : i₂.val = 0 := by
            dsimp [i₂]; rw [heq, ← h2M, ← h4M, show 2 * M + M + M = 4 * M by ring, Nat.mod_self]
          rw [hi1_eq, hi2_eq, Nat.div_self (NeZero.pos _), Nat.zero_div]; exact ⟨rfl, rfl⟩
      have h1 := dihedralShift_oneDim_shift k r l hk hr hodd i₁ y b s (by omega) hi1_mod
      have h2 := dihedralShift_oneDim_shift k r l hk hr hodd i₂ y b s (by omega) hi2_mod
      have h3 := dihedralShift_norm_two k r l hk hr hodd t s y (2 * r - 1) (by omega) (by omega)
        (by omega)
      have hu_node : (eVert ⟨.twoDim t s, y⟩).node =
          ⟨if b = 0 then 2 * r else 1,
            by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩ := by
        dsimp only [eVert, dihedralShiftVertEquiv_apply, dihedralShiftFwd]
        exact Fin.ext (by dsimp only [Fin.val_mk, b]; split_ifs <;> omega)
      have hu_val : (eVert ⟨.twoDim t s, y⟩).node.val = if b = 0 then 2 * r else 1 :=
        congrArg Fin.val hu_node
      have hfwd123 : ∀ v' ∈ [v₁, v₂, v₃],
          (AffineDynkinType.D (2 * r + 3)).graph.Adj (eVert ⟨.twoDim t s, y⟩).node
            (eVert v').node ∧
          (eVert ⟨.twoDim t s, y⟩).idx = (eVert v').idx +
            (if affineDColoring r hr (eVert ⟨.twoDim t s, y⟩).node then 1 else 0) := by
        intro v' hv'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl
        · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
            by rw [hcD, h1.1, hidx_u]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
          rw [hu_node]
          rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
          · obtain ⟨hd1, _⟩ := hdiv_even hs0; rw [h1.2.1 hs0, hd1, show b = 1 by omega]; simp
          · rcases hdiv_odd hs1 with ⟨hd1, _⟩ | ⟨hd1, _⟩ <;>
              rw [h1.2.2 hs1, hd1, show b = 0 by omega] <;> simp
        · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
            by rw [hcD, h2.1, hidx_u]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
          rw [hu_node]
          rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
          · obtain ⟨_, hd2⟩ := hdiv_even hs0; rw [h2.2.1 hs0, hd2, show b = 1 by omega]; simp
          · rcases hdiv_odd hs1 with ⟨_, hd2⟩ | ⟨_, hd2⟩ <;>
              rw [h2.2.2 hs1, hd2, show b = 0 by omega] <;> simp
        · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
            by rw [hcD, h3.2]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
          rw [hu_node, h3.1]; dsimp only [Fin.val_mk]; split_ifs <;> omega
      constructor
      · rintro ⟨hadj, hys⟩
        simp only [dihedralSmallAdj_twoDim, ht0, htr, ↓reduceDIte] at hadj
        rcases hadj with h | h | h
        · rw [show v = v₁ from ShiftVertex.ext h hys]; exact hfwd123 v₁ (by simp)
        · rw [show v = v₂ from ShiftVertex.ext h hys]; exact hfwd123 v₂ (by simp)
        · rw [show v = v₃ from ShiftVertex.ext h hys]; exact hfwd123 v₃ (by simp)
      · rintro ⟨hadj, hidx⟩
        change (AffineDynkinType.D (2 * r + 3)).graph.Adj
          (eVert ⟨.twoDim t s, y⟩).node (eVert v).node at hadj
        have hD := (dihedralShift_adj_D_iff r hr _ _).mp hadj
        rw [hu_val] at hD
        have hmem : eVert v = eVert v₁ ∨ eVert v = eVert v₂ ∨ eVert v = eVert v₃ := by
          have mk (v' : ShiftVertex (DihedralSmallVertex k r) l) (hv' : v' ∈ [v₁, v₂, v₃])
              (hn : (eVert v).node.val = (eVert v').node.val) : eVert v = eVert v' :=
            ARTwistedVertex.ext (Fin.ext hn) (by linear_combination (hfwd123 v' hv').2 - hidx)
          rcases Nat.mod_two_eq_zero_or_one s.val with hs0 | hs1
          · have hb1 : b = 1 := by omega
            obtain ⟨hd1, hd2⟩ := hdiv_even hs0
            simp only [hb1, one_ne_zero, ↓reduceIte] at hD
            rcases (show (eVert v).node.val = 0 ∨ (eVert v).node.val = 2 * r + 2 ∨
                (eVert v).node.val = 2 by omega) with hn | hn | hn
            · exact Or.inl (mk v₁ (by simp) (by rw [h1.2.1 hs0, hd1]; simpa using hn))
            · exact Or.inr (Or.inl (mk v₂ (by simp) (by rw [h2.2.1 hs0, hd2]; simpa using hn)))
            · exact Or.inr (Or.inr (mk v₃ (by simp) (by
                rw [h3.1]; dsimp only [Fin.val_mk]
                rw [ite_eq_right (by omega : (t.val + s.val) % 2 ≠ 0)]; omega)))
          · have hb0 : b = 0 := by omega
            simp only [hb0, ↓reduceIte] at hD
            rcases (show (eVert v).node.val = 2 * r + 1 ∨ (eVert v).node.val = 2 * r + 3 ∨
                (eVert v).node.val = 2 * r - 1 by omega) with hn | hn | hn
            · rcases hdiv_odd hs1 with ⟨hd1, _⟩ | ⟨_, hd2⟩
              · exact Or.inl (mk v₁ (by simp) (by rw [h1.2.2 hs1, hd1]; simpa using hn))
              · exact Or.inr (Or.inl (mk v₂ (by simp) (by rw [h2.2.2 hs1, hd2]; simpa using hn)))
            · rcases hdiv_odd hs1 with ⟨_, hd2⟩ | ⟨hd1, _⟩
              · exact Or.inr (Or.inl (mk v₂ (by simp) (by rw [h2.2.2 hs1, hd2]; simpa using hn)))
              · exact Or.inl (mk v₁ (by simp) (by rw [h1.2.2 hs1, hd1]; simpa using hn))
            · exact Or.inr (Or.inr (mk v₃ (by simp)
                (by rw [h3.1]; dsimp only [Fin.val_mk]; rw [ite_eq_left hb0]; exact hn)))
        rcases hmem with h | h | h <;> rw [eVert.injective h]
        · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, htr, v₁, i₁, M], rfl⟩
        · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, htr, v₂, i₂, M], rfl⟩
        · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, htr, v₃], rfl⟩
    · have ht_mid : 1 ≤ t.val ∧ t.val + 1 < 2 * r := by omega
      let v₁ : ShiftVertex (DihedralSmallVertex k r) l :=
        ⟨dihedralNormVertex k r hk2 hr t.val (s.val + 1) ht_mid.1 (by omega), y + 1⟩
      let v₂ : ShiftVertex (DihedralSmallVertex k r) l :=
        ⟨dihedralNormVertex k r hk2 hr (t.val + 2) (s.val + 1) (by omega) (by omega), y + 1⟩
      have h1 := dihedralShift_norm_two k r l hk hr hodd t s y t.val ht_mid.1 (by omega) rfl
      have h2 := dihedralShift_norm_two k r l hk hr hodd t s y (t.val + 2) (by omega) (by omega)
        (by omega)
      have hu_node : (eVert ⟨.twoDim t s, y⟩).node =
          ⟨if b = 0 then t.val + 1 else 2 * r - t.val,
            by rw [AffineDynkinType.nodes_D]; split_ifs <;> omega⟩ := rfl
      have hu_val : (eVert ⟨.twoDim t s, y⟩).node.val =
          if b = 0 then t.val + 1 else 2 * r - t.val := rfl
      have hfwd12 : ∀ v' ∈ [v₁, v₂],
          (AffineDynkinType.D (2 * r + 3)).graph.Adj (eVert ⟨.twoDim t s, y⟩).node
            (eVert v').node ∧
          (eVert ⟨.twoDim t s, y⟩).idx = (eVert v').idx +
            (if affineDColoring r hr (eVert ⟨.twoDim t s, y⟩).node then 1 else 0) := by
        intro v' hv'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
            by rw [hcD, h1.2]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
          rw [hu_node, h1.1]; dsimp only [Fin.val_mk]; split_ifs <;> omega
        · refine ⟨(dihedralShift_adj_D_iff r hr _ _).mpr ?_,
            by rw [hcD, h2.2]; simp only [decide_eq_true_eq]; split_ifs <;> ring⟩
          rw [hu_node, h2.1]; dsimp only [Fin.val_mk]; split_ifs <;> omega
      constructor
      · rintro ⟨hadj, hys⟩
        simp only [dihedralSmallAdj_twoDim, ht0, htr, ↓reduceDIte] at hadj
        rcases hadj with h | h
        · rw [show v = v₁ from ShiftVertex.ext h hys]; exact hfwd12 v₁ (by simp)
        · rw [show v = v₂ from ShiftVertex.ext h hys]; exact hfwd12 v₂ (by simp)
      · rintro ⟨hadj, hidx⟩
        change (AffineDynkinType.D (2 * r + 3)).graph.Adj
          (eVert ⟨.twoDim t s, y⟩).node (eVert v).node at hadj
        have hD := (dihedralShift_adj_D_iff r hr _ _).mp hadj
        rw [hu_val] at hD
        have hmem : eVert v = eVert v₁ ∨ eVert v = eVert v₂ := by
          have mk (v' : ShiftVertex (DihedralSmallVertex k r) l) (hv' : v' ∈ [v₁, v₂])
              (hn : (eVert v).node.val = (eVert v').node.val) : eVert v = eVert v' :=
            ARTwistedVertex.ext (Fin.ext hn) (by linear_combination (hfwd12 v' hv').2 - hidx)
          rcases (show b = 0 ∨ b = 1 by omega) with hb0 | hb1
          · simp only [hb0, ↓reduceIte] at hD
            rcases (show (eVert v).node.val = t.val ∨ (eVert v).node.val = t.val + 2 by omega) with
              hn | hn
            · exact Or.inl (mk v₁ (by simp)
                (by rw [h1.1]; dsimp only [Fin.val_mk]; rw [ite_eq_left hb0]; exact hn))
            · exact Or.inr (mk v₂ (by simp)
                (by rw [h2.1]; dsimp only [Fin.val_mk]; rw [ite_eq_left hb0]; exact hn))
          · simp only [hb1, one_ne_zero, ↓reduceIte] at hD
            rcases (show (eVert v).node.val = 2 * r + 1 - t.val ∨
                (eVert v).node.val = 2 * r - 1 - t.val by omega) with hn | hn
            · exact Or.inl (mk v₁ (by simp) (by
                rw [h1.1]; dsimp only [Fin.val_mk]
                rw [ite_eq_right (by omega : (t.val + s.val) % 2 ≠ 0)]; omega))
            · exact Or.inr (mk v₂ (by simp) (by
                rw [h2.1]; dsimp only [Fin.val_mk]
                rw [ite_eq_right (by omega : (t.val + s.val) % 2 ≠ 0)]; omega))
        rcases hmem with h | h <;> rw [eVert.injective h]
        · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, htr, v₁], rfl⟩
        · exact ⟨by simp [dihedralSmallAdj_twoDim, ht0, htr, v₂], rfl⟩

/-- **Remark 7.6 (`\S 7`, canonical coloring)**: for `3 ≤ k`, `1 ≤ r`, and `Odd l`, the shifted
product McKay quiver `ShiftVertex (DihedralSmallVertex k r) l` of
$D_{2^k(2r+1)} \times \mathbf{C}_l$ is isomorphic to
`[D̃_{2r+3}, 2^{k-2} l]_{affineDColoring r hr}`. -/
noncomputable def dihedralShift_equiv_arTwisted_canon (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hodd : Odd l) :
    Quiver.Equiv (ShiftVertex (DihedralSmallVertex k r) l)
      (ARTwistedVertex (affineDColoring r hr) (2 ^ (k - 2) * l)) where
  objEquiv := dihedralShiftVertEquiv k r l hk hr hodd
  homEquiv {u v} := by
    have hk2 : 2 ≤ k := by omega
    have hcond : 2 ≤ k ∧ 1 ≤ r := ⟨hk2, hr⟩
    have hadj : (dihedralSmallAdj k r hk2 hr u.fst v.fst ∧ v.snd = u.snd + 1) ↔
        ((AffineDynkinType.D (2 * r + 3)).graph.Adj
            (dihedralShiftVertEquiv k r l hk hr hodd u).node
            (dihedralShiftVertEquiv k r l hk hr hodd v).node ∧
          (dihedralShiftVertEquiv k r l hk hr hodd u).idx =
            (dihedralShiftVertEquiv k r l hk hr hodd v).idx +
              (if affineDColoring r hr
                (dihedralShiftVertEquiv k r l hk hr hodd u).node then 1 else 0)) := by
      rcases u with ⟨i | ⟨t, s⟩, y⟩
      · exact dihedralShift_adj_iff_oneDim k r l hk hr hodd i y v
      · exact dihedralShift_adj_iff_twoDim k r l hk hr hodd t s y v
    let eProd : (u ⟶ v) ≃
        (Fin (@ite _ (dihedralSmallAdj k r hcond.1 hcond.2 u.fst v.fst)
          (instDecidableDihedralSmallAdj k r hcond.1 hcond.2 u.fst v.fst) 1 0) ×
          PLift (v.snd = u.snd + 1)) :=
      Equiv.prodCongr (Equiv.cast (by
        change (if h : 2 ≤ k ∧ 1 ≤ r then _ else _) = _
        exact dite_eq_left hcond)) (Equiv.refl _)
    exact eProd.trans (@finProdPLiftEquivPLift' _ _ _
      (instDecidableDihedralSmallAdj k r hcond.1 hcond.2 u.fst v.fst) hadj)

/-- **Remark 7.6 (`\S 7`, arbitrary bipartite coloring)**: for `3 ≤ k`, `1 ≤ r`, `Odd l`, and any
bipartite `Bool`-coloring `c` of `D̃_{2r+3}`, `ShiftVertex (DihedralSmallVertex k r) l` is
isomorphic to `[D̃_{2r+3}, 2^{k-2} l]_c`. -/
noncomputable def dihedralShift_equiv_arTwisted (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hodd : Odd l) (c : (AffineDynkinType.D (2 * r + 3)).graph.Coloring Bool) :
    Quiver.Equiv (ShiftVertex (DihedralSmallVertex k r) l) (ARTwistedVertex c (2 ^ (k - 2) * l)) :=
  qEquivTrans' (dihedralShift_equiv_arTwisted_canon k r l hk hr hodd)
    (arTwistedEquivOfColorings (AffineDynkinType.graph_connected (by simp; omega))
      (affineDColoring r hr) c (2 ^ (k - 2) * l))

/-- **Remark 7.6 on the genuine `U(2)` subgroup `D_{2^k(2r+1)} × C_l`**: for `3 ≤ k`, `1 ≤ r`,
`Odd l`, and any bipartite `Bool`-coloring `c` of `D̃_{2r+3}`, `McKayQuiver (u2NatRep
(smallDihedralTwistedU2 k r l))` is isomorphic to `[D̃_{2r+3}, 2^{k-2} l]_c`. -/
noncomputable def smallDihedralTwisted_equiv_arTwisted (k r l : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hodd : Odd l) (c : (AffineDynkinType.D (2 * r + 3)).graph.Coloring Bool) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralTwistedU2 k r l)))
      (ARTwistedVertex c (2 ^ (k - 2) * l)) :=
  qEquivTrans' (smallDihedralTwisted_mcKayQuiverEquiv k r l hk hr hodd)
    (dihedralShift_equiv_arTwisted k r l hk hr hodd c)

end Remark76TwistedDihedral

end Papers.arxiv_2507_23171
