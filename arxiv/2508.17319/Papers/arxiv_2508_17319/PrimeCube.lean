module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Leibniz rings: some basic and structural results", arXiv:2508.17319,
   https://arxiv.org/abs/2508.17319v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17319.Basic
public import Papers.arxiv_2508_17319.IdealsAndSeries
public import Papers.arxiv_2508_17319.TorsionIdeals
public import Papers.arxiv_2508_17319.CyclicAndPrimeSq
public import Papers.arxiv_2508_17319.PrimeCubeModels
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card

/-!
# Classification of Leibniz Rings on `ZMod (p ^ 2) × ZMod p`

This module formalizes the structural arguments and complete classification theorem of Section 4
of Kurdachenko, Pypka, and Semko (`arXiv:2508.17319v1`, `LRings.tex` lines 517-621) for non-Lie
left Leibniz rings whose additive group is isomorphic to `ZMod (p ^ 2) × ZMod p` (`p` prime),
proved under standard Lean axioms.

## Main declarations

- `primeCube_leibnizKernel_not_cyclic_pSq`: reproduces lines 582-586 showing that the Leibniz
  kernel `leibnizKernel L` cannot be cyclic of order `p ^ 2`.
- `primeCube_case_K_order_p_not_pa`: reproduces lines 522-580 showing that if
  `|leibnizKernel L| = p` and `leibnizKernel L ≠ nsmulSubgroup L p`, then `L` is isomorphic to
  `L₄ p` or `L₅ p`.
- `primeCube_classification`: complete classification theorem showing that every non-Lie left
  Leibniz ring with additive group `ZMod (p ^ 2) × ZMod p` is isomorphic to `L₄ p`, `L₅ p`,
  some non-Lie `LpK p u r₁ r₂ w s hs hw`, some `Lnilp p α` (`α ≠ 0`), or some `L₆ p k`
  (`0 < k < p`).

## Source correspondence

- `LRings.tex` lines 517-580: `primeCube_case_K_order_p_not_pa` (`L₄` and `L₅`), plus the omitted
  `K = pL` case (`LpK`) in `primeCube_classification`.
- `LRings.tex` lines 582-586: `primeCube_leibnizKernel_not_cyclic_pSq`.
- `LRings.tex` lines 588-621: order-`p^2` elementary abelian kernel case (`Lnilp` and `L₆ p k`)
  in `primeCube_classification`.

## Formalization Notes

See `PrimeCubeModels.lean` for the concrete models, center corrections for `L₄` and `L₅`, and
non-isomorphism counterexamples establishing the three omitted families (`LpK`, `Lnilp`, and
`L₆ p k` for `1 < k < p`).
-/

public section

namespace Papers.arxiv_2508_17319

universe u

section PrimeCubeHelpers

private lemma pSq_smul_eq_zero {L : Type u} [AddCommGroup L] {p : ℕ}
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (x : L) : (p ^ 2) • x = 0 := by
  apply e.injective
  rw [map_nsmul, map_zero]
  ext
  · change (p ^ 2) • (e x).1 = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change (p ^ 2) • (e x).2 = 0
    rw [nsmul_eq_mul, Nat.cast_pow, sq, mul_assoc, ZMod.natCast_self, zero_mul]

private lemma card_eq_p_cube {L : Type u} [AddCommGroup L] {p : ℕ}
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) : Nat.card L = p ^ 3 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  ring

private lemma zmod_val_add_nsmul_of_p_torsion {L : Type u} [AddCommGroup L] {p : ℕ} [NeZero p]
    {x : L} (hx : p • x = 0) (c₁ c₂ : ZMod p) :
    (c₁ + c₂).val • x = c₁.val • x + c₂.val • x := by
  have hdiv : c₁.val + c₂.val = (c₁.val + c₂.val) % p + p * ((c₁.val + c₂.val) / p) := by
    linarith [Nat.div_add_mod (c₁.val + c₂.val) p]
  rw [ZMod.val_add, ← add_nsmul]
  calc
    ((c₁.val + c₂.val) % p) • x
        = ((c₁.val + c₂.val) % p) • x + ((c₁.val + c₂.val) / p) • (p • x) := by
          rw [hx, nsmul_zero, add_zero]
    _ = ((c₁.val + c₂.val) % p) • x + (p * ((c₁.val + c₂.val) / p)) • x := by
          rw [← mul_nsmul, mul_comm p]
    _ = (c₁.val + c₂.val) • x := by rw [← add_nsmul, ← hdiv]

private lemma zmod_val_mul_nsmul_of_p_torsion {L : Type u} [AddCommGroup L] {p : ℕ}
    {x : L} (hx : p • x = 0) (c₁ c₂ : ZMod p) :
    (c₁ * c₂).val • x = c₁.val • (c₂.val • x) := by
  have hdiv : c₁.val * c₂.val = (c₁.val * c₂.val) % p + p * ((c₁.val * c₂.val) / p) := by
    linarith [Nat.div_add_mod (c₁.val * c₂.val) p]
  rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
  calc
    ((c₁.val * c₂.val) % p) • x
        = ((c₁.val * c₂.val) % p) • x + ((c₁.val * c₂.val) / p) • (p • x) := by
          rw [hx, nsmul_zero, add_zero]
    _ = ((c₁.val * c₂.val) % p) • x + (p * ((c₁.val * c₂.val) / p)) • x := by
          rw [← mul_nsmul, mul_comm p]
    _ = (c₁.val * c₂.val) • x := by rw [← add_nsmul, ← hdiv]

private lemma zmod_val_sub_nsmul_of_p_torsion {L : Type u} [AddCommGroup L] {p : ℕ} [NeZero p]
    {x : L} (hx : p • x = 0) (c₁ c₂ : ZMod p) :
    (c₁ - c₂).val • x = c₁.val • x - c₂.val • x := by
  have h : (c₁ - c₂).val • x + c₂.val • x = c₁.val • x := by
    rw [← zmod_val_add_nsmul_of_p_torsion hx, sub_add_cancel]
  exact eq_sub_of_add_eq h

private lemma zmodSq_val_add_nsmul {L : Type u} [AddCommGroup L] {p : ℕ} [NeZero (p ^ 2)]
    {x : L} (hx : (p ^ 2) • x = 0) (c₁ c₂ : ZMod (p ^ 2)) :
    (c₁ + c₂).val • x = c₁.val • x + c₂.val • x := by
  have hdiv : c₁.val + c₂.val = (c₁.val + c₂.val) % (p ^ 2) +
      (p ^ 2) * ((c₁.val + c₂.val) / (p ^ 2)) := by
    linarith [Nat.div_add_mod (c₁.val + c₂.val) (p ^ 2)]
  rw [ZMod.val_add, ← add_nsmul]
  calc
    ((c₁.val + c₂.val) % (p ^ 2)) • x
        = ((c₁.val + c₂.val) % (p ^ 2)) • x + ((c₁.val + c₂.val) / (p ^ 2)) • ((p ^ 2) • x) := by
          rw [hx, nsmul_zero, add_zero]
    _ = ((c₁.val + c₂.val) % (p ^ 2)) • x + ((p ^ 2) * ((c₁.val + c₂.val) / (p ^ 2))) • x := by
          rw [← mul_nsmul, mul_comm (p ^ 2)]
    _ = (c₁.val + c₂.val) • x := by rw [← add_nsmul, ← hdiv]

private lemma zmodSq_castP_val_nsmul_of_p_torsion {L : Type u} [AddCommGroup L] {p : ℕ}
    (hp : p.Prime) {x : L} (hx : p • x = 0) (c : ZMod (p ^ 2)) :
    (zmodSqToZMod p c).val • x = c.val • x := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcast : zmodSqToZMod p c = (c.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact map_natCast (zmodSqToZMod p) c.val
  rw [hcast, ZMod.val_natCast]
  have hdiv : c.val % p + p * (c.val / p) = c.val := Nat.mod_add_div c.val p
  calc
    (c.val % p) • x = (c.val % p) • x + (c.val / p) • (p • x) := by rw [hx, nsmul_zero, add_zero]
    _ = (c.val % p) • x + (p * (c.val / p)) • x := by rw [← mul_nsmul, mul_comm p]
    _ = c.val • x := by rw [← add_nsmul, hdiv]

private lemma p_nsmul_zmodSq_val {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    {a : L} (ha : (p ^ 2) • a = 0) (c : ZMod p) :
    ((p : ZMod (p ^ 2)) * (c.val : ZMod (p ^ 2))).val • a = c.val • (p • a) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hlt : p * c.val < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left c.val_lt hp.pos
  have hval : ((p : ZMod (p ^ 2)) * (c.val : ZMod (p ^ 2))).val = p * c.val := by
    rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt]
  let _ := ha
  rw [hval, mul_nsmul, smul_comm]

private lemma zmodSq_mul_p_val_nsmul {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    {a : L} (ha : (p ^ 2) • a = 0) (c : ZMod (p ^ 2)) :
    ((p : ZMod (p ^ 2)) * c).val • a = c.val • (p • a) := by
  have hp_pa : p • (p • a) = 0 := by rw [← mul_nsmul, ← sq]; exact ha
  rw [← p_mul_val_zmodSqToZMod p c, p_nsmul_zmodSq_val hp ha (zmodSqToZMod p c),
    zmodSq_castP_val_nsmul_of_p_torsion hp hp_pa c]

private lemma zmod_val_smul_eq_zero_iff' {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    {x : L} (hx_p : p • x = 0) (hx : x ≠ 0) {c : ZMod p} : c.val • x = 0 ↔ c = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hcx
    by_contra hc0
    apply hx
    calc
      x = (1 : ZMod p).val • x := by rw [ZMod.val_one, one_nsmul]
      _ = (c⁻¹ * c).val • x := by rw [inv_mul_cancel₀ hc0]
      _ = c⁻¹.val • (c.val • x) := zmod_val_mul_nsmul_of_p_torsion hx_p c⁻¹ c
      _ = 0 := by rw [hcx, nsmul_zero]
  · rintro rfl; simp

/-- Any `a, b : L` with `p • a ≠ 0`, `p • b = 0`, `b ∉ ⟨p • a⟩` form an additive basis
`ZMod (p ^ 2) × ZMod p ≃+ L`. -/
private noncomputable def basisEquiv {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (a b : L)
    (hpa : p • a ≠ 0) (hpb : p • b = 0)
    (hdisj : ∀ c : ZMod p, b ≠ c.val • (p • a)) :
    ZMod (p ^ 2) × ZMod p ≃+ L := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have _ : Finite L := e.symm.toEquiv.finite_iff.mp inferInstance
  let _ : Fintype L := Fintype.ofEquiv (ZMod (p ^ 2) × ZMod p) e.symm.toEquiv
  have ha2 : (p ^ 2) • a = 0 := pSq_smul_eq_zero e a
  let f : ZMod (p ^ 2) × ZMod p →+ L :=
    { toFun := fun v ↦ v.1.val • a + v.2.val • b
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, zmodSq_val_add_nsmul ha2,
          zmod_val_add_nsmul_of_p_torsion hpb]
        abel }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    dsimp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hv
    have hpv : p • (v.1.val • a + v.2.val • b) = 0 := by rw [hv, nsmul_zero]
    rw [smul_add, smul_comm p v.1.val a, smul_comm p v.2.val b, hpb, nsmul_zero, add_zero] at hpv
    have hpa_p : p • (p • a) = 0 := by rw [← mul_nsmul, ← sq]; exact ha2
    have hv1_cast : zmodSqToZMod p v.1 = 0 := by
      rw [← zmodSq_castP_val_nsmul_of_p_torsion hp hpa_p v.1] at hpv
      exact (zmod_val_smul_eq_zero_iff' hp hpa_p hpa).mp hpv
    obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp v.1).mp hv1_cast
    have hv1_smul : v.1.val • a = u.val • (p • a) := by
      rw [hu, p_nsmul_zmodSq_val hp ha2 u]
    rw [hv1_smul] at hv
    have hv2 : v.2 = 0 := by
      by_contra hv20
      have hb_eq : b = (-(v.2⁻¹ * u)).val • (p • a) := by
        have h1 : v.2.val • b = (-u).val • (p • a) := by
          have hadd : u.val • (p • a) + (-u).val • (p • a) = 0 := by
            rw [← zmod_val_add_nsmul_of_p_torsion hpa_p, add_neg_cancel, ZMod.val_zero, zero_nsmul]
          exact eq_of_sub_eq_zero (by
            have : v.2.val • b - (-u).val • (p • a) =
                (u.val • (p • a) + v.2.val • b) - (u.val • (p • a) + (-u).val • (p • a)) := by abel
            rw [this, hv, hadd, sub_zero])
        calc
          b = (1 : ZMod p).val • b := by rw [ZMod.val_one, one_nsmul]
          _ = (v.2⁻¹ * v.2).val • b := by rw [inv_mul_cancel₀ hv20]
          _ = v.2⁻¹.val • (v.2.val • b) := zmod_val_mul_nsmul_of_p_torsion hpb _ _
          _ = v.2⁻¹.val • ((-u).val • (p • a)) := by rw [h1]
          _ = (v.2⁻¹ * (-u)).val • (p • a) := (zmod_val_mul_nsmul_of_p_torsion hpa_p _ _).symm
          _ = (-(v.2⁻¹ * u)).val • (p • a) := by rw [mul_neg]
      exact hdisj _ hb_eq
    rw [hv2, ZMod.val_zero, zero_nsmul, add_zero] at hv
    have hu0 : u = 0 := (zmod_val_smul_eq_zero_iff' hp hpa_p hpa).mp hv
    exact Prod.ext (by simp [hu, hu0]) hv2
  have hcard : Fintype.card (ZMod (p ^ 2) × ZMod p) = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_eq_p_cube e, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod]
    ring
  exact AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma basisEquiv_apply {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (a b : L)
    (hpa : p • a ≠ 0) (hpb : p • b = 0) (hdisj : ∀ c : ZMod p, b ≠ c.val • (p • a))
    (v : ZMod (p ^ 2) × ZMod p) :
    basisEquiv hp e a b hpa hpb hdisj v = v.1.val • a + v.2.val • b := rfl

private lemma p_smul_e_symm_one_zero_ne {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) : p • e.symm (1, 0) ≠ 0 := fun h0 ↦ by
  have he : e (p • e.symm (1, 0)) = 0 := by rw [h0, map_zero]
  rw [map_nsmul, e.apply_symm_apply] at he
  have hf : p • (1 : ZMod (p ^ 2)) = 0 := congrArg Prod.fst he
  rw [nsmul_eq_mul, mul_one] at hf
  exact p_ne_zero_zmod_sq hp hf

private lemma mem_p_torsion_eq_comb {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) {x : L} (hx : p • x = 0) :
    ∃ (c d : ZMod p), x = c.val • (p • e.symm (1, 0)) + d.val • e.symm (0, 1) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hx1 : zmodSqToZMod p (e x).1 = 0 := by
    have he : e (p • x) = 0 := by rw [hx, map_zero]
    rw [map_nsmul] at he
    have hpx : p • (e x).1 = 0 := congrArg Prod.fst he
    rw [nsmul_eq_mul, ← p_mul_val_zmodSqToZMod] at hpx
    exact (p_mul_val_eq_zero_iff hp _).mp hpx
  obtain ⟨c, hc⟩ := (zmodSqToZMod_eq_zero_iff_exists hp (e x).1).mp hx1
  refine ⟨c, (e x).2, ?_⟩
  apply e.injective
  simp only [map_add, map_nsmul, e.apply_symm_apply]
  ext
  · change (e x).1 = c.val • (p • (1 : ZMod (p ^ 2))) + (e x).2.val • (0 : ZMod (p ^ 2))
    simp [hc, nsmul_eq_mul, mul_comm]
  · change (e x).2 = c.val • (p • (0 : ZMod p)) + (e x).2.val • (1 : ZMod p)
    simp [nsmul_eq_mul]

private lemma p_torsion_eq_comb_of_basis {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) {a b : L}
    (hpa : p • a ≠ 0) (hpb : p • b = 0) (hdisj : ∀ c : ZMod p, b ≠ c.val • (p • a))
    {x : L} (hx : p • x = 0) :
    ∃ (c d : ZMod p), x = c.val • (p • a) + d.val • b := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let eB := (basisEquiv hp e a b hpa hpb hdisj).symm
  obtain ⟨c, d, hcd⟩ := mem_p_torsion_eq_comb hp eB hx
  refine ⟨c, d, ?_⟩
  have h10 : eB.symm (1, 0) = a := by
    change (1 : ZMod (p ^ 2)).val • a + (0 : ZMod p).val • b = a
    have h1 : (1 : ZMod (p ^ 2)).val = 1 :=
      ZMod.val_one_eq_one_mod _ ▸ Nat.mod_eq_of_lt (by nlinarith [hp.two_le])
    simp [h1]
  have h01 : eB.symm (0, 1) = b := by
    change (0 : ZMod (p ^ 2)).val • a + (1 : ZMod p).val • b = b
    rw [ZMod.val_zero, zero_nsmul, zero_add, ZMod.val_one, one_nsmul]
  rwa [h10, h01] at hcd

private lemma mem_zmultiples_eq_zmod_val {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    {b : L} (hpb : p • b = 0) {w : L} (hw : w ∈ AddSubgroup.zmultiples b) :
    ∃ r : ZMod p, w = r.val • b := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
  refine ⟨(z : ZMod p), ?_⟩
  have h0 : ((z - (z : ZMod p).val : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  have hz : z = (z : ZMod p).val + p * q := by linarith
  conv_lhs => rw [hz]
  rw [add_zsmul, natCast_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul, hpb,
    zsmul_zero, add_zero]

private lemma nsmulSubgroup_eq_zmultiples_pa {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) :
    nsmulSubgroup L p = AddSubgroup.zmultiples (p • e.symm (1, 0)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  ext x
  rw [mem_nsmulSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (e y).1
    refine ⟨k, ?_⟩
    apply e.injective
    simp only [map_zsmul, map_nsmul, e.apply_symm_apply]
    ext
    · change k • (p • (1 : ZMod (p ^ 2))) = p • (e y).1
      simp [zsmul_eq_mul, nsmul_eq_mul, hk, mul_comm]
    · change k • (p • (0 : ZMod p)) = p • (e y).2
      simp [nsmul_eq_mul]
  · rintro ⟨k, rfl⟩
    exact ⟨k • e.symm (1, 0), smul_comm p k _⟩

private lemma card_leibnizKernel_cases {L : Type u} [LeftLeibnizRing L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    Nat.card (leibnizKernel L) = p ∨ Nat.card (leibnizKernel L) = p ^ 2 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite L := e.symm.toEquiv.finite_iff.mp inferInstance
  have hdvd : Nat.card (leibnizKernel L) ∣ p ^ 3 := by
    rw [← card_eq_p_cube e]
    exact AddSubgroup.card_addSubgroup_dvd_card (leibnizKernel L)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk_eq
    have hbot : leibnizKernel L = ⊥ := AddSubgroup.eq_bot_of_card_eq _ hk_eq
    rcases hnonlie with ⟨x, hx⟩
    exact hx (AddSubgroup.mem_bot.mp (hbot ▸ lie_self_mem_leibnizKernel x))
  have hk_ne3 : k ≠ 3 := by
    rintro rfl
    have htop : leibnizKernel L = ⊤ :=
      AddSubgroup.eq_top_of_card_eq _ (hk_eq.trans (card_eq_p_cube e).symm)
    rcases hnonlie with ⟨x, hx⟩
    have hx_mem : x ∈ leibnizKernel L := htop ▸ AddSubgroup.mem_top x
    exact hx (mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hx_mem) x)
  have h12 : k = 1 ∨ k = 2 := by omega
  rcases h12 with rfl | rfl
  · left; simpa using hk_eq
  · right; exact hk_eq

end PrimeCubeHelpers

/-! ### Intermediate paper results (`LRings.tex` lines 522-586) -/

/-- **`LRings.tex` lines 582-586**: In any left Leibniz ring `L` additively isomorphic to
`ZMod (p ^ 2) × ZMod p` (`p` prime), the Leibniz kernel `leibnizKernel L` cannot be cyclic of
order `p ^ 2`. -/
theorem primeCube_leibnizKernel_not_cyclic_pSq {L : Type u} [LeftLeibnizRing L] {p : ℕ}
    (hp : p.Prime) (e : L ≃+ ZMod (p ^ 2) × ZMod p) :
    ¬ (IsAddCyclic (leibnizKernel L) ∧ Nat.card (leibnizKernel L) = p ^ 2) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite L := e.symm.toEquiv.finite_iff.mp inferInstance
  rintro ⟨hcyc, hcardK⟩
  obtain ⟨⟨g, hgK⟩, hgen⟩ := IsAddCyclic.exists_generator (α := leibnizKernel L)
  have hg_p2 : (p ^ 2) • g = 0 := pSq_smul_eq_zero e g
  have hpg_ne : p • g ≠ 0 := by
    intro hpg0
    have hle : leibnizKernel L ≤ AddSubgroup.zmultiples g := by
      intro x hx
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgen ⟨x, hx⟩)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, congrArg Subtype.val hz⟩
    have hcard_le : Nat.card (AddSubgroup.zmultiples g) ≤ p := by
      rw [Nat.card_zmultiples]
      exact Nat.le_of_dvd hp.pos (addOrderOf_dvd_of_nsmul_eq_zero hpg0)
    have hK_le_z : Nat.card (leibnizKernel L) ≤ Nat.card (AddSubgroup.zmultiples g) :=
      Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le hle)
    have hp2_le_p : p ^ 2 ≤ p := by linarith
    nlinarith [hp.two_le]
  let b₀ : L := e.symm (0, 1)
  have hpb₀ : p • b₀ = 0 := by
    apply e.injective; simp [b₀, map_nsmul, nsmul_eq_mul]
  have hpg_mem_pL : p • g ∈ nsmulSubgroup L p := mem_nsmulSubgroup_iff.mpr ⟨g, rfl⟩
  have hpb₀_not_pL : b₀ ∉ nsmulSubgroup L p := by
    rw [nsmulSubgroup_eq_zmultiples_pa hp e, AddSubgroup.mem_zmultiples_iff]
    rintro ⟨k, hk⟩
    have he := congrArg e hk
    rw [map_zsmul, map_nsmul, e.apply_symm_apply, e.apply_symm_apply] at he
    have h1 : k • (p • (0 : ZMod p)) = (1 : ZMod p) := congrArg Prod.snd he
    simp only [smul_zero] at h1
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp h1.symm)
  have hdisj : ∀ c : ZMod p, b₀ ≠ c.val • (p • g) := fun c hbc ↦
    hpb₀_not_pL (hbc ▸ AddSubgroup.nsmul_mem (nsmulSubgroup L p) hpg_mem_pL c.val)
  let e' : ZMod (p ^ 2) × ZMod p ≃+ L := basisEquiv hp e g b₀ hpg_ne hpb₀ hdisj
  have hK_eq_g : leibnizKernel L = AddSubgroup.zmultiples g := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr hgK)
    intro x hx
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgen ⟨x, hx⟩)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, congrArg Subtype.val hz⟩
  have hbr_le_pg : derivedIdeal L ≤ AddSubgroup.zmultiples (p • g) := by
    rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨vx, rfl⟩ := e'.surjective x
    obtain ⟨vy, rfl⟩ := e'.surjective y
    have hga : ∀ z : L, ⁅g, z⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hgK)
    have hbg_p : p • ⁅b₀, g⁆ = 0 := by
      rw [← LeftLeibnizRing.nsmul_lie, hpb₀, LeftLeibnizRing.zero_lie]
    have hbb_p : p • ⁅b₀, b₀⁆ = 0 := by
      rw [← LeftLeibnizRing.nsmul_lie, hpb₀, LeftLeibnizRing.zero_lie]
    have hbg_K : ⁅b₀, g⁆ ∈ AddSubgroup.zmultiples g := by
      rw [← hK_eq_g]; exact prop5_isIdeal_leibnizKernel.lie_mem_left b₀ hgK
    have hbb_K : ⁅b₀, b₀⁆ ∈ AddSubgroup.zmultiples g := by
      rw [← hK_eq_g]; exact lie_self_mem_leibnizKernel b₀
    have hmem_pg : ∀ w : L, p • w = 0 → w ∈ AddSubgroup.zmultiples g →
        w ∈ AddSubgroup.zmultiples (p • g) := fun w hpw hw ↦ by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
      have h10 : e' (1, 0) = g := by
        have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
        have hv1 : (1 : ZMod (p ^ 2)).val = 1 :=
          ZMod.val_one_eq_one_mod _ ▸ Nat.mod_eq_of_lt (by nlinarith [hp.two_le])
        simp [e', basisEquiv_apply, hv1]
      have hk' : k • g = (k : ZMod (p ^ 2)).val • g := by
        calc
          k • g = e' (k • (1, 0)) := by rw [map_zsmul, h10]
          _ = e' ((k : ZMod (p ^ 2)), 0) := by simp [zsmul_eq_mul]
          _ = (k : ZMod (p ^ 2)).val • g := by simp [e', basisEquiv_apply]
      have hp_pg : p • (p • g) = 0 := by rw [← mul_nsmul, ← sq]; exact hg_p2
      have hk_p : zmodSqToZMod p (k : ZMod (p ^ 2)) = 0 := by
        have h1 : (k : ZMod (p ^ 2)).val • (p • g) = 0 := by
          rw [← smul_comm p, ← hk']; exact hpw
        rw [← zmodSq_castP_val_nsmul_of_p_torsion hp hp_pg] at h1
        exact (zmod_val_smul_eq_zero_iff' hp hp_pg hpg_ne).mp h1
      obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp (k : ZMod (p ^ 2))).mp hk_p
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(u.val : ℤ), ?_⟩
      calc
        (u.val : ℤ) • (p • g) = u.val • (p • g) := natCast_zsmul _ _
        _ = ((p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))).val • g :=
              (p_nsmul_zmodSq_val hp hg_p2 u).symm
        _ = (k : ZMod (p ^ 2)).val • g := by rw [← hu]
        _ = k • g := hk'.symm
    have hbg_pg : ⁅b₀, g⁆ ∈ AddSubgroup.zmultiples (p • g) := hmem_pg _ hbg_p hbg_K
    have hbb_pg : ⁅b₀, b₀⁆ ∈ AddSubgroup.zmultiples (p • g) := hmem_pg _ hbb_p hbb_K
    simp only [e', basisEquiv_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
      LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, hga, nsmul_zero, zero_add]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ hbg_pg _) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ hbb_pg _) _)
  have hK_le_pg : leibnizKernel L ≤ AddSubgroup.zmultiples (p • g) :=
    (leibnizKernel_le_derivedIdeal L).trans hbr_le_pg
  have hcard_pg : Nat.card (AddSubgroup.zmultiples (p • g)) ≤ p := by
    rw [Nat.card_zmultiples]
    have hp_pg : p • (p • g) = 0 := by rw [← mul_nsmul, ← sq]; exact hg_p2
    exact Nat.le_of_dvd hp.pos (addOrderOf_dvd_of_nsmul_eq_zero hp_pg)
  have hK_le : Nat.card (leibnizKernel L) ≤ p :=
    (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le hK_le_pg)).trans hcard_pg
  rw [hcardK] at hK_le
  nlinarith [hp.two_le]

/-- **`LRings.tex` lines 522-580**: If `L ≃+ ZMod (p ^ 2) × ZMod p` (`p` prime) has
`|leibnizKernel L| = p` and `leibnizKernel L ≠ nsmulSubgroup L p`, then `L` is isomorphic to
`L₄ p` or `L₅ p`. -/
theorem primeCube_case_K_order_p_not_pa {L : Type u} [LeftLeibnizRing L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (hcardK : Nat.card (leibnizKernel L) = p)
    (hne_pL : leibnizKernel L ≠ nsmulSubgroup L p) :
    Nonempty (LeibnizEquiv ℤ L (L₄ p)) ∨ Nonempty (LeibnizEquiv ℤ L (L₅ p)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have _ : Finite L := e.symm.toEquiv.finite_iff.mp inferInstance
  have hK_ne_bot : leibnizKernel L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, AddSubgroup.card_bot] at hcardK
    exact hp.ne_one hcardK.symm
  obtain ⟨b, hbK, hb_ne⟩ : ∃ b ∈ leibnizKernel L, b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hK_ne_bot (eq_bot_iff.mpr fun x hx ↦ AddSubgroup.mem_bot.mpr (hall x hx))
  have hpb : p • b = 0 := by
    have h1 : Nat.card (leibnizKernel L) • (⟨b, hbK⟩ : leibnizKernel L) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    rw [hcardK] at h1
    exact congrArg Subtype.val h1
  have hK_eq_b : leibnizKernel L = AddSubgroup.zmultiples b := by
    have hle : AddSubgroup.zmultiples b ≤ leibnizKernel L := AddSubgroup.zmultiples_le.mpr hbK
    have hord : addOrderOf b = p := by
      rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hpb) with h1 | hp'
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hb_ne
      · exact hp'
    have hcard_b : Nat.card (AddSubgroup.zmultiples b) = p := by rw [Nat.card_zmultiples, hord]
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcardK, hcard_b])).symm
  have hb_not_pL : b ∉ nsmulSubgroup L p := by
    intro hbp
    apply hne_pL
    have hle : leibnizKernel L ≤ nsmulSubgroup L p := by
      rw [hK_eq_b, AddSubgroup.zmultiples_le]; exact hbp
    have hcard_pL : Nat.card (nsmulSubgroup L p) ≤ p := by
      rw [nsmulSubgroup_eq_zmultiples_pa hp e, Nat.card_zmultiples]
      have hp_pa : p • (p • e.symm (1, 0)) = 0 := by
        rw [← mul_nsmul, ← sq]; exact pSq_smul_eq_zero e _
      exact Nat.le_of_dvd hp.pos (addOrderOf_dvd_of_nsmul_eq_zero hp_pa)
    exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcardK]; exact hcard_pL)
  let a₀ : L := e.symm (1, 0)
  have hpa₀_ne : p • a₀ ≠ 0 := p_smul_e_symm_one_zero_ne hp e
  have hdisj₀ : ∀ c : ZMod p, b ≠ c.val • (p • a₀) := fun c hbc ↦
    hb_not_pL (hbc ▸ AddSubgroup.nsmul_mem (nsmulSubgroup L p)
      (mem_nsmulSubgroup_iff.mpr ⟨a₀, rfl⟩) c.val)
  let e₀ : ZMod (p ^ 2) × ZMod p ≃+ L := basisEquiv hp e a₀ b hpa₀_ne hpb hdisj₀
  have hba₀ : ⁅b, a₀⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hbK) a₀
  have hbb : ⁅b, b⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hbK) b
  obtain ⟨γ₀, hγ₀⟩ := mem_zmultiples_eq_zmod_val hp hpb (hK_eq_b ▸ lie_self_mem_leibnizKernel a₀)
  obtain ⟨α, hα⟩ := mem_zmultiples_eq_zmod_val hp hpb
    (hK_eq_b ▸ prop5_isIdeal_leibnizKernel.lie_mem_left a₀ hbK)
  have hex_a : ∃ (a : L) (γ : ZMod p), p • a ≠ 0 ∧ (∀ c : ZMod p, b ≠ c.val • (p • a)) ∧
      γ ≠ 0 ∧ ⁅a, a⁆ = γ.val • b ∧ ⁅a, b⁆ = α.val • b := by
    by_cases hγ0 : γ₀ ≠ 0
    · exact ⟨a₀, γ₀, hpa₀_ne, hdisj₀, hγ0, hγ₀, hα⟩
    · push Not at hγ0
      have hα0 : α ≠ 0 := by
        intro hα_eq
        have haa0 : ⁅a₀, a₀⁆ = 0 := by rw [hγ₀, hγ0, ZMod.val_zero, zero_nsmul]
        have hab0 : ⁅a₀, b⁆ = 0 := by rw [hα, hα_eq, ZMod.val_zero, zero_nsmul]
        have hlie0 : ∀ x : L, ⁅x, x⁆ = 0 := fun x ↦ by
          obtain ⟨⟨v1, v2⟩, rfl⟩ := e₀.surjective x
          simp only [e₀, basisEquiv_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
            LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, haa0, hab0, hba₀, hbb,
            nsmul_zero, add_zero]
        have hbot : leibnizKernel L = ⊥ := by
          rw [leibnizKernel_eq_closure, eq_bot_iff, AddSubgroup.closure_le]
          rintro _ ⟨x, rfl⟩
          exact AddSubgroup.mem_bot.mpr (hlie0 x)
        exact hK_ne_bot hbot
      refine ⟨a₀ + b, α, ?_, ?_, hα0, ?_, ?_⟩
      · rwa [smul_add, hpb, add_zero]
      · simpa only [smul_add, hpb, add_zero] using hdisj₀
      · rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
          hγ₀, hγ0, ZMod.val_zero, zero_nsmul, hα, hba₀, hbb, zero_add, add_zero, add_zero]
      · rw [LeftLeibnizRing.add_lie, hα, hbb, add_zero]
  obtain ⟨a, γ, hpa_ne, hdisj, hγ_ne, haa, hab⟩ := hex_a
  let b₁ : L := ⁅a, a⁆
  have hb₁_eq : b₁ = γ.val • b := haa
  have hpb₁ : p • b₁ = 0 := by rw [hb₁_eq, smul_comm, hpb, nsmul_zero]
  have hdisj₁ : ∀ c : ZMod p, b₁ ≠ c.val • (p • a) := fun c hbc ↦ by
    apply hdisj (γ⁻¹ * c)
    calc
      b = (1 : ZMod p).val • b := by rw [ZMod.val_one, one_nsmul]
      _ = (γ⁻¹ * γ).val • b := by rw [inv_mul_cancel₀ hγ_ne]
      _ = γ⁻¹.val • (γ.val • b) := zmod_val_mul_nsmul_of_p_torsion hpb _ _
      _ = γ⁻¹.val • (c.val • (p • a)) := by rw [← hb₁_eq, hbc]
      _ = (γ⁻¹ * c).val • (p • a) :=
            (zmod_val_mul_nsmul_of_p_torsion (by rw [← mul_nsmul, ← sq]; exact pSq_smul_eq_zero e a)
              _ _).symm
  have hab₁ : ⁅a, b₁⁆ = α.val • b₁ := by
    rw [hb₁_eq, LeftLeibnizRing.lie_nsmul, hab, smul_comm]
  have hb₁a : ⁅b₁, a⁆ = 0 := LeftLeibnizRing.lie_self_lie a a
  have hb₁b₁ : ⁅b₁, b₁⁆ = 0 := LeftLeibnizRing.lie_self_lie a b₁
  by_cases hα0 : α = 0
  · left
    rw [hα0, ZMod.val_zero, zero_nsmul] at hab₁
    let ψAdd : L₄ p ≃+ L := L₄.addEquiv.trans (basisEquiv hp e a b₁ hpa_ne hpb₁ hdisj₁)
    have hψ_lie : ∀ x y : L₄ p, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have haa1 : ⁅a, a⁆ = b₁ := rfl
      simp only [ψAdd, AddEquiv.trans_apply, L₄.addEquiv_apply, basisEquiv_apply,
        L₄.fst_bracket, L₄.snd_bracket]
      rw [ZMod.val_zero, zero_nsmul, zero_add, zmod_val_mul_nsmul_of_p_torsion hpb₁,
        zmodSq_castP_val_nsmul_of_p_torsion hp hpb₁,
        smul_comm (zmodSqToZMod p x.fst).val,
        zmodSq_castP_val_nsmul_of_p_torsion hp hpb₁, smul_comm y.fst.val]
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
        LeftLeibnizRing.lie_nsmul, haa1, hab₁, hb₁a, hb₁b₁, nsmul_zero, add_zero]
      exact smul_comm x.fst.val y.fst.val b₁
    exact ⟨(⟨ψAdd.toIntLinearEquiv, hψ_lie⟩ : LeibnizEquiv ℤ (L₄ p) L).symm⟩
  · right
    let β : ZMod p := α⁻¹
    have hβα : β * α = 1 := inv_mul_cancel₀ hα0
    have hβ_ne : β ≠ 0 := inv_ne_zero hα0
    let c : L := β.val • a
    let d : L := ⁅c, c⁆
    have hpc_ne : p • c ≠ 0 := fun h0 ↦ by
      rw [smul_comm] at h0
      have hpa_p : p • (p • a) = 0 := by rw [← mul_nsmul, ← sq]; exact pSq_smul_eq_zero e a
      exact hβ_ne ((zmod_val_smul_eq_zero_iff' hp hpa_p hpa_ne).mp h0)
    have hd_eq : d = (β * β).val • b₁ := by
      dsimp only [d, c]
      rw [LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul,
        ← zmod_val_mul_nsmul_of_p_torsion hpb₁]
    have hpd : p • d = 0 := by rw [hd_eq, smul_comm, hpb₁, nsmul_zero]
    have hpc_eq : p • c = β.val • (p • a) := smul_comm p β.val a
    have hdisj_cd : ∀ q : ZMod p, d ≠ q.val • (p • c) := fun q hq ↦ by
      have hβ2_ne : β * β ≠ 0 := mul_ne_zero hβ_ne hβ_ne
      apply hdisj₁ ((β * β)⁻¹ * (q * β))
      have hpa_p : p • (p • a) = 0 := by rw [← mul_nsmul, ← sq]; exact pSq_smul_eq_zero e a
      calc
        b₁ = (1 : ZMod p).val • b₁ := by rw [ZMod.val_one, one_nsmul]
        _ = ((β * β)⁻¹ * (β * β)).val • b₁ := by rw [inv_mul_cancel₀ hβ2_ne]
        _ = (β * β)⁻¹.val • d := by rw [hd_eq, zmod_val_mul_nsmul_of_p_torsion hpb₁]
        _ = (β * β)⁻¹.val • (q.val • (β.val • (p • a))) := by rw [hq, hpc_eq]
        _ = (β * β)⁻¹.val • ((q * β).val • (p • a)) := by
              rw [zmod_val_mul_nsmul_of_p_torsion hpa_p]
        _ = ((β * β)⁻¹ * (q * β)).val • (p • a) :=
              (zmod_val_mul_nsmul_of_p_torsion hpa_p _ _).symm
    have hcd : ⁅c, d⁆ = d := by
      have h1 : ⁅c, d⁆ = (β * (β * β) * α).val • b₁ := by
        dsimp only [c]
        rw [hd_eq, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, hab₁,
          ← zmod_val_mul_nsmul_of_p_torsion hpb₁, ← zmod_val_mul_nsmul_of_p_torsion hpb₁]
        congr 2; ring
      have h2 : β * (β * β) * α = β * β := by
        calc
          β * (β * β) * α = (β * α) * (β * β) := by ring
          _ = β * β := by rw [hβα, one_mul]
      rw [h1, h2, hd_eq]
    have hdc : ⁅d, c⁆ = 0 := LeftLeibnizRing.lie_self_lie c c
    have hdd : ⁅d, d⁆ = 0 := LeftLeibnizRing.lie_self_lie c d
    let ψAdd : L₅ p ≃+ L := L₅.addEquiv.trans (basisEquiv hp e c d hpc_ne hpd hdisj_cd)
    have hψ_lie : ∀ x y : L₅ p, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have hcc : ⁅c, c⁆ = d := rfl
      simp only [ψAdd, AddEquiv.trans_apply, L₅.addEquiv_apply, basisEquiv_apply,
        L₅.fst_bracket, L₅.snd_bracket]
      rw [ZMod.val_zero, zero_nsmul, zero_add, mul_add, zmod_val_add_nsmul_of_p_torsion hpd,
        zmod_val_mul_nsmul_of_p_torsion hpd, zmod_val_mul_nsmul_of_p_torsion hpd,
        zmodSq_castP_val_nsmul_of_p_torsion hp hpd,
        smul_comm (zmodSqToZMod p x.fst).val y.fst.val,
        zmodSq_castP_val_nsmul_of_p_torsion hp hpd, smul_comm y.fst.val,
        smul_comm (zmodSqToZMod p x.fst).val y.snd.val,
        zmodSq_castP_val_nsmul_of_p_torsion hp hpd, smul_comm y.snd.val]
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
        LeftLeibnizRing.lie_nsmul, hcc, hcd, hdc, hdd, nsmul_zero, add_zero]
      rw [smul_comm x.fst.val y.fst.val d, smul_comm x.fst.val y.snd.val d]
    exact ⟨(⟨ψAdd.toIntLinearEquiv, hψ_lie⟩ : LeibnizEquiv ℤ (L₅ p) L).symm⟩

/-! ### Case `|K| = p`, `K = pL = ⟨pa⟩` (`LpK` family) -/

private lemma primeCube_case_K_eq_pa {L : Type u} [LeftLeibnizRing L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0)
    (hK_eq_pL : leibnizKernel L = nsmulSubgroup L p) :
    ∃ (u r₁ r₂ w s : ZMod p) (hs : s * (r₁ + r₂) = 0) (hw : 2 * s * w = 0),
      (u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0) ∧ Nonempty (LeibnizEquiv ℤ L (LpK p u r₁ r₂ w s hs hw)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let a₀ : L := e.symm (1, 0)
  let b₀ : L := e.symm (0, 1)
  have ha₀2 : (p ^ 2) • a₀ = 0 := pSq_smul_eq_zero e a₀
  have hpa₀_p : p • (p • a₀) = 0 := by rw [← mul_nsmul, ← sq]; exact ha₀2
  have hpa₀_ne : p • a₀ ≠ 0 := p_smul_e_symm_one_zero_ne hp e
  have hpb₀ : p • b₀ = 0 := by apply e.injective; simp [b₀, map_nsmul, nsmul_eq_mul]
  have hdisj₀ : ∀ c : ZMod p, b₀ ≠ c.val • (p • a₀) := fun c hbc ↦ by
    have he := congrArg e hbc
    rw [map_nsmul, map_nsmul, e.apply_symm_apply, e.apply_symm_apply] at he
    have hs : (1 : ZMod p) = c.val • (p • (0 : ZMod p)) := congrArg Prod.snd he
    simp only [smul_zero] at hs
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp hs)
  have hK_eq_pa : leibnizKernel L = AddSubgroup.zmultiples (p • a₀) := by
    rw [hK_eq_pL, nsmulSubgroup_eq_zmultiples_pa hp e]
  have hpa₀_left : ∀ x : L, ⁅p • a₀, x⁆ = 0 :=
    mem_leftCenter_iff.mp
      (prop6_leibnizKernel_le_leftCenter (hK_eq_pa ▸ AddSubgroup.mem_zmultiples _))
  have hpa₀_right : ∀ x : L, ⁅x, p • a₀⁆ = 0 := fun x ↦ by
    obtain ⟨vx, rfl⟩ := (basisEquiv hp e a₀ b₀ hpa₀_ne hpb₀ hdisj₀).surjective x
    rw [basisEquiv_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.nsmul_lie,
      LeftLeibnizRing.nsmul_lie]
    have haa_K : ⁅a₀, a₀⁆ ∈ AddSubgroup.zmultiples (p • a₀) :=
      hK_eq_pa ▸ lie_self_mem_leibnizKernel a₀
    obtain ⟨u₀, hu₀⟩ := mem_zmultiples_eq_zmod_val hp hpa₀_p haa_K
    have ha_pa : ⁅a₀, p • a₀⁆ = 0 := by
      rw [LeftLeibnizRing.lie_nsmul, hu₀, smul_comm, hpa₀_p, nsmul_zero]
    have hb_pa : ⁅b₀, p • a₀⁆ = 0 := by
      rw [LeftLeibnizRing.lie_nsmul, ← LeftLeibnizRing.nsmul_lie, hpb₀, LeftLeibnizRing.zero_lie]
    rw [ha_pa, hb_pa, nsmul_zero, nsmul_zero, add_zero]
  have haa_K : ⁅a₀, a₀⁆ ∈ AddSubgroup.zmultiples (p • a₀) :=
    hK_eq_pa ▸ lie_self_mem_leibnizKernel a₀
  have hbb_K : ⁅b₀, b₀⁆ ∈ AddSubgroup.zmultiples (p • a₀) :=
    hK_eq_pa ▸ lie_self_mem_leibnizKernel b₀
  have hsym_K : ⁅a₀, b₀⁆ + ⁅b₀, a₀⁆ ∈ AddSubgroup.zmultiples (p • a₀) :=
    hK_eq_pa ▸ lie_add_swap_mem_leibnizKernel a₀ b₀
  obtain ⟨u, hu⟩ := mem_zmultiples_eq_zmod_val hp hpa₀_p haa_K
  obtain ⟨w, hw_eq⟩ := mem_zmultiples_eq_zmod_val hp hpa₀_p hbb_K
  have hab_p : p • ⁅a₀, b₀⁆ = 0 := by
    rw [← LeftLeibnizRing.lie_nsmul, hpb₀, LeftLeibnizRing.lie_zero]
  have hba_p : p • ⁅b₀, a₀⁆ = 0 := by
    rw [← LeftLeibnizRing.nsmul_lie, hpb₀, LeftLeibnizRing.zero_lie]
  obtain ⟨r₁, s, hab⟩ := p_torsion_eq_comb_of_basis hp e hpa₀_ne hpb₀ hdisj₀ hab_p
  obtain ⟨r₂, s₂, hba'⟩ := p_torsion_eq_comb_of_basis hp e hpa₀_ne hpb₀ hdisj₀ hba_p
  obtain ⟨rsum, hrsum⟩ := mem_zmultiples_eq_zmod_val hp hpa₀_p hsym_K
  have hs₂ : s₂ = -s := by
    have hsum : (r₁ + r₂).val • (p • a₀) + (s + s₂).val • b₀ = rsum.val • (p • a₀) := by
      rw [zmod_val_add_nsmul_of_p_torsion hpa₀_p, zmod_val_add_nsmul_of_p_torsion hpb₀]
      calc
        r₁.val • (p • a₀) + r₂.val • (p • a₀) + (s.val • b₀ + s₂.val • b₀)
            = (r₁.val • (p • a₀) + s.val • b₀) + (r₂.val • (p • a₀) + s₂.val • b₀) := by abel
        _ = ⁅a₀, b₀⁆ + ⁅b₀, a₀⁆ := by rw [← hab, ← hba']
        _ = rsum.val • (p • a₀) := hrsum
    have he := congrArg e hsum
    simp only [map_add, map_nsmul, a₀, b₀, e.apply_symm_apply] at he
    have h2 : (r₁ + r₂).val • (p • (0 : ZMod p)) + (s + s₂).val • (1 : ZMod p) =
        rsum.val • (p • (0 : ZMod p)) := congrArg Prod.snd he
    simp only [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hba : ⁅b₀, a₀⁆ = r₂.val • (p • a₀) + (-s).val • b₀ := by rwa [hs₂] at hba'
  have hs_rel : s * (r₁ + r₂) = 0 := by
    have hleib := LeftLeibnizRing.leibniz_lie a₀ b₀ a₀
    rw [hab, hba, hu] at hleib
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
      LeftLeibnizRing.lie_nsmul, hpa₀_left, hpa₀_right, nsmul_zero, zero_add, add_zero] at hleib
    rw [hab, hba] at hleib
    simp only [smul_add, ← zmod_val_mul_nsmul_of_p_torsion hpa₀_p,
      ← zmod_val_mul_nsmul_of_p_torsion hpb₀] at hleib
    have hss : (-s) * s = s * (-s) := by ring
    rw [hss] at hleib
    have hpa_eq : (-s * r₁).val • (p • a₀) = (s * r₂).val • (p • a₀) := add_right_cancel hleib
    have hzero : (s * (r₁ + r₂)).val • (p • a₀) = 0 := by
      have hring : s * (r₁ + r₂) = s * r₂ - (-s * r₁) := by ring
      rw [hring, zmod_val_sub_nsmul_of_p_torsion hpa₀_p, hpa_eq, sub_self]
    exact (zmod_val_smul_eq_zero_iff' hp hpa₀_p hpa₀_ne).mp hzero
  have hw_rel : 2 * s * w = 0 := by
    have hleib := LeftLeibnizRing.leibniz_lie a₀ b₀ b₀
    rw [hw_eq, hab] at hleib
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
      LeftLeibnizRing.lie_nsmul, hpa₀_left, hpa₀_right, nsmul_zero, zero_add] at hleib
    rw [hw_eq, ← zmod_val_mul_nsmul_of_p_torsion hpa₀_p,
      ← zmod_val_add_nsmul_of_p_torsion hpa₀_p] at hleib
    have hsum : s * w + s * w = 2 * s * w := by ring
    rw [hsum] at hleib
    exact (zmod_val_smul_eq_zero_iff' hp hpa₀_p hpa₀_ne).mp hleib.symm
  have hnondeg : u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨hu0, hr0, hw0⟩ := hall
    have haa0 : ⁅a₀, a₀⁆ = 0 := by rw [hu, hu0, ZMod.val_zero, zero_nsmul]
    have hbb0 : ⁅b₀, b₀⁆ = 0 := by rw [hw_eq, hw0, ZMod.val_zero, zero_nsmul]
    have hab_ba : ⁅a₀, b₀⁆ + ⁅b₀, a₀⁆ = 0 := by
      rw [hab, hba]
      calc
        r₁.val • (p • a₀) + s.val • b₀ + (r₂.val • (p • a₀) + (-s).val • b₀)
            = (r₁.val • (p • a₀) + r₂.val • (p • a₀)) + (s.val • b₀ + (-s).val • b₀) := by abel
        _ = (r₁ + r₂).val • (p • a₀) + (s + -s).val • b₀ := by
              rw [zmod_val_add_nsmul_of_p_torsion hpa₀_p, zmod_val_add_nsmul_of_p_torsion hpb₀]
        _ = 0 := by rw [hr0, add_neg_cancel, ZMod.val_zero, zero_nsmul, zero_nsmul, add_zero]
    rcases hnonlie with ⟨x, hx⟩
    obtain ⟨⟨v1, v2⟩, rfl⟩ := (basisEquiv hp e a₀ b₀ hpa₀_ne hpb₀ hdisj₀).surjective x
    apply hx
    rw [basisEquiv_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
      LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, LeftLeibnizRing.nsmul_lie,
      LeftLeibnizRing.lie_nsmul, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul,
      LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, haa0, hbb0, nsmul_zero, nsmul_zero,
      nsmul_zero, nsmul_zero, zero_add, add_zero]
    rw [smul_comm v2.val v1.val, ← smul_add, ← smul_add, hab_ba, nsmul_zero, nsmul_zero]
  let ψAdd : LpK p u r₁ r₂ w s hs_rel hw_rel ≃+ L :=
    LpK.addEquiv.trans (basisEquiv hp e a₀ b₀ hpa₀_ne hpb₀ hdisj₀)
  have hψ_lie : ∀ x y : LpK p u r₁ r₂ w s hs_rel hw_rel,
      ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
    simp only [ψAdd, AddEquiv.trans_apply, LpK.addEquiv_apply, basisEquiv_apply]
    let c : ZMod p := u * zmodSqToZMod p x.fst * zmodSqToZMod p y.fst +
      r₁ * zmodSqToZMod p x.fst * y.snd + r₂ * x.snd * zmodSqToZMod p y.fst + w * x.snd * y.snd
    have hfst_eq : ⁅x, y⁆.fst = (p : ZMod (p ^ 2)) * (c.val : ZMod (p ^ 2)) := by
      simp only [LpK.fst_bracket, c, p_mul_zmod_val_add, p_mul_zmod_val_mul]
      have hx := p_mul_val_zmodSqToZMod p x.fst
      have hy := p_mul_val_zmodSqToZMod p y.fst
      have h1 : (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2)) *
          ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) *
          ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * ((u.val : ZMod (p ^ 2)) * x.fst * y.fst) := by
        calc
          _ = (u.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
                ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) *
                ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2)) := by ring
          _ = (u.val : ZMod (p ^ 2)) * x.fst *
                ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2))) := by
                rw [hx]; ring
          _ = _ := by rw [hy]; ring
      have h2 : (p : ZMod (p ^ 2)) * (r₁.val : ZMod (p ^ 2)) *
          ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) * (y.snd.val : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * ((r₁.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2))) := by
        calc
          _ = (r₁.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
                ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) * (y.snd.val : ZMod (p ^ 2)) := by ring
          _ = _ := by rw [hx]; ring
      have h3 : (p : ZMod (p ^ 2)) * (r₂.val : ZMod (p ^ 2)) *
          (x.snd.val : ZMod (p ^ 2)) * ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * ((r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * y.fst) := by
        calc
          _ = (r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) *
                ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2))) := by ring
          _ = _ := by rw [hy]; ring
      rw [h1, h2, h3]; ring
    rw [hfst_eq, p_nsmul_zmodSq_val hp ha₀2 c]
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
      LeftLeibnizRing.lie_nsmul, hu, hab, hba, hw_eq, smul_add, LpK.snd_bracket]
    have hx_pa : ∀ t : ZMod p, x.fst.val • (t.val • (p • a₀)) =
        (zmodSqToZMod p x.fst * t).val • (p • a₀) := fun t ↦ by
      rw [smul_comm x.fst.val t.val, ← zmodSq_castP_val_nsmul_of_p_torsion hp hpa₀_p x.fst,
        smul_comm t.val, ← zmod_val_mul_nsmul_of_p_torsion hpa₀_p]
    have hy_pa : ∀ t : ZMod p, y.fst.val • (t.val • (p • a₀)) =
        (zmodSqToZMod p y.fst * t).val • (p • a₀) := fun t ↦ by
      rw [smul_comm y.fst.val t.val, ← zmodSq_castP_val_nsmul_of_p_torsion hp hpa₀_p y.fst,
        smul_comm t.val, ← zmod_val_mul_nsmul_of_p_torsion hpa₀_p]
    have hx_b : ∀ t : ZMod p, x.fst.val • (t.val • b₀) =
        (zmodSqToZMod p x.fst * t).val • b₀ := fun t ↦ by
      rw [smul_comm x.fst.val t.val, ← zmodSq_castP_val_nsmul_of_p_torsion hp hpb₀ x.fst,
        smul_comm t.val, ← zmod_val_mul_nsmul_of_p_torsion hpb₀]
    have hy_b : ∀ t : ZMod p, y.fst.val • (t.val • b₀) =
        (zmodSqToZMod p y.fst * t).val • b₀ := fun t ↦ by
      rw [smul_comm y.fst.val t.val, ← zmodSq_castP_val_nsmul_of_p_torsion hp hpb₀ y.fst,
        smul_comm t.val, ← zmod_val_mul_nsmul_of_p_torsion hpb₀]
    simp only [hx_pa, hx_b, ← zmod_val_mul_nsmul_of_p_torsion hpa₀_p,
      ← zmod_val_mul_nsmul_of_p_torsion hpb₀, hy_pa, hy_b]
    have hmul_c : c.val • (p • a₀) =
        (zmodSqToZMod p y.fst * (zmodSqToZMod p x.fst * u)).val • (p • a₀) +
          (y.snd * (zmodSqToZMod p x.fst * r₁)).val • (p • a₀) +
          (zmodSqToZMod p y.fst * (x.snd * r₂)).val • (p • a₀) +
          (y.snd * (x.snd * w)).val • (p • a₀) := by
      simp only [← zmod_val_add_nsmul_of_p_torsion hpa₀_p]
      congr 2; dsimp [c]; ring
    have hmul_s : (s * (zmodSqToZMod p x.fst * y.snd - x.snd * zmodSqToZMod p y.fst)).val • b₀ =
        (y.snd * (zmodSqToZMod p x.fst * s)).val • b₀ +
          (zmodSqToZMod p y.fst * (x.snd * (-s))).val • b₀ := by
      rw [← zmod_val_add_nsmul_of_p_torsion hpb₀]
      congr 2; ring
    rw [hmul_c, hmul_s]
    abel
  exact ⟨u, r₁, r₂, w, s, hs_rel, hw_rel, hnondeg,
    ⟨(⟨ψAdd.toIntLinearEquiv, hψ_lie⟩ : LeibnizEquiv ℤ (LpK p u r₁ r₂ w s hs_rel hw_rel) L).symm⟩⟩

/-! ### Case `|K| = p^2` (elementary abelian `K = ⟨pa⟩ ⊕ ⟨b⟩`: `Lnilp` and `L₆`) -/

private lemma primeCube_case_K_order_pSq {L : Type u} [LeftLeibnizRing L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (hcardK : Nat.card (leibnizKernel L) = p ^ 2) :
    (∃ α : ZMod p, α ≠ 0 ∧ Nonempty (LeibnizEquiv ℤ L (Lnilp p α))) ∨
      (∃ k : ℕ, 0 < k ∧ k < p ∧ Nonempty (LeibnizEquiv ℤ L (L₆ p k))) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have _ : Finite L := e.symm.toEquiv.finite_iff.mp inferInstance
  have hK_not_cyc : ¬ IsAddCyclic (leibnizKernel L) := fun hcyc ↦
    primeCube_leibnizKernel_not_cyclic_pSq hp e ⟨hcyc, hcardK⟩
  have hK_p : ∀ x ∈ leibnizKernel L, p • x = 0 := by
    intro x hx
    have hx2 : (p ^ 2) • x = 0 := pSq_smul_eq_zero e x
    have hord_dvd : addOrderOf x ∣ p ^ 2 := addOrderOf_dvd_of_nsmul_eq_zero hx2
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
    have hm_ne2 : m ≠ 2 := by
      rintro rfl
      apply hK_not_cyc
      have hle : AddSubgroup.zmultiples x ≤ leibnizKernel L := AddSubgroup.zmultiples_le.mpr hx
      have hcard_x : Nat.card (AddSubgroup.zmultiples x) = p ^ 2 := by
        rw [Nat.card_zmultiples, hm_eq]
      have hK_eq : AddSubgroup.zmultiples x = leibnizKernel L :=
        AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcardK, hcard_x])
      refine ⟨⟨⟨x, hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩⟩
      rw [← hK_eq] at hy
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, Subtype.ext hz⟩
    have hm_le1 : m ≤ 1 := by omega
    have hdvd_p : addOrderOf x ∣ p := by
      rw [hm_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with rfl | rfl
      · simp
      · simp
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd_p
  have hK_eq_tor : leibnizKernel L = AddSubgroup.torsionBy L (p : ℤ) := by
    have hle : leibnizKernel L ≤ AddSubgroup.torsionBy L (p : ℤ) := fun x hx ↦
      mem_torsionBy_nat_iff.mpr (hK_p x hx)
    have hcard_tor : Nat.card (AddSubgroup.torsionBy L (p : ℤ)) = p ^ 2 := by
      let a₀ : L := e.symm (1, 0)
      let b₀ : L := e.symm (0, 1)
      have ha₀2 : (p ^ 2) • a₀ = 0 := pSq_smul_eq_zero e a₀
      have hpa₀_p : p • (p • a₀) = 0 := by rw [← mul_nsmul, ← sq]; exact ha₀2
      have hpb₀ : p • b₀ = 0 := by apply e.injective; simp [b₀, map_nsmul, nsmul_eq_mul]
      let g : ZMod p × ZMod p → AddSubgroup.torsionBy L (p : ℤ) := fun v ↦
        ⟨v.1.val • (p • a₀) + v.2.val • b₀, mem_torsionBy_nat_iff.mpr (by
          rw [smul_add, smul_comm p v.1.val, hpa₀_p, nsmul_zero, smul_comm p v.2.val, hpb₀,
            nsmul_zero, add_zero])⟩
      have hbij : Function.Bijective g := by
        refine ⟨fun v₁ v₂ hv ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hv' := congrArg (fun y : AddSubgroup.torsionBy L (p : ℤ) ↦ e y.1) hv
          simp only [g, map_add, map_nsmul, a₀, b₀, e.apply_symm_apply] at hv'
          have h1 : v₁.1.val • (p • (1 : ZMod (p ^ 2))) + v₁.2.val • (0 : ZMod (p ^ 2)) =
              v₂.1.val • (p • (1 : ZMod (p ^ 2))) + v₂.2.val • (0 : ZMod (p ^ 2)) :=
            congrArg Prod.fst hv'
          have h2 : v₁.1.val • (p • (0 : ZMod p)) + v₁.2.val • (1 : ZMod p) =
              v₂.1.val • (p • (0 : ZMod p)) + v₂.2.val • (1 : ZMod p) :=
            congrArg Prod.snd hv'
          simp only [smul_zero, add_zero, zero_add, nsmul_eq_mul, mul_one,
            ZMod.natCast_zmod_val] at h1 h2
          have h1' : (p : ZMod (p ^ 2)) * ((v₁.1 - v₂.1).val : ZMod (p ^ 2)) = 0 := by
            have hsub : (p : ZMod (p ^ 2)) * (v₁.1.val : ZMod (p ^ 2)) -
                (p : ZMod (p ^ 2)) * (v₂.1.val : ZMod (p ^ 2)) = 0 := by
              rw [mul_comm (p : ZMod (p ^ 2)), mul_comm (p : ZMod (p ^ 2))]
              exact sub_eq_zero.mpr h1
            have hadd : (p : ZMod (p ^ 2)) * ((v₁.1 - v₂.1).val : ZMod (p ^ 2)) +
                (p : ZMod (p ^ 2)) * (v₂.1.val : ZMod (p ^ 2)) =
                (p : ZMod (p ^ 2)) * (v₁.1.val : ZMod (p ^ 2)) := by
              rw [← p_mul_zmod_val_add, sub_add_cancel]
            rw [eq_sub_of_add_eq hadd, hsub]
          exact Prod.ext (sub_eq_zero.mp ((p_mul_val_eq_zero_iff hp _).mp h1')) h2
        · obtain ⟨c, d, hcd⟩ := mem_p_torsion_eq_comb hp e (mem_torsionBy_nat_iff.mp hx)
          exact ⟨(c, d), Subtype.ext hcd.symm⟩
      rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_prod, Nat.card_zmod, sq]
    exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcardK, hcard_tor])
  let a : L := e.symm (1, 0)
  let b : L := e.symm (0, 1)
  have ha2 : (p ^ 2) • a = 0 := pSq_smul_eq_zero e a
  have hpa_p : p • (p • a) = 0 := by rw [← mul_nsmul, ← sq]; exact ha2
  have hpa_ne : p • a ≠ 0 := p_smul_e_symm_one_zero_ne hp e
  have hpb : p • b = 0 := by apply e.injective; simp [b, map_nsmul, nsmul_eq_mul]
  have hdisj : ∀ c : ZMod p, b ≠ c.val • (p • a) := fun c hbc ↦ by
    have he := congrArg e hbc
    rw [map_nsmul, map_nsmul, e.apply_symm_apply, e.apply_symm_apply] at he
    have hs : (1 : ZMod p) = c.val • (p • (0 : ZMod p)) := congrArg Prod.snd he
    simp only [smul_zero] at hs
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp hs)
  have hpa_K : p • a ∈ leibnizKernel L := hK_eq_tor ▸ mem_torsionBy_nat_iff.mpr hpa_p
  have hb_K : b ∈ leibnizKernel L := hK_eq_tor ▸ mem_torsionBy_nat_iff.mpr hpb
  have hba : ⁅b, a⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hb_K) a
  have hbb : ⁅b, b⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter hb_K) b
  have haa_p : p • ⁅a, a⁆ = 0 := hK_p ⁅a, a⁆ (lie_self_mem_leibnizKernel a)
  have hpa_right : ∀ x : L, ⁅x, p • a⁆ = 0 := fun x ↦ by
    obtain ⟨⟨v1, v2⟩, rfl⟩ := (basisEquiv hp e a b hpa_ne hpb hdisj).surjective x
    rw [basisEquiv_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.nsmul_lie,
      LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, haa_p, nsmul_zero,
      LeftLeibnizRing.lie_nsmul, hba, nsmul_zero, nsmul_zero, add_zero]
  have hab_p : p • ⁅a, b⁆ = 0 := by rw [← LeftLeibnizRing.lie_nsmul, hpb, LeftLeibnizRing.lie_zero]
  obtain ⟨γ₁, δ₁, haa_eq⟩ := mem_p_torsion_eq_comb hp e haa_p
  obtain ⟨γ₂, β, hab_eq⟩ := mem_p_torsion_eq_comb hp e hab_p
  change ⁅a, a⁆ = γ₁.val • (p • a) + δ₁.val • b at haa_eq
  change ⁅a, b⁆ = γ₂.val • (p • a) + β.val • b at hab_eq
  have hdet_ne : γ₁ * β - δ₁ * γ₂ ≠ 0 := by
    intro hdet
    have hK_le : leibnizKernel L ≤ AddSubgroup.closure ({⁅a, a⁆, ⁅a, b⁆} : Set L) := by
      rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨⟨v1, v2⟩, rfl⟩ := (basisEquiv hp e a b hpa_ne hpb hdisj).surjective x
      change ⁅v1.val • a + v2.val • b, v1.val • a + v2.val • b⁆ ∈
        AddSubgroup.closure ({⁅a, a⁆, ⁅a, b⁆} : Set L)
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
        LeftLeibnizRing.lie_nsmul, hba, hbb, nsmul_zero, add_zero]
      exact AddSubgroup.add_mem _
        (AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _
          (AddSubgroup.subset_closure (Set.mem_insert _ _)) _) _)
        (AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _
          (AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) _) _)
    have hcol : ∃ v : L, p • v = 0 ∧
        AddSubgroup.closure ({⁅a, a⁆, ⁅a, b⁆} : Set L) ≤ AddSubgroup.zmultiples v := by
      by_cases h1 : γ₁ ≠ 0 ∨ δ₁ ≠ 0
      · refine ⟨⁅a, a⁆, haa_p, ?_⟩
        rw [AddSubgroup.closure_le]
        rintro y (rfl | rfl)
        · exact AddSubgroup.mem_zmultiples _
        · have hdep : ∃ t : ZMod p, γ₂ = t * γ₁ ∧ β = t * δ₁ := by
            rcases h1 with hγ1 | hδ1
            · refine ⟨γ₂ * γ₁⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hγ1, mul_one], ?_⟩
              have h0 : γ₁ * β = δ₁ * γ₂ := sub_eq_zero.mp hdet
              calc
                β = γ₁⁻¹ * (γ₁ * β) := by rw [← mul_assoc, inv_mul_cancel₀ hγ1, one_mul]
                _ = γ₁⁻¹ * (δ₁ * γ₂) := by rw [h0]
                _ = γ₂ * γ₁⁻¹ * δ₁ := by ring
            · refine ⟨β * δ₁⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hδ1, mul_one]⟩
              have h0 : γ₁ * β = δ₁ * γ₂ := sub_eq_zero.mp hdet
              calc
                γ₂ = δ₁⁻¹ * (δ₁ * γ₂) := by rw [← mul_assoc, inv_mul_cancel₀ hδ1, one_mul]
                _ = δ₁⁻¹ * (γ₁ * β) := by rw [← h0]
                _ = β * δ₁⁻¹ * γ₁ := by ring
          obtain ⟨t, ht1, ht2⟩ := hdep
          refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(t.val : ℤ), ?_⟩
          rw [natCast_zsmul, haa_eq, hab_eq, smul_add,
            ← zmod_val_mul_nsmul_of_p_torsion hpa_p, ← zmod_val_mul_nsmul_of_p_torsion hpb,
            ← ht1, ← ht2]
      · push Not at h1
        refine ⟨⁅a, b⁆, hab_p, ?_⟩
        rw [AddSubgroup.closure_le]
        rintro y (rfl | rfl)
        · rw [haa_eq, h1.1, h1.2, ZMod.val_zero, zero_nsmul, zero_nsmul, add_zero]
          exact AddSubgroup.zero_mem _
        · exact AddSubgroup.mem_zmultiples _
    obtain ⟨v, hpv, hle_v⟩ := hcol
    have hK_le_v : leibnizKernel L ≤ AddSubgroup.zmultiples v := hK_le.trans hle_v
    have hcard_v : Nat.card (AddSubgroup.zmultiples v) ≤ p := by
      rw [Nat.card_zmultiples]
      exact Nat.le_of_dvd hp.pos (addOrderOf_dvd_of_nsmul_eq_zero hpv)
    have hp2_le : p ^ 2 ≤ p :=
      hcardK ▸ (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le hK_le_v)).trans hcard_v
    nlinarith [hp.two_le]
  by_cases hβ0 : β = 0
  · left
    have hδ₁_ne : δ₁ ≠ 0 := fun h0 ↦ hdet_ne (by simp [hβ0, h0])
    have hγ₂_ne : γ₂ ≠ 0 := fun h0 ↦ hdet_ne (by simp [hβ0, h0])
    let b' : L := ⁅a, a⁆
    have hpb' : p • b' = 0 := haa_p
    have hdisj' : ∀ c : ZMod p, b' ≠ c.val • (p • a) := fun c hbc ↦ by
      have he := congrArg e hbc
      simp only [b', haa_eq, map_add, map_nsmul, a, b, e.apply_symm_apply] at he
      have hs : γ₁.val • (p • (0 : ZMod p)) + δ₁.val • (1 : ZMod p) =
          c.val • (p • (0 : ZMod p)) := congrArg Prod.snd he
      simp only [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at hs
      exact hδ₁_ne hs
    have hα_ne : δ₁ * γ₂ ≠ 0 := mul_ne_zero hδ₁_ne hγ₂_ne
    have hab' : ⁅a, b'⁆ = (δ₁ * γ₂).val • (p • a) := by
      dsimp only [b']
      rw [haa_eq, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_nsmul, hpa_right, nsmul_zero,
        zero_add, LeftLeibnizRing.lie_nsmul, hab_eq, hβ0, ZMod.val_zero, zero_nsmul, add_zero,
        ← zmod_val_mul_nsmul_of_p_torsion hpa_p]
    have hb'a : ⁅b', a⁆ = 0 := LeftLeibnizRing.lie_self_lie a a
    have hb'b' : ⁅b', b'⁆ = 0 := LeftLeibnizRing.lie_self_lie a b'
    let ψAdd : Lnilp p (δ₁ * γ₂) ≃+ L :=
      Lnilp.addEquiv.trans (basisEquiv hp e a b' hpa_ne hpb' hdisj')
    have hψ_lie : ∀ x y : Lnilp p (δ₁ * γ₂), ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have haa' : ⁅a, a⁆ = b' := rfl
      simp only [ψAdd, AddEquiv.trans_apply, Lnilp.addEquiv_apply, basisEquiv_apply]
      have hfst_eq : ⁅x, y⁆.fst =
          (p : ZMod (p ^ 2)) * (((δ₁ * γ₂) * zmodSqToZMod p x.fst * y.snd).val : ZMod (p ^ 2)) := by
        rw [Lnilp.fst_bracket]
        calc
          (p : ZMod (p ^ 2)) * ((δ₁ * γ₂).val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2))
              = ((δ₁ * γ₂).val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * x.fst) *
                  (y.snd.val : ZMod (p ^ 2)) := by ring
          _ = ((δ₁ * γ₂).val : ZMod (p ^ 2)) *
                ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) *
                (y.snd.val : ZMod (p ^ 2)) := by rw [p_mul_val_zmodSqToZMod]
          _ = ((p : ZMod (p ^ 2)) * ((δ₁ * γ₂).val : ZMod (p ^ 2)) *
                ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) * (y.snd.val : ZMod (p ^ 2)) := by ring
          _ = (p : ZMod (p ^ 2)) *
                (((δ₁ * γ₂) * zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) *
                (y.snd.val : ZMod (p ^ 2)) := by rw [← p_mul_zmod_val_mul]
          _ = (p : ZMod (p ^ 2)) *
                (((δ₁ * γ₂) * zmodSqToZMod p x.fst * y.snd).val : ZMod (p ^ 2)) := by
              rw [← p_mul_zmod_val_mul]
      rw [hfst_eq, p_nsmul_zmodSq_val hp ha2, Lnilp.snd_bracket]
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
        LeftLeibnizRing.lie_nsmul, haa', hab', hb'a, hb'b', nsmul_zero, add_zero]
      have h1 : y.fst.val • (x.fst.val • b') =
          (zmodSqToZMod p x.fst * zmodSqToZMod p y.fst).val • b' := by
        rw [← zmodSq_castP_val_nsmul_of_p_torsion hp hpb' x.fst, smul_comm y.fst.val,
          ← zmodSq_castP_val_nsmul_of_p_torsion hp hpb' y.fst,
          ← zmod_val_mul_nsmul_of_p_torsion hpb']
      have h2 : y.snd.val • (x.fst.val • ((δ₁ * γ₂).val • (p • a))) =
          (δ₁ * γ₂ * zmodSqToZMod p x.fst * y.snd).val • (p • a) := by
        rw [smul_comm x.fst.val (δ₁ * γ₂).val, ← zmodSq_castP_val_nsmul_of_p_torsion hp hpa_p x.fst,
          ← zmod_val_mul_nsmul_of_p_torsion hpa_p, ← zmod_val_mul_nsmul_of_p_torsion hpa_p]
        congr 2; ring
      rw [h1, h2, add_comm]
    exact ⟨δ₁ * γ₂, hα_ne,
      ⟨(⟨ψAdd.toIntLinearEquiv, hψ_lie⟩ : LeibnizEquiv ℤ (Lnilp p (δ₁ * γ₂)) L).symm⟩⟩
  · right
    let a₂ : L := ⁅a, b⁆
    have hpa₂ : p • a₂ = 0 := hab_p
    have hdisj₂ : ∀ c : ZMod p, a₂ ≠ c.val • (p • a) := fun c hbc ↦ by
      have he := congrArg e hbc
      simp only [a₂, hab_eq, map_add, map_nsmul, a, b, e.apply_symm_apply] at he
      have hs : γ₂.val • (p • (0 : ZMod p)) + β.val • (1 : ZMod p) =
          c.val • (p • (0 : ZMod p)) := congrArg Prod.snd he
      simp only [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at hs
      exact hβ0 hs
    have haa₂ : ⁅a, a₂⁆ = β.val • a₂ := by
      dsimp only [a₂]
      rw [hab_eq, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_nsmul, hpa_right, nsmul_zero,
        zero_add, LeftLeibnizRing.lie_nsmul, ← hab_eq]
    have ha₂_K : a₂ ∈ leibnizKernel L := hK_eq_tor ▸ mem_torsionBy_nat_iff.mpr hpa₂
    have ha₂a₂ : ⁅a₂, a₂⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter ha₂_K) a₂
    let u : ZMod p := γ₁ - δ₁ * β⁻¹ * γ₂
    let β₁ : ZMod p := δ₁ * β⁻¹
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hdet_ne
      have h1 : u * β = γ₁ * β - δ₁ * γ₂ := by
        dsimp only [u]
        rw [sub_mul, mul_assoc (δ₁ * β⁻¹), mul_comm γ₂ β, ← mul_assoc (δ₁ * β⁻¹), mul_assoc δ₁,
          inv_mul_cancel₀ hβ0, mul_one]
      rw [← h1, hu0, zero_mul]
    have haa_in_a₂ : ⁅a, a⁆ = u.val • (p • a) + β₁.val • a₂ := by
      dsimp only [a₂]
      rw [haa_eq, hab_eq, smul_add, ← zmod_val_mul_nsmul_of_p_torsion hpa_p,
        ← zmod_val_mul_nsmul_of_p_torsion hpb]
      have hβ1β : β₁ * β = δ₁ := by dsimp only [β₁]; rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
      have hu_add : u + β₁ * γ₂ = γ₁ := by dsimp only [u, β₁]; ring
      rw [hβ1β, ← add_assoc, ← zmod_val_add_nsmul_of_p_torsion hpa_p, hu_add]
    let r : ZMod p := u⁻¹
    have hr_ne : r ≠ 0 := inv_ne_zero hu_ne
    have hru : r * u = 1 := inv_mul_cancel₀ hu_ne
    let a' : L := r.val • a
    let kZ : ZMod p := r * β
    have hkZ_ne : kZ ≠ 0 := mul_ne_zero hr_ne hβ0
    have hpa'_eq : p • a' = r.val • (p • a) := smul_comm p r.val a
    have ha'a₂ : ⁅a', a₂⁆ = kZ.val • a₂ := by
      dsimp only [a', kZ]
      rw [LeftLeibnizRing.nsmul_lie, haa₂, ← zmod_val_mul_nsmul_of_p_torsion hpa₂]
    have ha'a' : ⁅a', a'⁆ = p • a' + (r * r * β₁).val • a₂ := by
      dsimp only [a']
      rw [LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, haa_in_a₂, smul_add, smul_add,
        ← zmod_val_mul_nsmul_of_p_torsion hpa_p, ← zmod_val_mul_nsmul_of_p_torsion hpa_p,
        ← zmod_val_mul_nsmul_of_p_torsion hpa₂, ← zmod_val_mul_nsmul_of_p_torsion hpa₂,
        hpa'_eq]
      have h1 : r * (r * u) = r := by rw [hru, mul_one]
      have h2 : r * (r * β₁) = r * r * β₁ := by ring
      rw [h1, h2]
    let t : ZMod p := kZ⁻¹ * (r * r * β₁)
    let a₁ : L := a' - t.val • a₂
    have ha₁2 : (p ^ 2) • a₁ = 0 := pSq_smul_eq_zero e a₁
    have hpa₁_eq : p • a₁ = p • a' := by
      dsimp only [a₁]
      rw [smul_sub, smul_comm p t.val, hpa₂, nsmul_zero, sub_zero]
    have hpa₁_ne : p • a₁ ≠ 0 := by
      rw [hpa₁_eq, hpa'_eq]
      intro h0
      exact hr_ne ((zmod_val_smul_eq_zero_iff' hp hpa_p hpa_ne).mp h0)
    have hdisj₁ : ∀ c : ZMod p, a₂ ≠ c.val • (p • a₁) := fun c hbc ↦ by
      rw [hpa₁_eq, hpa'_eq, ← zmod_val_mul_nsmul_of_p_torsion hpa_p] at hbc
      exact hdisj₂ (c * r) hbc
    have ha₁a₂ : ⁅a₁, a₂⁆ = kZ.val • a₂ := by
      dsimp only [a₁]
      rw [LeftLeibnizRing.sub_lie, ha'a₂, LeftLeibnizRing.nsmul_lie, ha₂a₂, nsmul_zero, sub_zero]
    have ha₂a₁ : ⁅a₂, a₁⁆ = 0 := mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter ha₂_K) a₁
    have ha₁a₁ : ⁅a₁, a₁⁆ = p • a₁ := by
      have ha₂a' : ⁅a₂, a'⁆ = 0 :=
        mem_leftCenter_iff.mp (prop6_leibnizKernel_le_leftCenter ha₂_K) a'
      have hsplit : ⁅a' - t.val • a₂, a' - t.val • a₂⁆ =
          (⁅a', a'⁆ - t.val • ⁅a', a₂⁆) - (t.val • ⁅a₂, a'⁆ - t.val • (t.val • ⁅a₂, a₂⁆)) := by
        simp only [LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub, LeftLeibnizRing.lie_nsmul,
          LeftLeibnizRing.nsmul_lie, smul_sub]
        abel
      change ⁅a' - t.val • a₂, a' - t.val • a₂⁆ = p • a₁
      rw [hsplit, ha₂a', ha₂a₂, nsmul_zero, nsmul_zero, sub_zero, sub_zero,
        ha'a', ha'a₂, hpa₁_eq, ← zmod_val_mul_nsmul_of_p_torsion hpa₂]
      have ht : t * kZ = r * r * β₁ := by
        dsimp only [t]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hkZ_ne, one_mul]
      rw [ht, add_sub_cancel_right]
    have hk_pos : 0 < kZ.val := Nat.pos_of_ne_zero (fun h0 ↦ hkZ_ne ((ZMod.val_eq_zero kZ).mp h0))
    have hk_lt : kZ.val < p := kZ.val_lt
    let ψAdd : L₆ p kZ.val ≃+ L := L₆.addEquiv.trans (basisEquiv hp e a₁ a₂ hpa₁_ne hpa₂ hdisj₁)
    have hψ_lie : ∀ x y : L₆ p kZ.val, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      simp only [ψAdd, AddEquiv.trans_apply, L₆.addEquiv_apply, basisEquiv_apply,
        L₆.fst_bracket, L₆.snd_bracket, ZMod.natCast_zmod_val, LeftLeibnizRing.add_lie,
        LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul,
        ha₁a₁, ha₁a₂, ha₂a₁, ha₂a₂, nsmul_zero, add_zero]
      have hpa₁_p : p • (p • a₁) = 0 := by rw [← mul_nsmul, ← sq]; exact ha₁2
      have h1 : ((p : ZMod (p ^ 2)) * x.fst * y.fst).val • a₁ =
          y.fst.val • (x.fst.val • (p • a₁)) := by
        rw [mul_assoc (p : ZMod (p ^ 2)), zmodSq_mul_p_val_nsmul hp ha₁2,
          ← zmodSq_castP_val_nsmul_of_p_torsion hp hpa₁_p, map_mul,
          zmod_val_mul_nsmul_of_p_torsion hpa₁_p,
          zmodSq_castP_val_nsmul_of_p_torsion hp hpa₁_p,
          smul_comm (zmodSqToZMod p x.fst).val,
          zmodSq_castP_val_nsmul_of_p_torsion hp hpa₁_p]
      have h2 : (kZ * zmodSqToZMod p x.fst * y.snd).val • a₂ =
          y.snd.val • (x.fst.val • (kZ.val • a₂)) := by
        rw [smul_comm x.fst.val kZ.val, ← zmodSq_castP_val_nsmul_of_p_torsion hp hpa₂ x.fst,
          ← zmod_val_mul_nsmul_of_p_torsion hpa₂, ← zmod_val_mul_nsmul_of_p_torsion hpa₂]
        congr 2; ring
      rw [h1, h2]
    exact ⟨kZ.val, hk_pos, hk_lt,
      ⟨(⟨ψAdd.toIntLinearEquiv, hψ_lie⟩ : LeibnizEquiv ℤ (L₆ p kZ.val) L).symm⟩⟩

/-! ### Complete classification theorem (`LRings.tex` Section 4) -/

/-- **Complete classification of Section 4 (`LRings.tex` lines 517-621)**: Every non-Lie left
Leibniz ring `L` whose additive group is isomorphic to `ZMod (p ^ 2) × ZMod p` (`p` prime) is
isomorphic to one of:
1. `L₄ p` (`|K| = p`, `K ≠ pL`, symmetric),
2. `L₅ p` (`|K| = p`, `K ≠ pL`, non-symmetric),
3. `LpK p u r₁ r₂ w s hs hw` (`|K| = p`, `K = pL`, with `u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0`),
4. `Lnilp p α` (`|K| = p^2`, `α ≠ 0`, nilpotent of class 3), or
5. `L₆ p k` (`|K| = p^2`, `0 < k < p`, non-nilpotent). -/
theorem primeCube_classification {L : Type u} [LeftLeibnizRing L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod (p ^ 2) × ZMod p) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    Nonempty (LeibnizEquiv ℤ L (L₄ p)) ∨
    Nonempty (LeibnizEquiv ℤ L (L₅ p)) ∨
    (∃ (u r₁ r₂ w s : ZMod p) (hs : s * (r₁ + r₂) = 0) (hw : 2 * s * w = 0),
      (u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0) ∧ Nonempty (LeibnizEquiv ℤ L (LpK p u r₁ r₂ w s hs hw))) ∨
    (∃ α : ZMod p, α ≠ 0 ∧ Nonempty (LeibnizEquiv ℤ L (Lnilp p α))) ∨
    (∃ k : ℕ, 0 < k ∧ k < p ∧ Nonempty (LeibnizEquiv ℤ L (L₆ p k))) := by
  rcases card_leibnizKernel_cases hp e hnonlie with hcard_p | hcard_p2
  · by_cases hEq : leibnizKernel L = nsmulSubgroup L p
    · exact Or.inr (Or.inr (Or.inl (primeCube_case_K_eq_pa hp e hnonlie hEq)))
    · rcases primeCube_case_K_order_p_not_pa hp e hcard_p hEq with h4 | h5
      · exact Or.inl h4
      · exact Or.inr (Or.inl h5)
  · rcases primeCube_case_K_order_pSq hp e hcard_p2 with hnilp | h6
    · exact Or.inr (Or.inr (Or.inr (Or.inl hnilp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))

end Papers.arxiv_2508_17319
