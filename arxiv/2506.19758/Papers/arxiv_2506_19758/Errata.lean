module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Towers, Ismael Gutierrez, Luis
   Fernandez, "The nilpotent graph of a finite-dimensional Lie algebra", arXiv:2506.19758,
   https://arxiv.org/abs/2506.19758v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Papers.arxiv_2506_19758.NilpotentGraph

import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2506.19758v1`)

This module records compiling Lean counterexamples on canonical carriers satisfying every standing
and local assumption of David Towers, Ismael Gutierrez, and Luis Fernandez,
*The nilpotent graph of a finite-dimensional Lie algebra* (`arXiv:2506.19758v1`), documenting the
discrepancies whose sharp repairs appear in `PaperLib.Algebra.Lie.Nilpotentizer`,
`Papers.arxiv_2506_19758.NilpotentGraph`, `Papers.arxiv_2506_19758.UpperTriangular`, and
`Papers.arxiv_2506_19758.StronglySelfCentralizing`:

1. **Section 3, Lemma 3.1**: `nil_L(x)` being a subspace (or even a Lie subalgebra) does not imply
   that `nil_L(x)` is a maximal nilpotent subalgebra or that `x` lies in a unique maximal nilpotent
   subalgebra — both at `x = 0` in `AffineLine ℚ` and at the nonzero element
   `x = (0, dilation ℚ) ∉ nil(L)` in `JordanSolvable3 ℚ × AffineLine ℚ`.
2. **Section 3, Lemma 3.2(v)**: even when `nil_L(x)` is an abelian (hence nilpotent) Lie
   subalgebra and `y ∈ nil_L(x)` is nonzero outside `nil(L)`, one need not have `nil_L(y) =
   nil_L(x)`, witnessed in `sl (Fin 2) ℚ × sl (Fin 2) ℚ` at `x = (h, h)` and `y = (h, 0)`.
3. **Section 4, Example 4.2 (invertible matrix count remark)**: in `t(2, ZMod 3)`, both `I₂` and
   `2 • I₂` are distinct invertible matrices lying in `nil(t(2, ZMod 3))` outside the four graph
   components (so `2 • I₂` is not the unique such matrix).
4. **Section 6, Example 6.3**: for `n ≥ 3` (even with `p ∤ n`), the diagonal subalgebra of
   `sl_n(F_q)` is not strongly self-centralizing, witnessed at `sl (Fin 3) (ZMod 5)` via
   `diag(1, 1, -2)` commuting with the off-diagonal unit `E₀₁` (and generally for `Fin (m + 3)` over
   any field `K`).

## Main declarations

* `Papers.arxiv_2506_19758.not_isNilpotent_nilpotentizerAt_affineLine_zero`,
  `Papers.arxiv_2506_19758.not_isNilpotent_nilpotentizerAt_jordanSolvable3_prod`: counterexamples
  showing `nil_L(x)` being a subspace/subalgebra does not imply `nil_L(x)` is maximal nilpotent or
  unique.
* `Papers.arxiv_2506_19758.nilpotentizerAt_ne_of_mem_abelian_sl_fin_two_prod`: counterexample
  showing `nil_L(x)` being an abelian subalgebra and `y ∈ nil_L(x)` does not imply
  `nil_L(y) = nil_L(x)`.
* `Papers.arxiv_2506_19758.exists_two_invertible_mem_nilpotentizer_upperTriangularFinTwo_zmod3`:
  counterexample showing `2 • I₂` is not the unique invertible matrix outside the components in
  `t(2, ZMod 3)`.
* `Papers.arxiv_2506_19758.not_isStronglySelfCentralizing_diagonalCartan_sl_fin_three_zmod5`,
  `Papers.arxiv_2506_19758.not_isStronglySelfCentralizing_diagonalCartan_sl_fin_add_three`:
  counterexamples showing `diagonalCartan` of `sl n K` is not strongly self-centralizing for
  `n ≥ 3`.

## Source correspondence

From `arXiv:2506.19758v1`:
* Section 3, Lemma 3.1 (lines 293–304): `not_isNilpotent_nilpotentizerAt_affineLine_zero`,
  `not_isNilpotent_nilpotentizerAt_jordanSolvable3_prod` (repaired by
  `nilpotentizerAt_subalgebra_isNilpotent_tfae`).
* Section 3, Lemma 3.2(v) (line 312): `nilpotentizerAt_ne_of_mem_abelian_sl_fin_two_prod`
  (repaired by `LieAlgebra.nilpotentizerAt_eq_of_isNilpotent_subalgebra`).
* Section 4, Example 4.2 (lines 678–682):
  `exists_two_invertible_mem_nilpotentizer_upperTriangularFinTwo_zmod3` (corrected statement in
  `upperTriangularFinTwo_nilpotentGraph_zmod3`).
* Section 6, Example 6.3 (lines 892–894):
  `not_isStronglySelfCentralizing_diagonalCartan_sl_fin_three_zmod5`,
  `not_isStronglySelfCentralizing_diagonalCartan_sl_fin_add_three` (sharp `n = 2` repair in
  `isStronglySelfCentralizing_diagonalCartan_fin_two`).

## Formalization Notes

See the module overview above and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_19758

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Section 3, Lemma 3.1 counterexamples -/

section SubspaceCounterexamples

private lemma affineLine_isNilpotent_lieSpan_pair_iff {F : Type*} [Field F]
    (a b : TauCeti.LieAlgebra.AffineLine F) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan F (TauCeti.LieAlgebra.AffineLine F) {a, b}) ↔
      ⁅a, b⁆ = 0 := by
  let S := LieSubalgebra.lieSpan F (TauCeti.LieAlgebra.AffineLine F) {a, b}
  constructor
  · intro hnil
    by_contra hbr
    let _ : LieRing.IsNilpotent S := hnil
    have haS : a ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert a {b})
    have hbS : b ∈ S := LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem a (Set.mem_singleton b))
    obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra (R := F) (L := S)
    have hpow : ∀ (z w : S) (m : ℕ),
        (((LieAlgebra.ad F S z ^ m) w).1) =
          ((LieAlgebra.ad F (TauCeti.LieAlgebra.AffineLine F) z.1) ^ m) w.1 := by
      intro z w m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, pow_succ', mul_apply_eq_comp,
          LieAlgebra.ad_apply]
        change ⁅z.1, ((LieAlgebra.ad F S z ^ m) w).1⁆ = _
        rw [ih]
    have ha_pow : ((LieAlgebra.ad F (TauCeti.LieAlgebra.AffineLine F) a) ^ (k + 1)) b = 0 := by
      have hk_a : (((LieAlgebra.ad F S ⟨a, haS⟩) ^ (k + 1)) ⟨b, hbS⟩) = 0 := by
        rw [pow_succ', mul_apply_eq_comp, hk ⟨a, haS⟩, LinearMap.zero_apply, map_zero]
      simpa [hpow] using congrArg Subtype.val hk_a
    have hb_pow : ((LieAlgebra.ad F (TauCeti.LieAlgebra.AffineLine F) b) ^ (k + 1)) a = 0 := by
      have hk_b : (((LieAlgebra.ad F S ⟨b, hbS⟩) ^ (k + 1)) ⟨a, haS⟩) = 0 := by
        rw [pow_succ', mul_apply_eq_comp, hk ⟨b, hbS⟩, LinearMap.zero_apply, map_zero]
      simpa [hpow] using congrArg Subtype.val hk_b
    rw [TauCeti.LieAlgebra.AffineLine.ad_pow a (Nat.succ_ne_zero k), LinearMap.smul_apply,
      LieAlgebra.ad_apply, Nat.succ_sub_one] at ha_pow
    rw [TauCeti.LieAlgebra.AffineLine.ad_pow b (Nat.succ_ne_zero k), LinearMap.smul_apply,
      LieAlgebra.ad_apply, Nat.succ_sub_one] at hb_pow
    have hbr2 : ⁅a, b⁆.2 ≠ 0 := fun h0 ↦ hbr (by ext; exacts [rfl, h0])
    have ha1 : a.1 = 0 :=
      IsNilpotent.eq_zero ⟨k, (mul_eq_zero.mp (congrArg Prod.snd ha_pow)).resolve_right hbr2⟩
    have hba2 : ⁅b, a⁆.2 ≠ 0 := by
      rw [← lie_skew, Prod.snd_neg, neg_ne_zero]; exact hbr2
    have hb1 : b.1 = 0 :=
      IsNilpotent.eq_zero ⟨k, (mul_eq_zero.mp (congrArg Prod.snd hb_pow)).resolve_right hba2⟩
    exact hbr2 (by simp [ha1, hb1])
  · intro hbr
    have hzero : ∀ u ∈ ({a, b} : Set (TauCeti.LieAlgebra.AffineLine F)),
        ∀ v ∈ ({a, b} : Set (TauCeti.LieAlgebra.AffineLine F)), ⁅u, v⁆ = 0 := by
      rintro u (rfl | rfl) v (rfl | rfl)
      · exact lie_self _
      · exact hbr
      · rw [← lie_skew, hbr, neg_zero]
      · exact lie_self _
    have hsp := LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (R := F) hzero
    have hall_right : ∀ p ∈ ({a, b} : Set (TauCeti.LieAlgebra.AffineLine F)),
        ∀ v ∈ Submodule.span F ({a, b} : Set (TauCeti.LieAlgebra.AffineLine F)), ⁅p, v⁆ = 0 := by
      intro p hp v hv
      induction hv using Submodule.span_induction with
      | mem q hq => exact hzero p hp q hq
      | zero => exact lie_zero p
      | add _ _ _ _ ih1 ih2 => rw [lie_add, ih1, ih2, add_zero]
      | smul _ _ _ ih => rw [lie_smul, ih, smul_zero]
    have hall : ∀ u ∈ Submodule.span F ({a, b} : Set (TauCeti.LieAlgebra.AffineLine F)),
        ∀ v ∈ Submodule.span F ({a, b} : Set (TauCeti.LieAlgebra.AffineLine F)), ⁅u, v⁆ = 0 := by
      intro u hu v hv
      induction hu using Submodule.span_induction with
      | mem p hp => exact hall_right p hp v hv
      | zero => exact zero_lie v
      | add _ _ _ _ ih1 ih2 => rw [add_lie, ih1, ih2, zero_add]
      | smul _ _ _ ih => rw [smul_lie, ih, smul_zero]
    have : IsLieAbelian S := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (hall u (hsp ▸ hu) v (hsp ▸ hv))⟩
    infer_instance


private lemma affineLine_not_isNilpotent (F : Type*) [Field F] :
    ¬ LieRing.IsNilpotent (TauCeti.LieAlgebra.AffineLine F) := by
  intro hnil
  have huniv := (nilpotentizer_eq_univ_iff_isNilpotent
    (R := F) (L := TauCeti.LieAlgebra.AffineLine F)).mpr hnil
  rw [LieAlgebra.AffineLine.nilpotentizer_eq_bot F] at huniv
  have hmem : TauCeti.LieAlgebra.AffineLine.dilation F ∈
      ({0} : Set (TauCeti.LieAlgebra.AffineLine F)) := huniv ▸ Set.mem_univ _
  have h0 := congrArg Prod.fst hmem
  simp at h0

/-- Elementary counterexample at `x = 0`: in `L = AffineLine ℚ`, `nil_L(0)` is the subspace (and
Lie subalgebra) `L`, yet `L` is not nilpotent and `0` lies in two distinct maximal nilpotent
subalgebras `ℚ ∙ dilation` and `ℚ ∙ translation`. -/
theorem not_isNilpotent_nilpotentizerAt_affineLine_zero :
    let L := TauCeti.LieAlgebra.AffineLine ℚ
    (∃ V : Submodule ℚ L, (V : Set L) = nilpotentizerAt ℚ L 0) ∧
      ¬ (∃ M : LieSubalgebra ℚ L, (M : Set L) = nilpotentizerAt ℚ L 0 ∧ LieRing.IsNilpotent M) ∧
      ¬ (∃! M : LieSubalgebra ℚ L, (0 : L) ∈ M ∧ LieRing.IsNilpotent M ∧
          ∀ N : LieSubalgebra ℚ L, M ≤ N → LieRing.IsNilpotent N → N = M) := by
  let L := TauCeti.LieAlgebra.AffineLine ℚ
  refine ⟨⟨⊤, by simp⟩, ?_, ?_⟩
  · rintro ⟨M, hM, hMnil⟩
    have htop : M = ⊤ := SetLike.coe_injective (by rw [hM, nilpotentizerAt_zero]; rfl)
    subst htop
    exact affineLine_not_isNilpotent ℚ
      ((LieSubalgebra.topEquiv (R := ℚ) (L := L)).nilpotent_iff_equiv_nilpotent.mp hMnil)
  · rintro ⟨M, _, huniq⟩
    let D := LieSubalgebra.lieSpan ℚ L {TauCeti.LieAlgebra.AffineLine.dilation ℚ}
    let T := LieSubalgebra.lieSpan ℚ L {TauCeti.LieAlgebra.AffineLine.translation ℚ}
    have isMax1D : ∀ (v : L), v ≠ 0 →
        let S := LieSubalgebra.lieSpan ℚ L {v}
        (0 : L) ∈ S ∧ LieRing.IsNilpotent S ∧
          ∀ N : LieSubalgebra ℚ L, S ≤ N → LieRing.IsNilpotent N → N = S := by
      intro v hv0 S
      have hS_span : S.toSubmodule = Submodule.span ℚ ({v} : Set L) :=
        LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun a ha b hb ↦ by
          rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb, lie_self]
      have hS_ab : IsLieAbelian S := by
        constructor
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        have ha' : a ∈ Submodule.span ℚ ({v} : Set L) := hS_span ▸ (ha : a ∈ S.toSubmodule)
        have hb' : b ∈ Submodule.span ℚ ({v} : Set L) := hS_span ▸ (hb : b ∈ S.toSubmodule)
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha'
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb'
        exact Subtype.ext (by
          change ⁅a, b⁆ = 0
          rw [← hr, ← hs, smul_lie, lie_smul, lie_self, smul_zero, smul_zero])
      refine ⟨S.zero_mem, inferInstance, fun N hSN hNnil ↦ ?_⟩
      refine le_antisymm ?_ hSN
      intro w hwN
      have hvw : LieRing.IsNilpotent (LieSubalgebra.lieSpan ℚ L {v, w}) := by
        have hle : LieSubalgebra.lieSpan ℚ L {v, w} ≤ N := by
          rw [LieSubalgebra.lieSpan_le]
          rintro z (rfl | rfl)
          · exact hSN (LieSubalgebra.subset_lieSpan (Set.mem_singleton z))
          · exact hwN
        exact (LieSubalgebra.inclusion_injective hle).lieAlgebra_isNilpotent
      have hbr : ⁅v, w⁆ = 0 := (affineLine_isNilpotent_lieSpan_pair_iff v w).mp hvw
      have h12 : v.1 * w.2 - v.2 * w.1 = 0 := congrArg Prod.snd hbr
      change w ∈ S.toSubmodule
      rw [hS_span, Submodule.mem_span_singleton]
      by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv0 (by ext <;> simp [hv1, h2])
        have hw1 : w.1 = 0 := by
          rw [hv1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h12
          exact h12.resolve_left hv2
        refine ⟨w.2 * v.2⁻¹, ?_⟩
        ext
        · change (w.2 * v.2⁻¹) * v.1 = w.1
          simp [hv1, hw1]
        · change (w.2 * v.2⁻¹) * v.2 = w.2
          rw [mul_assoc, inv_mul_cancel₀ hv2, mul_one]
      · refine ⟨w.1 * v.1⁻¹, ?_⟩
        ext
        · change (w.1 * v.1⁻¹) * v.1 = w.1
          rw [mul_assoc, inv_mul_cancel₀ hv1, mul_one]
        · have heq : v.1 * w.2 = v.2 * w.1 := sub_eq_zero.mp h12
          calc ((w.1 * v.1⁻¹ : ℚ) • v).2 = w.1 * v.1⁻¹ * v.2 := rfl
            _ = v.1⁻¹ * (v.2 * w.1) := by ring
            _ = v.1⁻¹ * (v.1 * w.2) := by rw [← heq]
            _ = w.2 := by rw [← mul_assoc, inv_mul_cancel₀ hv1, one_mul]
    have hD_eq : D = M := huniq D (isMax1D _ (by
      intro h
      have h1 : (TauCeti.LieAlgebra.AffineLine.dilation ℚ).1 = (0 : L).1 := congrArg Prod.fst h
      simp at h1))
    have hT_eq : T = M := huniq T (isMax1D _ (TauCeti.LieAlgebra.AffineLine.translation_ne_zero ℚ))
    have hDT : D = T := hD_eq.trans hT_eq.symm
    have hdilT : TauCeti.LieAlgebra.AffineLine.dilation ℚ ∈ T := by
      rw [← hDT]
      exact LieSubalgebra.subset_lieSpan (Set.mem_singleton _)
    have hT_span : T.toSubmodule =
        Submodule.span ℚ ({TauCeti.LieAlgebra.AffineLine.translation ℚ} : Set L) :=
      LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun a ha b hb ↦ by
        rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb, lie_self]
    have hdilT' : TauCeti.LieAlgebra.AffineLine.dilation ℚ ∈
        Submodule.span ℚ ({TauCeti.LieAlgebra.AffineLine.translation ℚ} : Set L) :=
      hT_span ▸ (hdilT : TauCeti.LieAlgebra.AffineLine.dilation ℚ ∈ T.toSubmodule)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdilT'
    have h0 := congrArg Prod.fst hc
    simp at h0

/-- Non-central nonzero counterexample: in `L = JordanSolvable3 ℚ × AffineLine ℚ` at
`x = (0, dilation ℚ) ∉ nil(L)`, `nil_L(x)` is a `4`-dimensional non-nilpotent Lie subalgebra
(and subspace) of `L`, so no maximal nilpotent subalgebra equals `nil_L(x)`. -/
theorem not_isNilpotent_nilpotentizerAt_jordanSolvable3_prod :
    let J := JordanSolvable3 ℚ
    let A := TauCeti.LieAlgebra.AffineLine ℚ
    let L := J × A
    let x : L := (0, TauCeti.LieAlgebra.AffineLine.dilation ℚ)
    x ≠ 0 ∧ x ∉ nilpotentizer ℚ L ∧
      (∃ S : LieSubalgebra ℚ L, (S : Set L) = nilpotentizerAt ℚ L x ∧ ¬ LieRing.IsNilpotent S) ∧
      ¬ (∃ M : LieSubalgebra ℚ L, (M : Set L) = nilpotentizerAt ℚ L x ∧ LieRing.IsNilpotent M) := by
  let J := JordanSolvable3 ℚ
  let A := TauCeti.LieAlgebra.AffineLine ℚ
  let L := J × A
  let x : L := (0, TauCeti.LieAlgebra.AffineLine.dilation ℚ)
  have hx0 : x ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : L ↦ p.2.1) h
    simp [x] at h1
  have hx_not : x ∉ nilpotentizer ℚ L := by
    rw [nilpotentizer_prod, LieAlgebra.AffineLine.nilpotentizer_eq_bot ℚ, Set.mem_prod]
    intro h
    have h1 := congrArg Prod.fst h.2
    simp [x] at h1
  let U : LieSubalgebra ℚ A := LieSubalgebra.lieSpan ℚ A {TauCeti.LieAlgebra.AffineLine.dilation ℚ}
  let S : LieSubalgebra ℚ L :=
    { carrier := Set.univ ×ˢ (U : Set A)
      zero_mem' := ⟨trivial, U.zero_mem⟩
      add_mem' := fun ha hb ↦ ⟨trivial, U.add_mem ha.2 hb.2⟩
      smul_mem' := fun c _ ha ↦ ⟨trivial, U.smul_mem c ha.2⟩
      lie_mem' := fun ha hb ↦ ⟨trivial, U.lie_mem ha.2 hb.2⟩ }
  have hS_set : (S : Set L) = nilpotentizerAt ℚ L x := by
    rw [nilpotentizerAt_prod, nilpotentizerAt_zero]
    ext ⟨j, b⟩
    change (j, b) ∈ (Set.univ ×ˢ (U : Set A)) ↔
      (j, b) ∈ Set.univ ×ˢ nilpotentizerAt ℚ A (TauCeti.LieAlgebra.AffineLine.dilation ℚ)
    rw [Set.mem_prod, Set.mem_prod]
    refine and_congr Iff.rfl ?_
    change b ∈ U ↔ LieRing.IsNilpotent (LieSubalgebra.lieSpan ℚ A
      {TauCeti.LieAlgebra.AffineLine.dilation ℚ, b})
    rw [affineLine_isNilpotent_lieSpan_pair_iff]
    have hU_span : U.toSubmodule =
        Submodule.span ℚ ({TauCeti.LieAlgebra.AffineLine.dilation ℚ} : Set A) :=
      LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun u hu v hv ↦ by
        rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv, lie_self]
    change b ∈ U.toSubmodule ↔ _
    rw [hU_span, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      rw [lie_smul, lie_self, smul_zero]
    · intro hbr
      have h2 := congrArg Prod.snd hbr
      simp only [TauCeti.LieAlgebra.AffineLine.snd_lie,
        TauCeti.LieAlgebra.AffineLine.fst_dilation, TauCeti.LieAlgebra.AffineLine.snd_dilation,
        one_mul, zero_mul, sub_zero, Prod.snd_zero] at h2
      refine ⟨b.1, Prod.ext ?_ ?_⟩
      · dsimp only [A]
        simp only [Prod.smul_fst, TauCeti.LieAlgebra.AffineLine.fst_dilation, smul_eq_mul, mul_one]
      · dsimp only [A]
        simp only [Prod.smul_snd, TauCeti.LieAlgebra.AffineLine.snd_dilation, smul_eq_mul, mul_zero,
          h2]
  have hS_nonnil : ¬ LieRing.IsNilpotent S := by
    intro hSnil
    let f : J →ₗ⁅ℚ⁆ S :=
      { toFun := fun j ↦ ⟨(j, 0), ⟨trivial, U.zero_mem⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm)
        map_lie' := fun {_ _} ↦ Subtype.ext (Prod.ext rfl (lie_zero 0).symm) }
    have hf : Function.Injective f := fun _ _ h ↦ congrArg (fun u : S ↦ u.1.1) h
    exact JordanSolvable3.not_isNilpotent ℚ (hf.lieAlgebra_isNilpotent)
  refine ⟨hx0, hx_not, ⟨S, hS_set, hS_nonnil⟩, ?_⟩
  rintro ⟨M, hM, hMnil⟩
  have hMS : M = S := SetLike.coe_injective (hM.trans hS_set.symm)
  exact hS_nonnil (hMS ▸ hMnil)

end SubspaceCounterexamples

/-! ### 2. Section 3, Lemma 3.2(v) counterexample -/

section SymmetryCounterexample

private lemma slFinTwo_nilpotentizerAt_h_eq (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    nilpotentizerAt K (SpecialLinear.sl (Fin 2) K)
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K)) =
      (Submodule.span K
        ({SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K)} :
          Set (SpecialLinear.sl (Fin 2) K)) : Set (SpecialLinear.sl (Fin 2) K)) := by
  let h : SpecialLinear.sl (Fin 2) K := SpecialLinear.singleSubSingle 0 1 1
  ext y
  rw [mem_nilpotentizerAt_iff, SetLike.mem_coe]
  constructor
  · intro hy
    have hmem : y ∈ LieSubalgebra.engel K h :=
      nilpotentizerAt_subset_engel h (mem_nilpotentizerAt_iff.mpr hy)
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff K h y).mp hmem
    have hy_exp := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle y zero_ne_one
    set a01 : K := y.val 0 1
    set a10 : K := y.val 1 0
    set a00 : K := y.val 0 0
    have hpow : ∀ m : ℕ,
        (LieAlgebra.ad K (SpecialLinear.sl (Fin 2) K) h ^ m) y =
          (2 : K) ^ m • (a01 • SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1) +
            (-2 : K) ^ m • (a10 • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero 1) +
            (if m = 0 then a00 • h else 0) := by
      intro m
      induction m with
      | zero =>
        simpa [h, a01, a10, a00] using hy_exp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, ih, lie_add, lie_add, lie_smul,
          lie_smul, lie_smul, lie_smul]
        have he : ⁅h, SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K)⁆ =
            (2 : K) • SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1 :=
          TauCeti.lie_singleSubSingle_single zero_ne_one 1
        have hf : ⁅h, SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)⁆ =
            -((2 : K) • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero 1) :=
          TauCeti.lie_singleSubSingle_single_swap zero_ne_one 1
        have hlast : ⁅h, if m = 0 then a00 • h else 0⁆ = 0 := by
          split_ifs <;> simp [lie_smul, lie_self]
        rw [he, hf, hlast, add_zero]
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
        congr 1
        · simp only [smul_smul]
          congr 1
          ring
        · simp only [smul_neg, smul_smul]
          rw [← neg_smul]
          congr 1
          ring
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [pow_zero, one_apply_eq_self] at hn
      subst hn
      exact zero_mem _
    · have h0 := hpow n
      rw [hn, ite_eq_right hn_pos.ne', add_zero] at h0
      have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) K ↦ M.val 0 1) h0
      have h10 := congrArg (fun M : SpecialLinear.sl (Fin 2) K ↦ M.val 1 0) h0
      have hadd : ∀ a b : SpecialLinear.sl (Fin 2) K, (a + b).val = a.val + b.val := fun _ _ ↦ rfl
      simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, hadd, SetLike.val_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, SpecialLinear.val_single,
        Matrix.single_apply] at h01 h10
      have h01' : (2 : K) ^ n * a01 = 0 := by simpa using h01.symm
      have h10' : (-2 : K) ^ n * a10 = 0 := by simpa using h10.symm
      have hy01 : a01 = 0 := (mul_eq_zero.mp h01').resolve_left (pow_ne_zero n h2)
      have hy10 : a10 = 0 :=
        (mul_eq_zero.mp h10').resolve_left (pow_ne_zero n (neg_ne_zero.mpr h2))
      change y ∈ Submodule.span K ({h} : Set (SpecialLinear.sl (Fin 2) K))
      rw [hy_exp]
      change a01 • SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1 +
          a10 • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero 1 + a00 • h ∈ _
      rw [hy01, hy10, zero_smul, zero_smul, add_zero, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton h))
  · intro hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hsp : (LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K) {h, c • h}).toSubmodule ≤
        Submodule.span K ({h} : Set (SpecialLinear.sl (Fin 2) K)) := by
      have hle : LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K) {h, c • h} ≤
          LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K) {h} := by
        rw [LieSubalgebra.lieSpan_le]
        rintro z (rfl | rfl)
        · exact LieSubalgebra.subset_lieSpan (Set.mem_singleton h)
        · exact (LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K) {h}).smul_mem c
            (LieSubalgebra.subset_lieSpan (Set.mem_singleton h))
      have h1_span : (LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K) {h}).toSubmodule =
          Submodule.span K ({h} : Set (SpecialLinear.sl (Fin 2) K)) :=
        LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero fun a ha b hb ↦ by
          rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb, lie_self]
      rw [← h1_span]
      exact (LieSubalgebra.toSubmodule_le_toSubmodule _ _).mpr hle
    have h_ab : IsLieAbelian (LieSubalgebra.lieSpan K (SpecialLinear.sl (Fin 2) K) {h, c • h}) := by
      constructor
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have ha' : a ∈ Submodule.span K ({h} : Set (SpecialLinear.sl (Fin 2) K)) :=
        hsp (ha : a ∈ (LieSubalgebra.lieSpan K _ {h, c • h}).toSubmodule)
      have hb' : b ∈ Submodule.span K ({h} : Set (SpecialLinear.sl (Fin 2) K)) :=
        hsp (hb : b ∈ (LieSubalgebra.lieSpan K _ {h, c • h}).toSubmodule)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha'
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb'
      exact Subtype.ext (by
        change ⁅a, b⁆ = 0
        rw [← hr, ← hs, smul_lie, lie_smul, lie_self, smul_zero, smul_zero])
    infer_instance

/-- Semisimple counterexample to naive symmetry of pointwise nilpotentizers when only one side is
an abelian subalgebra: in `L = sl (Fin 2) ℚ × sl (Fin 2) ℚ`, for `x = (h, h)` and `y = (h, 0)`
(both nonzero outside `nil(L) = {0}`), `nil_L(x)` is an abelian Lie subalgebra and `y ∈ nil_L(x)`,
yet `nil_L(y) ≠ nil_L(x)`. -/
theorem nilpotentizerAt_ne_of_mem_abelian_sl_fin_two_prod :
    let L := SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ
    let h : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.singleSubSingle 0 1 1
    let x : L := (h, h)
    let y : L := (h, 0)
    x ≠ 0 ∧ y ≠ 0 ∧ x ∉ nilpotentizer ℚ L ∧ y ∉ nilpotentizer ℚ L ∧
      (∃ S : LieSubalgebra ℚ L, (S : Set L) = nilpotentizerAt ℚ L x ∧ IsLieAbelian S) ∧
      y ∈ nilpotentizerAt ℚ L x ∧
      nilpotentizerAt ℚ L y ≠ nilpotentizerAt ℚ L x := by
  let L := SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ
  let h : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.singleSubSingle 0 1 1
  let e : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.single 0 1 zero_ne_one 1
  let x : L := (h, h)
  let y : L := (h, 0)
  have hh0 : h ≠ 0 := TauCeti.singleSubSingle_ne_zero zero_ne_one one_ne_zero
  have hx0 : x ≠ 0 := fun h0 ↦ hh0 (congrArg Prod.fst h0)
  have hy0 : y ≠ 0 := fun h0 ↦ hh0 (congrArg Prod.fst h0)
  have hnil_sl : nilpotentizer ℚ (SpecialLinear.sl (Fin 2) ℚ) = ({0} : Set _) :=
    SpecialLinear.sl_fin_two_nilpotentizer_eq_bot ℚ
  have hx_not : x ∉ nilpotentizer ℚ L := by
    rw [nilpotentizer_prod, hnil_sl, Set.mem_prod]
    exact fun hp ↦ hh0 hp.1
  have hy_not : y ∉ nilpotentizer ℚ L := by
    rw [nilpotentizer_prod, hnil_sl, Set.mem_prod]
    exact fun hp ↦ hh0 hp.1
  have hnilAt_h : nilpotentizerAt ℚ (SpecialLinear.sl (Fin 2) ℚ) h =
      (Submodule.span ℚ ({h} : Set _) : Set _) :=
    slFinTwo_nilpotentizerAt_h_eq ℚ two_ne_zero
  let S : LieSubalgebra ℚ L :=
    { carrier :=
        (Submodule.span ℚ ({h} : Set _) : Set _) ×ˢ (Submodule.span ℚ ({h} : Set _) : Set _)
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
      smul_mem' := fun c _ ha ↦ ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩
      lie_mem' := fun {u v} ha hb ↦ by
        obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp ha.1
        obtain ⟨s₁, hs₁⟩ := Submodule.mem_span_singleton.mp ha.2
        obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hb.1
        obtain ⟨s₂, hs₂⟩ := Submodule.mem_span_singleton.mp hb.2
        refine ⟨?_, ?_⟩
        · change ⁅u.1, v.1⁆ ∈ Submodule.span ℚ ({h} : Set _)
          rw [← hr₁, ← hr₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
          exact zero_mem _
        · change ⁅u.2, v.2⁆ ∈ Submodule.span ℚ ({h} : Set _)
          rw [← hs₁, ← hs₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
          exact zero_mem _ }
  have hS_set : (S : Set L) = nilpotentizerAt ℚ L x := by
    rw [nilpotentizerAt_prod, hnilAt_h]
    rfl
  have hS_ab : IsLieAbelian S := by
    constructor
    rintro ⟨⟨a₁, a₂⟩, ha₁, ha₂⟩ ⟨⟨b₁, b₂⟩, hb₁, hb₂⟩
    obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp ha₁
    obtain ⟨s₁, hs₁⟩ := Submodule.mem_span_singleton.mp ha₂
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hb₁
    obtain ⟨s₂, hs₂⟩ := Submodule.mem_span_singleton.mp hb₂
    change r₁ • h = a₁ at hr₁
    change s₁ • h = a₂ at hs₁
    change r₂ • h = b₁ at hr₂
    change s₂ • h = b₂ at hs₂
    apply Subtype.ext
    ext1
    · change ⁅a₁, b₁⁆ = 0
      rw [← hr₁, ← hr₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    · change ⁅a₂, b₂⁆ = 0
      rw [← hs₁, ← hs₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hy_mem : y ∈ nilpotentizerAt ℚ L x := by
    rw [← hS_set]
    exact ⟨Submodule.subset_span (Set.mem_singleton h), zero_mem _⟩
  have hne : nilpotentizerAt ℚ L y ≠ nilpotentizerAt ℚ L x := by
    intro heq
    have h0e_y : (h, e) ∈ nilpotentizerAt ℚ L y := by
      rw [nilpotentizerAt_prod, Set.mem_prod, hnilAt_h, nilpotentizerAt_zero]
      exact ⟨Submodule.subset_span (Set.mem_singleton h), Set.mem_univ e⟩
    rw [heq, ← hS_set] at h0e_y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h0e_y.2
    have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 0 1) hc
    simp [h, e, SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] at h01
  exact ⟨hx0, hy0, hx_not, hy_not, ⟨S, hS_set, hS_ab⟩, hy_mem, hne⟩

end SymmetryCounterexample

/-! ### 3. Section 4, Example 4.2 uniqueness remark counterexample -/

section InvertibleScalarCounterexample

/-- Counterexample in `t(2, ZMod 3)`: both `I₂` and `2 • I₂` are distinct invertible matrices
lying in `nil(t(2, ZMod 3))`, so `2 • I₂` is not the unique invertible matrix outside the four
graph components. -/
theorem exists_two_invertible_mem_nilpotentizer_upperTriangularFinTwo_zmod3 :
    let F := ZMod 3
    let L := TauCeti.upperTriangular F (Fin 2)
    let idM : L := ⟨(1 : Matrix (Fin 2) (Fin 2) F), TauCeti.mem_upperTriangular_iff.mpr
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    IsUnit (idM : Matrix (Fin 2) (Fin 2) F) ∧
      IsUnit (((2 : F) • idM : L) : Matrix (Fin 2) (Fin 2) F) ∧
      idM ≠ (2 : F) • idM ∧
      idM ∈ nilpotentizer F L ∧
      (2 : F) • idM ∈ nilpotentizer F L := by
  let F := ZMod 3
  let L := TauCeti.upperTriangular F (Fin 2)
  let idM : L := ⟨(1 : Matrix (Fin 2) (Fin 2) F), TauCeti.mem_upperTriangular_iff.mpr
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hid_unit : IsUnit (idM : Matrix (Fin 2) (Fin 2) F) := by
    change IsUnit (1 : Matrix (Fin 2) (Fin 2) F)
    exact isUnit_one
  have h2_unit : IsUnit (((2 : F) • idM : L) : Matrix (Fin 2) (Fin 2) F) := by
    have h2 : IsUnit (2 : F) := by decide
    change IsUnit ((2 : F) • (1 : Matrix (Fin 2) (Fin 2) F))
    rw [← Algebra.algebraMap_eq_smul_one]
    exact h2.map (algebraMap F (Matrix (Fin 2) (Fin 2) F))
  have hne : idM ≠ (2 : F) • idM := by
    intro h
    have h00 : (idM : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (((2 : F) • idM : L) : Matrix (Fin 2) (Fin 2) F) 0 0 :=
      congrArg (fun M : L ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) h
    have h00' : (1 : ZMod 3) = 2 := by simpa [idM] using h00
    exact absurd h00' (by decide)
  have hid_mem : idM ∈ center F L := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro w
    apply Subtype.ext
    change (w : Matrix (Fin 2) (Fin 2) F) * 1 - 1 * (w : Matrix (Fin 2) (Fin 2) F) = 0
    simp
  have hid_mem2 : (2 : F) • idM ∈ center F L := (center F L).smul_mem 2 hid_mem
  exact ⟨hid_unit, h2_unit, hne, center_subset_nilpotentizer hid_mem,
    center_subset_nilpotentizer hid_mem2⟩

end InvertibleScalarCounterexample

/-! ### 4. Section 6, Example 6.3 counterexamples (`n ≥ 3`) -/

section DiagonalCartanCounterexample

/-- Over any field `K` and any `m : ℕ`, the diagonal subalgebra `diagonalCartan (Fin (m + 3)) K`
of `sl (Fin (m + 3)) K` is not strongly self-centralizing: `x = diag(1, 1, -2, 0, ...)` is nonzero
in `diagonalCartan` yet commutes with the off-diagonal matrix unit `E₀₁`. -/
theorem not_isStronglySelfCentralizing_diagonalCartan_sl_fin_add_three (K : Type*) [Field K]
    (m : ℕ) :
    ¬ (SpecialLinear.diagonalCartan (Fin (m + 3)) K).IsStronglySelfCentralizing := by
  let n := Fin (m + 3)
  let i0 : n := ⟨0, by omega⟩
  let i1 : n := ⟨1, by omega⟩
  let i2 : n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; simp [i1, i2] at this
  let x : SpecialLinear.sl n K :=
    SpecialLinear.singleSubSingle i0 i2 1 + SpecialLinear.singleSubSingle i1 i2 1
  have hxU : x ∈ SpecialLinear.diagonalCartan n K :=
    (SpecialLinear.diagonalCartan n K).add_mem
      (SpecialLinear.singleSubSingle_mem_diagonalCartan i0 i2 1)
      (SpecialLinear.singleSubSingle_mem_diagonalCartan i1 i2 1)
  have hadd : ∀ a b : SpecialLinear.sl n K, (a + b).val = a.val + b.val := fun _ _ ↦ rfl
  have hx0 : x ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : SpecialLinear.sl n K ↦ M.val i0 i0) h0
    simp only [x, hadd, Matrix.add_apply, SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
      Matrix.single_apply, and_self, ↓reduceIte, h02.symm, h01.symm, sub_zero, add_zero,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at hval
    exact one_ne_zero hval
  let e01 : SpecialLinear.sl n K := SpecialLinear.single i0 i1 h01 1
  have he_cent : e01 ∈ centralizerSubalgebra K x := by
    rw [mem_centralizerSubalgebra_iff, SpecialLinear.lie_single_of_mem_diagonalCartan hxU h01 1]
    have hdiag : x.val i0 i0 - x.val i1 i1 = 0 := by
      simp [x, hadd, SpecialLinear.val_singleSubSingle, h01, h01.symm, h02.symm, h12.symm]
    rw [hdiag, zero_smul]
  have he_not : e01 ∉ SpecialLinear.diagonalCartan n K :=
    SpecialLinear.single_not_mem_diagonalCartan h01 one_ne_zero
  intro hssc
  rw [hssc.centralizer_eq hxU hx0] at he_cent
  exact he_not he_cent

/-- Prime-field witness with `p ∤ n`: in `sl (Fin 3) (ZMod 5)` (`p = 5`, `n = 3`, `¬ (5 ∣ 3)`),
`diagonalCartan (Fin 3) (ZMod 5)` fails to be strongly self-centralizing. -/
theorem not_isStronglySelfCentralizing_diagonalCartan_sl_fin_three_zmod5 :
    ¬ (5 ∣ 3) ∧ ¬ (SpecialLinear.diagonalCartan (Fin 3) (ZMod 5)).IsStronglySelfCentralizing := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by decide, not_isStronglySelfCentralizing_diagonalCartan_sl_fin_add_three (ZMod 5) 0⟩

end DiagonalCartanCounterexample

end Papers.arxiv_2506_19758
