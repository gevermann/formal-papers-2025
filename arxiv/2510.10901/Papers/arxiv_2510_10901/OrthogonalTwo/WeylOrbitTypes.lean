module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.OrthogonalTwo.Subgroups
public import PaperLib.RepresentationTheory.BurnsideRing.BurnsideModule

import Mathlib.GroupTheory.Index

/-!
# Weyl Groups, Closed Orbit Types, and Subconjugacy Multiplicities for O(2)

This module computes normalizers and Weyl groups $W(H) = N_{O(2)}(H)/H$ for all closed
subgroups of $O(2)$, characterizes the finite-Weyl closed orbit types
$\Phi_0^{\mathrm{closed}}(O(2)) = \{(O(2)), (SO(2))\} \cup \{(D_k) : k \ge 1\}$, proves
distinctness of these orbit types, and evaluates all subconjugacy multiplicities $n(L, K)$.
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real
open scoped Pointwise

/-! ### Normalizers, Weyl groups, and finite-Weyl closed orbit types -/

/-- `Circle` is infinite. -/
theorem infinite_circle : Infinite Circle := by
  refine Infinite.of_injective (fun n : ℕ ↦ Circle.exp (1 / ((n : ℝ) + 2))) fun m n h ↦ ?_
  rw [Circle.exp_eq_exp] at h
  rcases h with ⟨k, hk⟩
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hm1 : (1 / ((m : ℝ) + 2) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hn1 : (1 / ((n : ℝ) + 2) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hpi : (4 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hk0 : k = 0 := by
    by_contra hne
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hprod : (k : ℝ) * (2 * π) ≤ (-1) * (2 * π) :=
        mul_le_mul_of_nonneg_right hk_le h2pi.le
      nlinarith
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hprod : (1 : ℝ) * (2 * π) ≤ (k : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right hk_ge h2pi.le
      nlinarith
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero, one_div, inv_inj] at hk
  exact_mod_cast (add_right_cancel hk : (m : ℝ) = n)

/-- `O2` is infinite. -/
theorem infinite_o2 : Infinite O2 := by
  have : Infinite Circle := infinite_circle
  exact Infinite.of_injective rotHom rotHom_injective

/-- `SO2` is infinite. -/
theorem infinite_SO2 : Infinite SO2 := by
  have : Infinite Circle := infinite_circle
  exact Infinite.of_injective circleContinuousMulEquivSO2 circleContinuousMulEquivSO2.injective

/-- Normalizer of `SO2` in `O2` is all of `O2`. -/
@[simp]
theorem normalizer_SO2 : Subgroup.normalizer (SO2 : Set O2) = ⊤ :=
  have := SO2_normal
  Subgroup.normalizer_eq_top_iff.mpr this

/-- Explicit bijection `SO2.WeylGroup ≃ Bool`, showing $|W(SO(2))| = 2$. -/
private noncomputable def weylGroupSO2EquivBool : SO2.WeylGroup ≃ Bool where
  toFun w := Quotient.liftOn' w (fun n : Subgroup.normalizer (SO2 : Set O2) ↦
    @decide ((n : O2) ∈ SO2) (Classical.propDecidable _)) fun a b hab ↦ by
      have hab' : (a : O2)⁻¹ * (b : O2) ∈ SO2 :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
      have hiff : (a : O2) ∈ SO2 ↔ (b : O2) ∈ SO2 :=
        ⟨fun ha ↦ by
          have := SO2.mul_mem ha hab'
          simpa [mul_assoc] using this, fun hb ↦ by
          have := SO2.mul_mem hb (SO2.inv_mem hab')
          simpa [mul_assoc] using this⟩
      simp [hiff]
  invFun b :=
    if b then Subgroup.WeylGroup.mk ⟨1, Subgroup.mem_normalizer_iff.mpr (by simp)⟩
    else Subgroup.WeylGroup.mk ⟨kappa, by rw [normalizer_SO2]; exact Subgroup.mem_top _⟩
  left_inv w := by
    induction w using Quotient.inductionOn' with | h n =>
    change (if @decide ((n : O2) ∈ SO2) (Classical.propDecidable _) then _ else _) = _
    by_cases hn : (n : O2) ∈ SO2
    · simp only [decide_eq_true_eq, hn, ↓reduceIte]
      refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr ?_))
      simpa using hn
    · simp only [decide_eq_true_eq, hn, ↓reduceIte]
      refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr ?_))
      change ((kappa⁻¹ * (n : O2) : O2) : Matrix (Fin 2) (Fin 2) ℝ).det = 1
      rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, kappa_inv, kappa_det,
        det_eq_neg_one_of_notMem_SO2 hn]
      norm_num
  right_inv b := by
    cases b <;> simp
    norm_num

/-- `SO2` has finite Weyl group of cardinality `2`. -/
theorem weylCard_SO2 : OrbitType.weylCard (OrbitType.mk SO2) = 2 := by
  rw [OrbitType.weylCard_mk, Nat.card_congr weylGroupSO2EquivBool,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `OrbitType.HasFiniteWeylGroup` holds for `OrbitType.mk SO2`. -/
theorem hasFiniteWeylGroup_SO2 : OrbitType.HasFiniteWeylGroup (OrbitType.mk SO2) := by
  rw [OrbitType.hasFiniteWeylGroup_mk_iff]
  exact Finite.of_equiv Bool weylGroupSO2EquivBool.symm

/-- Normalizer of `dihedralSubgroupO2 k` in `O2` is `dihedralSubgroupO2 (2 * k)`. -/
theorem normalizer_dihedralSubgroupO2 (k : ℕ+) :
    Subgroup.normalizer (dihedralSubgroupO2 k : Set O2) = dihedralSubgroupO2 (2 * k) := by
  have hrot_iff (w : Circle) :
      rotHom w ∈ Subgroup.normalizer (dihedralSubgroupO2 k : Set O2) ↔
        rotHom w ∈ dihedralSubgroupO2 (2 * k) := by
    rw [Subgroup.mem_normalizer_iff, rotHom_mem_dihedralSubgroupO2_iff]
    constructor
    · intro hnorm
      have hk := (hnorm kappa).mp (kappa_mem_dihedralSubgroupO2 k)
      have hconj : rotHom w * kappa * (rotHom w)⁻¹ = rotHom (w ^ 2) * kappa := by
        calc
          rotHom w * kappa * (rotHom w)⁻¹
              = rotHom w * (kappa * rotHom w⁻¹) := by rw [map_inv, mul_assoc]
          _ = rotHom w * (rotHom w * kappa) := by rw [kappa_mul_rot, inv_inv]
          _ = rotHom (w ^ 2) * kappa := by rw [← mul_assoc, ← map_mul, sq]
      rw [hconj, rotHom_mul_kappa_mem_dihedralSubgroupO2_iff] at hk
      rw [PNat.mul_coe, PNat.val_ofNat, pow_mul]
      exact hk
    · intro hw h
      have hw2 : (w ^ 2) ^ (k : ℕ) = 1 := by
        rw [PNat.mul_coe, PNat.val_ofNat] at hw
        rwa [← pow_mul]
      have hwinv2 : ((w⁻¹) ^ 2) ^ (k : ℕ) = 1 := by
        rw [inv_pow, inv_pow, hw2, inv_one]
      have hconj_rot : ∀ u : Circle, ((u ^ 2) ^ (k : ℕ) = 1) →
          ∀ x ∈ dihedralSubgroupO2 k, rotHom u * x * (rotHom u)⁻¹ ∈ dihedralSubgroupO2 k := by
        intro u hu2 x hx
        rcases mem_dihedralSubgroupO2_iff.mp hx with ⟨z, hz, rfl | rfl⟩
        · have : rotHom u * rotHom z * (rotHom u)⁻¹ = rotHom z := by
            rw [← map_inv, ← map_mul, ← map_mul, mul_comm u z, mul_assoc, mul_inv_cancel, mul_one]
          rw [this, rotHom_mem_dihedralSubgroupO2_iff]
          exact hz
        · have : rotHom u * (rotHom z * kappa) * (rotHom u)⁻¹ =
              rotHom (z * u ^ 2) * kappa := by
            calc
              rotHom u * (rotHom z * kappa) * (rotHom u)⁻¹
                  = (rotHom u * rotHom z) * (kappa * rotHom u⁻¹) := by rw [map_inv]; group
              _ = rotHom (u * z) * (rotHom u * kappa) := by rw [map_mul, kappa_mul_rot, inv_inv]
              _ = rotHom (z * u ^ 2) * kappa := by
                rw [← mul_assoc, ← map_mul, mul_comm u z, mul_assoc, sq]
          rw [this, rotHom_mul_kappa_mem_dihedralSubgroupO2_iff, mul_pow, hz, hu2, one_mul]
      refine ⟨fun hh ↦ hconj_rot w hw2 h hh, fun hh ↦ ?_⟩
      have hback := hconj_rot w⁻¹ hwinv2 _ hh
      rw [map_inv, inv_inv] at hback
      simpa [mul_assoc] using hback
  ext g
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact hrot_iff w
  · have hk1 : kappa ∈ Subgroup.normalizer (dihedralSubgroupO2 k : Set O2) :=
      Subgroup.le_normalizer (kappa_mem_dihedralSubgroupO2 k)
    have hk2 : kappa ∈ dihedralSubgroupO2 (2 * k) := kappa_mem_dihedralSubgroupO2 (2 * k)
    rw [Subgroup.mul_mem_cancel_right _ hk1, Subgroup.mul_mem_cancel_right _ hk2]
    exact hrot_iff w

/-- `dihedralSubgroupO2 k` has finite Weyl group of cardinality `2`. -/
theorem weylCard_dihedralSubgroupO2 (k : ℕ+) :
    OrbitType.weylCard (OrbitType.mk (dihedralSubgroupO2 k)) = 2 := by
  rw [OrbitType.weylCard_mk]
  let H := dihedralSubgroupO2 k
  let N := Subgroup.normalizer (H : Set O2)
  let K : Subgroup N := H.subgroupOf N
  have hmul : Nat.card K * K.index = Nat.card N := Subgroup.card_mul_index K
  have hN : Nat.card N = 4 * k := by
    have hNeq : N = dihedralSubgroupO2 (2 * k) := normalizer_dihedralSubgroupO2 k
    rw [hNeq, card_dihedralSubgroupO2, PNat.mul_coe, PNat.val_ofNat]
    ring
  have hK : Nat.card K = 2 * k := by
    have hle : H ≤ N := Subgroup.le_normalizer
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, card_dihedralSubgroupO2]
  have hidx : K.index = Nat.card H.WeylGroup := rfl
  rw [hK, hN, hidx] at hmul
  have hkpos : 0 < (k : ℕ) := k.pos
  nlinarith

/-- `OrbitType.HasFiniteWeylGroup` holds for `OrbitType.mk (dihedralSubgroupO2 k)`. -/
theorem hasFiniteWeylGroup_dihedralSubgroupO2 (k : ℕ+) :
    OrbitType.HasFiniteWeylGroup (OrbitType.mk (dihedralSubgroupO2 k)) := by
  rw [OrbitType.hasFiniteWeylGroup_mk_iff]
  exact Nat.finite_of_card_ne_zero (by
    have h := weylCard_dihedralSubgroupO2 k
    rw [OrbitType.weylCard_mk] at h
    omega)

/-- Normalizer of `cyclicSubgroupO2 k` in `O2` is all of `O2`. -/
@[simp]
theorem normalizer_cyclicSubgroupO2 (k : ℕ+) :
    Subgroup.normalizer (cyclicSubgroupO2 k : Set O2) = ⊤ :=
  have := cyclicSubgroupO2_normal k
  Subgroup.normalizer_eq_top_iff.mpr this

/-- `cyclicSubgroupO2 k` does NOT have a finite Weyl group. -/
theorem not_hasFiniteWeylGroup_cyclicSubgroupO2 (k : ℕ+) :
    ¬ OrbitType.HasFiniteWeylGroup (OrbitType.mk (cyclicSubgroupO2 k)) := by
  rw [OrbitType.hasFiniteWeylGroup_mk_iff]
  intro hfin
  let N := Subgroup.normalizer (cyclicSubgroupO2 k : Set O2)
  let K : Subgroup N := (cyclicSubgroupO2 k).subgroupOf N
  have hidx : Finite (N ⧸ K) := hfin
  have hN_inf : Infinite N := by
    have : Infinite O2 := infinite_o2
    exact Infinite.of_injective
      (fun x : O2 ↦
        (⟨x, by dsimp [N]; rw [normalizer_cyclicSubgroupO2]; exact Subgroup.mem_top _⟩ : N))
      (fun a b h ↦ congrArg Subtype.val h)
  have hK_fin : Finite K :=
    Finite.of_equiv (cyclicSubgroupO2 k)
      (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv.symm
  have hmul : Nat.card K * Nat.card (N ⧸ K) = Nat.card N := Subgroup.card_mul_index K
  have hpos1 : 0 < Nat.card K := @Nat.card_pos K _ hK_fin
  have hpos2 : 0 < Nat.card (N ⧸ K) := @Nat.card_pos (N ⧸ K) _ hidx
  have hzero : Nat.card N = 0 := @Nat.card_eq_zero_of_infinite N hN_inf
  nlinarith

/-! ### Closed finite-Weyl orbit types and subconjugacy counts -/

/-- An orbit type $o \in \Phi(O(2))$ is closed if it is represented by a closed subgroup. -/
def IsClosedOrbitType (o : OrbitType O2) : Prop :=
  ∃ H : Subgroup O2, IsClosed (H : Set O2) ∧ OrbitType.mk H = o

/-- Conjugation in `O2` preserves closedness of subgroups. -/
theorem isClosed_conj_smul_iff (g : O2) {H : Subgroup O2} :
    IsClosed ((MulAut.conj g • H : Subgroup O2) : Set O2) ↔ IsClosed (H : Set O2) := by
  have himg : ((MulAut.conj g • H : Subgroup O2) : Set O2) =
      (fun x : O2 ↦ g⁻¹ * x * g) ⁻¹' (H : Set O2) := by
    ext x
    rw [SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Set.mem_preimage,
      SetLike.mem_coe]
    rfl
  have himg' : (H : Set O2) =
      (fun x : O2 ↦ g * x * g⁻¹) ⁻¹' ((MulAut.conj g • H : Subgroup O2) : Set O2) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.coe_pointwise_smul,
      Set.mem_smul_set_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    exact ⟨fun h ↦ by simpa [mul_assoc] using h, fun h ↦ by simpa [mul_assoc] using h⟩
  exact ⟨fun h ↦ himg' ▸ h.preimage (by fun_prop), fun h ↦ himg ▸ h.preimage (by fun_prop)⟩

/-- `OrbitType.mk H` is closed iff `H` itself is closed in `O2`. -/
@[simp]
theorem isClosedOrbitType_mk_iff {H : Subgroup O2} :
    IsClosedOrbitType (OrbitType.mk H) ↔ IsClosed (H : Set O2) := by
  refine ⟨?_, fun h ↦ ⟨H, h, rfl⟩⟩
  rintro ⟨K, hK, hmk⟩
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp hmk
  rw [← hg, isClosed_conj_smul_iff]
  exact hK

/-- The set $\Phi_0^{\mathrm{closed}}(O(2))$ of closed finite-Weyl orbit types of $O(2)$. -/
def closedFiniteWeylOrbitTypes : Set (OrbitType O2) :=
  {o : OrbitType O2 | IsClosedOrbitType o ∧ OrbitType.HasFiniteWeylGroup o}

/-- Characterization of $\Phi_0^{\mathrm{closed}}(O(2))$: exact disjoint union of `(O(2))`,
`(SO(2))`, and `(D_k)` for $k \ge 1$. -/
theorem mem_closedFiniteWeylOrbitTypes_iff {o : OrbitType O2} :
    o ∈ closedFiniteWeylOrbitTypes ↔
      o = OrbitType.mk ⊤ ∨ o = OrbitType.mk SO2 ∨
        ∃ k : ℕ+, o = OrbitType.mk (dihedralSubgroupO2 k) := by
  constructor
  · rintro ⟨hc, hfin⟩
    induction o using OrbitType.ind with | h H =>
    have hH : IsClosed (H : Set O2) := isClosedOrbitType_mk_iff.mp hc
    rcases isClosed_subgroup_o2_classification hH with h | h | ⟨k, h⟩ | ⟨k, h⟩
    · exact Or.inl (OrbitType.mk_eq_mk_iff.mpr h)
    · exact Or.inr (Or.inl (OrbitType.mk_eq_mk_iff.mpr h))
    · exact Or.inr (Or.inr ⟨k, OrbitType.mk_eq_mk_iff.mpr h⟩)
    · exfalso
      have heq : OrbitType.mk H = OrbitType.mk (cyclicSubgroupO2 k) :=
        OrbitType.mk_eq_mk_iff.mpr h
      rw [heq] at hfin
      exact not_hasFiniteWeylGroup_cyclicSubgroupO2 k hfin
  · rintro (rfl | rfl | ⟨k, rfl⟩)
    · exact ⟨isClosedOrbitType_mk_iff.mpr isClosed_univ, OrbitType.hasFiniteWeylGroup_top⟩
    · exact ⟨isClosedOrbitType_mk_iff.mpr isClosed_SO2, hasFiniteWeylGroup_SO2⟩
    · exact ⟨isClosedOrbitType_mk_iff.mpr (isClosed_dihedralSubgroupO2 k),
        hasFiniteWeylGroup_dihedralSubgroupO2 k⟩

/-- `(⊤)` is distinct from `(SO2)`. -/
theorem orbitType_top_ne_SO2 : OrbitType.mk (⊤ : Subgroup O2) ≠ OrbitType.mk SO2 := by
  intro h
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp h
  have h1 : kappa ∈ (MulAut.conj g • (⊤ : Subgroup O2) : Subgroup O2) := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    exact Subgroup.mem_top _
  rw [hg] at h1
  exact kappa_notMem_SO2 h1

/-- `(⊤)` is distinct from `(dihedralSubgroupO2 k)`. -/
theorem orbitType_top_ne_dihedral (k : ℕ+) :
    OrbitType.mk (⊤ : Subgroup O2) ≠ OrbitType.mk (dihedralSubgroupO2 k) := by
  intro h
  have hfin : Finite (⊤ : Subgroup O2) :=
    @Nat.finite_of_card_ne_zero _ (by
      rw [Subgroup.IsConjugate.card_eq (OrbitType.mk_eq_mk_iff.mp h), card_dihedralSubgroupO2]
      have hk : 0 < (k : ℕ) := k.pos
      omega)
  have : Infinite O2 := infinite_o2
  have ho2 : Finite O2 := Finite.of_equiv (⊤ : Subgroup O2) Subgroup.topEquiv.toEquiv
  exact not_finite O2

/-- `(SO2)` is distinct from `(dihedralSubgroupO2 k)`. -/
theorem orbitType_SO2_ne_dihedral (k : ℕ+) :
    OrbitType.mk SO2 ≠ OrbitType.mk (dihedralSubgroupO2 k) := by
  intro h
  have hfin : Finite SO2 :=
    @Nat.finite_of_card_ne_zero _ (by
      rw [Subgroup.IsConjugate.card_eq (OrbitType.mk_eq_mk_iff.mp h), card_dihedralSubgroupO2]
      have hk : 0 < (k : ℕ) := k.pos
      omega)
  have : Infinite SO2 := infinite_SO2
  exact not_finite SO2

/-- `(dihedralSubgroupO2 k) = (dihedralSubgroupO2 m)` iff `k = m`. -/
theorem orbitType_dihedral_inj {k m : ℕ+} :
    OrbitType.mk (dihedralSubgroupO2 k) = OrbitType.mk (dihedralSubgroupO2 m) ↔ k = m := by
  refine ⟨fun h ↦ PNat.coe_injective ?_, fun h ↦ h ▸ rfl⟩
  have hc := Subgroup.IsConjugate.card_eq (OrbitType.mk_eq_mk_iff.mp h)
  rw [card_dihedralSubgroupO2, card_dihedralSubgroupO2] at hc
  omega

private lemma conj_kappa_notMem_SO2 (g : O2) : MulAut.conj g kappa ∉ SO2 := by
  rw [mem_SO2_iff, MulAut.conj_apply, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Matrix.det_mul, Matrix.det_mul, kappa_det]
  have hdetg : (g : Matrix (Fin 2) (Fin 2) ℝ).det *
      ((g⁻¹ : O2) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    have h := congrArg Matrix.det (congrArg Subtype.val (mul_inv_cancel g))
    rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, Matrix.UnitaryGroup.one_val,
      Matrix.det_one] at h
    exact h
  intro h1
  have h1' : ((g : Matrix (Fin 2) (Fin 2) ℝ).det *
      ((g⁻¹ : O2) : Matrix (Fin 2) (Fin 2) ℝ).det) * (-1) = 1 := by
    ring_nf at h1 ⊢
    exact h1
  rw [hdetg] at h1'
  norm_num at h1'

/-- `n(O2, SO2) = 0`. -/
theorem subconjugateCount_top_SO2 :
    OrbitType.subconjugateCount (OrbitType.mk (⊤ : Subgroup O2)) (OrbitType.mk SO2) = 0 := by
  rw [OrbitType.subconjugateCount_mk]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨H', hconj, hle⟩ ↦ ?_⟩)
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp hconj
  have hk : MulAut.conj g kappa ∈ MulAut.conj g • H' :=
    Subgroup.smul_mem_pointwise_smul kappa (MulAut.conj g) H' (hle (Subgroup.mem_top _))
  rw [hg] at hk
  exact conj_kappa_notMem_SO2 g hk

/-- `n(D_k, SO2) = 0`. -/
theorem subconjugateCount_dihedral_SO2 (k : ℕ+) :
    OrbitType.subconjugateCount (OrbitType.mk (dihedralSubgroupO2 k)) (OrbitType.mk SO2) = 0 := by
  rw [OrbitType.subconjugateCount_mk]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨H', hconj, hle⟩ ↦ ?_⟩)
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp hconj
  have hk : MulAut.conj g kappa ∈ MulAut.conj g • H' :=
    Subgroup.smul_mem_pointwise_smul kappa (MulAut.conj g) H' (hle (kappa_mem_dihedralSubgroupO2 k))
  rw [hg] at hk
  exact conj_kappa_notMem_SO2 g hk

/-- `n(SO2, SO2) = 1`. -/
theorem subconjugateCount_SO2_SO2 :
    OrbitType.subconjugateCount (OrbitType.mk SO2) (OrbitType.mk SO2) = 1 := by
  rw [OrbitType.subconjugateCount_mk]
  have hunique : Unique {H' : Subgroup O2 // OrbitType.mk H' = OrbitType.mk SO2 ∧ SO2 ≤ H'} :=
    ⟨⟨SO2, rfl, le_rfl⟩, fun ⟨H', hconj, _⟩ ↦ Subtype.ext (by
      obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp hconj
      ext x
      have hx : x ∈ H' ↔ MulAut.conj g x ∈ MulAut.conj g • H' :=
        ⟨fun h ↦ Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) H' h,
         fun h ↦ by
           rcases h with ⟨y, hy, hyx⟩
           exact (MulAut.conj g).injective hyx ▸ hy⟩
      rw [hx, hg]
      exact ⟨fun h ↦ by
        simpa [MulAut.conj_apply, mul_assoc] using SO2_normal.conj_mem _ h g⁻¹,
        fun h ↦ SO2_normal.conj_mem x h g⟩)⟩
  exact Nat.card_unique

/-- `n(O2, D_m) = 0`. -/
theorem subconjugateCount_top_dihedral (m : ℕ+) :
    OrbitType.subconjugateCount
      (OrbitType.mk (⊤ : Subgroup O2)) (OrbitType.mk (dihedralSubgroupO2 m)) = 0 := by
  rw [OrbitType.subconjugateCount_mk]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨H', hconj, hle⟩ ↦ ?_⟩)
  have hc2 := (OrbitType.mk_eq_mk_iff.mp hconj).card_eq
  rw [card_dihedralSubgroupO2] at hc2
  have hm : 0 < (m : ℕ) := m.pos
  have hpos : 0 < Nat.card H' := by omega
  have : Finite H' := Nat.finite_of_card_ne_zero hpos.ne'
  have : Finite (⊤ : Subgroup O2) :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have : Infinite O2 := infinite_o2
  have ho2 : Finite O2 := Finite.of_equiv (⊤ : Subgroup O2) Subgroup.topEquiv.toEquiv
  exact not_finite O2

/-- `n(SO2, D_m) = 0`. -/
theorem subconjugateCount_SO2_dihedral (m : ℕ+) :
    OrbitType.subconjugateCount
      (OrbitType.mk SO2) (OrbitType.mk (dihedralSubgroupO2 m)) = 0 := by
  rw [OrbitType.subconjugateCount_mk]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨H', hconj, hle⟩ ↦ ?_⟩)
  have hc2 := (OrbitType.mk_eq_mk_iff.mp hconj).card_eq
  rw [card_dihedralSubgroupO2] at hc2
  have hm : 0 < (m : ℕ) := m.pos
  have hpos : 0 < Nat.card H' := by omega
  have : Finite H' := Nat.finite_of_card_ne_zero hpos.ne'
  have : Finite SO2 :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have : Infinite SO2 := infinite_SO2
  exact not_finite SO2

/-- Any conjugate of `dihedralSubgroupO2 m` containing `dihedralSubgroupO2 k` forces `k ∣ m` and
equals `dihedralSubgroupO2 m` itself. -/
private theorem eq_dihedral_of_conj_and_le {k m : ℕ+} {H' : Subgroup O2}
    (hconj : OrbitType.mk H' = OrbitType.mk (dihedralSubgroupO2 m))
    (hle : dihedralSubgroupO2 k ≤ H') :
    (k : ℕ) ∣ (m : ℕ) ∧ H' = dihedralSubgroupO2 m := by
  obtain ⟨g₀, hg₀⟩ := OrbitType.mk_eq_mk_iff.mp hconj
  have hH' : H' = MulAut.conj g₀⁻¹ • dihedralSubgroupO2 m := by
    rw [← hg₀, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  generalize g₀⁻¹ = g at hH'
  subst hH'
  have hgen : rotHom (circleGen k) ∈ MulAut.conj g • dihedralSubgroupO2 m :=
    hle (rotHom_mem_dihedralSubgroupO2_iff.mpr (by
      rw [← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen]))
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgen
  have hdvd : (k : ℕ) ∣ (m : ℕ) := by
    have hconj_rot : (MulAut.conj g)⁻¹ (rotHom (circleGen k)) = rotHom (circleGen k) ∨
        (MulAut.conj g)⁻¹ (rotHom (circleGen k)) = rotHom (circleGen k)⁻¹ := by
      rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · left
        change (rotHom w)⁻¹ * rotHom (circleGen k) * rotHom w = rotHom (circleGen k)
        rw [← map_inv, ← map_mul, ← map_mul, mul_comm w⁻¹ (circleGen k), inv_mul_cancel_right]
      · right
        change (rotHom w * kappa)⁻¹ * rotHom (circleGen k) * (rotHom w * kappa) =
          rotHom (circleGen k)⁻¹
        calc
          (rotHom w * kappa)⁻¹ * rotHom (circleGen k) * (rotHom w * kappa)
              = kappa * ((rotHom w)⁻¹ * rotHom (circleGen k) * rotHom w) * kappa := by
                simp only [mul_inv_rev, kappa_inv]; group
          _ = kappa * rotHom (circleGen k) * kappa := by
              have hc : (rotHom w)⁻¹ * rotHom (circleGen k) * rotHom w = rotHom (circleGen k) := by
                rw [← map_inv, ← map_mul, ← map_mul, mul_comm w⁻¹ (circleGen k),
                  inv_mul_cancel_right]
              rw [hc]
          _ = rotHom (circleGen k)⁻¹ := kappa_mul_rot_mul_kappa _
    rcases hconj_rot with hc | hc
    · change (MulAut.conj g)⁻¹ (rotHom (circleGen k)) ∈ dihedralSubgroupO2 m at hgen
      rw [hc, rotHom_mem_dihedralSubgroupO2_iff, ← orderOf_dvd_iff_pow_eq_one,
        orderOf_circleGen] at hgen
      exact hgen
    · change (MulAut.conj g)⁻¹ (rotHom (circleGen k)) ∈ dihedralSubgroupO2 m at hgen
      rw [hc, rotHom_mem_dihedralSubgroupO2_iff, inv_pow, inv_eq_one,
        ← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen] at hgen
      exact hgen
  refine ⟨hdvd, ?_⟩
  have hrot_conj : ∃ w : Circle,
      MulAut.conj g • dihedralSubgroupO2 m = MulAut.conj (rotHom w) • dihedralSubgroupO2 m := by
    rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨w, rfl⟩
    · refine ⟨w, ?_⟩
      ext x
      simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
      change (rotHom w * kappa)⁻¹ * x * (rotHom w * kappa) ∈ dihedralSubgroupO2 m ↔
        (rotHom w)⁻¹ * x * rotHom w ∈ dihedralSubgroupO2 m
      have hk : ∀ y : O2, kappa * y * kappa ∈ dihedralSubgroupO2 m ↔ y ∈ dihedralSubgroupO2 m := by
        intro y
        refine ⟨fun hy ↦ ?_, fun hy ↦
          (dihedralSubgroupO2 m).mul_mem
            ((dihedralSubgroupO2 m).mul_mem (kappa_mem_dihedralSubgroupO2 m) hy)
            (kappa_mem_dihedralSubgroupO2 m)⟩
        have h1 := (dihedralSubgroupO2 m).mul_mem
          ((dihedralSubgroupO2 m).mul_mem (kappa_mem_dihedralSubgroupO2 m) hy)
          (kappa_mem_dihedralSubgroupO2 m)
        have h2 : kappa * (kappa * (y * kappa)) ∈ dihedralSubgroupO2 m :=
          (dihedralSubgroupO2 m).mul_mem (kappa_mem_dihedralSubgroupO2 m)
            (by rwa [← mul_assoc])
        have h3 : kappa * (kappa * (y * kappa)) = y * kappa := by
          rw [← mul_assoc, kappa_mul_self, one_mul]
        rw [h3] at h2
        have h4 : (y * kappa) * kappa ∈ dihedralSubgroupO2 m :=
          (dihedralSubgroupO2 m).mul_mem h2 (kappa_mem_dihedralSubgroupO2 m)
        rwa [mul_assoc, kappa_mul_self, mul_one] at h4
      have hcalc : (rotHom w * kappa)⁻¹ * x * (rotHom w * kappa) =
          kappa * ((rotHom w)⁻¹ * x * rotHom w) * kappa := by
        simp only [mul_inv_rev, kappa_inv]
        group
      rw [hcalc, hk]
  rcases hrot_conj with ⟨w, hw_eq⟩
  rw [hw_eq] at hle ⊢
  have hkap : kappa ∈ MulAut.conj (rotHom w) • dihedralSubgroupO2 m :=
    hle (kappa_mem_dihedralSubgroupO2 k)
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hkap
  have hconj_k : (MulAut.conj (rotHom w))⁻¹ kappa = rotHom (w⁻¹ ^ 2) * kappa := by
    change (rotHom w)⁻¹ * kappa * rotHom w = rotHom (w⁻¹ ^ 2) * kappa
    calc
      (rotHom w)⁻¹ * kappa * rotHom w
          = rotHom w⁻¹ * (kappa * rotHom w) := by rw [map_inv, mul_assoc]
      _ = rotHom w⁻¹ * (rotHom w⁻¹ * kappa) := by rw [kappa_mul_rot]
      _ = rotHom (w⁻¹ ^ 2) * kappa := by rw [← mul_assoc, ← map_mul, sq]
  change (MulAut.conj (rotHom w))⁻¹ kappa ∈ dihedralSubgroupO2 m at hkap
  rw [hconj_k, rotHom_mul_kappa_mem_dihedralSubgroupO2_iff, ← pow_mul, inv_pow, inv_eq_one] at hkap
  have hnorm : rotHom w ∈ Subgroup.normalizer (dihedralSubgroupO2 m : Set O2) := by
    rw [normalizer_dihedralSubgroupO2, rotHom_mem_dihedralSubgroupO2_iff, PNat.mul_coe,
      PNat.val_ofNat]
    exact hkap
  exact Subgroup.conjAct_pointwise_smul_iff.mpr hnorm

/-- Subconjugacy of dihedral orbit types: `(D_k) ≤ (D_m)` iff `k ∣ m`. -/
theorem orbitType_dihedral_le_iff (k m : ℕ+) :
    OrbitType.mk (dihedralSubgroupO2 k) ≤ OrbitType.mk (dihedralSubgroupO2 m) ↔
      (k : ℕ) ∣ (m : ℕ) := by
  constructor
  · intro h
    rcases OrbitType.mk_le_mk_iff.mp h with ⟨g, hg⟩
    have hconj : OrbitType.mk (MulAut.conj g⁻¹ • dihedralSubgroupO2 m) =
        OrbitType.mk (dihedralSubgroupO2 m) := OrbitType.mk_conj_smul g⁻¹ _
    have hle : dihedralSubgroupO2 k ≤ MulAut.conj g⁻¹ • dihedralSubgroupO2 m := by
      rwa [← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g),
        ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    exact (eq_dihedral_of_conj_and_le hconj hle).1
  · rintro ⟨d, hd⟩
    refine OrbitType.mk_le_mk_iff.mpr ⟨1, ?_⟩
    rw [map_one, one_smul]
    rintro g ⟨z, hz, rfl | rfl⟩
    · exact rotHom_mem_dihedralSubgroupO2_iff.mpr (by rw [hd, pow_mul, hz, one_pow])
    · exact rotHom_mul_kappa_mem_dihedralSubgroupO2_iff.mpr (by rw [hd, pow_mul, hz, one_pow])

/-- Exact subconjugacy count $n(D_k, D_m) = [k \mid m]$. -/
theorem subconjugateCount_dihedral_dihedral (k m : ℕ+) :
    OrbitType.subconjugateCount
      (OrbitType.mk (dihedralSubgroupO2 k)) (OrbitType.mk (dihedralSubgroupO2 m)) =
        if (k : ℕ) ∣ (m : ℕ) then 1 else 0 := by
  rw [OrbitType.subconjugateCount_mk]
  split_ifs with hdvd
  · have hle : dihedralSubgroupO2 k ≤ dihedralSubgroupO2 m := by
      rintro g ⟨z, hz, rfl | rfl⟩
      · rcases hdvd with ⟨d, hd⟩
        exact rotHom_mem_dihedralSubgroupO2_iff.mpr (by rw [hd, pow_mul, hz, one_pow])
      · rcases hdvd with ⟨d, hd⟩
        exact rotHom_mul_kappa_mem_dihedralSubgroupO2_iff.mpr (by rw [hd, pow_mul, hz, one_pow])
    have hunique : Unique {H' : Subgroup O2 //
        OrbitType.mk H' = OrbitType.mk (dihedralSubgroupO2 m) ∧ dihedralSubgroupO2 k ≤ H'} :=
      ⟨⟨dihedralSubgroupO2 m, rfl, hle⟩, fun ⟨H', hconj, hle'⟩ ↦
        Subtype.ext (eq_dihedral_of_conj_and_le hconj hle').2⟩
    exact Nat.card_unique
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨H', hconj, hle'⟩ ↦
      hdvd (eq_dihedral_of_conj_and_le hconj hle').1⟩)

end Papers.arxiv_2510_10901
