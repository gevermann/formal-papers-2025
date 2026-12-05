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

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsFamilies
public import Papers.arxiv_2507_23171.TetrahedralCharacters
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Twisted Tetrahedral Small Subgroups of $U(2)$

Formalizes the twisted tetrahedral family of small finite subgroups of $U(2)$ from Section 4.2.2
(Theorem 4.1) of José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small finite
subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

* Unit quaternion `tetraQuatW0 = (-1 - i - j - k) / 2` and proof
  `tetraQuatW0 ∈ Quaternion.binaryTetrahedralSubgroup`.
* Generators `tetraTwistedGenX`, `tetraTwistedGenY`, `tetraTwistedGenZ`, `tetraTwistedGenW`,
  unitary representation `tetraUnitaryRhoHom : TetraPresented k →* U(2)` (equiv `tetraRho 1`),
  and subgroup `smallTetrahedralTwistedU2 k l ≤ U(2)` (`2 ≤ k`, `Odd l`, `Coprime l 3`).
* Exact order `8 * 3^k * l`, isomorphism `TetraPresented k × C_l ≃* smallTetrahedralTwistedU2 k l`,
  and smallness `isSmallU2_smallTetrahedralTwistedU2`.
* Exact Goursat reconstruction `(C_{6m}, C_{2m}; BT, BD_4)` (`m = 3^{k-1} l`, `BD_4 = Q_8`) via
  `natCard_u2FromGoursat`.

## Main declarations
* `tetraQuatW0`, `tetraQuatW0_mem_binaryTetrahedralSubgroup`.
* `tetraTwistedGenX`, `tetraTwistedGenY`, `tetraTwistedGenZ`, `tetraTwistedGenW`,
  `tetraUnitaryRhoHom`, `tetraUnitaryRho_equiv_tetraRho`, `smallTetrahedralTwistedU2`,
  `smallTetrahedralTwistedHom`, `smallTetrahedralTwistedU2_card_and_equiv`,
  `isSmallU2_smallTetrahedralTwistedU2`, `smallTetrahedralTwistedU2_eq_u2FromGoursat`.

## Source correspondence
* `sssec:sfsU2`, `thm:sfs`: twisted tetrahedral subgroup family $(C_{6m}, C_{2m}; BT, BD_4)$
  in $U(2)$ (`P'_{8 \cdot 3^k} \times C_l`).
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Quaternion
open Multiplicative (ofAdd toAdd)
open TauCeti (SU2)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

/-! ### 1. The Order-3 Hurwitz Unit `w₀ = (-1 - i - j - k) / 2` in `BT` -/

/-- Canonical order-3 unit quaternion `(-1 - i - j - k) / 2` in `binaryTetrahedralSubgroup`. -/
@[expose] noncomputable def tetraQuatW0 : unitary ℍ[ℝ] :=
  ⟨⟨-(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']; norm_num)⟩

@[simp] theorem coe_tetraQuatW0 :
    (tetraQuatW0 : ℍ[ℝ]) = ⟨-(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)⟩ := rfl

theorem tetraQuatW0_cube : tetraQuatW0 ^ 3 = 1 := by
  have h2 : (tetraQuatW0 : ℍ[ℝ]) ^ 2 + (tetraQuatW0 : ℍ[ℝ]) + 1 = 0 := by
    ext <;> simp [sq] <;> norm_num
  have h3 : (tetraQuatW0 : ℍ[ℝ]) ^ 3 - 1 =
      ((tetraQuatW0 : ℍ[ℝ]) - 1) * ((tetraQuatW0 : ℍ[ℝ]) ^ 2 + (tetraQuatW0 : ℍ[ℝ]) + 1) := by
    noncomm_ring
  rw [h2, mul_zero] at h3
  exact Subtype.ext (sub_eq_zero.mp h3)

theorem tetraQuatW0_conj_unitI :
    tetraQuatW0 * Quaternion.unitI * tetraQuatW0⁻¹ = Quaternion.unitJ := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext <;> simp; norm_num

theorem tetraQuatW0_conj_unitJ :
    tetraQuatW0 * Quaternion.unitJ * tetraQuatW0⁻¹ = Quaternion.unitI * Quaternion.unitJ := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext <;> simp; norm_num

private lemma q8_unitary_cases {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
    q = 1 ∨ q = -1 ∨ q = Quaternion.unitI ∨ q = -Quaternion.unitI ∨
    q = Quaternion.unitJ ∨ q = -Quaternion.unitJ ∨
    q = Quaternion.unitK ∨ q = -Quaternion.unitK := by
  let S : Set (unitary ℍ[ℝ]) :=
    {1, -1, Quaternion.unitI, -Quaternion.unitI, Quaternion.unitJ, -Quaternion.unitJ,
     Quaternion.unitK, -Quaternion.unitK}
  change q ∈ S
  have hmemS : ∀ a ∈ S, a = 1 ∨ a = -1 ∨ a = Quaternion.unitI ∨ a = -Quaternion.unitI ∨
      a = Quaternion.unitJ ∨ a = -Quaternion.unitJ ∨
      a = Quaternion.unitK ∨ a = -Quaternion.unitK := fun _ ha ↦ ha
  have hneg_S : ∀ {x : unitary ℍ[ℝ]}, x ∈ S → -x ∈ S := by
    intro x hx
    rcases hmemS x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [S, neg_neg]
  have hpos_S : ∀ {a b : unitary ℍ[ℝ]},
      (a = 1 ∨ a = Quaternion.unitI ∨ a = Quaternion.unitJ ∨ a = Quaternion.unitK) →
      (b = 1 ∨ b = Quaternion.unitI ∨ b = Quaternion.unitJ ∨ b = Quaternion.unitK) →
      a * b ∈ S := by
    have hi2 : Quaternion.unitI * Quaternion.unitI = -1 := by ext <;> simp [Unitary.coe_neg]
    have hj2 : Quaternion.unitJ * Quaternion.unitJ = -1 := by ext <;> simp [Unitary.coe_neg]
    have hk2 : Quaternion.unitK * Quaternion.unitK = -1 := by ext <;> simp [Unitary.coe_neg]
    have hij : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
    have hji : Quaternion.unitJ * Quaternion.unitI = -Quaternion.unitK := by
      ext <;> simp [Unitary.coe_neg]
    have hjk : Quaternion.unitJ * Quaternion.unitK = Quaternion.unitI := by ext <;> simp
    have hkj : Quaternion.unitK * Quaternion.unitJ = -Quaternion.unitI := by
      ext <;> simp [Unitary.coe_neg]
    have hki : Quaternion.unitK * Quaternion.unitI = Quaternion.unitJ := by ext <;> simp
    have hik : Quaternion.unitI * Quaternion.unitK = -Quaternion.unitJ := by
      ext <;> simp [Unitary.coe_neg]
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [S, hi2, hj2, hk2, hij, hji, hjk, hkj, hki, hik]
  have hsplit : ∀ {x : unitary ℍ[ℝ]}, x ∈ S →
      (∃ p, (p = 1 ∨ p = Quaternion.unitI ∨ p = Quaternion.unitJ ∨ p = Quaternion.unitK) ∧
        x = p) ∨
      (∃ p, (p = 1 ∨ p = Quaternion.unitI ∨ p = Quaternion.unitJ ∨ p = Quaternion.unitK) ∧
        x = -p) := by
    intro x hx
    rcases hmemS x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨1, .inl rfl, rfl⟩
    · exact .inr ⟨1, .inl rfl, rfl⟩
    · exact .inl ⟨Quaternion.unitI, .inr (.inl rfl), rfl⟩
    · exact .inr ⟨Quaternion.unitI, .inr (.inl rfl), rfl⟩
    · exact .inl ⟨Quaternion.unitJ, .inr (.inr (.inl rfl)), rfl⟩
    · exact .inr ⟨Quaternion.unitJ, .inr (.inr (.inl rfl)), rfl⟩
    · exact .inl ⟨Quaternion.unitK, .inr (.inr (.inr rfl)), rfl⟩
    · exact .inr ⟨Quaternion.unitK, .inr (.inr (.inr rfl)), rfl⟩
  have hrot2 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
    ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  let K : Subgroup (unitary ℍ[ℝ]) :=
    { carrier := S
      one_mem' := by simp [S]
      mul_mem' := fun {a b} ha hb ↦ by
        rcases hsplit ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
          rcases hsplit hb with ⟨q, hq', rfl⟩ | ⟨q, hq', rfl⟩
        · exact hpos_S hp hq'
        · simpa [mul_neg] using hneg_S (hpos_S hp hq')
        · simpa [neg_mul] using hneg_S (hpos_S hp hq')
        · simpa [neg_mul_neg] using hpos_S hp hq'
      inv_mem' := fun {a} ha ↦ by
        have hii : Quaternion.unitI⁻¹ = -Quaternion.unitI :=
          inv_eq_of_mul_eq_one_right (by ext <;> simp [Unitary.coe_neg])
        have hji : Quaternion.unitJ⁻¹ = -Quaternion.unitJ :=
          inv_eq_of_mul_eq_one_right (by ext <;> simp [Unitary.coe_neg])
        have hki : Quaternion.unitK⁻¹ = -Quaternion.unitK :=
          inv_eq_of_mul_eq_one_right (by ext <;> simp [Unitary.coe_neg])
        rcases hmemS a ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [S, hii, hji, hki] }
  have hsub : Quaternion.binaryDihedralUnitarySubgroup 2 ≤ K := by
    rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2, Subgroup.closure_le,
      Set.insert_subset_iff, Set.singleton_subset_iff, hrot2]
    exact ⟨by simp [K, S], by simp [K, S]⟩
  exact hsub hq

theorem tetraQuatW0_mem_binaryTetrahedralSubgroup :
    tetraQuatW0 ∈ Quaternion.binaryTetrahedralSubgroup := by
  have hex : ∃ w ∈ Quaternion.binaryTetrahedralSubgroup, (w : ℍ[ℝ]).re = -(1 / 2 : ℝ) := by
    have hsum : (∑ g : Quaternion.binaryTetrahedralSubgroup,
        (if (g.1 : ℍ[ℝ]).re = -(1 / 2 : ℝ) then 1 else 0 : ℕ)) ≠ 0 := by
      rw [Quaternion.sum_binaryTetrahedralSubgroup_re (fun x : ℝ ↦
        if x = -(1 / 2 : ℝ) then (1 : ℕ) else 0)]; norm_num
    obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact ⟨g.1, g.2, by by_contra hc; exact hg (ite_eq_right_iff.mpr fun h ↦ absurd h hc)⟩
  obtain ⟨w, hw, hre⟩ := hex
  have hQ_norm {q : unitary ℍ[ℝ]} (hq : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
      w * q * w⁻¹ ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
    have hker := Quaternion.ker_binaryTetrahedralCubicHom
    have hle := Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    let wB : Quaternion.binaryTetrahedralSubgroup := ⟨w, hw⟩
    let qB : Quaternion.binaryTetrahedralSubgroup := ⟨q, hle hq⟩
    have hqK : qB ∈ Quaternion.binaryTetrahedralCubicHom.ker := by
      rw [hker]; exact hq
    have hconjK : wB * qB * wB⁻¹ ∈ Quaternion.binaryTetrahedralCubicHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hqK]
      group
    rw [hker] at hconjK
    exact hconjK
  have hI_mem : Quaternion.unitI ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
    have hrot2 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
      ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact hrot2 ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2
  have hJ_mem := Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2
  have hK_mem : Quaternion.unitK ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
    (show Quaternion.unitK = Quaternion.unitI * Quaternion.unitJ by ext <;> simp) ▸
      mul_mem hI_mem hJ_mem
  have hcoord_sq {q : unitary ℍ[ℝ]} (hq : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
      ((q : ℍ[ℝ]).imI = 0 ∨ (q : ℍ[ℝ]).imI = 1 ∨ (q : ℍ[ℝ]).imI = -1) ∧
      ((q : ℍ[ℝ]).imJ = 0 ∨ (q : ℍ[ℝ]).imJ = 1 ∨ (q : ℍ[ℝ]).imJ = -1) ∧
      ((q : ℍ[ℝ]).imK = 0 ∨ (q : ℍ[ℝ]).imK = 1 ∨ (q : ℍ[ℝ]).imK = -1) := by
    rcases q8_unitary_cases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Unitary.coe_neg]
  let x := (w : ℍ[ℝ]).imI
  let y := (w : ℍ[ℝ]).imJ
  let z := (w : ℍ[ℝ]).imK
  have hns : (1 / 4 : ℝ) + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h := (Quaternion.mem_unitary_iff_normSq_eq_one (w : ℍ[ℝ])).mp w.2
    rw [Quaternion.normSq_def', hre] at h
    dsimp [x, y, z]; nlinarith
  have himI : (w * Quaternion.unitI * w⁻¹ : ℍ[ℝ]).imI = 2 * x ^ 2 - 1 / 2 := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.coe_unitI, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, hre]
    dsimp [x, y, z]; linarith
  have himJ : (w * Quaternion.unitJ * w⁻¹ : ℍ[ℝ]).imJ = 2 * y ^ 2 - 1 / 2 := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.coe_unitJ, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, hre]
    dsimp [x, y, z]; linarith
  have himK : (w * Quaternion.unitK * w⁻¹ : ℍ[ℝ]).imK = 2 * z ^ 2 - 1 / 2 := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.coe_unitK, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, hre]
    dsimp [x, y, z]; linarith
  have hcI := (hcoord_sq (hQ_norm hI_mem)).1
  have hcJ := (hcoord_sq (hQ_norm hJ_mem)).2.1
  have hcK := (hcoord_sq (hQ_norm hK_mem)).2.2
  rw [Submonoid.coe_mul, Submonoid.coe_mul, himI] at hcI
  rw [Submonoid.coe_mul, Submonoid.coe_mul, himJ] at hcJ
  rw [Submonoid.coe_mul, Submonoid.coe_mul, himK] at hcK
  have hx_sq : x ^ 2 = 1 / 4 := by
    rcases hcI with h | h | h
    · linarith
    · have hyz : y = 0 ∧ z = 0 := ⟨by nlinarith, by nlinarith⟩
      rw [hyz.1] at hcJ; norm_num at hcJ
    · nlinarith
  have hy_sq : y ^ 2 = 1 / 4 := by
    rcases hcJ with h | h | h
    · linarith
    · have hxz : x = 0 := by nlinarith
      rw [hxz] at hx_sq; norm_num at hx_sq
    · nlinarith
  have hz_sq : z ^ 2 = 1 / 4 := by
    rcases hcK with h | h | h
    · linarith
    · have hxy : x = 0 := by nlinarith
      rw [hxy] at hx_sq; norm_num at hx_sq
    · nlinarith
  have hx : x = 1 / 2 ∨ x = -(1 / 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with h | h
    exacts [.inl h, .inr h]
  have hy : y = 1 / 2 ∨ y = -(1 / 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show y ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with h | h
    exacts [.inl h, .inr h]
  have hz : z = 1 / 2 ∨ z = -(1 / 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with h | h
    exacts [.inl h, .inr h]
  have hle := Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
  have hI_bt : Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup := hle hI_mem
  have hJ_bt : Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup := hle hJ_mem
  have hK_bt : Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup := hle hK_mem
  have hconj (u v : unitary ℍ[ℝ]) (hv : v ∈ Quaternion.binaryTetrahedralSubgroup)
      (heq : u = v ∨ u = Quaternion.unitI * v * Quaternion.unitI⁻¹ ∨
        u = Quaternion.unitJ * v * Quaternion.unitJ⁻¹ ∨
        u = Quaternion.unitK * v * Quaternion.unitK⁻¹) :
      u ∈ Quaternion.binaryTetrahedralSubgroup := by
    rcases heq with rfl | rfl | rfl | rfl
    · exact hv
    · exact mul_mem (mul_mem hI_bt hv) (inv_mem hI_bt)
    · exact mul_mem (mul_mem hJ_bt hv) (inv_mem hJ_bt)
    · exact mul_mem (mul_mem hK_bt hv) (inv_mem hK_bt)
  have hwin : (tetraQuatW0 = w ∨ tetraQuatW0 = Quaternion.unitI * w * Quaternion.unitI⁻¹ ∨
      tetraQuatW0 = Quaternion.unitJ * w * Quaternion.unitJ⁻¹ ∨
      tetraQuatW0 = Quaternion.unitK * w * Quaternion.unitK⁻¹) ∨
      (tetraQuatW0 = w⁻¹ ∨ tetraQuatW0 = Quaternion.unitI * w⁻¹ * Quaternion.unitI⁻¹ ∨
      tetraQuatW0 = Quaternion.unitJ * w⁻¹ * Quaternion.unitJ⁻¹ ∨
      tetraQuatW0 = Quaternion.unitK * w⁻¹ * Quaternion.unitK⁻¹) := by
    rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1 <;> rcases hz with hz1 | hz1
    · right; left; apply Subtype.ext
      simp only [← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · left; right; right; right; apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · left; right; right; left; apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · right; right; left; apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · left; right; left; apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · right; right; right; left; apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · right; right; right; right; apply Subtype.ext
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
    · left; left; apply Subtype.ext
      ext <;> simp [hre, show (w : ℍ[ℝ]).imI = _ from hx1,
        show (w : ℍ[ℝ]).imJ = _ from hy1, show (w : ℍ[ℝ]).imK = _ from hz1]
  rcases hwin with h | h
  · exact hconj tetraQuatW0 w hw h
  · exact hconj tetraQuatW0 w⁻¹ (inv_mem hw) h

/-! ### 2. Generators, Homomorphism, Order, and Isomorphism -/

/-- Unitary generator `x = toSU(i)` for `smallTetrahedralTwistedU2 k l`. -/
noncomputable def tetraTwistedGenX : Matrix.unitaryGroup (Fin 2) ℂ :=
  quatToU2Hom Quaternion.unitI

/-- Unitary generator `y = toSU(j)` for `smallTetrahedralTwistedU2 k l`. -/
noncomputable def tetraTwistedGenY : Matrix.unitaryGroup (Fin 2) ℂ :=
  quatToU2Hom Quaternion.unitJ

/-- Unitary generator `z = ζ_{3^k} • toSU(w₀)` for `smallTetrahedralTwistedU2 k l`. -/
noncomputable def tetraTwistedGenZ (k : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  u2CoverHom (circleGen (3 ^ k), Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0)

/-- Central cyclic generator `w = ζ_l • I` for `smallTetrahedralTwistedU2 k l`. -/
noncomputable def tetraTwistedGenW (l : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  u2CoverHom (circleGen l, 1)

/-- Twisted small tetrahedral subgroup `(C_{6m}, C_{2m}; BT, BD_4) ≤ U(2)`
(`m = 3^{k-1} l`, `k ≥ 2`, `Odd l`, `gcd(l, 3) = 1`). -/
noncomputable def smallTetrahedralTwistedU2 (k l : ℕ) :
    Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  Subgroup.closure
    {tetraTwistedGenX, tetraTwistedGenY, tetraTwistedGenZ k, tetraTwistedGenW l}

theorem tetraTwistedGenX_def : tetraTwistedGenX = quatToU2Hom Quaternion.unitI := by rfl

theorem tetraTwistedGenY_def : tetraTwistedGenY = quatToU2Hom Quaternion.unitJ := by rfl

theorem tetraTwistedGenZ_def (k : ℕ) :
    tetraTwistedGenZ k =
      u2CoverHom (circleGen (3 ^ k), Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0) :=
  by rfl

theorem tetraTwistedGenW_def (l : ℕ) :
    tetraTwistedGenW l = u2CoverHom (circleGen l, 1) := by rfl

theorem smallTetrahedralTwistedU2_def (k l : ℕ) :
    smallTetrahedralTwistedU2 k l =
      Subgroup.closure
        {tetraTwistedGenX, tetraTwistedGenY, tetraTwistedGenZ k, tetraTwistedGenW l} := by rfl

/-- Canonical unitary embedding `P'_{8·3^k} →* U(2)` realizing the 2-dimensional small
representation on `TetraPresented k`. -/
noncomputable def tetraUnitaryRhoHom (k : ℕ) (hk : 1 ≤ k) :
    TetraPresented k →* Matrix.unitaryGroup (Fin 2) ℂ :=
  tetraPresentedLift tetraTwistedGenX tetraTwistedGenY (tetraTwistedGenZ k)
    (by
      have hi2 : Quaternion.unitI ^ 2 = -1 := by ext <;> simp [Unitary.coe_neg, sq]
      have hij2 : (Quaternion.unitI * Quaternion.unitJ) ^ 2 = -1 := by
        ext <;> simp [Unitary.coe_neg, sq]
      rw [tetraTwistedGenX, tetraTwistedGenY, ← map_mul, ← map_pow, ← map_pow, hi2, hij2])
    (by
      have hj2 : Quaternion.unitJ ^ 2 = -1 := by ext <;> simp [Unitary.coe_neg, sq]
      have hij2 : (Quaternion.unitI * Quaternion.unitJ) ^ 2 = -1 := by
        ext <;> simp [Unitary.coe_neg, sq]
      rw [tetraTwistedGenX, tetraTwistedGenY, ← map_mul, ← map_pow, ← map_pow, hj2, hij2])
    (by
      rw [tetraTwistedGenZ, tetraTwistedGenX, tetraTwistedGenY, quatToU2Hom_eq_u2CoverHom,
        quatToU2Hom_eq_u2CoverHom, ← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk,
        Prod.mk_mul_mk, mul_one, mul_inv_cancel, ← map_inv, ← map_mul, ← map_mul,
        tetraQuatW0_conj_unitI])
    (by
      rw [tetraTwistedGenZ, tetraTwistedGenX, tetraTwistedGenY, quatToU2Hom_eq_u2CoverHom,
        quatToU2Hom_eq_u2CoverHom, ← map_inv, ← map_mul, ← map_mul, ← map_mul, Prod.inv_mk,
        Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_mul_mk, mul_one,
        ← map_inv, ← map_mul, ← map_mul, ← map_mul, tetraQuatW0_conj_unitJ])
    (by
      have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [tetraTwistedGenZ, ← map_pow, Prod.pow_mk, circleGen_pow_self, ← map_pow,
        ← h3k, pow_mul, tetraQuatW0_cube, one_pow, map_one, Prod.mk_one_one, map_one])

@[simp] theorem tetraUnitaryRhoHom_x (k : ℕ) (hk : 1 ≤ k) :
    tetraUnitaryRhoHom k hk (tetraX k) = tetraTwistedGenX := by
  dsimp [tetraUnitaryRhoHom]; exact tetraPresentedLift_x ..

@[simp] theorem tetraUnitaryRhoHom_y (k : ℕ) (hk : 1 ≤ k) :
    tetraUnitaryRhoHom k hk (tetraY k) = tetraTwistedGenY := by
  dsimp [tetraUnitaryRhoHom]; exact tetraPresentedLift_y ..

@[simp] theorem tetraUnitaryRhoHom_z (k : ℕ) (hk : 1 ≤ k) :
    tetraUnitaryRhoHom k hk (tetraZ k) = tetraTwistedGenZ k := by
  dsimp [tetraUnitaryRhoHom]; exact tetraPresentedLift_z ..

private lemma coe_circleGen_three_pow (k : ℕ) : (circleGen (3 ^ k) : ℂ) = tetraZeta k := by
  rw [coe_circleGen_eq_zeta, zeta_def, tetraZeta_def]

private lemma tetraUnitaryRhoHom_classRep {k : ℕ} (hk : 1 ≤ k) (l : Fin (3 ^ (k - 1))) :
    tetraUnitaryRhoHom k hk (tetraClassRep k 0 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val), 1) ∧
    tetraUnitaryRhoHom k hk (tetraClassRep k 1 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val),
        Quaternion.unitaryEquivSpecialUnitaryGroup (-1)) ∧
    tetraUnitaryRhoHom k hk (tetraClassRep k 2 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val + 1),
        Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0) ∧
    tetraUnitaryRhoHom k hk (tetraClassRep k 3 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val + 2),
        Quaternion.unitaryEquivSpecialUnitaryGroup (tetraQuatW0 ^ 2)) ∧
    tetraUnitaryRhoHom k hk (tetraClassRep k 4 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val + 1),
        Quaternion.unitaryEquivSpecialUnitaryGroup (Quaternion.unitI * tetraQuatW0)) ∧
    tetraUnitaryRhoHom k hk (tetraClassRep k 5 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val + 2),
        Quaternion.unitaryEquivSpecialUnitaryGroup (-(tetraQuatW0 ^ 2))) ∧
    tetraUnitaryRhoHom k hk (tetraClassRep k 6 l) =
      u2CoverHom (circleGen (3 ^ k) ^ (3 * l.val),
        Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) := by
  have hzpow (r : ℕ) : tetraUnitaryRhoHom k hk (tetraZ k ^ r) =
      u2CoverHom (circleGen (3 ^ k) ^ r,
        Quaternion.unitaryEquivSpecialUnitaryGroup (tetraQuatW0 ^ r)) := by
    rw [map_pow, tetraUnitaryRhoHom_z, tetraTwistedGenZ, ← map_pow, Prod.pow_mk, map_pow]
  have hw3l : tetraQuatW0 ^ (3 * l.val) = 1 := by
    rw [pow_mul, tetraQuatW0_cube, one_pow]
  have hw3l1 : tetraQuatW0 ^ (3 * l.val + 1) = tetraQuatW0 := by
    rw [pow_succ, hw3l, one_mul]
  have hw3l2 : tetraQuatW0 ^ (3 * l.val + 2) = tetraQuatW0 ^ 2 := by
    rw [pow_add, hw3l, one_mul]
  have hx1 : tetraUnitaryRhoHom k hk (tetraX k) =
      u2CoverHom (1, Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) := by
    rw [tetraUnitaryRhoHom_x, tetraTwistedGenX, quatToU2Hom_eq_u2CoverHom]
  have hx2 : tetraUnitaryRhoHom k hk (tetraX k ^ 2) =
      u2CoverHom (1, Quaternion.unitaryEquivSpecialUnitaryGroup (-1)) := by
    rw [map_pow, hx1, ← map_pow, Prod.pow_mk, one_pow, ← map_pow,
      show Quaternion.unitI ^ 2 = -1 by ext <;> simp [Unitary.coe_neg, sq]]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show tetraClassRep k 0 l = tetraZ k ^ (3 * l.val) from rfl, hzpow, hw3l, map_one]
  · rw [show tetraClassRep k 1 l = tetraX k ^ 2 * tetraZ k ^ (3 * l.val) from rfl,
      map_mul, hx2, hzpow, hw3l, ← map_mul, Prod.mk_mul_mk, one_mul, map_one, mul_one]
  · rw [show tetraClassRep k 2 l = tetraZ k ^ (3 * l.val + 1) from rfl, hzpow, hw3l1]
  · rw [show tetraClassRep k 3 l = tetraZ k ^ (3 * l.val + 2) from rfl, hzpow, hw3l2]
  · rw [show tetraClassRep k 4 l = tetraX k * tetraZ k ^ (3 * l.val + 1) from rfl,
      map_mul, hx1, hzpow, hw3l1, ← map_mul, Prod.mk_mul_mk, one_mul, ← map_mul]
  · rw [show tetraClassRep k 5 l = tetraX k ^ 2 * tetraZ k ^ (3 * l.val + 2) from rfl,
      map_mul, hx2, hzpow, hw3l2, ← map_mul, Prod.mk_mul_mk, one_mul, ← map_mul]
    congr 2; exact Subtype.ext (by simp [Unitary.coe_neg])
  · rw [show tetraClassRep k 6 l = tetraX k * tetraZ k ^ (3 * l.val) from rfl,
      map_mul, hx1, hzpow, hw3l, ← map_mul, Prod.mk_mul_mk, one_mul, map_one, mul_one]

private lemma trace_u2CoverHom_quat (z : Circle) (q : unitary ℍ[ℝ]) :
    (u2CoverHom (z, Quaternion.unitaryEquivSpecialUnitaryGroup q) : Mat2).trace =
      (z : ℂ) * ((2 * (q : ℍ[ℝ]).re : ℝ) : ℂ) := by
  rw [coe_u2CoverHom, Matrix.trace_smul, smul_eq_mul,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.trace_toComplexMatrix]

/-- Unitary representation on `Fin 2 → ℂ` induced by `tetraUnitaryRhoHom`. -/
noncomputable def tetraUnitaryRhoRep (k : ℕ) (hk : 1 ≤ k) :
    Representation ℂ (TetraPresented k) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (tetraUnitaryRhoHom k hk g : Mat2)
  map_one' := by ext i; simp
  map_mul' g₁ g₂ := by ext i; simp [Module.End.mul_eq_comp]

/-- Evaluation of `tetraUnitaryRhoRep` on vectors agrees with `Matrix.mulVec` by
`tetraUnitaryRhoHom`. -/
theorem tetraUnitaryRhoRep_apply (k : ℕ) (hk : 1 ≤ k) (g : TetraPresented k) (v : Fin 2 → ℂ) :
    tetraUnitaryRhoRep k hk g v =
      (tetraUnitaryRhoHom k hk g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v := by
  rfl

/-- Equivalence between the unitary realization `tetraUnitaryRhoRep` and the matrix realization
`tetraRho 1` from §5.3. -/
theorem tetraUnitaryRho_equiv_tetraRho (k : ℕ) (hk : 1 ≤ k) :
    Nonempty ((tetraUnitaryRhoRep k hk).Equiv (tetraRho k hk 1)) := by
  apply Representation.nonempty_equiv_of_character_eq
  ext g
  obtain ⟨⟨t, l⟩, htl⟩ := (tetraConjClassesEquiv k hk).surjective (ConjClasses.mk g)
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (tetraConjClassesEquiv_apply k hk (t, l) ▸ htl))
  dsimp only at hc
  rw [← hc, Representation.char_conj, Representation.char_conj]
  have htr (h : TetraPresented k) : (tetraUnitaryRhoRep k hk).character h =
      (tetraUnitaryRhoHom k hk h : Mat2).trace := by
    change LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLin' (tetraUnitaryRhoHom k hk h : Mat2)) = _
    exact Matrix.trace_toLin'_eq _
  rw [htr]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := tetraUnitaryRhoHom_classRep hk l
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := character_tetraRho_reps k hk 1 l
  have hw0re : (tetraQuatW0 : ℍ[ℝ]).re = -(1 / 2 : ℝ) := rfl
  have hw02re : (((tetraQuatW0 ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]).re) = -(1 / 2 : ℝ) := by
    simp [sq]; norm_num
  have hiwre : (((Quaternion.unitI * tetraQuatW0 : unitary ℍ[ℝ]) : ℍ[ℝ]).re) = 1 / 2 := by simp
  have hnwre : (((-(tetraQuatW0 ^ 2) : unitary ℍ[ℝ]) : ℍ[ℝ]).re) = 1 / 2 := by
    simp [Unitary.coe_neg, sq]; norm_num
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
    fin_cases t <;> simp
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, show (1 : SU2) = Quaternion.unitaryEquivSpecialUnitaryGroup 1 from (map_one _).symm,
      trace_u2CoverHom_quat, Circle.coe_pow, coe_circleGen_three_pow, c0]
    simp; ring
  · rw [h1, trace_u2CoverHom_quat, Circle.coe_pow, coe_circleGen_three_pow, c1]
    simp [Unitary.coe_neg]; ring
  · rw [h2, trace_u2CoverHom_quat, Circle.coe_pow, coe_circleGen_three_pow, hw0re, c2]
    push_cast; ring
  · rw [h3, trace_u2CoverHom_quat, Circle.coe_pow, coe_circleGen_three_pow, hw02re, c3]
    push_cast; ring
  · rw [h4, trace_u2CoverHom_quat, Circle.coe_pow, coe_circleGen_three_pow, hiwre, c4]
    push_cast; ring
  · rw [h5, trace_u2CoverHom_quat, Circle.coe_pow, coe_circleGen_three_pow, hnwre, c5]
    push_cast; ring
  · rw [h6, trace_u2CoverHom_quat, Quaternion.coe_unitI, c6]
    simp

/-- Canonical homomorphism `P'_{8·3^k} × C_l →* smallTetrahedralTwistedU2 k l`. -/
noncomputable def smallTetrahedralTwistedHom (k l : ℕ) (hk : 2 ≤ k) [NeZero l] :
    TetraPresented k × Multiplicative (ZMod l) →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun p :=
    tetraUnitaryRhoHom k (by omega) p.1 * u2CoverHom (circleGen l ^ p.2.toAdd.val, 1)
  map_one' := by simp
  map_mul' p q := by
    have hpow : circleGen l ^ (p.2.toAdd + q.2.toAdd).val =
        circleGen l ^ p.2.toAdd.val * circleGen l ^ q.2.toAdd.val := by
      have hmod (a : ℕ) : circleGen l ^ a = circleGen l ^ (a % l) := by
        conv_lhs => rw [← Nat.mod_add_div a l, pow_add, pow_mul, circleGen_pow_self,
          one_pow, mul_one]
      rw [← pow_add, hmod (p.2.toAdd.val + q.2.toAdd.val), ZMod.val_add, ← hmod]
    have hcomm (a : U2) (z : Circle) : a * u2CoverHom (z, 1) = u2CoverHom (z, 1) * a :=
      Subtype.ext (by simp [coe_u2CoverHom])
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, hpow,
      show (circleGen l ^ p.2.toAdd.val * circleGen l ^ q.2.toAdd.val, (1 : SU2)) =
        (circleGen l ^ p.2.toAdd.val, 1) * (circleGen l ^ q.2.toAdd.val, 1) by simp]
    calc (tetraUnitaryRhoHom k (by omega) p.1 * tetraUnitaryRhoHom k (by omega) q.1) *
          (u2CoverHom (circleGen l ^ p.2.toAdd.val, 1) *
            u2CoverHom (circleGen l ^ q.2.toAdd.val, 1))
        = tetraUnitaryRhoHom k (by omega) p.1 *
            (tetraUnitaryRhoHom k (by omega) q.1 *
              u2CoverHom (circleGen l ^ p.2.toAdd.val, 1)) *
            u2CoverHom (circleGen l ^ q.2.toAdd.val, 1) := by group
      _ = tetraUnitaryRhoHom k (by omega) p.1 *
            (u2CoverHom (circleGen l ^ p.2.toAdd.val, 1) *
              tetraUnitaryRhoHom k (by omega) q.1) *
            u2CoverHom (circleGen l ^ q.2.toAdd.val, 1) := by
          rw [hcomm (tetraUnitaryRhoHom k (by omega) q.1)]
      _ = _ := by group

theorem smallTetrahedralTwistedHom_apply (k l : ℕ) (hk : 2 ≤ k) [NeZero l]
    (p : TetraPresented k × Multiplicative (ZMod l)) :
    smallTetrahedralTwistedHom k l hk p =
      tetraUnitaryRhoHom k (by omega) p.1 * u2CoverHom (circleGen l ^ p.2.toAdd.val, 1) := by rfl

theorem range_smallTetrahedralTwistedHom (k l : ℕ) (hk : 2 ≤ k) (hl : 0 < l) [NeZero l] :
    (smallTetrahedralTwistedHom k l hk).range = smallTetrahedralTwistedU2 k l := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨g, c⟩, rfl⟩
    have hgen : tetraUnitaryRhoHom k (by omega) g ∈ smallTetrahedralTwistedU2 k l := by
      have hle : Subgroup.closure {tetraX k, tetraY k, tetraZ k} ≤
          (smallTetrahedralTwistedU2 k l).comap (tetraUnitaryRhoHom k (by omega)) := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl | rfl)
        · rw [SetLike.mem_coe, Subgroup.mem_comap, tetraUnitaryRhoHom_x]
          exact Subgroup.subset_closure (by simp)
        · rw [SetLike.mem_coe, Subgroup.mem_comap, tetraUnitaryRhoHom_y]
          exact Subgroup.subset_closure (by simp)
        · rw [SetLike.mem_coe, Subgroup.mem_comap, tetraUnitaryRhoHom_z]
          exact Subgroup.subset_closure (by simp)
      have htop : Subgroup.closure {tetraX k, tetraY k, tetraZ k} = (⊤ : Subgroup _) := by
        rw [eq_top_iff]; intro x _
        obtain ⟨⟨p, q, r⟩, rfl⟩ := (tetraNormalFormEquiv k (by omega)).surjective x
        rw [tetraNormalFormEquiv_apply]
        exact mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
            (pow_mem (Subgroup.subset_closure (by simp)) _))
          (pow_mem (Subgroup.subset_closure (by simp)) _)
      exact hle (htop ▸ Subgroup.mem_top g)
    have hzw : u2CoverHom (circleGen l ^ c.toAdd.val, 1) ∈ smallTetrahedralTwistedU2 k l := by
      have hpow : u2CoverHom (circleGen l ^ c.toAdd.val, 1) =
          tetraTwistedGenW l ^ c.toAdd.val := by
        rw [tetraTwistedGenW, ← map_pow]; simp
      rw [hpow]; exact pow_mem (Subgroup.subset_closure (by simp)) _
    exact mul_mem hgen hzw
  · rw [smallTetrahedralTwistedU2, Subgroup.closure_le]
    rintro u (rfl | rfl | rfl | rfl)
    · exact ⟨(tetraX k, 1), by simp [smallTetrahedralTwistedHom]⟩
    · exact ⟨(tetraY k, 1), by simp [smallTetrahedralTwistedHom]⟩
    · exact ⟨(tetraZ k, 1), by simp [smallTetrahedralTwistedHom]⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hl1
      · refine ⟨(1, 1), ?_⟩
        have hz : circleGen 1 = 1 := by simpa using circleGen_pow_self 1
        simp [smallTetrahedralTwistedHom, tetraTwistedGenW, hz]
      · have hv1 : (1 : ZMod l).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast_of_lt hl1]
        exact ⟨(1, ofAdd 1), by simp [smallTetrahedralTwistedHom, tetraTwistedGenW, hv1]⟩

private lemma det_sub_one_conj_u2 (u v : U2) :
    (((u * v * u⁻¹ : U2) : Mat2) - 1).det = ((v : Mat2) - 1).det := by
  have hi : (u : Mat2) * ((u⁻¹ : U2) : Mat2) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  rw [show ((u * v * u⁻¹ : U2) : Mat2) - 1 = (u : Mat2) * ((v : Mat2) - 1) * (u⁻¹ : U2) by
    simp [mul_sub, sub_mul, mul_assoc]]
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (((v : Mat2) - 1).det), mul_assoc,
    ← Matrix.det_mul, hi, Matrix.det_one, mul_one]

private lemma smallTetrahedralTwisted_small_or_trivial (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l 3) [NeZero l] (g : TetraPresented k) (c : Multiplicative (ZMod l)) :
    ((smallTetrahedralTwistedHom k l hk (g, c) : Mat2) - 1).det = 0 → g = 1 ∧ c = 1 := by
  intro hdet
  have hl_pos : 0 < l := hodd.pos
  have hk1 : 1 ≤ k := by omega
  obtain ⟨⟨t, s⟩, hts⟩ := (tetraConjClassesEquiv k hk1).surjective (ConjClasses.mk g)
  obtain ⟨c₀, hc₀⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (tetraConjClassesEquiv_apply k hk1 (t, s) ▸ hts))
  let U : U2 := tetraUnitaryRhoHom k hk1 c₀
  let w : Circle := circleGen l ^ c.toAdd.val
  have hconj_eq : smallTetrahedralTwistedHom k l hk (g, c) =
      U * (tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * u2CoverHom (w, 1)) * U⁻¹ := by
    have hcomm (a : U2) (z : Circle) : a * u2CoverHom (z, 1) = u2CoverHom (z, 1) * a :=
      Subtype.ext (by simp [coe_u2CoverHom])
    dsimp [smallTetrahedralTwistedHom]
    rw [← hc₀, map_mul, map_mul, map_inv]
    change U * tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * U⁻¹ * u2CoverHom (w, 1) = _
    calc U * tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * U⁻¹ * u2CoverHom (w, 1)
        = U * tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * (U⁻¹ * u2CoverHom (w, 1)) := by
          group
      _ = U * tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * (u2CoverHom (w, 1) * U⁻¹) := by
          rw [hcomm U⁻¹ w]
      _ = U * (tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * u2CoverHom (w, 1)) * U⁻¹ := by
          group
  rw [hconj_eq, det_sub_one_conj_u2] at hdet
  have hstep {e : ℕ} {q : unitary ℍ[ℝ]}
      (heq : tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) =
        u2CoverHom (circleGen (3 ^ k) ^ e, Quaternion.unitaryEquivSpecialUnitaryGroup q)) :
      ((w * circleGen (3 ^ k) ^ e : Circle) : ℂ).re = (q : ℍ[ℝ]).re := by
    have hprod : tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) * u2CoverHom (w, 1) =
        u2CoverHom (w * circleGen (3 ^ k) ^ e,
          Quaternion.unitaryEquivSpecialUnitaryGroup q) := by
      rw [heq, ← map_mul, Prod.mk_mul_mk, mul_one, mul_comm _ w]
    rwa [hprod, coe_u2CoverHom, det_smul_sub_one_eq_zero_iff] at hdet
  have hwl : w ^ l = 1 := by
    dsimp [w]; rw [← pow_mul, mul_comm c.toAdd.val l, pow_mul, circleGen_pow_self, one_pow]
  have hz_ord (e : ℕ) : (w * circleGen (3 ^ k) ^ e) ^ (3 ^ k * l) = 1 := by
    have hwkl : w ^ (3 ^ k * l) = 1 := by rw [mul_comm (3 ^ k) l, pow_mul, hwl, one_pow]
    rw [mul_pow, hwkl, one_mul, ← pow_mul, show e * (3 ^ k * l) = 3 ^ k * (e * l) by ring,
      pow_mul, circleGen_pow_self, one_pow]
  have hodd_3kl : Odd (3 ^ k * l) := (by decide : Odd 3).pow.mul hodd
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := tetraUnitaryRhoHom_classRep hk1 s
  have hcase_half {e : ℕ} (hne3 : ¬ 3 ∣ e) {q : unitary ℍ[ℝ]}
      (hqre : (q : ℍ[ℝ]).re = -(1 / 2 : ℝ) ∨ (q : ℍ[ℝ]).re = 1 / 2)
      (heq : tetraUnitaryRhoHom k hk1 (tetraClassRep k t s) =
        u2CoverHom (circleGen (3 ^ k) ^ e, Quaternion.unitaryEquivSpecialUnitaryGroup q)) :
      False := by
    set z : Circle := w * circleGen (3 ^ k) ^ e
    have hzre : (z : ℂ).re = -(1 / 2 : ℝ) ∨ (z : ℂ).re = 1 / 2 := by
      have hre := hstep heq
      rcases hqre with h | h <;> [left; right] <;> linarith
    have hz6 : z ^ 6 = 1 := by
      have ha : (z : ℂ) + (z : ℂ)⁻¹ = 1 ∨ (z : ℂ) + (z : ℂ)⁻¹ = -1 := by
        have hadd : (z : ℂ) + (z : ℂ)⁻¹ = ((2 * (z : ℂ).re : ℝ) : ℂ) := by
          have hznorm : Complex.normSq (z : ℂ) = 1 := by
            rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
          have hzinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) :=
            (eq_inv_of_mul_eq_one_right
              (by rw [Complex.mul_conj, hznorm, Complex.ofReal_one])).symm
          rw [hzinv]
          apply Complex.ext <;> simp; ring
        rcases hzre with h | h <;> rw [h] at hadd <;> [right; left] <;> convert hadd using 1 <;>
          norm_num
      apply Subtype.ext; rw [Circle.coe_pow, Circle.coe_one]
      have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
      rcases ha with hs | hs
      · have h2 : (z : ℂ) ^ 2 - (z : ℂ) + 1 = 0 := by
          calc (z : ℂ) ^ 2 - (z : ℂ) + 1 = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ - 1) := by
                field_simp [hz0]; ring
            _ = 0 := by rw [hs, sub_self, mul_zero]
        exact sub_eq_zero.mp (by linear_combination ((z : ℂ) ^ 4 + (z : ℂ) ^ 3 - (z : ℂ) - 1) * h2)
      · have h2 : (z : ℂ) ^ 2 + (z : ℂ) + 1 = 0 := by
          calc (z : ℂ) ^ 2 + (z : ℂ) + 1 = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹ + 1) := by
                field_simp [hz0]; ring
            _ = 0 := by rw [hs, neg_add_cancel, mul_zero]
        exact sub_eq_zero.mp (by linear_combination ((z : ℂ) ^ 4 - (z : ℂ) ^ 3 + (z : ℂ) - 1) * h2)
    have hp6l : z ^ (6 * l) = 1 := by rw [pow_mul, hz6, one_pow]
    have h6l_cg : circleGen (3 ^ k) ^ (6 * l * e) = 1 := by
      have hw6l : w ^ (6 * l) = 1 := by
        rw [show 6 * l = l * 6 by ring, pow_mul, hwl, one_pow]
      have hmul : z ^ (6 * l) = w ^ (6 * l) * (circleGen (3 ^ k) ^ e) ^ (6 * l) := mul_pow _ _ _
      rw [hp6l, hw6l, one_mul, ← pow_mul, mul_comm e (6 * l)] at hmul
      exact hmul.symm
    have hdvd : 3 ^ k ∣ 6 * l * e := by
      have := orderOf_dvd_iff_pow_eq_one.mpr h6l_cg
      rwa [orderOf_circleGen (pow_pos (by decide) k)] at this
    have h9 : 9 ∣ 3 ^ k := by
      have h2_le : 3 ^ 2 ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk
      simpa using h2_le
    have h9dvd := dvd_trans h9 hdvd
    have h3_dvd : 3 ∣ 2 * (l * e) :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
        (by rwa [show 3 * (2 * (l * e)) = 6 * l * e by ring])
    have h3cop : Nat.Coprime 3 2 := by decide
    have h3dvd : 3 ∣ l * e := h3cop.dvd_of_dvd_mul_left h3_dvd
    rcases Nat.prime_three.dvd_mul.mp h3dvd with h3l | h3e
    · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop.symm) h3l
    · exact hne3 h3e
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
    fin_cases t <;> simp
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hre := hstep (e := 3 * s.val) (q := 1) (h0.trans (by simp))
    have hq1 : ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 1 := rfl
    rw [hq1] at hre
    have hz1 : w * circleGen (3 ^ k) ^ (3 * s.val) = 1 := by
      apply Subtype.ext
      have hc := Complex.normSq_eq_norm_sq ((w * circleGen (3 ^ k) ^ (3 * s.val) : Circle) : ℂ)
      have hn : ‖((w * circleGen (3 ^ k) ^ (3 * s.val) : Circle) : ℂ)‖ = 1 :=
        Circle.norm_coe _
      rw [hn, one_pow, Complex.normSq_apply, hre] at hc
      have him : ((w * circleGen (3 ^ k) ^ (3 * s.val) : Circle) : ℂ).im = 0 := by nlinarith
      exact Complex.ext hre him
    have hpow_l : circleGen (3 ^ k) ^ (3 * s.val * l) = 1 := by
      have hl := congrArg (· ^ l) hz1
      rw [one_pow, mul_pow, hwl, one_mul, ← pow_mul] at hl
      exact hl
    have hdvd : 3 ^ k ∣ 3 * s.val * l := by
      have := orderOf_dvd_iff_pow_eq_one.mpr hpow_l
      rwa [orderOf_circleGen (pow_pos (by decide) k)] at this
    have h3split : 3 * 3 ^ (k - 1) = 3 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hdvd2 : 3 ^ (k - 1) ∣ s.val * l := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
      (by rwa [h3split, show 3 * (s.val * l) = 3 * s.val * l by ring])
    have hcop_pow : Nat.Coprime l (3 ^ (k - 1)) := hcop.pow_right _
    have hs_dvd : 3 ^ (k - 1) ∣ s.val := hcop_pow.symm.dvd_of_dvd_mul_right hdvd2
    have hs0 : s.val = 0 := Nat.eq_zero_of_dvd_of_lt hs_dvd s.isLt
    have hw1 : w = 1 := by simpa [hs0] using hz1
    have hc0 : c = 1 := by
      have := orderOf_dvd_iff_pow_eq_one.mpr hw1
      rw [orderOf_circleGen hl_pos] at this
      exact toAdd.injective (ZMod.val_injective l
        (by simpa using Nat.eq_zero_of_dvd_of_lt this c.toAdd.val_lt))
    have hg1 : g = 1 := by
      rw [← hc₀, show tetraClassRep k 0 s = tetraZ k ^ (3 * s.val) from rfl, hs0, mul_zero,
        pow_zero, mul_one, mul_inv_cancel]
    exact ⟨hg1, hc0⟩
  · exfalso
    have hre := hstep h1
    have hqm1 : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -1 := by simp [Unitary.coe_neg]
    rw [hqm1] at hre
    have hzm1 : w * circleGen (3 ^ k) ^ (3 * s.val) = -1 := by
      apply Subtype.ext
      have hc := Complex.normSq_eq_norm_sq ((w * circleGen (3 ^ k) ^ (3 * s.val) : Circle) : ℂ)
      have hn : ‖((w * circleGen (3 ^ k) ^ (3 * s.val) : Circle) : ℂ)‖ = 1 :=
        Circle.norm_coe _
      rw [hn, one_pow, Complex.normSq_apply, hre] at hc
      have him : ((w * circleGen (3 ^ k) ^ (3 * s.val) : Circle) : ℂ).im = 0 := by nlinarith
      exact Complex.ext hre (by simpa using him)
    have hbot := hz_ord (3 * s.val)
    rw [hzm1, hodd_3kl.neg_one_pow] at hbot
    exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hbot) (by norm_num)
  · exfalso; exact hcase_half (by omega) (.inl rfl) h2
  · exfalso; exact hcase_half (by omega) (.inl (by simp [sq]; norm_num)) h3
  · exfalso; exact hcase_half (by omega) (.inr (by simp)) h4
  · exfalso; exact hcase_half (by omega) (.inr (by simp [Unitary.coe_neg, sq]; norm_num)) h5
  · exfalso
    have hre := hstep h6
    have hqi : (Quaternion.unitI : ℍ[ℝ]).re = 0 := by simp
    rw [hqi] at hre
    set z : Circle := w * circleGen (3 ^ k) ^ (3 * s.val)
    have hzsq : z ^ 2 = -1 := by
      have ha : (z : ℂ) + (z : ℂ)⁻¹ = 0 := by
        have hznorm : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        have hzinv : (z : ℂ)⁻¹ = starRingEnd ℂ (z : ℂ) :=
          (eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, hznorm, Complex.ofReal_one])).symm
        rw [hzinv]
        apply Complex.ext
        · simp [hre]
        · simp
      apply Subtype.ext
      have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
      have hmul : (z : ℂ) ^ 2 + 1 = 0 := by
        calc (z : ℂ) ^ 2 + 1 = (z : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹) := by field_simp [hz0]
          _ = 0 := by rw [ha, mul_zero]
      simpa using eq_neg_of_add_eq_zero_left hmul
    have h1 := congrArg (· ^ 2) (hz_ord (3 * s.val))
    rw [one_pow, ← pow_mul, mul_comm (3 ^ k * l) 2, pow_mul, hzsq, hodd_3kl.neg_one_pow] at h1
    exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) h1) (by norm_num)

theorem smallTetrahedralTwistedU2_card_and_equiv (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l 3) :
    Nat.card (smallTetrahedralTwistedU2 k l) = 8 * 3 ^ k * l ∧
    Nonempty (TetraPresented k × Multiplicative (ZMod l) ≃* smallTetrahedralTwistedU2 k l) := by
  have hl_pos : 0 < l := hodd.pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  have hrange := range_smallTetrahedralTwistedHom k l hk hl_pos
  have hinj : Function.Injective (smallTetrahedralTwistedHom k l hk) :=
    (injective_iff_map_eq_one _).mpr fun (g, c) h1 ↦ by
      have hdet : ((smallTetrahedralTwistedHom k l hk (g, c) : Mat2) - 1).det = 0 := by
        rw [h1, Submonoid.coe_one, sub_self, Matrix.det_zero]
      exact Prod.ext
        (smallTetrahedralTwisted_small_or_trivial k l hk hodd hcop g c hdet).1
        (smallTetrahedralTwisted_small_or_trivial k l hk hodd hcop g c hdet).2
  let e : TetraPresented k × Multiplicative (ZMod l) ≃* smallTetrahedralTwistedU2 k l :=
    (MulEquiv.ofBijective (smallTetrahedralTwistedHom k l hk).rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
        (smallTetrahedralTwistedHom k l hk).rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  refine ⟨?_, ⟨e⟩⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, card_tetraPresented k (by omega),
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-! ### 3. Smallness and Goursat Reconstruction -/

theorem isSmallU2_smallTetrahedralTwistedU2 (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l 3) : IsSmallU2 (smallTetrahedralTwistedU2 k l) := by
  have hl_pos : 0 < l := hodd.pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  have hrange := range_smallTetrahedralTwistedHom k l hk hl_pos
  rw [isSmallU2_iff]; intro u hu hne hdet
  rw [← hrange] at hu; rcases hu with ⟨⟨g, c⟩, rfl⟩
  obtain ⟨hg, hc⟩ := smallTetrahedralTwisted_small_or_trivial k l hk hodd hcop g c hdet
  exact hne (by rw [hg, hc]; exact map_one _)

private def c3ZModHom {G : Type*} [Group G] (g : G) (hg : g ^ 3 = 1) :
    Multiplicative (ZMod 3) →* G :=
  AddMonoidHom.toMultiplicative (ZMod.lift 3 ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    change Additive.ofMul (g ^ (3 : ℤ)) = 0
    exact congrArg Additive.ofMul ((zpow_natCast g 3).trans hg)⟩)

private lemma c3ZModHom_intCast {G : Type*} [Group G] (g : G) (hg : g ^ 3 = 1) (z : ℤ) :
    c3ZModHom g hg (ofAdd (z : ZMod 3)) = g ^ z := by
  change Additive.toMul (ZMod.lift 3 _ (z : ZMod 3)) = g ^ z; rw [ZMod.lift_coe]; rfl

private lemma c3ZModHom_natCast {G : Type*} [Group G] (g : G) (hg : g ^ 3 = 1) (m : ℕ) :
    c3ZModHom g hg (ofAdd (m : ZMod 3)) = g ^ m := by
  simpa using c3ZModHom_intCast g hg m

theorem smallTetrahedralTwistedU2_eq_u2FromGoursat (k l : ℕ) (hk : 2 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l 3) :
    let m := 3 ^ (k - 1) * l
    let L := circleCyclic (6 * m)
    let L_K : Subgroup L := (circleCyclic (2 * m)).subgroupOf L
    let R := Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
    let R_K : Subgroup R := (TauCeti.SU2.binaryDihedralSubgroup 2).subgroupOf R
    ∃ (_ : L_K.Normal) (_ : R_K.Normal) (ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K)),
      smallTetrahedralTwistedU2 k l = u2FromGoursat ϕ := by
  intro m L L_K R R_K
  have hl_pos : 0 < l := hodd.pos
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by decide) _) hl_pos
  have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have h6m : 6 * m = 2 * (3 ^ k * l) := by
    calc 6 * m = 2 * (3 * 3 ^ (k - 1) * l) := by dsimp [m]; ring
      _ = 2 * (3 ^ k * l) := by rw [h3k]
  have hLK_le : circleCyclic (2 * m) ≤ L := circleCyclic_dvd_le (by omega) ⟨3, by ring⟩
  have hRK_le : TauCeti.SU2.binaryDihedralSubgroup 2 ≤ R := by
    rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
    exact Subgroup.map_mono
      Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
  let c3Equiv : Multiplicative (ZMod 3) ≃* circleCyclic 3 :=
    MulEquiv.ofBijective ((c3ZModHom (circleGen 3) (circleGen_pow_self 3)).codRestrict
        (circleCyclic 3) fun y ↦ by
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, ofAdd (a : ZMod 3) = y :=
        ⟨y.toAdd.val, congrArg ofAdd (ZMod.natCast_zmod_val y.toAdd)⟩
      rw [c3ZModHom_natCast, circleCyclic_def]; exact Subgroup.npow_mem_zpowers _ a)
      ⟨(injective_iff_map_eq_one _).mpr fun y hy ↦ by
        obtain ⟨a, rfl⟩ : ∃ a : ℕ, ofAdd (a : ZMod 3) = y :=
          ⟨y.toAdd.val, congrArg ofAdd (ZMod.natCast_zmod_val y.toAdd)⟩
        have hz : circleGen 3 ^ a = 1 := by
          simpa [c3ZModHom_natCast] using congrArg Subtype.val hy
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hz
        rw [orderOf_circleGen (by decide)] at hdvd
        exact toAdd.injective (ZMod.natCast_eq_zero_iff a 3 |>.mpr hdvd),
      fun ⟨z, hz⟩ ↦ by
        rw [circleCyclic_def, Subgroup.mem_zpowers_iff] at hz
        rcases hz with ⟨a, rfl⟩
        exact ⟨ofAdd (a : ZMod 3), Subtype.ext (c3ZModHom_intCast _ _ a)⟩⟩
  let pow2m : L →* circleCyclic 3 :=
    { toFun := fun z ↦ ⟨z.1 ^ (2 * m), by
        have hz6m : (z.1 ^ (2 * m)) ^ 3 = 1 := by
          rw [← pow_mul, show 2 * m * 3 = 6 * m by ring]
          exact mem_circleCyclic_pow_eq_one z.2
        have _ : Finite L := instFiniteCircleCyclic (6 * m)
        have _ : Finite (Subgroup.zpowers (z.1 ^ (2 * m))) :=
          Finite.of_injective
            (Subgroup.inclusion (Subgroup.zpowers_le_of_mem (pow_mem z.2 (2 * m))))
            (Subgroup.inclusion_injective _)
        have hdvd_3 : orderOf (z.1 ^ (2 * m)) ∣ 3 := orderOf_dvd_of_pow_eq_one hz6m
        have hsub : Subgroup.zpowers (z.1 ^ (2 * m)) ≤ circleCyclic 3 := by
          rw [eq_circleCyclic_of_finite (Subgroup.zpowers (z.1 ^ (2 * m))), Nat.card_zpowers]
          exact circleCyclic_dvd_le (by decide) hdvd_3
        exact hsub (Subgroup.mem_zpowers _)⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' := fun _ _ ↦ Subtype.ext (mul_pow _ _ _) }
  let goursatCharL : L →* Multiplicative (ZMod 3) := c3Equiv.symm.toMonoidHom.comp pow2m
  have hpow2m_surj : Function.Surjective pow2m := fun y ↦ by
    obtain ⟨a, ha⟩ := c3Equiv.surjective y
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, ofAdd (n : ZMod 3) = a :=
      ⟨a.toAdd.val, congrArg ofAdd (ZMod.natCast_zmod_val a.toAdd)⟩
    have hmem : circleGen (6 * m) ∈ L := by
      dsimp [L]; rw [circleCyclic_def]; exact Subgroup.mem_zpowers _
    refine ⟨⟨circleGen (6 * m) ^ n, pow_mem hmem n⟩, Subtype.ext ?_⟩
    rw [← ha]
    have hpow : (circleGen (6 * m) ^ n) ^ (2 * m) = circleGen 3 ^ n := by
      rw [← pow_mul, mul_comm n (2 * m), pow_mul, show 6 * m = (2 * m) * 3 by ring,
        circleGen_pow_mul (m := 3) (by omega)]
    have hc3 : (c3Equiv (ofAdd (n : ZMod 3)) : Circle) = circleGen 3 ^ n :=
      c3ZModHom_natCast _ _ n
    exact hpow.trans hc3.symm
  have hsurjL : Function.Surjective goursatCharL := c3Equiv.symm.surjective.comp hpow2m_surj
  have hkerL : goursatCharL.ker = L_K := by
    have hle : L_K ≤ goursatCharL.ker := fun x hx ↦ by
      dsimp [goursatCharL]
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      have hp : pow2m x = 1 := Subtype.ext (mem_circleCyclic_pow_eq_one hx)
      rw [hp, map_one]
    have _ : Finite L := instFiniteCircleCyclic (6 * m)
    have hcard_L : Nat.card L = 6 * m := natCard_circleCyclic (by omega)
    have hcard_LK : Nat.card L_K = 2 * m := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLK_le).toEquiv,
        natCard_circleCyclic (by omega)]
    have hcard_ker : Nat.card goursatCharL.ker * 3 = 6 * m := by
      have hq := QuotientGroup.quotientKerEquivOfSurjective goursatCharL hsurjL
      have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup goursatCharL.ker
      rw [Nat.card_congr hq.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
        mul_comm, hcard_L] at hc
      exact hc.symm
    exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm
  let _ : L_K.Normal := hkerL ▸ inferInstance
  let eL : (L ⧸ L_K) ≃* Multiplicative (ZMod 3) :=
    (QuotientGroup.quotientMulEquivOfEq hkerL.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective goursatCharL hsurjL)
  let eR_quat := Subgroup.equivMapOfInjective Quaternion.binaryTetrahedralSubgroup
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
    Quaternion.unitaryEquivSpecialUnitaryGroup.injective
  let eR_SU2 : R ≃* Quaternion.binaryTetrahedralSubgroup := eR_quat.symm
  let goursatCharR : R →* Multiplicative (ZMod 3) :=
    Quaternion.binaryTetrahedralCubicHom.comp eR_SU2.toMonoidHom
  have hsurjR : Function.Surjective goursatCharR :=
    Quaternion.binaryTetrahedralCubicHom_surjective.comp eR_SU2.surjective
  have hkerR : goursatCharR.ker = R_K := by
    ext r
    dsimp [goursatCharR, R_K]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
      Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf]
    change (eR_SU2 r).1 ∈ Quaternion.binaryDihedralUnitarySubgroup 2 ↔
      r.1 ∈ TauCeti.SU2.binaryDihedralSubgroup 2
    rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
    refine ⟨fun h ↦ ⟨(eR_SU2 r).1, h, ?_⟩, ?_⟩
    · have he := congrArg Subtype.val (eR_quat.apply_symm_apply r)
      exact he
    · rintro ⟨q, hq, hqr⟩
      have heq : (eR_SU2 r).1 = q := Quaternion.unitaryEquivSpecialUnitaryGroup.injective
        ((congrArg Subtype.val (eR_quat.apply_symm_apply r)).trans hqr.symm)
      rwa [heq]
  let _ : R_K.Normal := hkerR ▸ inferInstance
  let eR : (R ⧸ R_K) ≃* Multiplicative (ZMod 3) :=
    (QuotientGroup.quotientMulEquivOfEq hkerR.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective goursatCharR hsurjR)
  have hz3k_L : circleGen (3 ^ k) ∈ L := by
    dsimp [L]; rw [h6m]
    exact circleCyclic_dvd_le (d := 3 ^ k) (by positivity) ⟨2 * l, by ring⟩
      (by rw [circleCyclic_def]; exact Subgroup.mem_zpowers _)
  have hw0_R : Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0 ∈ R :=
    ⟨tetraQuatW0, tetraQuatW0_mem_binaryTetrahedralSubgroup, rfl⟩
  let vL : Multiplicative (ZMod 3) := goursatCharL ⟨circleGen (3 ^ k), hz3k_L⟩
  let vR : Multiplicative (ZMod 3) := goursatCharR ⟨_, hw0_R⟩
  have hvL_ne : vL ≠ 1 := fun h1 ↦ by
    have hp : pow2m ⟨circleGen (3 ^ k), hz3k_L⟩ = 1 :=
      c3Equiv.symm.injective (by simpa [vL, goursatCharL] using h1)
    have hpow : circleGen (3 ^ k) ^ (2 * m) = 1 := congrArg Subtype.val hp
    have hdvd : 3 ^ k ∣ 2 * m := by
      have := orderOf_dvd_iff_pow_eq_one.mpr hpow
      rwa [orderOf_circleGen (pow_pos (by decide) k)] at this
    have hdvd2 : 3 ∣ 2 * l := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) (k - 1))).mp
      (by rwa [show 3 ^ (k - 1) * 3 = 3 ^ k by rw [mul_comm, h3k],
        show 3 ^ (k - 1) * (2 * l) = 2 * m by dsimp [m]; ring])
    have h32 : Nat.Coprime 3 2 := by decide
    have h3l : 3 ∣ l := h32.dvd_of_dvd_mul_left hdvd2
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop.symm) h3l
  have hvR_ne : vR ≠ 1 := fun h1 ↦ by
    have hmem : (⟨_, hw0_R⟩ : R) ∈ R_K := hkerR ▸ MonoidHom.mem_ker.mpr h1
    change Quaternion.unitaryEquivSpecialUnitaryGroup tetraQuatW0 ∈
      TauCeti.SU2.binaryDihedralSubgroup 2 at hmem
    rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2] at hmem
    rcases hmem with ⟨q, hq, hqeq⟩
    have hqw : q = tetraQuatW0 := Quaternion.unitaryEquivSpecialUnitaryGroup.injective hqeq
    subst hqw
    rcases q8_unitary_cases hq with h | h | h | h | h | h | h | h <;>
      have hre := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) h <;>
      simp [Unitary.coe_neg] at hre ; norm_num at hre
  let invAut : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) :=
    { toFun := fun x ↦ x⁻¹, invFun := fun x ↦ x⁻¹, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' := fun x y ↦ (mul_inv_rev x y).trans (mul_comm _ _) }
  have htw : ∃ ψ : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3), ψ vL = vR := by
    have hcases : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a = b ∨ -a = b := by decide
    rcases hcases vL.toAdd vR.toAdd (fun h ↦ hvL_ne (toAdd.injective h))
        (fun h ↦ hvR_ne (toAdd.injective h)) with h | h
    · exact ⟨MulEquiv.refl _, toAdd.injective h⟩
    · exact ⟨invAut, toAdd.injective (by simpa [invAut] using h)⟩
  rcases htw with ⟨ψ, hψ⟩
  let ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K) := (eL.trans ψ).trans eR.symm
  refine ⟨inferInstance, inferInstance, ϕ, ?_⟩
  have hle : smallTetrahedralTwistedU2 k l ≤ u2FromGoursat ϕ := by
    rw [smallTetrahedralTwistedU2, Subgroup.closure_le]
    rintro u (rfl | rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      have hI_mem : Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup :=
        Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
          ((show Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI by
              ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]) ▸
            Quaternion.binaryDihedralUnitaryRotation_mem 2)
      have hI_R : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI ∈ R :=
        ⟨Quaternion.unitI, hI_mem, rfl⟩
      have hI_RK : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI ∈
          TauCeti.SU2.binaryDihedralSubgroup 2 := by
        rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
        exact ⟨Quaternion.unitI, (show Quaternion.binaryDihedralUnitaryRotation 2 =
            Quaternion.unitI by ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]) ▸
          Quaternion.binaryDihedralUnitaryRotation_mem 2, rfl⟩
      refine ⟨1, ⟨_, hI_R⟩, ?_, (quatToU2Hom_eq_u2CoverHom _).symm⟩
      have hqR : (QuotientGroup.mk ⟨_, hI_R⟩ : R ⧸ R_K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hI_RK
      rw [QuotientGroup.mk_one, map_one, hqR]
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      have hJ_mem : Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup :=
        Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
          (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)
      have hJ_R : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ ∈ R :=
        ⟨Quaternion.unitJ, hJ_mem, rfl⟩
      have hJ_RK : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ ∈
          TauCeti.SU2.binaryDihedralSubgroup 2 := by
        rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
        exact ⟨Quaternion.unitJ, Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2, rfl⟩
      refine ⟨1, ⟨_, hJ_R⟩, ?_, (quatToU2Hom_eq_u2CoverHom _).symm⟩
      have hqR : (QuotientGroup.mk ⟨_, hJ_R⟩ : R ⧸ R_K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hJ_RK
      rw [QuotientGroup.mk_one, map_one, hqR]
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      refine ⟨⟨circleGen (3 ^ k), hz3k_L⟩, ⟨_, hw0_R⟩, ?_, rfl⟩
      apply eR.injective
      change eR (eR.symm (ψ (eL (QuotientGroup.mk ⟨circleGen (3 ^ k), hz3k_L⟩)))) = _
      rw [eR.apply_symm_apply]
      exact hψ
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      have hl_L : circleGen l ∈ L := by
        dsimp [L]; rw [show 6 * m = 6 * 3 ^ (k - 1) * l by dsimp [m]; ring]
        exact circleCyclic_dvd_le (d := l) (by positivity) ⟨6 * 3 ^ (k - 1), by ring⟩
          (by rw [circleCyclic_def]; exact Subgroup.mem_zpowers _)
      have hl_LK : circleGen l ∈ circleCyclic (2 * m) := by
        rw [show 2 * m = (2 * 3 ^ (k - 1)) * l by dsimp [m]; ring]
        exact circleCyclic_dvd_le (d := l) (by positivity) ⟨2 * 3 ^ (k - 1), by ring⟩
          (by rw [circleCyclic_def]; exact Subgroup.mem_zpowers _)
      refine ⟨⟨circleGen l, hl_L⟩, 1, ?_, rfl⟩
      have hq1 : (QuotientGroup.mk ⟨circleGen l, hl_L⟩ : L ⧸ L_K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hl_LK
      change ϕ (QuotientGroup.mk ⟨circleGen l, hl_L⟩) = QuotientGroup.mk (1 : R)
      rw [hq1, map_one, QuotientGroup.mk_one]
  have _ : Finite L := instFiniteCircleCyclic (6 * m)
  have _ : Finite R := by
    dsimp [R]; exact Finite.of_equiv _ eR_quat.toEquiv
  have hnegL : (-1 : Circle) ∈ L :=
    hLK_le (by
      rw [circleCyclic_def]
      exact ⟨(m : ℤ), by simpa using circleGen_two_mul_pow_half hm_pos⟩)
  have hnegLK : (-1 : Circle) ∈ circleCyclic (2 * m) := by
    rw [circleCyclic_def]; exact ⟨(m : ℤ), by simpa using circleGen_two_mul_pow_half hm_pos⟩
  have hnegR : Matrix.su2NegOne ∈ R :=
    su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryTetrahedralSubgroup
  have hnegRK : Matrix.su2NegOne ∈ TauCeti.SU2.binaryDihedralSubgroup 2 :=
    su2NegOne_mem_binaryDihedral 2
  have hpair : ϕ (QuotientGroup.mk ⟨-1, hnegL⟩) = QuotientGroup.mk ⟨Matrix.su2NegOne, hnegR⟩ := by
    have hqL : (QuotientGroup.mk ⟨-1, hnegL⟩ : L ⧸ L_K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hnegLK
    have hqR : (QuotientGroup.mk ⟨Matrix.su2NegOne, hnegR⟩ : R ⧸ R_K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hnegRK
    rw [hqL, hqR, map_one]
  have hcard_goursat : 2 * Nat.card (u2FromGoursat ϕ) = Nat.card L * Nat.card R_K :=
    natCard_u2FromGoursat ϕ hnegL hnegR hpair
  have hcard_L : Nat.card L = 6 * m := natCard_circleCyclic (by omega)
  have hcard_RK : Nat.card R_K = 8 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRK_le).toEquiv,
      TauCeti.SU2.natCard_binaryDihedralSubgroup 2]
  have hcard_eq : Nat.card (u2FromGoursat ϕ) = 8 * 3 ^ k * l := by
    rw [hcard_L, hcard_RK] at hcard_goursat
    have hmul : 2 * Nat.card (u2FromGoursat ϕ) = 2 * (3 * 8 * m) := by linarith [hcard_goursat]
    have h1 := Nat.mul_left_cancel (by omega : 0 < 2) hmul
    rw [h1]
    calc 3 * 8 * m = 8 * (3 * 3 ^ (k - 1)) * l := by dsimp [m]; ring
      _ = 8 * 3 ^ k * l := by rw [h3k]
  have _ : Finite (u2FromGoursat ϕ) := finite_u2FromGoursat ϕ
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [(smallTetrahedralTwistedU2_card_and_equiv k l hk hodd hcop).1, hcard_eq]

end Papers.arxiv_2507_23171
