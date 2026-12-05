module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16178.EffectiveConstruction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Theorem 4.7, Theorem A, and Corollary 4.6

This module completes the proofs of the three central presentation isomorphisms in Section 4 of
`arXiv:2510.16178`, strictly under standard Lean axioms:
1. **Theorem 4.7**: `effectiveNuMulEquivThmA : K ≃* MetacyclicThmAGroup m n r s`,
   identifying the effective iterated semidirect product
   $K = (A \rtimes_f G) \rtimes_\varepsilon G$ with the 8-generator presentation $M$ of Theorem A.
2. **Theorem A / Theorem 4.5**:
   `metacyclicThmAMulEquivNu : MetacyclicThmAGroup m n r s ≃* NuGroup (MetacyclicGroup m n r s)`,
   obtained by verifying Rocco's mixed-commutator conjugation laws on $K$ to construct the
   universal homomorphism `nuToEffectiveNu : NuGroup G →* K`.
3. **Corollary 4.6**:
   `metacyclicTensorMulEquivUpsilon : MetacyclicTensorGroup m n r s ≃* upsilonSubgroup G` and
   `metacyclicTensorMulEquivTensorSquare :`
   `MetacyclicTensorGroup m n r s ≃* NonabelianTensorSquare G`.

## Main declarations

- `Papers.arxiv_2510_16178.thmAToEffectiveNu`, `Papers.arxiv_2510_16178.effectiveNuToThmA`,
  `Papers.arxiv_2510_16178.effectiveNuMulEquivThmA`: Theorem 4.7,
  $K \simeq_* M$.
- `Papers.arxiv_2510_16178.nuToEffectiveNu`: universal homomorphism $\nu(G) \to_* K$.
- `Papers.arxiv_2510_16178.metacyclicThmAMulEquivNu`: Theorem A / Theorem 4.5, $M \simeq_* \nu(G)$.
- `Papers.arxiv_2510_16178.metacyclicTensorMulEquivUpsilon`,
  `metacyclicTensorMulEquivTensorSquare`: Corollary 4.6, $A \simeq_* \Upsilon(G) \simeq_* G
  \otimes G$.
- `Papers.arxiv_2510_16178.erratum_thr2_pow_s_not_cancellable_9_3_4_3`: concrete witness on
  $G = g(a, b; 9, 3, 4, 3)$ showing why $s$-th root cancellation at line 594 is invalid.

## Source correspondence

- Theorem 4.7 (, Section 4, lines 653–662): `thmAToEffectiveNu`,
  `effectiveNuToThmA`, `effectiveNuMulEquivThmA`.
- Theorem A / Theorem 4.5 (, , lines 431–447):
  `nuToEffectiveNu`, `metacyclicThmAMulEquivNu`.
- Corollary 4.6 (, lines 450–455): `metacyclicTensorMulEquivUpsilon`,
  `metacyclicTensorMulEquivTensorSquare`.

## Formalization Notes

- Line 658 of the source TeX prints $a^{a^\varphi} = a u$ instead of $a^{a^\varphi} = a v$ in the
  presentation of $K$; the corrected relation $a^{a^\varphi} = a v$ matches Theorem A
  (`[x_1, x_2] = v`) and is used here (see also `erratum_thr2_conj_genA_ne_mul_u` in
  `Papers.arxiv_2510_16178.SplitCorollaries`).
- Line 594 of the source TeX infers $(a v)^s = (b u^{-1} z)^n$ by canceling $s$ from
  $(b u^{-1} z)^{n s} = (a v)^{s^2}$; `erratum_thr2_pow_s_not_cancellable_9_3_4_3` witnesses on
  $G = g(a, b; 9, 3, 4, 3)$ that $s$-th root cancellation fails in `EffectiveInnerGroup`.

-/

public section

namespace Papers.arxiv_2510_16178

private lemma rcomm_eq_one_of_commute {H : Type*} [Group H] {a b : H} (h : Commute a b) :
    rcomm a b = 1 := by
  rw [rcomm_def, mul_assoc (a⁻¹ * b⁻¹), h.eq]; group

/-! ### 1. Theorem 4.7: Isomorphism $K \simeq_* M$ -/

/-- Canonical homomorphism $M \to_* K = (A \rtimes_f G) \rtimes_\varepsilon G$ from the 8-generator
presentation `MetacyclicThmAGroup` into `EffectiveNuGroup`. -/
def thmAToEffectiveNu {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicThmAGroup m n r s →* EffectiveNuGroup hm hn hrn hsr := by
  let K := EffectiveNuGroup hm hn hrn hsr
  let jA : MetacyclicTensorGroup m n r s →* K := SemidirectProduct.inl.comp SemidirectProduct.inl
  let j₁ : MetacyclicGroup m n r s →* K := SemidirectProduct.inl.comp SemidirectProduct.inr
  let j₂ : MetacyclicGroup m n r s →* K := SemidirectProduct.inr
  let a : MetacyclicGroup m n r s := MetacyclicGroup.genA
  let b : MetacyclicGroup m n r s := MetacyclicGroup.genB
  let vx₁ : K := j₁ a
  let vy₁ : K := j₁ b
  let vx₂ : K := j₂ a
  let vy₂ : K := j₂ b
  let vu : K := jA MetacyclicTensorGroup.u
  let vv : K := jA MetacyclicTensorGroup.v
  let vw : K := jA MetacyclicTensorGroup.w
  let vz : K := jA MetacyclicTensorGroup.z
  let vals : Fin 8 → K := ![vx₁, vy₁, vx₂, vy₂, vu, vv, vw, vz]
  have hval0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 8)) = vx₁ := by simp [vals]
  have hval1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 8)) = vy₁ := by simp [vals]
  have hval2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 8)) = vx₂ := by simp [vals]
  have hval3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 8)) = vy₂ := by simp [vals]
  have hval4 : FreeGroup.lift vals (FreeGroup.of (4 : Fin 8)) = vu := by simp [vals]
  have hval5 : FreeGroup.lift vals (FreeGroup.of (5 : Fin 8)) = vv := by simp [vals]
  have hval6 : FreeGroup.lift vals (FreeGroup.of (6 : Fin 8)) = vw := by simp [vals]
  have hval7 : FreeGroup.lift vals (FreeGroup.of (7 : Fin 8)) = vz := by simp [vals]
  have hrc := effectiveNu_rcomm_genA_genB hm hn hrn hsr
  have hcentral : ∀ (t : MetacyclicTensorGroup m n r s),
      (∀ g : MetacyclicGroup m n r s, effectiveActionF hm hn hrn hsr g t = t) →
      ∀ k : K, Commute (jA t) k := by
    intro t ht k
    have hcomm_at : Commute (jA t) (jA k.left.left) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    have hcomm_g₁ : Commute (jA t) (j₁ k.left.right) := by
      have h1 : (j₁ k.left.right)⁻¹ * jA t * j₁ k.left.right = jA t := by
        have h := (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr t k.left.right).1
        rw [ht k.left.right⁻¹, rconj_def] at h
        exact h
      change jA t * j₁ k.left.right = j₁ k.left.right * jA t
      calc jA t * j₁ k.left.right
          = j₁ k.left.right * ((j₁ k.left.right)⁻¹ * jA t * j₁ k.left.right) := by group
        _ = j₁ k.left.right * jA t := by rw [h1]
    have hcomm_g₂ : Commute (jA t) (j₂ k.right) := by
      have h2 : (j₂ k.right)⁻¹ * jA t * j₂ k.right = jA t := by
        have h := (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr t k.right).2
        rw [ht k.right⁻¹, rconj_def] at h
        exact h
      change jA t * j₂ k.right = j₂ k.right * jA t
      calc jA t * j₂ k.right
          = j₂ k.right * ((j₂ k.right)⁻¹ * jA t * j₂ k.right) := by group
        _ = j₂ k.right * jA t := by rw [h2]
    have hk : k = jA k.left.left * j₁ k.left.right * j₂ k.right := by
      calc k = SemidirectProduct.inl k.left * SemidirectProduct.inr k.right :=
            (SemidirectProduct.inl_left_mul_inr_right k).symm
        _ = SemidirectProduct.inl
              (SemidirectProduct.inl k.left.left * SemidirectProduct.inr k.left.right) *
              SemidirectProduct.inr k.right := by
            congr 2; exact (SemidirectProduct.inl_left_mul_inr_right k.left).symm
        _ = jA k.left.left * j₁ k.left.right * j₂ k.right := by
            rw [map_mul]; rfl
    rw [hk]
    exact (hcomm_at.mul_right hcomm_g₁).mul_right hcomm_g₂
  have hv_cent : ∀ k : K, Commute vv k := hcentral _ (effectiveActionF_v hm hn hrn hsr)
  have hw_cent : ∀ k : K, Commute vw k := hcentral _ (effectiveActionF_w hm hn hrn hsr)
  have hz_cent : ∀ k : K, Commute vz k := hcentral _ (effectiveActionF_z hm hn hrn hsr)
  refine MetacyclicThmAGroup.lift vx₁ vy₁ vx₂ vy₂ vu vv vw vz (fun i ↦ ?_)
  fin_cases i
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 8) ^ m) = 1
    rw [map_pow, hval0, ← map_pow, MetacyclicGroup.genA_pow_m, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 8) ^ m) = 1
    rw [map_pow, hval2, ← map_pow, MetacyclicGroup.genA_pow_m, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 8) ^ n * (FreeGroup.of (0 : Fin 8) ^ s)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_pow, hval1, hval0, ← map_pow, ← map_pow,
      MetacyclicGroup.genB_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 8) ^ n * (FreeGroup.of (2 : Fin 8) ^ s)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_pow, hval3, hval2, ← map_pow, ← map_pow,
      MetacyclicGroup.genB_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (0 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_rcomm, hval0, hval1, ← map_rcomm, ← map_zpow,
      show rcomm a b = a ^ ((r : ℤ) - 1) from MetacyclicGroup.rcomm_genA_genB, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (2 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (2 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_rcomm, hval2, hval3, ← map_rcomm, ← map_zpow,
      show rcomm a b = a ^ ((r : ℤ) - 1) from MetacyclicGroup.rcomm_genA_genB, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, hval0, hval3, hval4]
    exact mul_inv_eq_one.mpr hrc.1
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (5 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, hval0, hval2, hval5]
    exact mul_inv_eq_one.mpr hrc.2.1
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (6 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, hval1, hval3, hval6]
    exact mul_inv_eq_one.mpr hrc.2.2.1
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      ((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_inv, map_rcomm, hval1, hval2, hval4, hval7, ← map_inv,
      ← map_mul]
    exact mul_inv_eq_one.mpr hrc.2.2.2
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ _) = 1
    rw [map_pow, hval5, ← map_pow, MetacyclicTensorGroup.v_pow_gcd, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (6 : Fin 8) ^ _) = 1
    rw [map_pow, hval6, ← map_pow, MetacyclicTensorGroup.w_pow_mul_gcd, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ s * (FreeGroup.of (6 : Fin 8) ^ n)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_pow, hval4, hval6, ← map_pow, ← map_pow,
      MetacyclicTensorGroup.u_pow_s_eq_w_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8)) ^ s *
      (FreeGroup.of (6 : Fin 8) ^ n)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_mul, map_inv, map_pow, hval4, hval7, hval6, ← map_inv,
      ← map_mul, ← map_pow, ← map_pow, MetacyclicTensorGroup.u_inv_mul_z_pow_s_eq_w_pow_n,
      mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ s *
      (FreeGroup.of (4 : Fin 8) ^ emFunc m r n)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_zpow, hval5, hval4, ← map_pow, ← map_zpow,
      MetacyclicTensorGroup.u_zpow_emFunc_eq_v_pow_s, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8)) ^
      emFunc m r n * (FreeGroup.of (4 : Fin 8) ^ emFunc m r n)⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow, hval4, hval7, ← map_inv, ← map_mul,
      ← map_zpow, ← map_zpow, MetacyclicTensorGroup.u_inv_mul_z_zpow_emFunc_eq_v_pow_s,
      MetacyclicTensorGroup.u_zpow_emFunc_eq_v_pow_s, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ _) = 1
    rw [map_pow, hval4, ← map_pow, MetacyclicTensorGroup.u_pow_gcd, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (7 : Fin 8) ^ _) = 1
    rw [map_pow, hval7, ← map_pow, MetacyclicTensorGroup.z_pow_gcd, map_one]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (0 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rconj, hval4, hval0]
    have h1 := (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr MetacyclicTensorGroup.u a).1
    rw [map_inv, effectiveActionF_genA, inv_one, MulAut.one_apply] at h1
    exact mul_inv_eq_one.mpr h1
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rconj, hval4, hval2]
    have h1 := (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr MetacyclicTensorGroup.u a).2
    rw [map_inv, effectiveActionF_genA, inv_one, MulAut.one_apply] at h1
    exact mul_inv_eq_one.mpr h1
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_rconj, hval4, hval1, ← map_pow]
    have h1 := (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr MetacyclicTensorGroup.u b).1
    rw [map_inv, MulAut.inv_apply, effectiveActionF_genB_symm_u] at h1
    exact mul_inv_eq_one.mpr h1
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_rconj, hval4, hval3, ← map_pow]
    have h1 := (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr MetacyclicTensorGroup.u b).2
    rw [map_inv, MulAut.inv_apply, effectiveActionF_genB_symm_u] at h1
    exact mul_inv_eq_one.mpr h1
  all_goals
    change FreeGroup.lift vals (rcomm _ _) = 1
    rw [map_rcomm]
    simp only [hval0, hval1, hval2, hval3, hval4, hval5, hval6, hval7]
    first
    | exact rcomm_eq_one_of_commute (hv_cent _)
    | exact rcomm_eq_one_of_commute (hw_cent _)
    | exact rcomm_eq_one_of_commute (hz_cent _)

private lemma thmAToEffectiveNu_gens {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    let φ := thmAToEffectiveNu hm hn hrn hsr
    φ MetacyclicThmAGroup.x₁ =
      SemidirectProduct.inl (SemidirectProduct.inr MetacyclicGroup.genA) ∧
    φ MetacyclicThmAGroup.y₁ =
      SemidirectProduct.inl (SemidirectProduct.inr MetacyclicGroup.genB) ∧
    φ MetacyclicThmAGroup.x₂ = SemidirectProduct.inr MetacyclicGroup.genA ∧
    φ MetacyclicThmAGroup.y₂ = SemidirectProduct.inr MetacyclicGroup.genB ∧
    φ MetacyclicThmAGroup.u =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.u) ∧
    φ MetacyclicThmAGroup.v =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.v) ∧
    φ MetacyclicThmAGroup.w =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.w) ∧
    φ MetacyclicThmAGroup.z =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.z) :=
  ⟨by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_x₁ ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_y₁ ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_x₂ ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_y₂ ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_u ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_v ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_w ..,
   by unfold thmAToEffectiveNu; exact MetacyclicThmAGroup.lift_z ..⟩

/-- Canonical inverse homomorphism $K = (A \rtimes_f G) \rtimes_\varepsilon G \to_* M$. -/
def effectiveNuToThmA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    EffectiveNuGroup hm hn hrn hsr →* MetacyclicThmAGroup m n r s := by
  let M := MetacyclicThmAGroup m n r s
  let fA : MetacyclicTensorGroup m n r s →* M :=
    MetacyclicTensorGroup.lift MetacyclicThmAGroup.u MetacyclicThmAGroup.v
      MetacyclicThmAGroup.w MetacyclicThmAGroup.z fun i ↦ by
        let vals : Fin 4 → M :=
          ![MetacyclicThmAGroup.u, MetacyclicThmAGroup.v,
            MetacyclicThmAGroup.w, MetacyclicThmAGroup.z]
        have h0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 4)) = MetacyclicThmAGroup.u := by
          simp [vals]
        have h1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 4)) = MetacyclicThmAGroup.v := by
          simp [vals]
        have h2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 4)) = MetacyclicThmAGroup.w := by
          simp [vals]
        have h3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 4)) = MetacyclicThmAGroup.z := by
          simp [vals]
        fin_cases i
        · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ _) = 1
          rw [map_pow, h0]; exact MetacyclicThmAGroup.u_pow_gcd
        · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 4) ^ _) = 1
          rw [map_pow, h1]; exact MetacyclicThmAGroup.v_pow_gcd
        · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 4) ^ _) = 1
          rw [map_pow, h3]; exact MetacyclicThmAGroup.z_pow_gcd
        · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 4) ^ _) = 1
          rw [map_pow, h2]; exact MetacyclicThmAGroup.w_pow_mul_gcd
        · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ s *
            (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
          rw [map_mul, map_inv, map_pow, map_pow, h0, h2,
            MetacyclicThmAGroup.u_pow_s_eq_w_pow_n, mul_inv_cancel]
        · change FreeGroup.lift vals
            (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^ s *
              (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
          rw [map_mul, map_inv, map_pow, map_mul, map_inv, map_pow, h0, h3, h2,
            MetacyclicThmAGroup.u_inv_mul_z_pow_s_eq_w_pow_n, mul_inv_cancel]
        · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ emFunc m r n *
            (FreeGroup.of (1 : Fin 4) ^ s)⁻¹) = 1
          rw [map_mul, map_inv, map_pow, map_zpow, h0, h1,
            ← MetacyclicThmAGroup.v_pow_s_eq_u_zpow_emFunc, mul_inv_cancel]
        · change FreeGroup.lift vals (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^
            emFunc m r n * (FreeGroup.of (1 : Fin 4) ^ s)⁻¹) = 1
          rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_pow, h0, h3, h1,
            MetacyclicThmAGroup.u_inv_mul_z_zpow_emFunc_eq,
            ← MetacyclicThmAGroup.v_pow_s_eq_u_zpow_emFunc, mul_inv_cancel]
        all_goals
          change FreeGroup.lift vals (rcomm _ _) = 1
          rw [map_rcomm]
          simp only [h0, h1, h2, h3]
          first
          | exact rcomm_eq_one_of_commute (MetacyclicThmAGroup.commute_vwz _).1
          | exact rcomm_eq_one_of_commute (MetacyclicThmAGroup.commute_vwz _).1.symm
          | exact rcomm_eq_one_of_commute (MetacyclicThmAGroup.commute_vwz _).2.1
          | exact rcomm_eq_one_of_commute (MetacyclicThmAGroup.commute_vwz _).2.1.symm
          | exact rcomm_eq_one_of_commute (MetacyclicThmAGroup.commute_vwz _).2.2.symm
  have hfA_u : fA MetacyclicTensorGroup.u = MetacyclicThmAGroup.u := MetacyclicTensorGroup.lift_u ..
  have hfA_v : fA MetacyclicTensorGroup.v = MetacyclicThmAGroup.v := MetacyclicTensorGroup.lift_v ..
  have hfA_w : fA MetacyclicTensorGroup.w = MetacyclicThmAGroup.w := MetacyclicTensorGroup.lift_w ..
  have hfA_z : fA MetacyclicTensorGroup.z = MetacyclicThmAGroup.z := MetacyclicTensorGroup.lift_z ..
  let fG₁ : MetacyclicGroup m n r s →* M :=
    MetacyclicGroup.lift MetacyclicThmAGroup.x₁ MetacyclicThmAGroup.y₁
      MetacyclicThmAGroup.x₁_pow_m MetacyclicThmAGroup.y₁_pow_n MetacyclicThmAGroup.conj_x₁_y₁
  let fG₂ : MetacyclicGroup m n r s →* M :=
    MetacyclicGroup.lift MetacyclicThmAGroup.x₂ MetacyclicThmAGroup.y₂
      MetacyclicThmAGroup.x₂_pow_m MetacyclicThmAGroup.y₂_pow_n MetacyclicThmAGroup.conj_x₂_y₂
  have hconjA : ∀ (fG : MetacyclicGroup m n r s →* M),
      rconj (MetacyclicThmAGroup.u : M) (fG MetacyclicGroup.genA) = MetacyclicThmAGroup.u →
      rconj (MetacyclicThmAGroup.u : M) (fG MetacyclicGroup.genB) = MetacyclicThmAGroup.u ^ r →
      ∀ g : MetacyclicGroup m n r s,
        fA.comp (effectiveActionF hm hn hrn hsr g).toMonoidHom =
          (MulAut.conj (fG g)).toMonoidHom.comp fA := by
    intro fG hA hB
    refine semidirect_conj_of_generators hm hn hrn hsr fA fG ?_ ?_
    · refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, hfA_u]
        rw [rconj_def] at hA
        calc (MetacyclicThmAGroup.u : M) =
              fG MetacyclicGroup.genA *
                ((fG MetacyclicGroup.genA)⁻¹ * MetacyclicThmAGroup.u * fG MetacyclicGroup.genA) *
                (fG MetacyclicGroup.genA)⁻¹ := by group
          _ = fG MetacyclicGroup.genA * MetacyclicThmAGroup.u * (fG MetacyclicGroup.genA)⁻¹ := by
              rw [hA]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, hfA_v]
        rw [(MetacyclicThmAGroup.commute_vwz _).1.symm.eq, mul_inv_cancel_right]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, hfA_w]
        rw [(MetacyclicThmAGroup.commute_vwz _).2.1.symm.eq, mul_inv_cancel_right]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, hfA_z]
        rw [(MetacyclicThmAGroup.commute_vwz _).2.2.symm.eq, mul_inv_cancel_right]
    · suffices hinv :
          fA.comp (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB)⁻¹.toMonoidHom =
          (MulAut.conj (fG MetacyclicGroup.genB)⁻¹).toMonoidHom.comp fA by
        exact MonoidHom.ext fun t ↦ by
          have e := DFunLike.congr_fun hinv
            (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB t)
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
            MulEquiv.symm_apply_apply, MulAut.conj_apply, inv_inv] at e ⊢
          calc fA (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB t)
              = fG MetacyclicGroup.genB *
                  ((fG MetacyclicGroup.genB)⁻¹ *
                    fA (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB t) *
                    fG MetacyclicGroup.genB) * (fG MetacyclicGroup.genB)⁻¹ := by group
            _ = fG MetacyclicGroup.genB * fA t * (fG MetacyclicGroup.genB)⁻¹ := by rw [← e]
      refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
          effectiveActionF_genB_symm_u, map_pow, hfA_u, MulAut.conj_apply, inv_inv]
        rw [← rconj_def, hB]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
          MulAut.conj_apply, inv_inv]
        have hv : (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).symm
            MetacyclicTensorGroup.v = MetacyclicTensorGroup.v := by
          simpa only [map_inv, MulAut.inv_apply] using
            effectiveActionF_v hm hn hrn hsr MetacyclicGroup.genB⁻¹
        rw [hv, hfA_v, (MetacyclicThmAGroup.commute_vwz _).1.symm.eq, inv_mul_cancel_right]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
          MulAut.conj_apply, inv_inv]
        have hw : (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).symm
            MetacyclicTensorGroup.w = MetacyclicTensorGroup.w := by
          simpa only [map_inv, MulAut.inv_apply] using
            effectiveActionF_w hm hn hrn hsr MetacyclicGroup.genB⁻¹
        rw [hw, hfA_w, (MetacyclicThmAGroup.commute_vwz _).2.1.symm.eq, inv_mul_cancel_right]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
          MulAut.conj_apply, inv_inv]
        have hz : (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).symm
            MetacyclicTensorGroup.z = MetacyclicTensorGroup.z := by
          simpa only [map_inv, MulAut.inv_apply] using
            effectiveActionF_z hm hn hrn hsr MetacyclicGroup.genB⁻¹
        rw [hz, hfA_z, (MetacyclicThmAGroup.commute_vwz _).2.2.symm.eq, inv_mul_cancel_right]
  let fH : EffectiveInnerGroup hm hn hrn hsr →* M :=
    SemidirectProduct.lift fA fG₁
      (hconjA fG₁ (by simpa [fG₁] using MetacyclicThmAGroup.rconj_u_x₁)
        (by simpa [fG₁] using MetacyclicThmAGroup.rconj_u_y₁))
  have hsymm := effectiveActionEps_symm_gens hm hn hrn hsr
  refine SemidirectProduct.lift fH fG₂ fun g ↦ ?_
  let S : Subgroup (MetacyclicGroup m n r s) :=
    { carrier := {g | fH.comp (effectiveActionEps hm hn hrn hsr g).toMonoidHom =
        (MulAut.conj (fG₂ g)).toMonoidHom.comp fH}
      one_mem' := MonoidHom.ext fun h ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ MonoidHom.ext fun h ↦ by
        have e₁ := DFunLike.congr_fun h₁ (effectiveActionEps hm hn hrn hsr g₂ h)
        have e₂ := DFunLike.congr_fun h₂ h
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul,
          MulAut.mul_apply, MulAut.conj_apply] at e₁ e₂ ⊢
        rw [e₁, e₂]; group
      inv_mem' := fun {g₁} h₁ ↦ MonoidHom.ext fun h ↦ by
        have e₁ := DFunLike.congr_fun h₁ ((effectiveActionEps hm hn hrn hsr g₁).symm h)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          MulEquiv.apply_symm_apply, map_inv, MulAut.inv_apply] at e₁ ⊢
        rw [MulAut.conj_symm_apply]
        calc fH ((effectiveActionEps hm hn hrn hsr g₁).symm h)
            = (fG₂ g₁)⁻¹ * (fG₂ g₁ * fH ((effectiveActionEps hm hn hrn hsr g₁).symm h) *
                (fG₂ g₁)⁻¹) * fG₂ g₁ := by group
          _ = (fG₂ g₁)⁻¹ * fH h * fG₂ g₁ := by rw [← e₁] }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
    rintro g₀ (rfl | rfl)
    · suffices hinv :
          fH.comp (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA)⁻¹.toMonoidHom =
          (MulAut.conj (fG₂ MetacyclicGroup.genA)⁻¹).toMonoidHom.comp fH by
        exact MonoidHom.ext fun h ↦ by
          have e := DFunLike.congr_fun hinv
            (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA h)
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
            MulEquiv.symm_apply_apply, MulAut.conj_apply, inv_inv] at e ⊢
          calc fH (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA h)
              = fG₂ MetacyclicGroup.genA *
                  ((fG₂ MetacyclicGroup.genA)⁻¹ *
                    fH (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA h) *
                    fG₂ MetacyclicGroup.genA) * (fG₂ MetacyclicGroup.genA)⁻¹ := by group
            _ = fG₂ MetacyclicGroup.genA * fH h * (fG₂ MetacyclicGroup.genA)⁻¹ := by rw [← e]
      apply SemidirectProduct.hom_ext
      · exact MonoidHom.ext fun t ↦ by
          have hc := DFunLike.congr_fun
            (hconjA fG₂ (by simpa [fG₂] using MetacyclicThmAGroup.rconj_u_x₂)
              (by simpa [fG₂] using MetacyclicThmAGroup.rconj_u_y₂) MetacyclicGroup.genA⁻¹) t
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, MulAut.inv_apply,
            fH] at hc ⊢
          have he := effectiveActionEps_inl hm hn hrn hsr MetacyclicGroup.genA⁻¹ t
          simp only [map_inv, MulAut.inv_apply] at he
          rw [he, SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
          simpa only [map_inv, MulAut.inv_apply] using hc
      · refine MetacyclicGroup.hom_ext ?_ ?_
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
            MulAut.conj_apply, inv_inv, fH, fG₂, MetacyclicGroup.lift_genA, hsymm.1, map_mul,
            SemidirectProduct.lift_inr, SemidirectProduct.lift_inl, hfA_v]
          simp only [fG₁, MetacyclicGroup.lift_genA]
          have hrc := MetacyclicThmAGroup.rcomm_x₁_x₂ (m := m) (n := n) (r := r) (s := s)
          rw [rcomm_def] at hrc
          calc (MetacyclicThmAGroup.x₁ : M) * MetacyclicThmAGroup.v
              = MetacyclicThmAGroup.x₁ *
                  (MetacyclicThmAGroup.x₁⁻¹ * MetacyclicThmAGroup.x₂⁻¹ *
                    MetacyclicThmAGroup.x₁ * MetacyclicThmAGroup.x₂) := by rw [hrc]
            _ = MetacyclicThmAGroup.x₂⁻¹ * MetacyclicThmAGroup.x₁ * MetacyclicThmAGroup.x₂ := by
                group
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply, fH, fG₂,
            MetacyclicGroup.lift_genA, hsymm.2.1, map_mul, SemidirectProduct.lift_inr,
            SemidirectProduct.lift_inl, map_inv, hfA_u, hfA_z]
          simp only [fG₁, MetacyclicGroup.lift_genB]
          have hrc := MetacyclicThmAGroup.rcomm_y₁_x₂ (m := m) (n := n) (r := r) (s := s)
          rw [rcomm_def] at hrc
          calc (MetacyclicThmAGroup.y₁ : M) * (MetacyclicThmAGroup.u⁻¹ * MetacyclicThmAGroup.z)
              = MetacyclicThmAGroup.y₁ *
                  (MetacyclicThmAGroup.y₁⁻¹ * MetacyclicThmAGroup.x₂⁻¹ *
                    MetacyclicThmAGroup.y₁ * MetacyclicThmAGroup.x₂) := by rw [hrc]
            _ = MetacyclicThmAGroup.x₂⁻¹ * MetacyclicThmAGroup.y₁ * MetacyclicThmAGroup.x₂ := by
                group
    · suffices hinv :
          fH.comp (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB)⁻¹.toMonoidHom =
          (MulAut.conj (fG₂ MetacyclicGroup.genB)⁻¹).toMonoidHom.comp fH by
        exact MonoidHom.ext fun h ↦ by
          have e := DFunLike.congr_fun hinv
            (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB h)
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
            MulEquiv.symm_apply_apply, MulAut.conj_apply, inv_inv] at e ⊢
          calc fH (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB h)
              = fG₂ MetacyclicGroup.genB *
                  ((fG₂ MetacyclicGroup.genB)⁻¹ *
                    fH (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB h) *
                    fG₂ MetacyclicGroup.genB) * (fG₂ MetacyclicGroup.genB)⁻¹ := by group
            _ = fG₂ MetacyclicGroup.genB * fH h * (fG₂ MetacyclicGroup.genB)⁻¹ := by rw [← e]
      apply SemidirectProduct.hom_ext
      · exact MonoidHom.ext fun t ↦ by
          have hc := DFunLike.congr_fun
            (hconjA fG₂ (by simpa [fG₂] using MetacyclicThmAGroup.rconj_u_x₂)
              (by simpa [fG₂] using MetacyclicThmAGroup.rconj_u_y₂) MetacyclicGroup.genB⁻¹) t
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, MulAut.inv_apply,
            fH] at hc ⊢
          have he := effectiveActionEps_inl hm hn hrn hsr MetacyclicGroup.genB⁻¹ t
          simp only [map_inv, MulAut.inv_apply] at he
          rw [he, SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
          simpa only [map_inv, MulAut.inv_apply] using hc
      · refine MetacyclicGroup.hom_ext ?_ ?_
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
            MulAut.conj_apply, inv_inv, fH, fG₂, MetacyclicGroup.lift_genB, hsymm.2.2.1, map_mul,
            SemidirectProduct.lift_inr, SemidirectProduct.lift_inl, hfA_u]
          simp only [fG₁, MetacyclicGroup.lift_genA]
          have hrc := MetacyclicThmAGroup.rcomm_x₁_y₂ (m := m) (n := n) (r := r) (s := s)
          rw [rcomm_def] at hrc
          calc (MetacyclicThmAGroup.x₁ : M) * MetacyclicThmAGroup.u
              = MetacyclicThmAGroup.x₁ *
                  (MetacyclicThmAGroup.x₁⁻¹ * MetacyclicThmAGroup.y₂⁻¹ *
                    MetacyclicThmAGroup.x₁ * MetacyclicThmAGroup.y₂) := by rw [hrc]
            _ = MetacyclicThmAGroup.y₂⁻¹ * MetacyclicThmAGroup.x₁ * MetacyclicThmAGroup.y₂ := by
                group
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply,
            MulAut.conj_apply, inv_inv, fH, fG₂, MetacyclicGroup.lift_genB, hsymm.2.2.2, map_mul,
            SemidirectProduct.lift_inr, SemidirectProduct.lift_inl, hfA_w]
          simp only [fG₁, MetacyclicGroup.lift_genB]
          have hrc := MetacyclicThmAGroup.rcomm_y₁_y₂ (m := m) (n := n) (r := r) (s := s)
          rw [rcomm_def] at hrc
          calc (MetacyclicThmAGroup.y₁ : M) * MetacyclicThmAGroup.w
              = MetacyclicThmAGroup.y₁ *
                  (MetacyclicThmAGroup.y₁⁻¹ * MetacyclicThmAGroup.y₂⁻¹ *
                    MetacyclicThmAGroup.y₁ * MetacyclicThmAGroup.y₂) := by rw [hrc]
            _ = MetacyclicThmAGroup.y₂⁻¹ * MetacyclicThmAGroup.y₁ * MetacyclicThmAGroup.y₂ := by
                group
  have hmem : g ∈ S := htop ▸ Subgroup.mem_top g
  exact hmem

/-- Under Hölder's consistency conditions ($0 < m$, $0 < n$, $r^n \equiv 1 \pmod m$,
$m \mid s(r - 1)$), the effective iterated semidirect product
$K = (A \rtimes_f G) \rtimes_\varepsilon G$ is canonically isomorphic to the 8-generator
presented group `MetacyclicThmAGroup m n r s`. -/
def effectiveNuMulEquivThmA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    EffectiveNuGroup hm hn hrn hsr ≃* MetacyclicThmAGroup m n r s := by
  let φ := effectiveNuToThmA hm hn hrn hsr
  let ψ := thmAToEffectiveNu hm hn hrn hsr
  have hψ := thmAToEffectiveNu_gens hm hn hrn hsr
  have hφ_u : φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.u)) =
      MetacyclicThmAGroup.u := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
    exact MetacyclicTensorGroup.lift_u ..
  have hφ_v : φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.v)) =
      MetacyclicThmAGroup.v := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
    exact MetacyclicTensorGroup.lift_v ..
  have hφ_w : φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.w)) =
      MetacyclicThmAGroup.w := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
    exact MetacyclicTensorGroup.lift_w ..
  have hφ_z : φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.z)) =
      MetacyclicThmAGroup.z := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
    exact MetacyclicTensorGroup.lift_z ..
  have hφ_x₁ : φ (SemidirectProduct.inl (SemidirectProduct.inr MetacyclicGroup.genA)) =
      MetacyclicThmAGroup.x₁ := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, MetacyclicGroup.lift_genA]
  have hφ_y₁ : φ (SemidirectProduct.inl (SemidirectProduct.inr MetacyclicGroup.genB)) =
      MetacyclicThmAGroup.y₁ := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, MetacyclicGroup.lift_genB]
  have hφ_x₂ : φ (SemidirectProduct.inr MetacyclicGroup.genA) = MetacyclicThmAGroup.x₂ := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genA]
  have hφ_y₂ : φ (SemidirectProduct.inr MetacyclicGroup.genB) = MetacyclicThmAGroup.y₂ := by
    unfold φ effectiveNuToThmA
    rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genB]
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply SemidirectProduct.hom_ext
      · refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
        · change ψ (φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.u))) = _
          rw [hφ_u, hψ.2.2.2.2.1]; rfl
        · change ψ (φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.v))) = _
          rw [hφ_v, hψ.2.2.2.2.2.1]; rfl
        · change ψ (φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.w))) = _
          rw [hφ_w, hψ.2.2.2.2.2.2.1]; rfl
        · change ψ (φ (SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.z))) = _
          rw [hφ_z, hψ.2.2.2.2.2.2.2]; rfl
      · refine MetacyclicGroup.hom_ext ?_ ?_
        · change ψ (φ (SemidirectProduct.inl (SemidirectProduct.inr MetacyclicGroup.genA))) = _
          rw [hφ_x₁, hψ.1]; rfl
        · change ψ (φ (SemidirectProduct.inl (SemidirectProduct.inr MetacyclicGroup.genB))) = _
          rw [hφ_y₁, hψ.2.1]; rfl
    · refine MetacyclicGroup.hom_ext ?_ ?_
      · change ψ (φ (SemidirectProduct.inr MetacyclicGroup.genA)) = _
        rw [hφ_x₂, hψ.2.2.1]; rfl
      · change ψ (φ (SemidirectProduct.inr MetacyclicGroup.genB)) = _
        rw [hφ_y₂, hψ.2.2.2.1]; rfl
  have hright : φ.comp ψ = MonoidHom.id _ := by
    refine MetacyclicThmAGroup.hom_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change φ (ψ MetacyclicThmAGroup.x₁) = _; rw [hψ.1, hφ_x₁]; rfl
    · change φ (ψ MetacyclicThmAGroup.y₁) = _; rw [hψ.2.1, hφ_y₁]; rfl
    · change φ (ψ MetacyclicThmAGroup.x₂) = _; rw [hψ.2.2.1, hφ_x₂]; rfl
    · change φ (ψ MetacyclicThmAGroup.y₂) = _; rw [hψ.2.2.2.1, hφ_y₂]; rfl
    · change φ (ψ MetacyclicThmAGroup.u) = _; rw [hψ.2.2.2.2.1, hφ_u]; rfl
    · change φ (ψ MetacyclicThmAGroup.v) = _; rw [hψ.2.2.2.2.2.1, hφ_v]; rfl
    · change φ (ψ MetacyclicThmAGroup.w) = _; rw [hψ.2.2.2.2.2.2.1, hφ_w]; rfl
    · change φ (ψ MetacyclicThmAGroup.z) = _; rw [hψ.2.2.2.2.2.2.2, hφ_z]; rfl
  exact
    { toFun := φ
      invFun := ψ
      map_mul' := map_mul φ
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright }

/-! ### 2. Universal Homomorphism $\nu(G) \to_* K$ and Theorem A / Corollary 4.6 Isomorphisms -/

private lemma effectiveNu_rcomm_law {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    let K := EffectiveNuGroup hm hn hrn hsr
    let j₁ : MetacyclicGroup m n r s →* K := SemidirectProduct.inl.comp SemidirectProduct.inr
    let j₂ : MetacyclicGroup m n r s →* K := SemidirectProduct.inr
    (∀ x y z : MetacyclicGroup m n r s,
      rconj (rcomm (j₁ x) (j₂ y)) (j₁ z) = rcomm (j₁ (rconj x z)) (j₂ (rconj y z))) ∧
    (∀ x y z : MetacyclicGroup m n r s,
      rconj (rcomm (j₁ x) (j₂ y)) (j₂ z) = rcomm (j₁ (rconj x z)) (j₂ (rconj y z))) := by
  let G := MetacyclicGroup m n r s
  let K := EffectiveNuGroup hm hn hrn hsr
  let jA : MetacyclicTensorGroup m n r s →* K := SemidirectProduct.inl.comp SemidirectProduct.inl
  let j₁ : G →* K := SemidirectProduct.inl.comp SemidirectProduct.inr
  let j₂ : G →* K := SemidirectProduct.inr
  let φ : G → G → K := fun x y ↦ rcomm (j₁ x) (j₂ y)
  have hact_eq : ∀ (x y z : G), rconj (φ x y) (j₁ z) = rconj (φ x y) (j₂ z) := by
    intro x y z
    obtain ⟨t, ht⟩ := effectiveNu_rcomm_mem_tensor hm hn hrn hsr x y
    have hφt : φ x y = SemidirectProduct.inl (SemidirectProduct.inl t) := ht
    rw [hφt]
    exact (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr t z).1.trans
      (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr t z).2.symm
  have hmul_left : ∀ x₁ x₂ y : G, φ (x₁ * x₂) y = rconj (φ x₁ y) (j₁ x₂) * φ x₂ y := by
    intro x₁ x₂ y; simp only [φ, map_mul, rcomm_mul_left]
  have hmul_right : ∀ x y₁ y₂ : G, φ x (y₁ * y₂) = φ x y₂ * rconj (φ x y₁) (j₁ y₂) := by
    intro x y₁ y₂; simp only [φ, map_mul, rcomm_mul_right]; rw [hact_eq x y₁ y₂]
  have hinv_left : ∀ x y : G, φ x⁻¹ y = (rconj (φ x y) (j₁ x⁻¹))⁻¹ := by
    intro x y
    have h := hmul_left x x⁻¹ y
    rw [mul_inv_cancel] at h
    have h1 : φ 1 y = 1 := by simp [φ]
    rw [h1] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hinv_right : ∀ x y : G, φ x y⁻¹ = (rconj (φ x y) (j₁ y⁻¹))⁻¹ := by
    intro x y
    have h := hmul_right x y y⁻¹
    rw [mul_inv_cancel] at h
    have h1 : φ x 1 = 1 := by simp [φ]
    rw [h1] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hconj_comp : ∀ (x y z w : G),
      rconj (rconj (φ x y) (j₁ z)) (j₁ w) = rconj (φ x y) (j₁ (z * w)) := by
    intro x y z w; rw [map_mul, rconj_rconj]
  have hgen_z : ∀ z : G,
      (∀ x y : G, x ∈ ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) →
        y ∈ ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) →
        rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z)) →
      ∀ x y : G, rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z) := by
    intro z hbase
    have hfixed_y : ∀ y : G,
        (∀ x : G, x ∈ ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) →
          rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z)) →
        ∀ x : G, rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z) := by
      intro y hy
      let Px : Subgroup G :=
        { carrier := {x | rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z)}
          one_mem' := by simp [φ]
          mul_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
            change rconj (φ (x₁ * x₂) y) (j₁ z) = φ (rconj (x₁ * x₂) z) (rconj y z)
            rw [hmul_left, rconj_mul_left, rconj_mul_left, hmul_left, ← hx₂]
            congr 1
            have hconj_z : rconj (rconj (φ x₁ y) (j₁ x₂)) (j₁ z) =
                rconj (rconj (φ x₁ y) (j₁ z)) (j₁ (rconj x₂ z)) := by
              rw [hconj_comp, hconj_comp]
              congr 2; rw [rconj_def]; group
            rw [hconj_z, hx₁]
          inv_mem' := fun {x} hx ↦ by
            change rconj (φ x⁻¹ y) (j₁ z) = φ (rconj x⁻¹ z) (rconj y z)
            rw [hinv_left, rconj_inv_left, rconj_inv_left, hinv_left]
            congr 1
            have hconj_z : rconj (rconj (φ x y) (j₁ x⁻¹)) (j₁ z) =
                rconj (rconj (φ x y) (j₁ z)) (j₁ (rconj x z)⁻¹) := by
              rw [hconj_comp, hconj_comp]
              congr 2; rw [rconj_def]; group
            rw [hconj_z, hx] }
      have htop : Px = ⊤ := by
        rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
        exact hy
      intro x
      have hmem : x ∈ Px := htop ▸ Subgroup.mem_top x
      exact hmem
    let Py : Subgroup G :=
      { carrier := {y | ∀ x : G, rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z)}
        one_mem' := fun x ↦ by simp [φ]
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ x ↦ by
          rw [hmul_right, rconj_mul_left, rconj_mul_left, hmul_right, ← hy₂ x]
          congr 1
          have hconj_z : rconj (rconj (φ x y₁) (j₁ y₂)) (j₁ z) =
              rconj (rconj (φ x y₁) (j₁ z)) (j₁ (rconj y₂ z)) := by
            rw [hconj_comp, hconj_comp]
            congr 2; rw [rconj_def]; group
          rw [hconj_z, hy₁ x]
        inv_mem' := fun {y} hy x ↦ by
          rw [hinv_right, rconj_inv_left, rconj_inv_left, hinv_right]
          congr 1
          have hconj_z : rconj (rconj (φ x y) (j₁ y⁻¹)) (j₁ z) =
              rconj (rconj (φ x y) (j₁ z)) (j₁ (rconj y z)⁻¹) := by
            rw [hconj_comp, hconj_comp]
            congr 2; rw [rconj_def]; group
          rw [hconj_z, hy x] }
    have htop : Py = ⊤ := by
      rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
      intro y hy
      exact hfixed_y y fun x hx ↦ hbase x y hx hy
    intro x y
    have hmem : y ∈ Py := htop ▸ Subgroup.mem_top y
    exact hmem x
  have hrc := effectiveNu_rcomm_genA_genB hm hn hrn hsr
  have hφ_ab : φ MetacyclicGroup.genA MetacyclicGroup.genB = jA MetacyclicTensorGroup.u := hrc.1
  have hφ_aa : φ MetacyclicGroup.genA MetacyclicGroup.genA = jA MetacyclicTensorGroup.v := hrc.2.1
  have hφ_bb : φ MetacyclicGroup.genB MetacyclicGroup.genB = jA MetacyclicTensorGroup.w :=
    hrc.2.2.1
  have hφ_ba : φ MetacyclicGroup.genB MetacyclicGroup.genA =
      jA (MetacyclicTensorGroup.u⁻¹ * MetacyclicTensorGroup.z) := hrc.2.2.2
  have hjA_conj : ∀ (t : MetacyclicTensorGroup m n r s) (g : G),
      rconj (jA t) (j₁ g) = jA (effectiveActionF hm hn hrn hsr g⁻¹ t) := fun t g ↦
    (effectiveNu_rconj_inl_inl_eq hm hn hrn hsr t g).1
  have hfix_a : ∀ t : MetacyclicTensorGroup m n r s,
      rconj (jA t) (j₁ MetacyclicGroup.genA) = jA t := by
    intro t
    rw [hjA_conj, map_inv, effectiveActionF_genA, inv_one, MulAut.one_apply]
  have hfix_a_zpow : ∀ (t : MetacyclicTensorGroup m n r s) (k : ℤ),
      rconj (jA t) (j₁ (MetacyclicGroup.genA ^ k)) = jA t := by
    intro t k
    have h : (effectiveActionF hm hn hrn hsr (MetacyclicGroup.genA ^ k)⁻¹) = 1 := by
      rw [map_inv, map_zpow, effectiveActionF_genA, one_zpow, inv_one]
    rw [hjA_conj, h, MulAut.one_apply]
  have hφ_zpow_left : ∀ (y : G) (k : ℤ),
      φ (MetacyclicGroup.genA ^ k) y = (φ MetacyclicGroup.genA y) ^ k := by
    intro y k
    obtain ⟨t, ht⟩ := effectiveNu_rcomm_mem_tensor hm hn hrn hsr MetacyclicGroup.genA y
    have h1 : ∀ q : ℕ, φ (MetacyclicGroup.genA ^ q) y = (φ MetacyclicGroup.genA y) ^ q := by
      intro q
      induction q with
      | zero => simp [φ]
      | succ q ih =>
        rw [pow_succ, hmul_left, ih, pow_succ]
        congr 1
        have ht' : φ MetacyclicGroup.genA y = jA t := ht
        rw [ht', ← map_pow, hfix_a]
    cases k with
    | ofNat q => simpa using h1 q
    | negSucc q =>
      rw [zpow_negSucc, zpow_negSucc, hinv_left, h1 (q + 1)]
      have ht' : φ MetacyclicGroup.genA y = jA t := ht
      have hpow_inv : (MetacyclicGroup.genA ^ (q + 1) : G)⁻¹ =
          MetacyclicGroup.genA ^ (-((q + 1 : ℕ) : ℤ)) := by rw [zpow_neg, zpow_natCast]
      rw [ht', ← map_pow, hpow_inv, hfix_a_zpow]
  have hφ_zpow_right : ∀ (x : G) (k : ℤ),
      φ x (MetacyclicGroup.genA ^ k) = (φ x MetacyclicGroup.genA) ^ k := by
    intro x k
    obtain ⟨t, ht⟩ := effectiveNu_rcomm_mem_tensor hm hn hrn hsr x MetacyclicGroup.genA
    have h1 : ∀ q : ℕ, φ x (MetacyclicGroup.genA ^ q) = (φ x MetacyclicGroup.genA) ^ q := by
      intro q
      induction q with
      | zero => simp [φ]
      | succ q ih =>
        rw [pow_succ, hmul_right, ih, pow_succ']
        congr 1
        have ht' : φ x MetacyclicGroup.genA = jA t := ht
        rw [ht', ← map_pow, hfix_a]
    cases k with
    | ofNat q => simpa using h1 q
    | negSucc q =>
      rw [zpow_negSucc, zpow_negSucc, hinv_right, h1 (q + 1)]
      have ht' : φ x MetacyclicGroup.genA = jA t := ht
      have hpow_inv : (MetacyclicGroup.genA ^ (q + 1) : G)⁻¹ =
          MetacyclicGroup.genA ^ (-((q + 1 : ℕ) : ℤ)) := by rw [zpow_neg, zpow_natCast]
      rw [ht', ← map_pow, hpow_inv, hfix_a_zpow]
  have hrc_ba : rconj (MetacyclicGroup.genB : G) MetacyclicGroup.genA =
      MetacyclicGroup.genB * MetacyclicGroup.genA ^ (1 - (r : ℤ)) := by
    have h := MetacyclicGroup.rcomm_genA_genB (m := m) (n := n) (r := r) (s := s)
    calc rconj (MetacyclicGroup.genB : G) MetacyclicGroup.genA
        = MetacyclicGroup.genA⁻¹ * MetacyclicGroup.genB * MetacyclicGroup.genA := rfl
      _ = MetacyclicGroup.genB *
            (MetacyclicGroup.genA⁻¹ * MetacyclicGroup.genB⁻¹ *
              MetacyclicGroup.genA * MetacyclicGroup.genB)⁻¹ := by group
      _ = MetacyclicGroup.genB * (MetacyclicGroup.genA ^ ((r : ℤ) - 1))⁻¹ := by rw [h]
      _ = MetacyclicGroup.genB * MetacyclicGroup.genA ^ (1 - (r : ℤ)) := by
          rw [← zpow_neg]; congr 2; ring
  have hrc_ab : rconj (MetacyclicGroup.genA : G) MetacyclicGroup.genB =
      MetacyclicGroup.genA ^ r := MetacyclicGroup.conj_genA_genB
  have hlaw_a : ∀ x y : G, rconj (φ x y) (j₁ MetacyclicGroup.genA) =
      φ (rconj x MetacyclicGroup.genA) (rconj y MetacyclicGroup.genA) := by
    refine hgen_z MetacyclicGroup.genA ?_
    rintro x y (rfl | rfl) (rfl | rfl)
    · rw [hφ_aa, hfix_a, rconj_self, hφ_aa]
    · rw [hφ_ab, hfix_a, rconj_self, hrc_ba, hmul_right, hφ_zpow_right, hφ_aa, hφ_ab,
        hfix_a_zpow, ← map_zpow, ← map_mul]
      congr 1
      have hv1 : (MetacyclicTensorGroup.v : MetacyclicTensorGroup m n r s) ^ (1 - (r : ℤ)) = 1 := by
        rw [show (1 : ℤ) - (r : ℤ) = -((r : ℤ) - 1) by ring, zpow_neg,
          MetacyclicTensorGroup.v_zpow_sub_one, inv_one]
      rw [hv1, one_mul]
    · rw [hφ_ba, hfix_a, rconj_self, hrc_ba, hmul_left, hφ_zpow_left, hφ_aa, hφ_ba,
        hfix_a_zpow, ← map_zpow, ← map_mul]
      congr 1
      have hv1 : (MetacyclicTensorGroup.v : MetacyclicTensorGroup m n r s) ^ (1 - (r : ℤ)) = 1 := by
        rw [show (1 : ℤ) - (r : ℤ) = -((r : ℤ) - 1) by ring, zpow_neg,
          MetacyclicTensorGroup.v_zpow_sub_one, inv_one]
      rw [hv1, mul_one]
    · rw [hφ_bb, hfix_a, hrc_ba, hmul_right, hφ_zpow_right, hmul_left, hmul_left,
        hφ_zpow_left, hφ_zpow_left, hφ_aa, hφ_ba, hφ_bb, hφ_ab,
        hfix_a_zpow, hfix_a_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul, hfix_a_zpow,
        ← map_zpow, ← map_mul]
      congr 1
      have hv1 : (MetacyclicTensorGroup.v : MetacyclicTensorGroup m n r s) ^ (1 - (r : ℤ)) = 1 := by
        rw [show (1 : ℤ) - (r : ℤ) = -((r : ℤ) - 1) by ring, zpow_neg,
          MetacyclicTensorGroup.v_zpow_sub_one, inv_one]
      have hz1 : (MetacyclicTensorGroup.z : MetacyclicTensorGroup m n r s) ^ (1 - (r : ℤ)) = 1 := by
        rw [show (1 : ℤ) - (r : ℤ) = -((r : ℤ) - 1) by ring, zpow_neg, tensor_z_zpow_sub_one,
          inv_one]
      rw [hv1, mul_one, mul_zpow, inv_zpow]
      calc MetacyclicTensorGroup.w
          = ((MetacyclicTensorGroup.u ^ (1 - (r : ℤ)))⁻¹ *
              MetacyclicTensorGroup.u ^ (1 - (r : ℤ))) *
              (MetacyclicTensorGroup.z ^ (1 - (r : ℤ)) * MetacyclicTensorGroup.w) := by
            rw [inv_mul_cancel, one_mul, hz1, one_mul]
        _ = (MetacyclicTensorGroup.u ^ (1 - (r : ℤ)))⁻¹ *
              MetacyclicTensorGroup.z ^ (1 - (r : ℤ)) *
              (MetacyclicTensorGroup.w * MetacyclicTensorGroup.u ^ (1 - (r : ℤ))) := by ac_rfl
  have hlaw_b : ∀ x y : G, rconj (φ x y) (j₁ MetacyclicGroup.genB) =
      φ (rconj x MetacyclicGroup.genB) (rconj y MetacyclicGroup.genB) := by
    refine hgen_z MetacyclicGroup.genB ?_
    rintro x y (rfl | rfl) (rfl | rfl)
    · rw [hφ_aa, hjA_conj, effectiveActionF_v, hrc_ab, ← zpow_natCast, hφ_zpow_left, hφ_zpow_right,
        hφ_aa, ← map_zpow, ← map_zpow, zpow_natCast, zpow_natCast, tensor_v_pow_r_eq_v,
        tensor_v_pow_r_eq_v]
    · rw [hφ_ab, hjA_conj, map_inv, MulAut.inv_apply, effectiveActionF_genB_symm_u, hrc_ab,
        rconj_self, ← zpow_natCast (MetacyclicGroup.genA : G), hφ_zpow_left, hφ_ab, ← map_zpow,
        zpow_natCast]
    · rw [hφ_ba, hjA_conj, map_mul, map_inv, map_inv, MulAut.inv_apply,
        effectiveActionF_genB_symm_u, MulAut.inv_apply]
      have hz_fix : (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).symm
          MetacyclicTensorGroup.z = MetacyclicTensorGroup.z := by
        simpa only [map_inv, MulAut.inv_apply] using
          effectiveActionF_z hm hn hrn hsr MetacyclicGroup.genB⁻¹
      rw [hz_fix, hrc_ab, rconj_self, ← zpow_natCast (MetacyclicGroup.genA : G), hφ_zpow_right,
        hφ_ba, ← map_zpow, zpow_natCast, mul_pow, inv_pow, tensor_z_pow_r_eq_z]
    · rw [hφ_bb, hjA_conj, effectiveActionF_w, rconj_self, hφ_bb]
  let Pz : Subgroup G :=
    { carrier := {z | ∀ x y : G, rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z)}
      one_mem' := fun x y ↦ by simp
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ x y ↦ by
        rw [map_mul, ← rconj_rconj, hz₁, hz₂, rconj_rconj, rconj_rconj]
      inv_mem' := fun {z} hz x y ↦ by
        have e := hz (rconj x z⁻¹) (rconj y z⁻¹)
        rw [rconj_rconj, inv_mul_cancel, rconj_one_right, rconj_rconj, inv_mul_cancel,
          rconj_one_right] at e
        rw [← e, map_inv, rconj_rconj, mul_inv_cancel, rconj_one_right] }
  have htop : Pz = ⊤ := by
    rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact hlaw_a
    · exact hlaw_b
  have h1 : ∀ x y z : G, rconj (φ x y) (j₁ z) = φ (rconj x z) (rconj y z) := by
    intro x y z
    have hmem : z ∈ Pz := htop ▸ Subgroup.mem_top z
    exact hmem x y
  exact ⟨h1, fun x y z ↦ (hact_eq x y z).symm.trans (h1 x y z)⟩

/-- Universal homomorphism $\nu(G) \to_* K = (A \rtimes_f G) \rtimes_\varepsilon G$ induced by the
embeddings $G \hookrightarrow H \hookrightarrow K$ and $G^\varphi \hookrightarrow K$. -/
def nuToEffectiveNu {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    NuGroup (MetacyclicGroup m n r s) →* EffectiveNuGroup hm hn hrn hsr :=
  NuGroup.lift (SemidirectProduct.inl.comp SemidirectProduct.inr) SemidirectProduct.inr
    (effectiveNu_rcomm_law hm hn hrn hsr).1 (effectiveNu_rcomm_law hm hn hrn hsr).2

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the 8-generator
presented group `MetacyclicThmAGroup m n r s` is canonically isomorphic to Rocco's group
`NuGroup G`. -/
def metacyclicThmAMulEquivNu {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicThmAGroup m n r s ≃* NuGroup (MetacyclicGroup m n r s) := by
  let ψ := metacyclicThmAToNu hodd hn hrn hsr
  let τ : NuGroup (MetacyclicGroup m n r s) →* MetacyclicThmAGroup m n r s :=
    (effectiveNuMulEquivThmA hodd.pos hn hrn hsr).toMonoidHom.comp
      (nuToEffectiveNu hodd.pos hn hrn hsr)
  have hψ_gens := thmAToEffectiveNu_gens hodd.pos hn hrn hsr
  have hτ_inlA : τ (NuGroup.inlHom MetacyclicGroup.genA) = MetacyclicThmAGroup.x₁ := by
    simp only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, nuToEffectiveNu,
      NuGroup.lift_inlHom]
    exact (effectiveNuMulEquivThmA hodd.pos hn hrn hsr).eq_symm_apply.mp hψ_gens.1.symm
  have hτ_inlB : τ (NuGroup.inlHom MetacyclicGroup.genB) = MetacyclicThmAGroup.y₁ := by
    simp only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, nuToEffectiveNu,
      NuGroup.lift_inlHom]
    exact (effectiveNuMulEquivThmA hodd.pos hn hrn hsr).eq_symm_apply.mp hψ_gens.2.1.symm
  have hτ_inrA : τ (NuGroup.inrHom MetacyclicGroup.genA) = MetacyclicThmAGroup.x₂ := by
    simp only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, nuToEffectiveNu,
      NuGroup.lift_inrHom]
    exact (effectiveNuMulEquivThmA hodd.pos hn hrn hsr).eq_symm_apply.mp hψ_gens.2.2.1.symm
  have hτ_inrB : τ (NuGroup.inrHom MetacyclicGroup.genB) = MetacyclicThmAGroup.y₂ := by
    simp only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, nuToEffectiveNu,
      NuGroup.lift_inrHom]
    exact (effectiveNuMulEquivThmA hodd.pos hn hrn hsr).eq_symm_apply.mp hψ_gens.2.2.2.1.symm
  have hleft : τ.comp ψ = MonoidHom.id _ := by
    refine MetacyclicThmAGroup.hom_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change τ (ψ MetacyclicThmAGroup.x₁) = _
      rw [metacyclicThmAToNu_x₁, hτ_inlA]; rfl
    · change τ (ψ MetacyclicThmAGroup.y₁) = _
      rw [metacyclicThmAToNu_y₁, hτ_inlB]; rfl
    · change τ (ψ MetacyclicThmAGroup.x₂) = _
      rw [metacyclicThmAToNu_x₂, hτ_inrA]; rfl
    · change τ (ψ MetacyclicThmAGroup.y₂) = _
      rw [metacyclicThmAToNu_y₂, hτ_inrB]; rfl
    · change τ (ψ MetacyclicThmAGroup.u) = _
      rw [metacyclicThmAToNu_u, nuComm_def, map_rcomm, hτ_inlA, hτ_inrB,
        MetacyclicThmAGroup.rcomm_x₁_y₂]; rfl
    · change τ (ψ MetacyclicThmAGroup.v) = _
      rw [metacyclicThmAToNu_v, nuComm_def, map_rcomm, hτ_inlA, hτ_inrA,
        MetacyclicThmAGroup.rcomm_x₁_x₂]; rfl
    · change τ (ψ MetacyclicThmAGroup.w) = _
      rw [metacyclicThmAToNu_w, nuComm_def, map_rcomm, hτ_inlB, hτ_inrB,
        MetacyclicThmAGroup.rcomm_y₁_y₂]; rfl
    · change τ (ψ MetacyclicThmAGroup.z) = _
      rw [metacyclicThmAToNu_z, nuComm_def, nuComm_def, map_mul, map_rcomm, map_rcomm, hτ_inlA,
        hτ_inlB, hτ_inrA, hτ_inrB, MetacyclicThmAGroup.rcomm_x₁_y₂,
        MetacyclicThmAGroup.rcomm_y₁_x₂, mul_inv_cancel_left]; rfl
  have hright : ψ.comp τ = MonoidHom.id _ := by
    refine NuGroup.hom_ext ?_ ?_
    · intro g
      have h1 : (ψ.comp τ).comp NuGroup.inlHom = NuGroup.inlHom :=
        MetacyclicGroup.hom_ext
          (by change ψ (τ (NuGroup.inlHom MetacyclicGroup.genA)) = _
              rw [hτ_inlA, metacyclicThmAToNu_x₁])
          (by change ψ (τ (NuGroup.inlHom MetacyclicGroup.genB)) = _
              rw [hτ_inlB, metacyclicThmAToNu_y₁])
      exact DFunLike.congr_fun h1 g
    · intro g
      have h2 : (ψ.comp τ).comp NuGroup.inrHom = NuGroup.inrHom :=
        MetacyclicGroup.hom_ext
          (by change ψ (τ (NuGroup.inrHom MetacyclicGroup.genA)) = _
              rw [hτ_inrA, metacyclicThmAToNu_x₂])
          (by change ψ (τ (NuGroup.inrHom MetacyclicGroup.genB)) = _
              rw [hτ_inrB, metacyclicThmAToNu_y₂])
      exact DFunLike.congr_fun h2 g
  exact
    { toFun := ψ
      invFun := τ
      map_mul' := map_mul ψ
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright }

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the 4-generator abelian
presented group `MetacyclicTensorGroup m n r s` is canonically isomorphic to
$\Upsilon(G) = [G, G^\varphi]$. -/
noncomputable def metacyclicTensorMulEquivUpsilon {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicTensorGroup m n r s ≃* upsilonSubgroup (MetacyclicGroup m n r s) := by
  let ψA := metacyclicTensorToUpsilon hodd hn hrn hsr
  have hsurj := metacyclicTensorToUpsilon_surjective hodd hn hrn hsr
  have hinj : Function.Injective ψA := by
    let φ : MetacyclicTensorGroup m n r s →* EffectiveNuGroup hodd.pos hn hrn hsr :=
      (nuToEffectiveNu hodd.pos hn hrn hsr).comp ((upsilonSubgroup _).subtype.comp ψA)
    have hφ_eq : φ = SemidirectProduct.inl.comp SemidirectProduct.inl := by
      have hrc := effectiveNu_rcomm_genA_genB hodd.pos hn hrn hsr
      refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
      · simp only [φ, ψA, MonoidHom.comp_apply, Subgroup.coe_subtype, metacyclicTensorToUpsilon_u,
          nuComm_def, map_rcomm, nuToEffectiveNu, NuGroup.lift_inlHom, NuGroup.lift_inrHom, hrc.1]
      · simp only [φ, ψA, MonoidHom.comp_apply, Subgroup.coe_subtype, metacyclicTensorToUpsilon_v,
          nuComm_def, map_rcomm, nuToEffectiveNu, NuGroup.lift_inlHom, NuGroup.lift_inrHom, hrc.2.1]
      · simp only [φ, ψA, MonoidHom.comp_apply, Subgroup.coe_subtype, metacyclicTensorToUpsilon_w,
          nuComm_def, map_rcomm, nuToEffectiveNu, NuGroup.lift_inlHom, NuGroup.lift_inrHom,
          hrc.2.2.1]
      · change nuToEffectiveNu hodd.pos hn hrn hsr (ψA MetacyclicTensorGroup.z).1 = _
        rw [metacyclicTensorToUpsilon_z, map_mul, nuComm_def, nuComm_def, map_rcomm, map_rcomm,
          nuToEffectiveNu, NuGroup.lift_inlHom, NuGroup.lift_inrHom, NuGroup.lift_inlHom,
          NuGroup.lift_inrHom]
        simp only [MonoidHom.comp_apply, hrc.1, hrc.2.2.2, ← map_mul, mul_inv_cancel_left]
    intro x y hxy
    have h1 : φ x = φ y := by simp only [φ, MonoidHom.comp_apply, hxy]
    rw [hφ_eq] at h1
    exact SemidirectProduct.inl_injective (SemidirectProduct.inl_injective h1)
  exact MulEquiv.ofBijective ψA ⟨hinj, hsurj⟩

/-- For a finite metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, the non-abelian tensor
square $G \otimes G$ is canonically isomorphic to the 4-generator abelian presented group
`MetacyclicTensorGroup m n r s`. -/
noncomputable def metacyclicTensorMulEquivTensorSquare {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicTensorGroup m n r s ≃* NonabelianTensorSquare (MetacyclicGroup m n r s) :=
  (metacyclicTensorMulEquivUpsilon hodd hn hrn hsr).trans upsilonMulEquivTensorSquare

/-- Generator evaluation of `metacyclicTensorMulEquivUpsilon` on $u$. -/
@[simp] theorem metacyclicTensorMulEquivUpsilon_u {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorMulEquivUpsilon hodd hn hrn hsr MetacyclicTensorGroup.u).1 =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genB :=
  metacyclicTensorToUpsilon_u hodd hn hrn hsr

/-- Generator evaluation of `metacyclicTensorMulEquivUpsilon` on $v$. -/
@[simp] theorem metacyclicTensorMulEquivUpsilon_v {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorMulEquivUpsilon hodd hn hrn hsr MetacyclicTensorGroup.v).1 =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genA :=
  metacyclicTensorToUpsilon_v hodd hn hrn hsr

/-- Generator evaluation of `metacyclicTensorMulEquivUpsilon` on $w$. -/
@[simp] theorem metacyclicTensorMulEquivUpsilon_w {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorMulEquivUpsilon hodd hn hrn hsr MetacyclicTensorGroup.w).1 =
      nuComm MetacyclicGroup.genB MetacyclicGroup.genB :=
  metacyclicTensorToUpsilon_w hodd hn hrn hsr

/-- Generator evaluation of `metacyclicTensorMulEquivUpsilon` on $z$. -/
@[simp] theorem metacyclicTensorMulEquivUpsilon_z {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorMulEquivUpsilon hodd hn hrn hsr MetacyclicTensorGroup.z).1 =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genB *
        nuComm MetacyclicGroup.genB MetacyclicGroup.genA :=
  metacyclicTensorToUpsilon_z hodd hn hrn hsr

/-- Concrete witness on Beyl's group $G = g(a, b; 9, 3, 4, 3)$ ($m = 9$ odd, $n = 3$, $r = 4$,
$s = 3$) showing that although $(a v)^s = (b u^{-1} z)^n$ holds in `EffectiveInnerGroup`,
canceling the exponent $s = 3$ from $(a v)^{s^2} = (b u^{-1} z)^{n s}$ is invalid in general:
$((a v)^s v)^s = (b u^{-1} z)^{n s}$ while $(a v)^s v \ne (b u^{-1} z)^n$. -/
theorem erratum_thr2_pow_s_not_cancellable_9_3_4_3 :
    let hm : 0 < 9 := by decide
    let hn : 0 < 3 := by decide
    let hrn : 4 ^ 3 ≡ 1 [MOD 9] := by decide
    let hsr : (9 : ℤ) ∣ (3 : ℤ) * ((4 : ℤ) - 1) := by decide
    let H := EffectiveInnerGroup hm hn hrn hsr
    let aH : H := SemidirectProduct.inr MetacyclicGroup.genA
    let bH : H := SemidirectProduct.inr MetacyclicGroup.genB
    let uH : H := SemidirectProduct.inl MetacyclicTensorGroup.u
    let vH : H := SemidirectProduct.inl MetacyclicTensorGroup.v
    let zH : H := SemidirectProduct.inl MetacyclicTensorGroup.z
    (aH * vH) ^ 3 = (bH * (uH⁻¹ * zH)) ^ 3 ∧
      ((aH * vH) ^ 3 * vH) ^ 3 = (bH * (uH⁻¹ * zH)) ^ (3 * 3) ∧
      (aH * vH) ^ 3 * vH ≠ (bH * (uH⁻¹ * zH)) ^ 3 := by
  intro hm hn hrn hsr H aH bH uH vH zH
  have hmain : (aH * vH) ^ 3 = (bH * (uH⁻¹ * zH)) ^ 3 := by
    let ε := (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA).symm
    have hgens := effectiveActionEps_symm_gens hm hn hrn hsr
    have ha : ε aH = aH * vH := hgens.1
    have hb : ε bH = bH * (uH⁻¹ * zH) := by
      simpa only [uH, zH, map_mul, map_inv] using hgens.2.1
    have hbn : bH ^ 3 = aH ^ 3 := by
      simp only [bH, aH, ← map_pow, MetacyclicGroup.genB_pow_n]
    have hmap := congrArg ε hbn
    simpa only [map_pow, ha, hb] using hmap.symm
  have hv3 : vH ^ 3 = 1 := by
    have hv : (MetacyclicTensorGroup.v : MetacyclicTensorGroup 9 3 4 3) ^ 3 = 1 := by
      have hg := MetacyclicTensorGroup.v_pow_gcd (m := 9) (n := 3) (r := 4) (s := 3)
      have hgcd : Nat.gcd 9 (((4 : ℕ) : ℤ) - 1).natAbs = 3 := by decide
      rwa [hgcd] at hg
    simp only [vH, ← map_pow, hv, map_one]
  have hav_comm : Commute aH vH := by
    rw [commute_iff_eq]
    dsimp only [H, aH, vH]
    apply SemidirectProduct.ext <;> simp
  have hcomm : Commute ((aH * vH) ^ 3) vH :=
    (hav_comm.mul_left (Commute.refl vH)).pow_left 3
  refine ⟨hmain, ?_, ?_⟩
  · rw [hcomm.mul_pow, hv3, mul_one, hmain, pow_mul]
  · intro heq
    rw [← hmain] at heq
    have hv1 : vH = 1 := by simpa using mul_left_cancel (heq.trans (mul_one _).symm)
    have hvt : (MetacyclicTensorGroup.v : MetacyclicTensorGroup 9 3 4 3) = 1 :=
      SemidirectProduct.inl_injective hv1
    let c : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    have hc3 : c ^ 3 = 1 := by decide
    let vals : Fin 4 → Multiplicative (ZMod 3) := ![1, c, 1, 1]
    have h0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 4)) = 1 := by simp [vals]
    have h1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 4)) = c := by simp [vals]
    have h2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 4)) = 1 := by simp [vals]
    have h3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 4)) = 1 := by simp [vals]
    let ψ : MetacyclicTensorGroup 9 3 4 3 →* Multiplicative (ZMod 3) :=
      MetacyclicTensorGroup.lift 1 c 1 1 fun i ↦ by
        fin_cases i
        · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ _) = 1
          rw [map_pow, h0, one_pow]
        · change FreeGroup.lift vals
              (FreeGroup.of (1 : Fin 4) ^ Nat.gcd 9 (((4 : ℕ) : ℤ) - 1).natAbs) = 1
          rw [map_pow, h1, show Nat.gcd 9 (((4 : ℕ) : ℤ) - 1).natAbs = 3 by decide, hc3]
        · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 4) ^ _) = 1
          rw [map_pow, h3, one_pow]
        · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 4) ^ _) = 1
          rw [map_pow, h2, one_pow]
        · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ 3 *
            (FreeGroup.of (2 : Fin 4) ^ 3)⁻¹) = 1
          rw [map_mul, map_inv, map_pow, map_pow, h0, h2, one_pow, inv_one, mul_one]
        · change FreeGroup.lift vals
              (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^ 3 *
                (FreeGroup.of (2 : Fin 4) ^ 3)⁻¹) = 1
          rw [map_mul, map_inv, map_pow, map_mul, map_inv, map_pow, h0, h3, h2]
          simp
        · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ emFunc 9 4 3 *
            (FreeGroup.of (1 : Fin 4) ^ 3)⁻¹) = 1
          rw [map_mul, map_inv, map_zpow, map_pow, h0, h1, one_zpow, hc3, inv_one, mul_one]
        · change FreeGroup.lift vals (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^
            emFunc 9 4 3 * (FreeGroup.of (1 : Fin 4) ^ 3)⁻¹) = 1
          rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_pow, h0, h3, h1,
            inv_one, one_mul, one_zpow, hc3, inv_one, mul_one]
        all_goals
          change FreeGroup.lift vals (rcomm _ _) = 1
          rw [map_rcomm]; exact rcomm_eq_one_of_commute (Commute.all _ _)
    have hψ : ψ MetacyclicTensorGroup.v = 1 := by rw [hvt, map_one]
    rw [MetacyclicTensorGroup.lift_v] at hψ
    exact (by decide : c ≠ 1) hψ

end Papers.arxiv_2510_16178
