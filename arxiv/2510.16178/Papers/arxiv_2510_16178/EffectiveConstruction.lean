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

public import Papers.arxiv_2510_16178.PresentationThmA

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Effective Iterated Semidirect Product Actions for Theorem 4.7

This module constructs the two semidirect-product actions $f : G \to_* \mathrm{MulAut}(A)$ and
$\varepsilon : G \to_* \mathrm{MulAut}(A \rtimes_f G)$ of Assertions 1 and 2 in the proof of
Theorem 4.7 of `arXiv:2510.16178`, strictly under standard Lean axioms.

Given a finite metacyclic group $G = g(a, b; m, n, r, s)$ satisfying Hölder's conditions ($0 < m$,
$0 < n$, $r^n \equiv 1 \pmod m$, $m \mid s(r - 1)$) and the 4-generator abelian presented group
$A = \mathrm{MetacyclicTensorGroup}\; m\; n\; r\; s$:
1. **Assertion 1 (`effectiveActionF`, `EffectiveInnerGroup`)**: $f : G \to_* \mathrm{MulAut}(A)$
   fixes $v, w, z$ and sends $u \mapsto u^{r^{-1} \bmod m}$ under $b$, so that right conjugation
   in $H = A \rtimes_f G$ satisfies $u^a = u$ and $u^b = u^r$.
2. **Assertion 2 (`effectiveActionEps`, `EffectiveNuGroup`)**: $\varepsilon : G \to_*
   \mathrm{MulAut}(H)$ has inverse action (matching the paper's right action) sending
   $(a, b, u, v, w, z) \mapsto (a v, b u^{-1} z, u, v, w, z)$ for $a^\varphi$ and
   $(a, b, u, v, w, z) \mapsto (a u, b w, u^r, v, w, z)$ for $b^\varphi$, defining
   $K = H \rtimes_\varepsilon G = (A \rtimes_f G) \rtimes_\varepsilon G$.

The presentation isomorphism $K \simeq_* M$ (Theorem 4.7) and the resulting Theorem A and
Corollary 4.6 isomorphisms are completed in `Papers.arxiv_2510_16178.TheoremAProof`.

## Main declarations

- `Papers.arxiv_2510_16178.effectiveActionF`, `Papers.arxiv_2510_16178.EffectiveInnerGroup`:
  Assertion 1 action $f : G \to_* \mathrm{MulAut}(A)$ and inner semidirect product
  $H = A \rtimes_f G$.
- `Papers.arxiv_2510_16178.effectiveActionEps`, `Papers.arxiv_2510_16178.EffectiveNuGroup`:
  Assertion 2 action $\varepsilon : G \to_* \mathrm{MulAut}(H)$ and iterated semidirect product
  $K = (A \rtimes_f G) \rtimes_\varepsilon G$.
- `Papers.arxiv_2510_16178.effectiveActionF_genA`,
  `Papers.arxiv_2510_16178.effectiveActionF_genB_symm_u`,
  `Papers.arxiv_2510_16178.effectiveActionF_v`,
  `Papers.arxiv_2510_16178.effectiveActionF_w`,
  `Papers.arxiv_2510_16178.effectiveActionF_z`,
  `Papers.arxiv_2510_16178.effectiveActionEps_inl`,
  `Papers.arxiv_2510_16178.effectiveNu_rconj_inl_inl_eq`,
  `Papers.arxiv_2510_16178.effectiveNu_rcomm_mem_tensor`,
  `Papers.arxiv_2510_16178.effectiveNu_rcomm_genA_genB`: API lemmas for `TheoremAProof`.

## Source correspondence

- Theorem 4.7 Assertions 1–2 (, Section 4, lines 483–653): `effectiveActionF`,
  `EffectiveInnerGroup`, `effectiveActionEps`, `EffectiveNuGroup`.

## Formalization Notes

In the proof of Assertion 2 (Section 4):
- Line 594 deduces $(a v)^s = (b u^{-1} z)^n$ from $(a v)^{s^2} = (b u^{-1} z)^{n s}$ (invalid
  $s$-th root cancellation in general); here it is proved directly via `z_pow_n_eq_v_pow_two_mul_s`
  using $E_m(r, n) \equiv n \pmod{\gcd(m, |r - 1|)}$.
- Line 602 prints "For $b^f$" instead of "For $b^{\varphi\varepsilon}$"; line 614 prints
  $b = b(u^{-1} z)(u^{-1} z)$ instead of $b(u^{-1} z)(u^{-1} z)^{-1}$; lines 639–646 contain
  arithmetic typos ($u^{r^2}$, $E_m(r, (b) - 1)$).

-/

public section

namespace Papers.arxiv_2510_16178

/-! ### 1. Arithmetic and `MetacyclicTensorGroup` helper identities -/

private lemma zpow_eq_of_modEq_order_dvd {H : Type*} [Group H] {x : H} {d : ℕ}
    (hx : x ^ d = 1) {a b : ℤ} (hmod : a ≡ b [ZMOD d]) : x ^ a = x ^ b := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have ha : a = b + (d : ℤ) * k := by linarith
  rw [ha, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]

private lemma pow_eq_of_modEq_order_dvd {H : Type*} [Group H] {x : H} {d : ℕ}
    (hx : x ^ d = 1) {a b : ℕ} (hmod : a ≡ b [MOD d]) : x ^ a = x ^ b := by
  have hz : (a : ℤ) ≡ (b : ℤ) [ZMOD d] := Int.natCast_modEq_iff.mpr hmod
  simpa only [zpow_natCast] using zpow_eq_of_modEq_order_dvd hx hz

private lemma emFunc_natCast_modEq_natCast_sub_one (m r n : ℕ) :
    emFunc m r n ≡ (n : ℤ) [ZMOD ((r : ℤ) - 1).natAbs] := by
  rw [emFunc_natCast]
  have hrmod : (r : ℤ) ≡ 1 [ZMOD ((r : ℤ) - 1).natAbs] := by
    rw [Int.modEq_iff_dvd]
    have hd : (((r : ℤ) - 1).natAbs : ℤ) ∣ (r : ℤ) - 1 := Int.natAbs_dvd.mpr dvd_rfl
    have hneg : (((r : ℤ) - 1).natAbs : ℤ) ∣ -((r : ℤ) - 1) := hd.neg_right
    rwa [show -((r : ℤ) - 1) = 1 - (r : ℤ) by ring] at hneg
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    simpa [one_pow] using ih.add (hrmod.pow k)

private lemma r_mul_emFunc_modEq_of_pow_modEq_one {m n r k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hkn : n ∣ k) :
    (r : ℤ) * emFunc m r k ≡ emFunc m r k [ZMOD m] := by
  obtain ⟨q, rfl⟩ := hkn
  have hrk : r ^ (n * q) ≡ 1 [MOD m] := by
    rw [pow_mul]; simpa [one_pow] using hrn.pow q
  have hcop : Int.gcd (r : ℤ) m = 1 := by
    simpa [Int.gcd] using coprime_of_pow_modEq_one hn hrn
  have htele := mul_emFunc_modEq hm hcop (n * q : ℕ)
  rw [modZPow_natCast] at htele
  have hpow1 : (r : ℤ) ^ (n * q) - 1 ≡ 0 [ZMOD m] := by
    have hz : ((r ^ (n * q) : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD m] := Int.natCast_modEq_iff.mpr hrk
    simpa using hz.sub_right 1
  have hdiff : (r : ℤ) * emFunc m r (n * q : ℕ) - emFunc m r (n * q : ℕ) ≡ 0 [ZMOD m] := by
    have h0 : ((r : ℤ) - 1) * emFunc m r (n * q : ℕ) ≡ 0 [ZMOD m] := htele.trans hpow1
    simpa [sub_mul] using h0
  simpa using hdiff.add_right (emFunc m r (n * q : ℕ))

private lemma modInvNat_mul_modEq_one {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) :
    r * (modInv m r).toNat ≡ 1 [MOD m] := by
  have hcop : Int.gcd (r : ℤ) m = 1 := by
    simpa [Int.gcd] using coprime_of_pow_modEq_one hn hrn
  by_cases hm1 : 1 < m
  · have hpos : 0 ≤ modInv m r := le_trans zero_le_one (one_le_modInv hm1 hcop)
    have hz : (r : ℤ) * modInv m r ≡ 1 [ZMOD m] := mul_modInv_modEq_one hm1 hcop
    rw [← Int.natCast_modEq_iff]; push_cast; rwa [Int.toNat_of_nonneg hpos]
  · have hm_eq : m = 1 := by omega
    subst hm_eq; exact Nat.modEq_one

/-- Derived relation $z^{\gcd(m, |r - 1|)} = 1$ in `MetacyclicTensorGroup`. -/
theorem tensor_z_pow_gcd_mr {m n r s : ℕ} :
    (MetacyclicTensorGroup.z : MetacyclicTensorGroup m n r s) ^
      Nat.gcd m ((r : ℤ) - 1).natAbs = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_iff_pow_eq_one.mpr MetacyclicTensorGroup.z_pow_gcd).trans
    (Nat.gcd_dvd_left _ _)

/-- Derived relation $z^{r - 1} = 1$ in `MetacyclicTensorGroup`. -/
theorem tensor_z_zpow_sub_one {m n r s : ℕ} :
    (MetacyclicTensorGroup.z : MetacyclicTensorGroup m n r s) ^ ((r : ℤ) - 1) = 1 := by
  have h1 : (MetacyclicTensorGroup.z : MetacyclicTensorGroup m n r s) ^
      ((r : ℤ) - 1).natAbs = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact (orderOf_dvd_iff_pow_eq_one.mpr tensor_z_pow_gcd_mr).trans (Nat.gcd_dvd_right _ _)
  cases h : ((r : ℤ) - 1) with
  | ofNat k => simpa [h] using h1
  | negSucc k => rw [zpow_negSucc, inv_eq_one]; simpa [h] using h1

/-- Derived relation $z^r = z$ in `MetacyclicTensorGroup`. -/
theorem tensor_z_pow_r_eq_z {m n r s : ℕ} :
    (MetacyclicTensorGroup.z : MetacyclicTensorGroup m n r s) ^ r = MetacyclicTensorGroup.z := by
  have h := tensor_z_zpow_sub_one (m := m) (n := n) (r := r) (s := s)
  rw [zpow_sub_one, zpow_natCast] at h
  exact eq_of_mul_inv_eq_one h

/-- Derived relation $v^r = v$ in `MetacyclicTensorGroup`. -/
theorem tensor_v_pow_r_eq_v {m n r s : ℕ} :
    (MetacyclicTensorGroup.v : MetacyclicTensorGroup m n r s) ^ r = MetacyclicTensorGroup.v := by
  have h := MetacyclicTensorGroup.v_zpow_sub_one (m := m) (n := n) (r := r) (s := s)
  rw [zpow_sub_one, zpow_natCast] at h
  exact eq_of_mul_inv_eq_one h

private lemma z_pow_n_eq_v_pow_two_mul_s {m n r s : ℕ} :
    (MetacyclicTensorGroup.z : MetacyclicTensorGroup m n r s) ^ n =
      MetacyclicTensorGroup.v ^ (2 * s) := by
  let u : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.u
  let v : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.v
  let z : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.z
  have hz_em : z ^ emFunc m r n = z ^ n := by
    have hmod : emFunc m r n ≡ (n : ℤ) [ZMOD Nat.gcd m ((r : ℤ) - 1).natAbs] :=
      (emFunc_natCast_modEq_natCast_sub_one m r n).of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m _))
    simpa only [zpow_natCast] using zpow_eq_of_modEq_order_dvd tensor_z_pow_gcd_mr hmod
  calc z ^ n = z ^ emFunc m r n := hz_em.symm
    _ = (u * (u⁻¹ * z)) ^ emFunc m r n := by rw [mul_inv_cancel_left]
    _ = u ^ emFunc m r n * (u⁻¹ * z) ^ emFunc m r n := mul_zpow _ _ _
    _ = v ^ s * v ^ s := by
      rw [MetacyclicTensorGroup.u_zpow_emFunc_eq_v_pow_s,
        MetacyclicTensorGroup.u_inv_mul_z_zpow_emFunc_eq_v_pow_s]
    _ = v ^ (2 * s) := by rw [two_mul, pow_add]

private lemma sum_range_pow_add_sub_one (q : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ i) + q ^ k - 1 = q * ∑ i ∈ Finset.range k, q ^ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linear_combination ih

private lemma emFunc_natCast_succ_eq (m r k : ℕ) :
    emFunc m r ((k + 1 : ℕ) : ℤ) = (r : ℤ) * emFunc m r (k : ℕ) + 1 := by
  rw [emFunc_natCast, emFunc_natCast, Finset.sum_range_succ]
  linarith [sum_range_pow_add_sub_one (r : ℤ) k]

private lemma commute_of_rconj_eq_self {H : Type*} [Group H] {a b : H}
    (h : rconj a b = a) : Commute a b := by
  rw [rconj_def] at h
  rw [commute_iff_eq]
  calc a * b = b * (b⁻¹ * a * b) := by group
    _ = b * a := by rw [h]

private lemma inl_commute_inl {N G : Type*} [CommGroup N] [Group G] {φ : G →* MulAut N}
    (a b : N) :
    Commute (SemidirectProduct.inl a : N ⋊[φ] G) (SemidirectProduct.inl b) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]

/-! ### 2. Assertion 1: Action $f : G \to_* \mathrm{MulAut}(A)$ and $H = A \rtimes_f G$ -/

private def tensorEndPow {m n r s : ℕ} (t : ℕ)
    (htem : (t : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m])
    (hst : s * t ≡ s [MOD m]) :
    MetacyclicTensorGroup m n r s →* MetacyclicTensorGroup m n r s := by
  let u : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.u
  let v : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.v
  let w : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.w
  let z : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.z
  let vals : Fin 4 → MetacyclicTensorGroup m n r s := ![u ^ t, v, w, z]
  have hv0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 4)) = u ^ t := by simp [vals]
  have hv1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 4)) = v := by simp [vals]
  have hv2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 4)) = w := by simp [vals]
  have hv3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 4)) = z := by simp [vals]
  refine MetacyclicTensorGroup.lift (u ^ t) v w z fun i ↦ ?_
  fin_cases i
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ _) = 1
    simp only [map_pow, hv0]
    rw [← pow_mul, mul_comm t, pow_mul, MetacyclicTensorGroup.u_pow_gcd, one_pow]
  · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 4) ^ _) = 1
    simp only [map_pow, hv1]; exact MetacyclicTensorGroup.v_pow_gcd
  · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 4) ^ _) = 1
    simp only [map_pow, hv3]; exact MetacyclicTensorGroup.z_pow_gcd
  · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 4) ^ _) = 1
    simp only [map_pow, hv2]; exact MetacyclicTensorGroup.w_pow_mul_gcd
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ s *
      (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hv0, hv2]
    rw [← pow_mul, mul_comm t s,
      pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hst,
      MetacyclicTensorGroup.u_pow_s_eq_w_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^ s *
      (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hv0, hv3, hv2]
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm t s,
      pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hst,
      ← inv_pow, ← mul_pow, MetacyclicTensorGroup.u_inv_mul_z_pow_s_eq_w_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ emFunc m r n *
      (FreeGroup.of (1 : Fin 4) ^ s)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_zpow, hv0, hv1]
    rw [← zpow_natCast, ← zpow_mul,
      zpow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m htem,
      MetacyclicTensorGroup.u_zpow_emFunc_eq_v_pow_s, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^
      emFunc m r n * (FreeGroup.of (1 : Fin 4) ^ s)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_zpow, hv0, hv3, hv1]
    rw [mul_zpow, inv_zpow, ← zpow_natCast, ← zpow_mul,
      zpow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m htem,
      ← inv_zpow, ← mul_zpow, MetacyclicTensorGroup.u_inv_mul_z_zpow_emFunc_eq_v_pow_s,
      mul_inv_cancel]
  all_goals
    change FreeGroup.lift vals (rcomm _ _) = 1
    rw [map_rcomm, rcomm_def, mul_assoc (_⁻¹ * _⁻¹), mul_comm (FreeGroup.lift vals _)]
    group

private lemma tensorEndPow_u {m n r s : ℕ} (t : ℕ)
    (htem : (t : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m]) (hst : s * t ≡ s [MOD m]) :
    tensorEndPow t htem hst MetacyclicTensorGroup.u = MetacyclicTensorGroup.u ^ t := by
  unfold tensorEndPow; exact MetacyclicTensorGroup.lift_u ..

private lemma tensorEndPow_v {m n r s : ℕ} (t : ℕ)
    (htem : (t : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m]) (hst : s * t ≡ s [MOD m]) :
    tensorEndPow t htem hst MetacyclicTensorGroup.v = MetacyclicTensorGroup.v := by
  unfold tensorEndPow; exact MetacyclicTensorGroup.lift_v ..

private lemma tensorEndPow_w {m n r s : ℕ} (t : ℕ)
    (htem : (t : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m]) (hst : s * t ≡ s [MOD m]) :
    tensorEndPow t htem hst MetacyclicTensorGroup.w = MetacyclicTensorGroup.w := by
  unfold tensorEndPow; exact MetacyclicTensorGroup.lift_w ..

private lemma tensorEndPow_z {m n r s : ℕ} (t : ℕ)
    (htem : (t : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m]) (hst : s * t ≡ s [MOD m]) :
    tensorEndPow t htem hst MetacyclicTensorGroup.z = MetacyclicTensorGroup.z := by
  unfold tensorEndPow; exact MetacyclicTensorGroup.lift_z ..

private def tensorAutGenB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MulAut (MetacyclicTensorGroup m n r s) :=
  let r' := (modInv m r).toNat
  have hrr' : r * r' ≡ 1 [MOD m] := modInvNat_mul_modEq_one hm hn hrn
  have hsr_mod : s * r ≡ s [MOD m] := dvd_mul_sub_one_iff_mul_modEq.mp hsr
  have hsr'_mod : s * r' ≡ s [MOD m] := by
    calc s * r' ≡ (s * r) * r' [MOD m] := hsr_mod.symm.mul_right r'
      _ = s * (r * r') := by ring
      _ ≡ s * 1 [MOD m] := hrr'.mul_left s
      _ = s := mul_one s
  have hrem : (r : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m] :=
    r_mul_emFunc_modEq_of_pow_modEq_one hm hn hrn dvd_rfl
  have hr'em : (r' : ℤ) * emFunc m r n ≡ emFunc m r n [ZMOD m] := by
    have hrr'z : ((r * r' : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD m] := Int.natCast_modEq_iff.mpr hrr'
    calc (r' : ℤ) * emFunc m r n
        ≡ (r' : ℤ) * ((r : ℤ) * emFunc m r n) [ZMOD m] := hrem.symm.mul_left (r' : ℤ)
      _ = ((r * r' : ℕ) : ℤ) * emFunc m r n := by push_cast; ring
      _ ≡ (1 : ℤ) * emFunc m r n [ZMOD m] := hrr'z.mul_right _
      _ = emFunc m r n := one_mul _
  let φinv := tensorEndPow (m := m) (n := n) (r := r) (s := s) r hrem hsr_mod
  let φ := tensorEndPow (m := m) (n := n) (r := r) (s := s) r' hr'em hsr'_mod
  have hcomp1 : φinv.comp φ = MonoidHom.id _ := by
    refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, φinv,
        tensorEndPow_u, map_pow, ← pow_mul]
      simpa using pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hrr'
    · simp [φ, φinv, tensorEndPow_v]
    · simp [φ, φinv, tensorEndPow_w]
    · simp [φ, φinv, tensorEndPow_z]
  have hcomp2 : φ.comp φinv = MonoidHom.id _ := by
    refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, φinv,
        tensorEndPow_u, map_pow, ← pow_mul]
      rw [mul_comm r' r]
      simpa using pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hrr'
    · simp [φ, φinv, tensorEndPow_v]
    · simp [φ, φinv, tensorEndPow_w]
    · simp [φ, φinv, tensorEndPow_z]
  { toFun := φ
    invFun := φinv
    map_mul' := map_mul φ
    left_inv := DFunLike.congr_fun hcomp1
    right_inv := DFunLike.congr_fun hcomp2 }

private lemma tensorAutGenB_symm_u {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (tensorAutGenB hm hn hrn hsr).symm MetacyclicTensorGroup.u =
      MetacyclicTensorGroup.u ^ r := tensorEndPow_u r _ _

private lemma tensorAutGenB_symm_v {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (tensorAutGenB hm hn hrn hsr).symm MetacyclicTensorGroup.v =
      MetacyclicTensorGroup.v := tensorEndPow_v r _ _

private lemma tensorAutGenB_symm_w {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (tensorAutGenB hm hn hrn hsr).symm MetacyclicTensorGroup.w =
      MetacyclicTensorGroup.w := tensorEndPow_w r _ _

private lemma tensorAutGenB_symm_z {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (tensorAutGenB hm hn hrn hsr).symm MetacyclicTensorGroup.z =
      MetacyclicTensorGroup.z := tensorEndPow_z r _ _

private lemma tensorAutGenB_u {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    tensorAutGenB hm hn hrn hsr MetacyclicTensorGroup.u =
      MetacyclicTensorGroup.u ^ (modInv m r).toNat := tensorEndPow_u _ _ _

private lemma tensorAutGenB_v {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    tensorAutGenB hm hn hrn hsr MetacyclicTensorGroup.v = MetacyclicTensorGroup.v :=
  tensorEndPow_v _ _ _

private lemma tensorAutGenB_w {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    tensorAutGenB hm hn hrn hsr MetacyclicTensorGroup.w = MetacyclicTensorGroup.w :=
  tensorEndPow_w _ _ _

private lemma tensorAutGenB_z {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    tensorAutGenB hm hn hrn hsr MetacyclicTensorGroup.z = MetacyclicTensorGroup.z :=
  tensorEndPow_z _ _ _

private lemma tensorAutGenB_pow_symm_u {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (k : ℕ) :
    ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.u =
      MetacyclicTensorGroup.u ^ (r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_pow, pow_succ', pow_mul]
    exact congrArg (· ^ r ^ k) (tensorAutGenB_symm_u hm hn hrn hsr)

/-- The left action $f : G \to_* \mathrm{MulAut}(A)$ of $G = g(a, b; m, n, r, s)$ on
$A = \mathrm{MetacyclicTensorGroup}(m, n, r, s)$, chosen so that right conjugation in
$H = A \rtimes_f G$ satisfies $u^a = u$, $u^b = u^r$, and $v, w, z$ are central. -/
def effectiveActionF {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicGroup m n r s →* MulAut (MetacyclicTensorGroup m n r s) :=
  MetacyclicGroup.lift 1 (tensorAutGenB hm hn hrn hsr) (one_pow m)
    (by
      rw [one_pow]; apply inv_injective; rw [inv_one, ← inv_pow]
      apply MulEquiv.toMonoidHom_injective
      refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
      · change ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ n) MetacyclicTensorGroup.u = _
        rw [tensorAutGenB_pow_symm_u hm hn hrn hsr n]
        simpa using pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hrn
      · have hfix : ∀ k : ℕ, ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.v =
            MetacyclicTensorGroup.v := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact tensorAutGenB_symm_v ..
        exact hfix n
      · have hfix : ∀ k : ℕ, ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.w =
            MetacyclicTensorGroup.w := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact tensorAutGenB_symm_w ..
        exact hfix n
      · have hfix : ∀ k : ℕ, ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.z =
            MetacyclicTensorGroup.z := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact tensorAutGenB_symm_z ..
        exact hfix n)
    (by simp)

/-- Evaluation of `effectiveActionF` on generator $a$: $f(a) = 1$. -/
@[simp] theorem effectiveActionF_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    effectiveActionF hm hn hrn hsr MetacyclicGroup.genA = 1 :=
  MetacyclicGroup.lift_genA _ _ _ _ _

private lemma effectiveActionF_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    effectiveActionF hm hn hrn hsr MetacyclicGroup.genB = tensorAutGenB hm hn hrn hsr :=
  MetacyclicGroup.lift_genB _ _ _ _ _

/-- Right action of $b$ on $u$: $f(b)^{-1}(u) = u^r$. -/
theorem effectiveActionF_genB_symm_u {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).symm MetacyclicTensorGroup.u =
      MetacyclicTensorGroup.u ^ r := by
  rw [effectiveActionF_genB]; exact tensorAutGenB_symm_u hm hn hrn hsr

/-- The inner semidirect product $H = A \rtimes_f G$ of `MetacyclicTensorGroup m n r s` by
`MetacyclicGroup m n r s` under `effectiveActionF`. -/
abbrev EffectiveInnerGroup {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) : Type :=
  MetacyclicTensorGroup m n r s ⋊[effectiveActionF hm hn hrn hsr] MetacyclicGroup m n r s

private lemma effectiveActionF_fixed_of_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (t : MetacyclicTensorGroup m n r s)
    (hB : tensorAutGenB hm hn hrn hsr t = t) (g : MetacyclicGroup m n r s) :
    effectiveActionF hm hn hrn hsr g t = t := by
  let S : Subgroup (MetacyclicGroup m n r s) :=
    { carrier := {g | effectiveActionF hm hn hrn hsr g t = t}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change effectiveActionF hm hn hrn hsr (x * y) t = t
        rw [map_mul, MulAut.mul_apply, hy, hx]
      inv_mem' := fun {x} hx ↦ by
        change effectiveActionF hm hn hrn hsr x⁻¹ t = t
        rw [map_inv, MulAut.inv_apply]
        exact (effectiveActionF hm hn hrn hsr x).symm_apply_eq.mpr hx.symm }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · change effectiveActionF hm hn hrn hsr MetacyclicGroup.genA t = t; simp
    · change effectiveActionF hm hn hrn hsr MetacyclicGroup.genB t = t
      rw [effectiveActionF_genB]; exact hB
  have hmem : g ∈ S := htop ▸ Subgroup.mem_top g
  exact hmem

/-- Every $g \in G$ fixes $v$ under `effectiveActionF`. -/
theorem effectiveActionF_v {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (g : MetacyclicGroup m n r s) :
    effectiveActionF hm hn hrn hsr g MetacyclicTensorGroup.v = MetacyclicTensorGroup.v :=
  effectiveActionF_fixed_of_genB hm hn hrn hsr _ (tensorAutGenB_v hm hn hrn hsr) g

/-- Every $g \in G$ fixes $w$ under `effectiveActionF`. -/
theorem effectiveActionF_w {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (g : MetacyclicGroup m n r s) :
    effectiveActionF hm hn hrn hsr g MetacyclicTensorGroup.w = MetacyclicTensorGroup.w :=
  effectiveActionF_fixed_of_genB hm hn hrn hsr _ (tensorAutGenB_w hm hn hrn hsr) g

/-- Every $g \in G$ fixes $z$ under `effectiveActionF`. -/
theorem effectiveActionF_z {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (g : MetacyclicGroup m n r s) :
    effectiveActionF hm hn hrn hsr g MetacyclicTensorGroup.z = MetacyclicTensorGroup.z :=
  effectiveActionF_fixed_of_genB hm hn hrn hsr _ (tensorAutGenB_z hm hn hrn hsr) g

private lemma inner_comm_inl_vwz {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (h : EffectiveInnerGroup hm hn hrn hsr) :
    Commute (SemidirectProduct.inl MetacyclicTensorGroup.v) h ∧
      Commute (SemidirectProduct.inl MetacyclicTensorGroup.w) h ∧
      Commute (SemidirectProduct.inl MetacyclicTensorGroup.z) h := by
  rcases h with ⟨a, g⟩
  refine ⟨?_, ?_, ?_⟩
  · apply SemidirectProduct.ext <;> simp [effectiveActionF_v hm hn hrn hsr g, mul_comm]
  · apply SemidirectProduct.ext <;> simp [effectiveActionF_w hm hn hrn hsr g, mul_comm]
  · apply SemidirectProduct.ext <;> simp [effectiveActionF_z hm hn hrn hsr g, mul_comm]

private lemma inner_rconj_inl_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (a : MetacyclicTensorGroup m n r s) :
    rconj (SemidirectProduct.inl a : EffectiveInnerGroup hm hn hrn hsr)
      (SemidirectProduct.inr MetacyclicGroup.genA) = SemidirectProduct.inl a := by
  apply SemidirectProduct.ext <;> simp [rconj_def]

private lemma inner_rconj_inl_u_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    rconj (SemidirectProduct.inl MetacyclicTensorGroup.u : EffectiveInnerGroup hm hn hrn hsr)
      (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inl (MetacyclicTensorGroup.u ^ r) := by
  apply SemidirectProduct.ext
  · simp only [rconj_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, map_inv, inv_one, one_mul, mul_one,
      effectiveActionF_genB, MulAut.inv_apply]
    exact tensorAutGenB_symm_u hm hn hrn hsr
  · simp only [rconj_def, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl, SemidirectProduct.right_inr, mul_one, inv_mul_cancel]

private lemma inner_inr_genB_mul_inl_pow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (e1 e2 : ℤ) (k : ℕ) :
    (SemidirectProduct.inr MetacyclicGroup.genB *
      SemidirectProduct.inl (MetacyclicTensorGroup.u ^ e1 * MetacyclicTensorGroup.z ^ e2) :
      EffectiveInnerGroup hm hn hrn hsr) ^ k =
      SemidirectProduct.inr (MetacyclicGroup.genB ^ k) *
        SemidirectProduct.inl
          (MetacyclicTensorGroup.u ^ (e1 * emFunc m r k) *
            MetacyclicTensorGroup.z ^ (e2 * (k : ℤ))) := by
  let H := EffectiveInnerGroup hm hn hrn hsr
  let b : H := SemidirectProduct.inr MetacyclicGroup.genB
  let u : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.u
  let z : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.z
  have hconj : ∀ t : ℤ,
      SemidirectProduct.inl (u ^ t) * b = b * SemidirectProduct.inl (u ^ (t * (r : ℤ))) := by
    intro t
    have h1 : rconj (SemidirectProduct.inl u : H) b = SemidirectProduct.inl (u ^ r) :=
      inner_rconj_inl_u_genB hm hn hrn hsr
    have h2 : rconj (SemidirectProduct.inl (u ^ t) : H) b =
        SemidirectProduct.inl (u ^ (t * (r : ℤ))) := by
      rw [map_zpow, rconj_zpow_left, h1, ← map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ)]
    rw [rconj_def] at h2
    calc (SemidirectProduct.inl (u ^ t) : H) * b = b * (b⁻¹ * SemidirectProduct.inl (u ^ t) * b) :=
          by group
      _ = b * SemidirectProduct.inl (u ^ (t * (r : ℤ))) := by rw [h2]
  have hz_comm : Commute (SemidirectProduct.inl z : H) b :=
    (inner_comm_inl_vwz hm hn hrn hsr b).2.2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, map_mul (SemidirectProduct.inr : MetacyclicGroup m n r s →* H)]
    have hz1 : Commute (SemidirectProduct.inl (z ^ (e2 * (k : ℤ))) : H) b := by
      rw [map_zpow]; exact hz_comm.zpow_left _
    have hswap : (SemidirectProduct.inl (u ^ (e1 * emFunc m r k) * z ^ (e2 * (k : ℤ))) : H) * b =
        b * SemidirectProduct.inl
          (u ^ (e1 * emFunc m r k * (r : ℤ)) * z ^ (e2 * (k : ℤ))) := by
      rw [map_mul, mul_assoc, hz1.eq, ← mul_assoc, hconj, mul_assoc, ← map_mul]
    calc SemidirectProduct.inr (MetacyclicGroup.genB ^ k) *
          SemidirectProduct.inl (u ^ (e1 * emFunc m r k) * z ^ (e2 * (k : ℤ))) *
          (b * SemidirectProduct.inl (u ^ e1 * z ^ e2))
        = SemidirectProduct.inr (MetacyclicGroup.genB ^ k) *
          (SemidirectProduct.inl (u ^ (e1 * emFunc m r k) * z ^ (e2 * (k : ℤ))) * b) *
          SemidirectProduct.inl (u ^ e1 * z ^ e2) := by group
      _ = SemidirectProduct.inr (MetacyclicGroup.genB ^ k) * b *
          (SemidirectProduct.inl (u ^ (e1 * emFunc m r k * (r : ℤ)) * z ^ (e2 * (k : ℤ))) *
            SemidirectProduct.inl (u ^ e1 * z ^ e2)) := by rw [hswap]; group
      _ = SemidirectProduct.inr (MetacyclicGroup.genB ^ k) * b *
          SemidirectProduct.inl (u ^ (e1 * emFunc m r ((k + 1 : ℕ) : ℤ)) *
            z ^ (e2 * ((k + 1 : ℕ) : ℤ))) := by
          congr 1; rw [← map_mul]; congr 1; rw [emFunc_natCast_succ_eq]
          have h1 : u ^ (e1 * emFunc m r k * (r : ℤ)) * u ^ e1 =
              u ^ (e1 * ((r : ℤ) * emFunc m r k + 1)) := by
            rw [← zpow_add]; congr 1; ring
          have h2 : z ^ (e2 * (k : ℤ)) * z ^ e2 = z ^ (e2 * ((k + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add]; congr 1; push_cast; ring
          calc u ^ (e1 * emFunc m r k * (r : ℤ)) * z ^ (e2 * (k : ℤ)) * (u ^ e1 * z ^ e2)
              = (u ^ (e1 * emFunc m r k * (r : ℤ)) * u ^ e1) * (z ^ (e2 * (k : ℤ)) * z ^ e2) := by
                ac_rfl
            _ = u ^ (e1 * ((r : ℤ) * emFunc m r k + 1)) * z ^ (e2 * ((k + 1 : ℕ) : ℤ)) := by
                rw [h1, h2]

/-! ### 3. Assertion 2: Action $\varepsilon : G \to_* \mathrm{MulAut}(H)$ and
$K = H \rtimes_\varepsilon G$ -/

/-- Helper checking the semidirect-product conjugation compatibility for `effectiveActionF`
strictly on the two generators `genA` and `genB` of `MetacyclicGroup`. -/
theorem semidirect_conj_of_generators {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    {H : Type*} [Group H]
    (fA : MetacyclicTensorGroup m n r s →* H) (fG : MetacyclicGroup m n r s →* H)
    (hA : fA.comp (effectiveActionF hm hn hrn hsr MetacyclicGroup.genA).toMonoidHom =
      (MulAut.conj (fG MetacyclicGroup.genA)).toMonoidHom.comp fA)
    (hB : fA.comp (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).toMonoidHom =
      (MulAut.conj (fG MetacyclicGroup.genB)).toMonoidHom.comp fA)
    (g : MetacyclicGroup m n r s) :
    fA.comp (effectiveActionF hm hn hrn hsr g).toMonoidHom =
      (MulAut.conj (fG g)).toMonoidHom.comp fA := by
  let P : Subgroup (MetacyclicGroup m n r s) :=
    { carrier := {g | fA.comp (effectiveActionF hm hn hrn hsr g).toMonoidHom =
        (MulAut.conj (fG g)).toMonoidHom.comp fA}
      one_mem' := MonoidHom.ext fun t ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ MonoidHom.ext fun t ↦ by
        have e₁ := DFunLike.congr_fun h₁ (effectiveActionF hm hn hrn hsr g₂ t)
        have e₂ := DFunLike.congr_fun h₂ t
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul,
          MulAut.mul_apply, MulAut.conj_apply] at e₁ e₂ ⊢
        rw [e₁, e₂]; group
      inv_mem' := fun {g₁} h₁ ↦ MonoidHom.ext fun t ↦ by
        have e₁ := DFunLike.congr_fun h₁ ((effectiveActionF hm hn hrn hsr g₁).symm t)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          MulEquiv.apply_symm_apply, map_inv, MulAut.inv_apply] at e₁ ⊢
        rw [MulAut.conj_symm_apply]
        calc fA ((effectiveActionF hm hn hrn hsr g₁).symm t)
            = (fG g₁)⁻¹ * (fG g₁ * fA ((effectiveActionF hm hn hrn hsr g₁).symm t) *
                (fG g₁)⁻¹) * fG g₁ := by group
          _ = (fG g₁)⁻¹ * fA t * fG g₁ := by rw [← e₁] }
  have htop : P = ⊤ := by
    rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
    rintro g₀ (rfl | rfl)
    · exact hA
    · exact hB
  have hmem : g ∈ P := htop ▸ Subgroup.mem_top g
  exact hmem

private def innerAutGenAEnd {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (c : ℤ) :
    EffectiveInnerGroup hm hn hrn hsr →* EffectiveInnerGroup hm hn hrn hsr :=
  let H := EffectiveInnerGroup hm hn hrn hsr
  let aH : H := SemidirectProduct.inr MetacyclicGroup.genA
  let bH : H := SemidirectProduct.inr MetacyclicGroup.genB
  let u : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.u
  let v : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.v
  let z : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.z
  let x : H := aH * SemidirectProduct.inl (v ^ c)
  let y : H := bH * SemidirectProduct.inl (u ^ (-c) * z ^ c)
  have hcomm_a_v : Commute aH (SemidirectProduct.inl (v ^ c) : H) := by
    rw [map_zpow]; exact ((inner_comm_inl_vwz hm hn hrn hsr aH).1.symm).zpow_right c
  have hx_pow_m : x ^ m = 1 := by
    rw [hcomm_a_v.mul_pow, ← map_pow, MetacyclicGroup.genA_pow_m, map_one, one_mul,
      ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm c, zpow_mul, zpow_natCast,
      MetacyclicTensorGroup.v_pow_m, one_zpow, map_one]
  have hy_pow_n : y ^ n = x ^ s := by
    rw [inner_inr_genB_mul_inl_pow hm hn hrn hsr (-c) c n, hcomm_a_v.mul_pow,
      MetacyclicGroup.genB_pow_n, ← map_pow, ← map_pow]
    congr 1; congr 1
    have hu_em : u ^ (-c * emFunc m r n) = v ^ (-c * (s : ℤ)) := by
      rw [mul_comm, zpow_mul, MetacyclicTensorGroup.u_zpow_emFunc_eq_v_pow_s, ← zpow_natCast,
        ← zpow_mul, mul_comm]
    have hz_n : z ^ (c * (n : ℤ)) = v ^ (2 * c * (s : ℤ)) := by
      rw [mul_comm c, zpow_mul, zpow_natCast, z_pow_n_eq_v_pow_two_mul_s, ← zpow_natCast,
        ← zpow_mul]
      congr 1; push_cast; ring
    rw [hu_em, hz_n, ← zpow_add, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hconj_xy : y⁻¹ * x * y = x ^ r := by
    have hcomm_u_a : Commute (SemidirectProduct.inl (u ^ (-c)) : H) aH :=
      commute_of_rconj_eq_self (inner_rconj_inl_genA hm hn hrn hsr (u ^ (-c)))
    have hcomm_z_a : Commute (SemidirectProduct.inl (z ^ c) : H) aH := by
      rw [map_zpow]; exact ((inner_comm_inl_vwz hm hn hrn hsr aH).2.2).zpow_left c
    have hcomm_uz_a : Commute (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H) aH := by
      rw [map_mul]; exact hcomm_u_a.mul_left hcomm_z_a
    have hcomm_uz_v : Commute (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H)
        (SemidirectProduct.inl (v ^ c) : H) := inl_commute_inl _ _
    have hcomm_b_v : Commute bH (SemidirectProduct.inl (v ^ c) : H) := by
      rw [map_zpow]; exact ((inner_comm_inl_vwz hm hn hrn hsr bH).1.symm).zpow_right c
    have hvr : (v ^ c) ^ r = v ^ c := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm c, zpow_mul, zpow_natCast, tensor_v_pow_r_eq_v]
    have hbar : bH⁻¹ * aH * bH = SemidirectProduct.inr (MetacyclicGroup.genA ^ r) := by
      rw [← map_inv, ← map_mul, ← map_mul, MetacyclicGroup.conj_genA_genB]
    have hbv : bH⁻¹ * SemidirectProduct.inl (v ^ c) * bH = SemidirectProduct.inl (v ^ c) := by
      rw [mul_assoc, ← hcomm_b_v.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    calc y⁻¹ * x * y
        = (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H)⁻¹ *
            ((bH⁻¹ * aH * bH) * (bH⁻¹ * SemidirectProduct.inl (v ^ c) * bH)) *
            SemidirectProduct.inl (u ^ (-c) * z ^ c) := by simp only [y, x]; group
      _ = (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H)⁻¹ *
            (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) * SemidirectProduct.inl (v ^ c)) *
            SemidirectProduct.inl (u ^ (-c) * z ^ c) := by rw [hbar, hbv]
      _ = SemidirectProduct.inr (MetacyclicGroup.genA ^ r) * SemidirectProduct.inl (v ^ c) := by
          have hcomm_ar : Commute (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H)
              (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) : H) := by
            rw [map_pow]; exact hcomm_uz_a.pow_right r
          have hcomm_prod : Commute (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H)
              (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) *
                SemidirectProduct.inl (v ^ c)) := hcomm_ar.mul_right hcomm_uz_v
          rw [mul_assoc, ← hcomm_prod.eq, ← mul_assoc, inv_mul_cancel, one_mul]
      _ = x ^ r := by
          rw [hcomm_a_v.mul_pow, ← map_pow, ← map_pow, hvr]
  let gHom : MetacyclicGroup m n r s →* H := MetacyclicGroup.lift x y hx_pow_m hy_pow_n hconj_xy
  SemidirectProduct.lift SemidirectProduct.inl gHom <|
    semidirect_conj_of_generators hm hn hrn hsr SemidirectProduct.inl gHom
      (MonoidHom.ext fun t ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, gHom, MetacyclicGroup.lift_genA, x]
        have hcomm_at : Commute (SemidirectProduct.inl t : H) aH :=
          commute_of_rconj_eq_self (inner_rconj_inl_genA hm hn hrn hsr t)
        have hcomm_vt : Commute (SemidirectProduct.inl (v ^ c) : H) (SemidirectProduct.inl t) :=
          inl_commute_inl _ _
        have hcomm_xt : Commute (aH * SemidirectProduct.inl (v ^ c)) (SemidirectProduct.inl t) :=
          hcomm_at.symm.mul_left hcomm_vt
        rw [hcomm_xt.eq, mul_inv_cancel_right])
      (MonoidHom.ext fun t ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          gHom, MetacyclicGroup.lift_genB, y]
        have hcomm_t : Commute (SemidirectProduct.inl (u ^ (-c) * z ^ c) : H)
            (SemidirectProduct.inl t) := inl_commute_inl _ _
        have hsd : bH * SemidirectProduct.inl t * bH⁻¹ =
            SemidirectProduct.inl (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB t) := by
          simpa [bH] using (SemidirectProduct.inl_aut (φ := effectiveActionF hm hn hrn hsr)
            MetacyclicGroup.genB t).symm
        rw [mul_assoc bH, hcomm_t.eq, ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_assoc (bH * _),
          mul_inv_cancel, mul_one, hsd])

private lemma innerAutGenAEnd_inl {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (c : ℤ)
    (t : MetacyclicTensorGroup m n r s) :
    innerAutGenAEnd hm hn hrn hsr c (SemidirectProduct.inl t) = SemidirectProduct.inl t := by
  unfold innerAutGenAEnd; exact SemidirectProduct.lift_inl _ _ _ t

private lemma innerAutGenAEnd_inr_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (c : ℤ) :
    innerAutGenAEnd hm hn hrn hsr c (SemidirectProduct.inr MetacyclicGroup.genA) =
      SemidirectProduct.inr MetacyclicGroup.genA *
        SemidirectProduct.inl (MetacyclicTensorGroup.v ^ c) := by
  unfold innerAutGenAEnd; rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genA]

private lemma innerAutGenAEnd_inr_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (c : ℤ) :
    innerAutGenAEnd hm hn hrn hsr c (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inr MetacyclicGroup.genB *
        SemidirectProduct.inl
          (MetacyclicTensorGroup.u ^ (-c) * MetacyclicTensorGroup.z ^ c) := by
  unfold innerAutGenAEnd; rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genB]

private lemma innerAutGenAEnd_comp {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (c₁ c₂ : ℤ) :
    (innerAutGenAEnd hm hn hrn hsr c₁).comp (innerAutGenAEnd hm hn hrn hsr c₂) =
      innerAutGenAEnd hm hn hrn hsr (c₁ + c₂) := by
  apply SemidirectProduct.hom_ext
  · exact MonoidHom.ext fun t ↦ by simp [innerAutGenAEnd_inl]
  · refine MetacyclicGroup.hom_ext ?_ ?_
    · change innerAutGenAEnd hm hn hrn hsr c₁
          (innerAutGenAEnd hm hn hrn hsr c₂ (SemidirectProduct.inr MetacyclicGroup.genA)) =
        innerAutGenAEnd hm hn hrn hsr (c₁ + c₂) (SemidirectProduct.inr MetacyclicGroup.genA)
      rw [innerAutGenAEnd_inr_genA, innerAutGenAEnd_inr_genA, map_mul, innerAutGenAEnd_inr_genA,
        innerAutGenAEnd_inl, mul_assoc, ← map_mul, ← zpow_add]
    · change innerAutGenAEnd hm hn hrn hsr c₁
          (innerAutGenAEnd hm hn hrn hsr c₂ (SemidirectProduct.inr MetacyclicGroup.genB)) =
        innerAutGenAEnd hm hn hrn hsr (c₁ + c₂) (SemidirectProduct.inr MetacyclicGroup.genB)
      rw [innerAutGenAEnd_inr_genB, innerAutGenAEnd_inr_genB, map_mul, innerAutGenAEnd_inr_genB,
        innerAutGenAEnd_inl, mul_assoc, ← map_mul]
      congr 2
      have h1 : (MetacyclicTensorGroup.u : MetacyclicTensorGroup m n r s) ^ (-c₁) *
          MetacyclicTensorGroup.z ^ c₁ *
          (MetacyclicTensorGroup.u ^ (-c₂) * MetacyclicTensorGroup.z ^ c₂) =
          (MetacyclicTensorGroup.u ^ (-c₁) * MetacyclicTensorGroup.u ^ (-c₂)) *
            (MetacyclicTensorGroup.z ^ c₁ * MetacyclicTensorGroup.z ^ c₂) := by ac_rfl
      rw [h1, ← zpow_add, ← zpow_add, show -c₁ + -c₂ = -(c₁ + c₂) by ring]

private lemma innerAutGenAEnd_zero {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    innerAutGenAEnd hm hn hrn hsr 0 = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · exact MonoidHom.ext fun t ↦ by simp [innerAutGenAEnd_inl]
  · refine MetacyclicGroup.hom_ext ?_ ?_
    · change innerAutGenAEnd hm hn hrn hsr 0 (SemidirectProduct.inr MetacyclicGroup.genA) = _
      simp [innerAutGenAEnd_inr_genA]
    · change innerAutGenAEnd hm hn hrn hsr 0 (SemidirectProduct.inr MetacyclicGroup.genB) = _
      simp [innerAutGenAEnd_inr_genB]

private def innerAutGenA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MulAut (EffectiveInnerGroup hm hn hrn hsr) where
  toFun := innerAutGenAEnd hm hn hrn hsr (-1)
  invFun := innerAutGenAEnd hm hn hrn hsr 1
  map_mul' := map_mul (innerAutGenAEnd hm hn hrn hsr (-1))
  left_inv x := DFunLike.congr_fun
    ((innerAutGenAEnd_comp hm hn hrn hsr 1 (-1)).trans
      (by rw [add_neg_cancel, innerAutGenAEnd_zero])) x
  right_inv x := DFunLike.congr_fun
    ((innerAutGenAEnd_comp hm hn hrn hsr (-1) 1).trans
      (by rw [neg_add_cancel, innerAutGenAEnd_zero])) x

private lemma innerAutGenA_symm_pow {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (k : ℕ) :
    ((innerAutGenA hm hn hrn hsr)⁻¹ ^ k).toMonoidHom =
      innerAutGenAEnd hm hn hrn hsr (k : ℤ) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, innerAutGenAEnd_zero]; rfl
  | succ k ih =>
    apply MonoidHom.ext; intro x
    simp only [MulEquiv.coe_toMonoidHom, pow_succ', MulAut.mul_apply]
    have hkx : ((innerAutGenA hm hn hrn hsr)⁻¹ ^ k) x = innerAutGenAEnd hm hn hrn hsr k x :=
      DFunLike.congr_fun ih x
    rw [hkx]
    change (innerAutGenAEnd hm hn hrn hsr 1).comp (innerAutGenAEnd hm hn hrn hsr k) x = _
    rw [innerAutGenAEnd_comp, Nat.cast_succ, add_comm]

private def innerAutGenBInvEnd {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    EffectiveInnerGroup hm hn hrn hsr →* EffectiveInnerGroup hm hn hrn hsr :=
  let H := EffectiveInnerGroup hm hn hrn hsr
  let aH : H := SemidirectProduct.inr MetacyclicGroup.genA
  let bH : H := SemidirectProduct.inr MetacyclicGroup.genB
  let u : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.u
  let w : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.w
  let αA : MetacyclicTensorGroup m n r s →* MetacyclicTensorGroup m n r s :=
    (tensorAutGenB hm hn hrn hsr).symm.toMonoidHom
  let x : H := aH * SemidirectProduct.inl u
  let y : H := bH * SemidirectProduct.inl w
  have hcomm_a_u : Commute aH (SemidirectProduct.inl u : H) :=
    (commute_of_rconj_eq_self (inner_rconj_inl_genA hm hn hrn hsr u)).symm
  have hcomm_b_w : Commute bH (SemidirectProduct.inl w : H) :=
    (inner_comm_inl_vwz hm hn hrn hsr bH).2.1.symm
  have hcomm_a_w : Commute aH (SemidirectProduct.inl w : H) :=
    (inner_comm_inl_vwz hm hn hrn hsr aH).2.1.symm
  have hcomm_u_w : Commute (SemidirectProduct.inl u : H) (SemidirectProduct.inl w : H) :=
    inl_commute_inl _ _
  have hx_pow_m : x ^ m = 1 := by
    rw [hcomm_a_u.mul_pow, ← map_pow, MetacyclicGroup.genA_pow_m, map_one, one_mul,
      ← map_pow, MetacyclicTensorGroup.u_pow_m, map_one]
  have hy_pow_n : y ^ n = x ^ s := by
    rw [hcomm_b_w.mul_pow, hcomm_a_u.mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
      MetacyclicGroup.genB_pow_n, MetacyclicTensorGroup.u_pow_s_eq_w_pow_n]
  have hconj_xy : y⁻¹ * x * y = x ^ r := by
    have hb1 : bH⁻¹ * aH * bH = SemidirectProduct.inr (MetacyclicGroup.genA ^ r) := by
      rw [← map_inv, ← map_mul, ← map_mul, MetacyclicGroup.conj_genA_genB]
    have hb2 : bH⁻¹ * SemidirectProduct.inl u * bH = SemidirectProduct.inl (u ^ r) :=
      inner_rconj_inl_u_genB hm hn hrn hsr
    calc y⁻¹ * x * y
        = (SemidirectProduct.inl w)⁻¹ *
            ((bH⁻¹ * aH * bH) * (bH⁻¹ * SemidirectProduct.inl u * bH)) *
            SemidirectProduct.inl w := by simp only [y, x]; group
      _ = (SemidirectProduct.inl w)⁻¹ *
            (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) *
              SemidirectProduct.inl (u ^ r)) * SemidirectProduct.inl w := by rw [hb1, hb2]
      _ = SemidirectProduct.inr (MetacyclicGroup.genA ^ r) * SemidirectProduct.inl (u ^ r) := by
          have hcw : Commute (SemidirectProduct.inl w : H)
              (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) *
                SemidirectProduct.inl (u ^ r)) := by
            rw [map_pow, map_pow]
            exact (hcomm_a_w.symm.pow_right r).mul_right (hcomm_u_w.symm.pow_right r)
          rw [mul_assoc, ← hcw.eq, ← mul_assoc, inv_mul_cancel, one_mul]
      _ = x ^ r := by rw [hcomm_a_u.mul_pow, map_pow, map_pow]
  let gHom : MetacyclicGroup m n r s →* H := MetacyclicGroup.lift x y hx_pow_m hy_pow_n hconj_xy
  have hα_comm : (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).toMonoidHom.comp αA =
      αA.comp (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB).toMonoidHom :=
    MonoidHom.ext fun t ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genB, αA]
      rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  SemidirectProduct.lift (SemidirectProduct.inl.comp αA) gHom <|
    semidirect_conj_of_generators hm hn hrn hsr (SemidirectProduct.inl.comp αA) gHom
      (MonoidHom.ext fun t ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, gHom, MetacyclicGroup.lift_genA, x]
        have hcomm_at : Commute (SemidirectProduct.inl (αA t) : H) aH :=
          commute_of_rconj_eq_self (inner_rconj_inl_genA hm hn hrn hsr (αA t))
        have hcomm_ut : Commute (SemidirectProduct.inl u : H) (SemidirectProduct.inl (αA t)) :=
          inl_commute_inl _ _
        have hcomm_xt : Commute (aH * SemidirectProduct.inl u) (SemidirectProduct.inl (αA t)) :=
          hcomm_at.symm.mul_left hcomm_ut
        rw [hcomm_xt.eq, mul_inv_cancel_right])
      (MonoidHom.ext fun t ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          gHom, MetacyclicGroup.lift_genB, y]
        have hcomm_wt : Commute (SemidirectProduct.inl w : H) (SemidirectProduct.inl (αA t)) :=
          inl_commute_inl _ _
        have hsd : bH * SemidirectProduct.inl (αA t) * bH⁻¹ =
            SemidirectProduct.inl (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB (αA t)) := by
          simpa [bH] using (SemidirectProduct.inl_aut (φ := effectiveActionF hm hn hrn hsr)
            MetacyclicGroup.genB (αA t)).symm
        rw [mul_assoc bH, hcomm_wt.eq, ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_assoc (bH * _),
          mul_inv_cancel, mul_one, hsd]
        exact congrArg SemidirectProduct.inl (DFunLike.congr_fun hα_comm t).symm)

private lemma innerAutGenBInvEnd_inl {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (t : MetacyclicTensorGroup m n r s) :
    innerAutGenBInvEnd hm hn hrn hsr (SemidirectProduct.inl t) =
      SemidirectProduct.inl ((tensorAutGenB hm hn hrn hsr).symm t) := by
  unfold innerAutGenBInvEnd; exact SemidirectProduct.lift_inl _ _ _ t

private lemma innerAutGenBInvEnd_inr_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    innerAutGenBInvEnd hm hn hrn hsr (SemidirectProduct.inr MetacyclicGroup.genA) =
      SemidirectProduct.inr MetacyclicGroup.genA *
        SemidirectProduct.inl MetacyclicTensorGroup.u := by
  unfold innerAutGenBInvEnd; rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genA]

private lemma innerAutGenBInvEnd_inr_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    innerAutGenBInvEnd hm hn hrn hsr (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inr MetacyclicGroup.genB *
        SemidirectProduct.inl MetacyclicTensorGroup.w := by
  unfold innerAutGenBInvEnd; rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genB]

private def innerAutGenBEnd {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    EffectiveInnerGroup hm hn hrn hsr →* EffectiveInnerGroup hm hn hrn hsr :=
  let H := EffectiveInnerGroup hm hn hrn hsr
  let aH : H := SemidirectProduct.inr MetacyclicGroup.genA
  let bH : H := SemidirectProduct.inr MetacyclicGroup.genB
  let r' := (modInv m r).toNat
  let u : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.u
  let w : MetacyclicTensorGroup m n r s := MetacyclicTensorGroup.w
  let αA : MetacyclicTensorGroup m n r s →* MetacyclicTensorGroup m n r s :=
    (tensorAutGenB hm hn hrn hsr).toMonoidHom
  let x : H := aH * SemidirectProduct.inl (u ^ (-(r' : ℤ)))
  let y : H := bH * SemidirectProduct.inl w⁻¹
  have hrr' : r * r' ≡ 1 [MOD m] := modInvNat_mul_modEq_one hm hn hrn
  have hsr_mod : s * r ≡ s [MOD m] := dvd_mul_sub_one_iff_mul_modEq.mp hsr
  have hsr'_mod : s * r' ≡ s [MOD m] := by
    calc s * r' ≡ (s * r) * r' [MOD m] := hsr_mod.symm.mul_right r'
      _ = s * (r * r') := by ring
      _ ≡ s * 1 [MOD m] := hrr'.mul_left s
      _ = s := mul_one s
  have hcomm_a_ur : Commute aH (SemidirectProduct.inl (u ^ (-(r' : ℤ))) : H) :=
    (commute_of_rconj_eq_self (inner_rconj_inl_genA hm hn hrn hsr (u ^ (-(r' : ℤ))))).symm
  have hcomm_b_w : Commute bH (SemidirectProduct.inl w⁻¹ : H) := by
    rw [map_inv]; exact (inner_comm_inl_vwz hm hn hrn hsr bH).2.1.symm.inv_right
  have hcomm_a_w : Commute aH (SemidirectProduct.inl w : H) :=
    (inner_comm_inl_vwz hm hn hrn hsr aH).2.1.symm
  have hcomm_ur_w : Commute (SemidirectProduct.inl (u ^ (-(r' : ℤ))) : H)
      (SemidirectProduct.inl w : H) := inl_commute_inl _ _
  have hx_pow_m : x ^ m = 1 := by
    rw [hcomm_a_ur.mul_pow, ← map_pow, MetacyclicGroup.genA_pow_m, map_one, one_mul,
      ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm (-(r' : ℤ)), zpow_mul, zpow_natCast,
      MetacyclicTensorGroup.u_pow_m, one_zpow, map_one]
  have hy_pow_n : y ^ n = x ^ s := by
    rw [hcomm_b_w.mul_pow, hcomm_a_ur.mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
      MetacyclicGroup.genB_pow_n]
    congr 1; congr 1
    rw [inv_pow, ← MetacyclicTensorGroup.u_pow_s_eq_w_pow_n, zpow_neg, zpow_natCast, inv_pow,
      ← pow_mul, mul_comm r' s]
    exact congrArg (·⁻¹) (pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hsr'_mod).symm
  have hconj_xy : y⁻¹ * x * y = x ^ r := by
    have hbur : bH⁻¹ * SemidirectProduct.inl (u ^ (-(r' : ℤ))) * bH =
        SemidirectProduct.inl ((u ^ (-(r' : ℤ))) ^ r) := by
      have h1 : rconj (SemidirectProduct.inl u : H) bH = SemidirectProduct.inl (u ^ r) :=
        inner_rconj_inl_u_genB hm hn hrn hsr
      have h2 := rconj_zpow_left (SemidirectProduct.inl u : H) bH (-(r' : ℤ))
      rw [h1, ← map_zpow, ← map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ),
        zpow_mul, zpow_natCast] at h2
      exact h2
    have hb1 : bH⁻¹ * aH * bH = SemidirectProduct.inr (MetacyclicGroup.genA ^ r) := by
      rw [← map_inv, ← map_mul, ← map_mul, MetacyclicGroup.conj_genA_genB]
    calc y⁻¹ * x * y
        = SemidirectProduct.inl w *
            ((bH⁻¹ * aH * bH) * (bH⁻¹ * SemidirectProduct.inl (u ^ (-(r' : ℤ))) * bH)) *
            (SemidirectProduct.inl w)⁻¹ := by simp only [y, x, map_inv]; group
      _ = SemidirectProduct.inl w *
            (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) *
              SemidirectProduct.inl ((u ^ (-(r' : ℤ))) ^ r)) *
            (SemidirectProduct.inl w)⁻¹ := by rw [hb1, hbur]
      _ = SemidirectProduct.inr (MetacyclicGroup.genA ^ r) *
            SemidirectProduct.inl ((u ^ (-(r' : ℤ))) ^ r) := by
          have hcw : Commute (SemidirectProduct.inl w : H)
              (SemidirectProduct.inr (MetacyclicGroup.genA ^ r) *
                SemidirectProduct.inl ((u ^ (-(r' : ℤ))) ^ r)) := by
            rw [map_pow, map_pow]
            exact (hcomm_a_w.symm.pow_right r).mul_right (hcomm_ur_w.symm.pow_right r)
          rw [hcw.eq, mul_assoc, mul_inv_cancel, mul_one]
      _ = x ^ r := by rw [hcomm_a_ur.mul_pow, map_pow, map_pow]
  let gHom : MetacyclicGroup m n r s →* H := MetacyclicGroup.lift x y hx_pow_m hy_pow_n hconj_xy
  SemidirectProduct.lift (SemidirectProduct.inl.comp αA) gHom <|
    semidirect_conj_of_generators hm hn hrn hsr (SemidirectProduct.inl.comp αA) gHom
      (MonoidHom.ext fun t ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, effectiveActionF_genA,
          MulAut.one_apply, MulAut.conj_apply, gHom, MetacyclicGroup.lift_genA, x]
        have hcomm_at : Commute (SemidirectProduct.inl (αA t) : H) aH :=
          commute_of_rconj_eq_self (inner_rconj_inl_genA hm hn hrn hsr (αA t))
        have hcomm_ut : Commute (SemidirectProduct.inl (u ^ (-(r' : ℤ))) : H)
            (SemidirectProduct.inl (αA t)) := inl_commute_inl _ _
        have hcomm_xt : Commute (aH * SemidirectProduct.inl (u ^ (-(r' : ℤ))))
            (SemidirectProduct.inl (αA t)) := hcomm_at.symm.mul_left hcomm_ut
        rw [hcomm_xt.eq, mul_inv_cancel_right])
      (MonoidHom.ext fun t ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          gHom, MetacyclicGroup.lift_genB, y]
        have hcomm_wt : Commute (SemidirectProduct.inl w⁻¹ : H) (SemidirectProduct.inl (αA t)) :=
          inl_commute_inl _ _
        have hsd : bH * SemidirectProduct.inl (αA t) * bH⁻¹ =
            SemidirectProduct.inl (effectiveActionF hm hn hrn hsr MetacyclicGroup.genB (αA t)) := by
          simpa [bH] using (SemidirectProduct.inl_aut (φ := effectiveActionF hm hn hrn hsr)
            MetacyclicGroup.genB (αA t)).symm
        rw [mul_assoc bH, hcomm_wt.eq, ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_assoc (bH * _),
          mul_inv_cancel, mul_one, hsd, effectiveActionF_genB]
        rfl)

private lemma innerAutGenBEnd_inl {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (t : MetacyclicTensorGroup m n r s) :
    innerAutGenBEnd hm hn hrn hsr (SemidirectProduct.inl t) =
      SemidirectProduct.inl (tensorAutGenB hm hn hrn hsr t) := by
  unfold innerAutGenBEnd; exact SemidirectProduct.lift_inl _ _ _ t

private lemma innerAutGenBEnd_inr_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    innerAutGenBEnd hm hn hrn hsr (SemidirectProduct.inr MetacyclicGroup.genA) =
      SemidirectProduct.inr MetacyclicGroup.genA *
        SemidirectProduct.inl (MetacyclicTensorGroup.u ^ (-((modInv m r).toNat : ℤ))) := by
  unfold innerAutGenBEnd; rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genA]

private lemma innerAutGenBEnd_inr_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    innerAutGenBEnd hm hn hrn hsr (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inr MetacyclicGroup.genB *
        SemidirectProduct.inl MetacyclicTensorGroup.w⁻¹ := by
  unfold innerAutGenBEnd; rw [SemidirectProduct.lift_inr, MetacyclicGroup.lift_genB]

private def innerAutGenB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MulAut (EffectiveInnerGroup hm hn hrn hsr) :=
  let φ := innerAutGenBEnd hm hn hrn hsr
  let φinv := innerAutGenBInvEnd hm hn hrn hsr
  have hrr' : r * (modInv m r).toNat ≡ 1 [MOD m] := modInvNat_mul_modEq_one hm hn hrn
  have hcomp1 : φinv.comp φ = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · exact MonoidHom.ext fun t ↦ by simp [φ, φinv, innerAutGenBEnd_inl, innerAutGenBInvEnd_inl]
    · refine MetacyclicGroup.hom_ext ?_ ?_
      · change φinv (φ (SemidirectProduct.inr MetacyclicGroup.genA)) =
          SemidirectProduct.inr MetacyclicGroup.genA
        rw [innerAutGenBEnd_inr_genA, map_mul, innerAutGenBInvEnd_inr_genA, innerAutGenBInvEnd_inl,
          map_zpow, tensorAutGenB_symm_u, mul_assoc, ← map_mul]
        have hu1 : MetacyclicTensorGroup.u *
            (MetacyclicTensorGroup.u ^ r) ^ (-((modInv m r).toNat : ℤ)) =
            (1 : MetacyclicTensorGroup m n r s) := by
          rw [zpow_neg, mul_inv_eq_one, zpow_natCast, ← pow_mul]
          simpa using (pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hrr').symm
        rw [hu1, map_one, mul_one]
      · change φinv (φ (SemidirectProduct.inr MetacyclicGroup.genB)) =
          SemidirectProduct.inr MetacyclicGroup.genB
        rw [innerAutGenBEnd_inr_genB, map_mul, innerAutGenBInvEnd_inr_genB,
          innerAutGenBInvEnd_inl, map_inv, tensorAutGenB_symm_w, mul_assoc, ← map_mul,
          mul_inv_cancel, map_one, mul_one]
  have hcomp2 : φ.comp φinv = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · exact MonoidHom.ext fun t ↦ by simp [φ, φinv, innerAutGenBEnd_inl, innerAutGenBInvEnd_inl]
    · refine MetacyclicGroup.hom_ext ?_ ?_
      · change φ (φinv (SemidirectProduct.inr MetacyclicGroup.genA)) =
          SemidirectProduct.inr MetacyclicGroup.genA
        rw [innerAutGenBInvEnd_inr_genA, map_mul, innerAutGenBEnd_inr_genA, innerAutGenBEnd_inl,
          tensorAutGenB_u, mul_assoc, ← map_mul, zpow_neg, zpow_natCast, inv_mul_cancel, map_one,
          mul_one]
      · change φ (φinv (SemidirectProduct.inr MetacyclicGroup.genB)) =
          SemidirectProduct.inr MetacyclicGroup.genB
        rw [innerAutGenBInvEnd_inr_genB, map_mul, innerAutGenBEnd_inr_genB, innerAutGenBEnd_inl,
          tensorAutGenB_w, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  { toFun := φ
    invFun := φinv
    map_mul' := map_mul φ
    left_inv := DFunLike.congr_fun hcomp1
    right_inv := DFunLike.congr_fun hcomp2 }

private lemma innerAutGenB_symm_pow_inl {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (k : ℕ) (t : MetacyclicTensorGroup m n r s) :
    ((innerAutGenB hm hn hrn hsr)⁻¹ ^ k) (SemidirectProduct.inl t) =
      SemidirectProduct.inl (((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, pow_succ', MulAut.mul_apply]
    exact innerAutGenBInvEnd_inl hm hn hrn hsr _

private lemma innerAutGenB_symm_pow_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (k : ℕ) :
    ((innerAutGenB hm hn hrn hsr)⁻¹ ^ k) (SemidirectProduct.inr MetacyclicGroup.genA) =
      SemidirectProduct.inr MetacyclicGroup.genA *
        SemidirectProduct.inl (MetacyclicTensorGroup.u ^ emFunc m r k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul]
    have h1 : (innerAutGenB hm hn hrn hsr)⁻¹ (SemidirectProduct.inr MetacyclicGroup.genA) =
        SemidirectProduct.inr MetacyclicGroup.genA *
          SemidirectProduct.inl MetacyclicTensorGroup.u :=
      innerAutGenBInvEnd_inr_genA hm hn hrn hsr
    have h2 : (innerAutGenB hm hn hrn hsr)⁻¹
        (SemidirectProduct.inl (MetacyclicTensorGroup.u ^ emFunc m r k)) =
        SemidirectProduct.inl ((MetacyclicTensorGroup.u ^ r) ^ emFunc m r k) := by
      change innerAutGenBInvEnd hm hn hrn hsr _ = _
      rw [innerAutGenBInvEnd_inl, map_zpow, tensorAutGenB_symm_u]
    rw [h1, h2, mul_assoc, ← map_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add, emFunc_natCast_succ_eq]
    congr 1; ring

private lemma innerAutGenB_symm_pow_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) (k : ℕ) :
    ((innerAutGenB hm hn hrn hsr)⁻¹ ^ k) (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inr MetacyclicGroup.genB *
        SemidirectProduct.inl (MetacyclicTensorGroup.w ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul]
    have h1 : (innerAutGenB hm hn hrn hsr)⁻¹ (SemidirectProduct.inr MetacyclicGroup.genB) =
        SemidirectProduct.inr MetacyclicGroup.genB *
          SemidirectProduct.inl MetacyclicTensorGroup.w :=
      innerAutGenBInvEnd_inr_genB hm hn hrn hsr
    have h2 : (innerAutGenB hm hn hrn hsr)⁻¹
        (SemidirectProduct.inl (MetacyclicTensorGroup.w ^ k)) =
        SemidirectProduct.inl (MetacyclicTensorGroup.w ^ k) := by
      change innerAutGenBInvEnd hm hn hrn hsr _ = _
      rw [innerAutGenBInvEnd_inl, map_pow, tensorAutGenB_symm_w]
    rw [h1, h2, mul_assoc, ← map_mul, ← pow_succ']

/-- The outer left action $\varepsilon : G \to_* \mathrm{MulAut}(H)$ on
`EffectiveInnerGroup hm hn hrn hsr`, whose inverse action realizes the right conjugation action of
$a^\varphi$ and $b^\varphi$ on $H = A \rtimes_f G$. -/
def effectiveActionEps {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicGroup m n r s →* MulAut (EffectiveInnerGroup hm hn hrn hsr) :=
  let α := innerAutGenA hm hn hrn hsr
  let β := innerAutGenB hm hn hrn hsr
  MetacyclicGroup.lift α β
    (by
      apply inv_injective; rw [inv_one, ← inv_pow]
      apply MulEquiv.toMonoidHom_injective
      rw [innerAutGenA_symm_pow]
      apply SemidirectProduct.hom_ext
      · exact MonoidHom.ext fun t ↦ by simp [innerAutGenAEnd_inl]
      · refine MetacyclicGroup.hom_ext ?_ ?_
        · change innerAutGenAEnd hm hn hrn hsr m (SemidirectProduct.inr MetacyclicGroup.genA) = _
          simp [innerAutGenAEnd_inr_genA, MetacyclicTensorGroup.v_pow_m]
        · change innerAutGenAEnd hm hn hrn hsr m (SemidirectProduct.inr MetacyclicGroup.genB) = _
          simp [innerAutGenAEnd_inr_genB, MetacyclicTensorGroup.u_pow_m,
            MetacyclicTensorGroup.z_pow_m])
    (by
      apply inv_injective; rw [← inv_pow, ← inv_pow]
      apply MulEquiv.toMonoidHom_injective
      rw [innerAutGenA_symm_pow]
      apply SemidirectProduct.hom_ext
      · refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
        · change ((β⁻¹ ^ n) (SemidirectProduct.inl MetacyclicTensorGroup.u)) =
            innerAutGenAEnd hm hn hrn hsr s (SemidirectProduct.inl MetacyclicTensorGroup.u)
          rw [innerAutGenB_symm_pow_inl, innerAutGenAEnd_inl, tensorAutGenB_pow_symm_u]
          congr 1; simpa using pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hrn
        · change ((β⁻¹ ^ n) (SemidirectProduct.inl MetacyclicTensorGroup.v)) =
            innerAutGenAEnd hm hn hrn hsr s (SemidirectProduct.inl MetacyclicTensorGroup.v)
          rw [innerAutGenB_symm_pow_inl, innerAutGenAEnd_inl]
          congr 1
          have hfix : ∀ k : ℕ, ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.v =
              MetacyclicTensorGroup.v := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact tensorAutGenB_symm_v ..
          exact hfix n
        · change ((β⁻¹ ^ n) (SemidirectProduct.inl MetacyclicTensorGroup.w)) =
            innerAutGenAEnd hm hn hrn hsr s (SemidirectProduct.inl MetacyclicTensorGroup.w)
          rw [innerAutGenB_symm_pow_inl, innerAutGenAEnd_inl]
          congr 1
          have hfix : ∀ k : ℕ, ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.w =
              MetacyclicTensorGroup.w := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact tensorAutGenB_symm_w ..
          exact hfix n
        · change ((β⁻¹ ^ n) (SemidirectProduct.inl MetacyclicTensorGroup.z)) =
            innerAutGenAEnd hm hn hrn hsr s (SemidirectProduct.inl MetacyclicTensorGroup.z)
          rw [innerAutGenB_symm_pow_inl, innerAutGenAEnd_inl]
          congr 1
          have hfix : ∀ k : ℕ, ((tensorAutGenB hm hn hrn hsr)⁻¹ ^ k) MetacyclicTensorGroup.z =
              MetacyclicTensorGroup.z := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact tensorAutGenB_symm_z ..
          exact hfix n
      · refine MetacyclicGroup.hom_ext ?_ ?_
        · change (β⁻¹ ^ n) (SemidirectProduct.inr MetacyclicGroup.genA) =
            innerAutGenAEnd hm hn hrn hsr s (SemidirectProduct.inr MetacyclicGroup.genA)
          rw [innerAutGenB_symm_pow_genA, innerAutGenAEnd_inr_genA, zpow_natCast,
            MetacyclicTensorGroup.u_zpow_emFunc_eq_v_pow_s]
        · change (β⁻¹ ^ n) (SemidirectProduct.inr MetacyclicGroup.genB) =
            innerAutGenAEnd hm hn hrn hsr s (SemidirectProduct.inr MetacyclicGroup.genB)
          rw [innerAutGenB_symm_pow_genB, innerAutGenAEnd_inr_genB]
          congr 2
          rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← mul_pow,
            MetacyclicTensorGroup.u_inv_mul_z_pow_s_eq_w_pow_n])
    (by
      apply inv_injective; rw [mul_inv_rev, mul_inv_rev, inv_inv, ← inv_pow]
      apply MulEquiv.toMonoidHom_injective; rw [innerAutGenA_symm_pow]
      apply SemidirectProduct.hom_ext
      · exact MonoidHom.ext fun t ↦ by
          change innerAutGenBInvEnd hm hn hrn hsr
            (innerAutGenAEnd hm hn hrn hsr 1
              (innerAutGenBEnd hm hn hrn hsr (SemidirectProduct.inl t))) =
            innerAutGenAEnd hm hn hrn hsr r (SemidirectProduct.inl t)
          rw [innerAutGenBEnd_inl, innerAutGenAEnd_inl, innerAutGenBInvEnd_inl,
            innerAutGenAEnd_inl, MulEquiv.symm_apply_apply]
      · refine MetacyclicGroup.hom_ext ?_ ?_
        · change innerAutGenBInvEnd hm hn hrn hsr
            (innerAutGenAEnd hm hn hrn hsr 1
              (innerAutGenBEnd hm hn hrn hsr (SemidirectProduct.inr MetacyclicGroup.genA))) =
            innerAutGenAEnd hm hn hrn hsr r (SemidirectProduct.inr MetacyclicGroup.genA)
          rw [innerAutGenBEnd_inr_genA, map_mul, innerAutGenAEnd_inr_genA, innerAutGenAEnd_inl,
            map_mul, map_mul, innerAutGenBInvEnd_inr_genA, innerAutGenBInvEnd_inl,
            innerAutGenBInvEnd_inl, zpow_one, tensorAutGenB_symm_v, map_zpow,
            tensorAutGenB_symm_u, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
            innerAutGenAEnd_inr_genA, zpow_natCast, tensor_v_pow_r_eq_v]
          congr 2
          have hrr' : r * (modInv m r).toNat ≡ 1 [MOD m] := modInvNat_mul_modEq_one hm hn hrn
          have hu1 : MetacyclicTensorGroup.u *
              (MetacyclicTensorGroup.u ^ r) ^ (-((modInv m r).toNat : ℤ)) =
              (1 : MetacyclicTensorGroup m n r s) := by
            rw [zpow_neg, mul_inv_eq_one, zpow_natCast, ← pow_mul]
            simpa using (pow_eq_of_modEq_order_dvd MetacyclicTensorGroup.u_pow_m hrr').symm
          calc MetacyclicTensorGroup.u *
                (MetacyclicTensorGroup.v *
                  (MetacyclicTensorGroup.u ^ r) ^ (-((modInv m r).toNat : ℤ)))
              = MetacyclicTensorGroup.v *
                  (MetacyclicTensorGroup.u *
                    (MetacyclicTensorGroup.u ^ r) ^ (-((modInv m r).toNat : ℤ))) := by ac_rfl
            _ = MetacyclicTensorGroup.v := by rw [hu1, mul_one]
        · change innerAutGenBInvEnd hm hn hrn hsr
            (innerAutGenAEnd hm hn hrn hsr 1
              (innerAutGenBEnd hm hn hrn hsr (SemidirectProduct.inr MetacyclicGroup.genB))) =
            innerAutGenAEnd hm hn hrn hsr r (SemidirectProduct.inr MetacyclicGroup.genB)
          rw [innerAutGenBEnd_inr_genB, map_mul, innerAutGenAEnd_inr_genB, innerAutGenAEnd_inl,
            map_mul, map_mul, innerAutGenBInvEnd_inr_genB, innerAutGenBInvEnd_inl,
            innerAutGenBInvEnd_inl, map_mul, map_zpow, map_zpow, map_inv, tensorAutGenB_symm_u,
            tensorAutGenB_symm_z, tensorAutGenB_symm_w, mul_assoc, mul_assoc, ← map_mul,
            ← map_mul, innerAutGenAEnd_inr_genB, zpow_natCast, tensor_z_pow_r_eq_z]
          congr 2
          rw [zpow_neg_one, zpow_one, zpow_neg, zpow_natCast]
          calc MetacyclicTensorGroup.w *
                ((MetacyclicTensorGroup.u ^ r)⁻¹ * MetacyclicTensorGroup.z *
                  MetacyclicTensorGroup.w⁻¹)
              = (MetacyclicTensorGroup.w * MetacyclicTensorGroup.w⁻¹) *
                  ((MetacyclicTensorGroup.u ^ r)⁻¹ * MetacyclicTensorGroup.z) := by ac_rfl
            _ = (MetacyclicTensorGroup.u ^ r)⁻¹ * MetacyclicTensorGroup.z := by
                rw [mul_inv_cancel, one_mul])

private lemma effectiveActionEps_genA {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA = innerAutGenA hm hn hrn hsr :=
  MetacyclicGroup.lift_genA _ _ _ _ _

private lemma effectiveActionEps_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB = innerAutGenB hm hn hrn hsr :=
  MetacyclicGroup.lift_genB _ _ _ _ _

/-- The effective iterated semidirect product
$K = H \rtimes_\varepsilon G = (A \rtimes_f G) \rtimes_\varepsilon G$ realizing $\nu(G)$ for
$G = g(a, b; m, n, r, s)$. -/
abbrev EffectiveNuGroup {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) : Type :=
  EffectiveInnerGroup hm hn hrn hsr ⋊[effectiveActionEps hm hn hrn hsr] MetacyclicGroup m n r s

/-! ### 4. Generator action and commutator API in $K = \mathrm{EffectiveNuGroup}$ -/

/-- The outer action `effectiveActionEps` restricts on the normal subgroup $A$ to
`effectiveActionF`. -/
theorem effectiveActionEps_inl {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (g : MetacyclicGroup m n r s) (t : MetacyclicTensorGroup m n r s) :
    effectiveActionEps hm hn hrn hsr g (SemidirectProduct.inl t) =
      SemidirectProduct.inl (effectiveActionF hm hn hrn hsr g t) := by
  let S : Subgroup (MetacyclicGroup m n r s) :=
    { carrier := {g | ∀ t, effectiveActionEps hm hn hrn hsr g (SemidirectProduct.inl t) =
        SemidirectProduct.inl (effectiveActionF hm hn hrn hsr g t)}
      one_mem' := fun t ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ t ↦ by
        rw [map_mul, MulAut.mul_apply, h₂ t, h₁, map_mul, MulAut.mul_apply]
      inv_mem' := fun {g₁} h₁ t ↦ by
        have h : effectiveActionEps hm hn hrn hsr g₁
            (SemidirectProduct.inl ((effectiveActionF hm hn hrn hsr g₁).symm t)) =
            SemidirectProduct.inl t := by
          simpa using h₁ ((effectiveActionF hm hn hrn hsr g₁).symm t)
        rw [map_inv, MulAut.inv_apply, map_inv, MulAut.inv_apply]
        exact (effectiveActionEps hm hn hrn hsr g₁).symm_apply_eq.mpr h.symm }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
    rintro g₀ (rfl | rfl)
    · intro t
      rw [effectiveActionEps_genA, effectiveActionF_genA, MulAut.one_apply]
      exact innerAutGenAEnd_inl hm hn hrn hsr (-1) t
    · intro t
      rw [effectiveActionEps_genB, effectiveActionF_genB]
      exact innerAutGenBEnd_inl hm hn hrn hsr t
  have hmem : g ∈ S := htop ▸ Subgroup.mem_top g
  exact hmem t

/-- Action of `effectiveActionEps` inverse on generators `inr genA` and `inr genB` of $H$. -/
theorem effectiveActionEps_symm_gens {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA).symm
        (SemidirectProduct.inr MetacyclicGroup.genA) =
      SemidirectProduct.inr MetacyclicGroup.genA *
        SemidirectProduct.inl MetacyclicTensorGroup.v ∧
    (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genA).symm
        (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inr MetacyclicGroup.genB *
        SemidirectProduct.inl (MetacyclicTensorGroup.u⁻¹ * MetacyclicTensorGroup.z) ∧
    (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB).symm
        (SemidirectProduct.inr MetacyclicGroup.genA) =
      SemidirectProduct.inr MetacyclicGroup.genA *
        SemidirectProduct.inl MetacyclicTensorGroup.u ∧
    (effectiveActionEps hm hn hrn hsr MetacyclicGroup.genB).symm
        (SemidirectProduct.inr MetacyclicGroup.genB) =
      SemidirectProduct.inr MetacyclicGroup.genB *
        SemidirectProduct.inl MetacyclicTensorGroup.w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [effectiveActionEps_genA]
    change innerAutGenAEnd hm hn hrn hsr 1 (SemidirectProduct.inr MetacyclicGroup.genA) = _
    rw [innerAutGenAEnd_inr_genA, zpow_one]
  · rw [effectiveActionEps_genA]
    change innerAutGenAEnd hm hn hrn hsr 1 (SemidirectProduct.inr MetacyclicGroup.genB) = _
    rw [innerAutGenAEnd_inr_genB, zpow_neg_one, zpow_one]
  · rw [effectiveActionEps_genB]; exact innerAutGenBInvEnd_inr_genA hm hn hrn hsr
  · rw [effectiveActionEps_genB]; exact innerAutGenBInvEnd_inr_genB hm hn hrn hsr

/-- Both copies $G$ and $G^\varphi$ in $K = (A \rtimes_f G) \rtimes_\varepsilon G$ act by the same
right conjugation $f(g^{-1})$ on $A$. -/
theorem effectiveNu_rconj_inl_inl_eq {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (t : MetacyclicTensorGroup m n r s) (g : MetacyclicGroup m n r s) :
    rconj (SemidirectProduct.inl (SemidirectProduct.inl t) : EffectiveNuGroup hm hn hrn hsr)
      (SemidirectProduct.inl (SemidirectProduct.inr g)) =
      SemidirectProduct.inl (SemidirectProduct.inl (effectiveActionF hm hn hrn hsr g⁻¹ t)) ∧
    rconj (SemidirectProduct.inl (SemidirectProduct.inl t) : EffectiveNuGroup hm hn hrn hsr)
      (SemidirectProduct.inr g) =
      SemidirectProduct.inl (SemidirectProduct.inl (effectiveActionF hm hn hrn hsr g⁻¹ t)) := by
  constructor
  · apply SemidirectProduct.ext
    · apply SemidirectProduct.ext <;> simp [rconj_def]
    · simp [rconj_def]
  · apply SemidirectProduct.ext
    · simp only [rconj_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
        map_one, map_inv, inv_one, one_mul, mul_one, MulAut.inv_apply]
      have h := effectiveActionEps_inl hm hn hrn hsr g⁻¹ t
      simpa only [map_inv, MulAut.inv_apply] using h
    · simp [rconj_def]

private lemma effectiveActionEps_right {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (g : MetacyclicGroup m n r s) (h : EffectiveInnerGroup hm hn hrn hsr) :
    (effectiveActionEps hm hn hrn hsr g h).right = h.right := by
  let S : Subgroup (MetacyclicGroup m n r s) :=
    { carrier := {g | ∀ h : EffectiveInnerGroup hm hn hrn hsr,
        (effectiveActionEps hm hn hrn hsr g h).right = h.right}
      one_mem' := fun _ ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ h ↦ by
        rw [map_mul, MulAut.mul_apply, h₁, h₂]
      inv_mem' := fun {g₁} h₁ h ↦ by
        have e := h₁ (effectiveActionEps hm hn hrn hsr g₁⁻¹ h)
        simp only [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply] at e ⊢
        exact e.symm }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← MetacyclicGroup.closure_genA_genB, Subgroup.closure_le]
    rintro g₀ (rfl | rfl)
    · intro h
      have hhom : SemidirectProduct.rightHom.comp (innerAutGenAEnd hm hn hrn hsr (-1)) =
          SemidirectProduct.rightHom := by
        apply SemidirectProduct.hom_ext
        · exact MonoidHom.ext fun t ↦ by simp [innerAutGenAEnd_inl]
        · refine MetacyclicGroup.hom_ext ?_ ?_
          · change (innerAutGenAEnd hm hn hrn hsr (-1)
              (SemidirectProduct.inr MetacyclicGroup.genA)).right = _
            rw [innerAutGenAEnd_inr_genA, SemidirectProduct.mul_right,
              SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one]
            rfl
          · change (innerAutGenAEnd hm hn hrn hsr (-1)
              (SemidirectProduct.inr MetacyclicGroup.genB)).right = _
            rw [innerAutGenAEnd_inr_genB, SemidirectProduct.mul_right,
              SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one]
            rfl
      rw [effectiveActionEps_genA]
      exact DFunLike.congr_fun hhom h
    · intro h
      have hhom : SemidirectProduct.rightHom.comp (innerAutGenBEnd hm hn hrn hsr) =
          SemidirectProduct.rightHom := by
        apply SemidirectProduct.hom_ext
        · exact MonoidHom.ext fun t ↦ by simp [innerAutGenBEnd_inl]
        · refine MetacyclicGroup.hom_ext ?_ ?_
          · change (innerAutGenBEnd hm hn hrn hsr
              (SemidirectProduct.inr MetacyclicGroup.genA)).right = _
            rw [innerAutGenBEnd_inr_genA, SemidirectProduct.mul_right,
              SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one]
            rfl
          · change (innerAutGenBEnd hm hn hrn hsr
              (SemidirectProduct.inr MetacyclicGroup.genB)).right = _
            rw [innerAutGenBEnd_inr_genB, SemidirectProduct.mul_right,
              SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one]
            rfl
      rw [effectiveActionEps_genB]
      exact DFunLike.congr_fun hhom h
  have hmem : g ∈ S := htop ▸ Subgroup.mem_top g
  exact hmem h

/-- Every mixed commutator $[x, y^\varphi]$ in $K = (A \rtimes_f G) \rtimes_\varepsilon G$ lies in
the normal subgroup $A$. -/
theorem effectiveNu_rcomm_mem_tensor {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1))
    (x y : MetacyclicGroup m n r s) :
    ∃ t : MetacyclicTensorGroup m n r s,
      rcomm (SemidirectProduct.inl (SemidirectProduct.inr x) : EffectiveNuGroup hm hn hrn hsr)
        (SemidirectProduct.inr y) = SemidirectProduct.inl (SemidirectProduct.inl t) := by
  let w := rcomm (SemidirectProduct.inl (SemidirectProduct.inr x) : EffectiveNuGroup hm hn hrn hsr)
    (SemidirectProduct.inr y)
  refine ⟨w.left.left, ?_⟩
  have hr : w.right = 1 := by simp [w, rcomm_def]
  have hlr : w.left.right = 1 := by
    simp only [w, rcomm_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, MulAut.one_apply, map_inv, inv_one, one_mul, mul_one, MulAut.inv_apply]
    have he := effectiveActionEps_right hm hn hrn hsr y⁻¹ (SemidirectProduct.inr x)
    simp only [map_inv, MulAut.inv_apply, SemidirectProduct.right_inr] at he
    rw [he, inv_mul_cancel]
  exact SemidirectProduct.ext (SemidirectProduct.ext rfl hlr) hr

/-- Evaluation of the four generator mixed commutators in
$K = (A \rtimes_f G) \rtimes_\varepsilon G$:
$[a, b^\varphi] = u$, $[a, a^\varphi] = v$, $[b, b^\varphi] = w$, and
$[b, a^\varphi] = u^{-1} z$. -/
theorem effectiveNu_rcomm_genA_genB {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    let K := EffectiveNuGroup hm hn hrn hsr
    let a : MetacyclicGroup m n r s := MetacyclicGroup.genA
    let b : MetacyclicGroup m n r s := MetacyclicGroup.genB
    rcomm (SemidirectProduct.inl (SemidirectProduct.inr a) : K) (SemidirectProduct.inr b) =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.u) ∧
    rcomm (SemidirectProduct.inl (SemidirectProduct.inr a) : K) (SemidirectProduct.inr a) =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.v) ∧
    rcomm (SemidirectProduct.inl (SemidirectProduct.inr b) : K) (SemidirectProduct.inr b) =
      SemidirectProduct.inl (SemidirectProduct.inl MetacyclicTensorGroup.w) ∧
    rcomm (SemidirectProduct.inl (SemidirectProduct.inr b) : K) (SemidirectProduct.inr a) =
      SemidirectProduct.inl (SemidirectProduct.inl
        (MetacyclicTensorGroup.u⁻¹ * MetacyclicTensorGroup.z)) := by
  let K := EffectiveNuGroup hm hn hrn hsr
  have hstep : ∀ (x y : MetacyclicGroup m n r s),
      rcomm (SemidirectProduct.inl (SemidirectProduct.inr x) : K) (SemidirectProduct.inr y) =
        SemidirectProduct.inl
          ((SemidirectProduct.inr x)⁻¹ *
            (effectiveActionEps hm hn hrn hsr y).symm (SemidirectProduct.inr x)) := by
    intro x y
    apply SemidirectProduct.ext
    · simp only [rcomm_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
        map_one, map_inv, inv_one, one_mul, mul_one, MulAut.inv_apply]
      rfl
    · simp [rcomm_def]
  have hsymm := effectiveActionEps_symm_gens hm hn hrn hsr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep, hsymm.2.2.1, inv_mul_cancel_left]
  · rw [hstep, hsymm.1, inv_mul_cancel_left]
  · rw [hstep, hsymm.2.2.2, inv_mul_cancel_left]
  · rw [hstep, hsymm.2.1, inv_mul_cancel_left]

end Papers.arxiv_2510_16178
