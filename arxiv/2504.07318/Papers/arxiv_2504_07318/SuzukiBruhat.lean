module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Cryptographic Strengthening of MST3 cryptosystem via Automorphism Group of Suzuki Function
   Fields", arXiv:2504.07318, https://arxiv.org/abs/2504.07318. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07318.SuzukiInvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bruhat Decomposition and Order of $\langle A(P_\infty), \psi \rangle \le \mathrm{Aut}_K(S)$

This module establishes the explicit Bruhat relations for the decomposition subgroup
$A(P_\infty)$ and the involution $\psi$ inside $\mathrm{Aut}_K(S)$ and proves the exact order
$|\langle A(P_\infty), \psi \rangle| = (q^2 + 1) q^2 (q - 1)$ (`paper.md:32, 50`).

## Main definitions

* `suzukiAutSubgroup`: the subgroup $\langle A(P_\infty), \psi \rangle \le \mathrm{Aut}_K(S)$.

## Main results

* `natCard_suzukiAutSubgroup`: proves
  $|\langle A(P_\infty), \psi \rangle| = (q^2 + 1) q^2 (q - 1)$.
-/

public section

namespace Papers.arxiv_2504_07318

section SuzukiBruhat

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {s : ℕ}

omit [CharP K 2] in
private lemma pow_two_mul_q0_add_one_pow_two_mul_q0 (hcard : Fintype.card K = suzukiQ s) (x : K) :
    (x ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s) = x ^ (2 * suzukiQ0 s + 2) := by
  rw [← pow_mul]
  have he : (2 * suzukiQ0 s + 1) * (2 * suzukiQ0 s) = 2 * suzukiQ s + 2 * suzukiQ0 s := by
    rw [suzukiQ_eq_two_mul_sq]; ring
  rw [he, pow_add, mul_comm 2 (suzukiQ s), pow_mul, pow_suzukiQ_eq_self hcard,
    ← pow_add, add_comm 2 (2 * suzukiQ0 s)]

/-- Nonvanishing of the Suzuki norm form $h_0(b, c) = b c + b^{2 q_0 + 2} + c^{2 q_0}$ on
$\mathbb{F}_q^2 \setminus \{(0, 0)\}$. -/
private lemma suzukiH0_ne_zero (hcard : Fintype.card K = suzukiQ s)
    {b c : K} (hbc : b ≠ 0 ∨ c ≠ 0) :
    b * c + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s) ≠ 0 := by
  intro h0
  by_cases hb : b = 0
  · subst hb
    have hc : c ≠ 0 := hbc.resolve_left (by simp)
    have hpos1 : 2 * suzukiQ0 s + 2 ≠ 0 := by omega
    simp only [zero_mul, zero_pow hpos1, add_zero, zero_add] at h0
    exact hc (eq_zero_of_pow_eq_zero h0)
  · -- Divide by b^(2q₀+2) and set w = c / b^(2q₀+1): w^(2q₀) + w + 1 = 0, impossible in F_q.
    let w : K := c * (b ^ (2 * suzukiQ0 s + 1))⁻¹
    have hw_eq : w ^ (2 * suzukiQ0 s) = w + 1 := by
      have hb_exp : (b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s) = b ^ (2 * suzukiQ0 s + 2) :=
        pow_two_mul_q0_add_one_pow_two_mul_q0 hcard b
      have hdiv : w ^ (2 * suzukiQ0 s) + w + 1 = 0 := by
        have hnz : b ^ (2 * suzukiQ0 s + 2) ≠ 0 := pow_ne_zero _ hb
        apply mul_right_cancel₀ hnz
        rw [zero_mul]
        dsimp only [w]
        rw [mul_pow, inv_pow, hb_exp]
        have h1 : b ^ (2 * suzukiQ0 s + 2) = b * b ^ (2 * suzukiQ0 s + 1) := by rw [pow_succ']
        have h2 : c * (b ^ (2 * suzukiQ0 s + 1))⁻¹ * b ^ (2 * suzukiQ0 s + 2) = b * c := by
          rw [h1]
          calc
            c * (b ^ (2 * suzukiQ0 s + 1))⁻¹ * (b * b ^ (2 * suzukiQ0 s + 1))
                = b * c * ((b ^ (2 * suzukiQ0 s + 1))⁻¹ * b ^ (2 * suzukiQ0 s + 1)) := by ring
            _ = b * c := by rw [inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]
        calc
          (c ^ (2 * suzukiQ0 s) * (b ^ (2 * suzukiQ0 s + 2))⁻¹ +
              c * (b ^ (2 * suzukiQ0 s + 1))⁻¹ + 1) * b ^ (2 * suzukiQ0 s + 2)
              = c ^ (2 * suzukiQ0 s) * ((b ^ (2 * suzukiQ0 s + 2))⁻¹ * b ^ (2 * suzukiQ0 s + 2)) +
                  c * (b ^ (2 * suzukiQ0 s + 1))⁻¹ * b ^ (2 * suzukiQ0 s + 2) +
                  b ^ (2 * suzukiQ0 s + 2) := by ring
          _ = b * c + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s) := by
                rw [inv_mul_cancel₀ hnz, mul_one, h2]; ring
          _ = 0 := h0
      calc
        w ^ (2 * suzukiQ0 s)
            = w ^ (2 * suzukiQ0 s) + (w + 1 + (w + 1)) := by
                rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (w ^ (2 * suzukiQ0 s) + w + 1) + (w + 1) := by ring
        _ = w + 1 := by rw [hdiv, zero_add]
    -- Iterating φ(x) = x^(2q₀) gives φ^[2*k](w) = w, hence φ^[2*s+1](w) = w + 1.
    -- Yet φ^[2*s+1](w) = w^(q^(s+1)) = w, contradiction!
    let φ : K → K := fun x ↦ x ^ (2 * suzukiQ0 s)
    have hφ2 : φ (φ w) = w := by
      dsimp only [φ]
      rw [hw_eq, add_pow_two_mul_suzukiQ0, one_pow, hw_eq, add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
    have hφ_even : ∀ k : ℕ, φ^[2 * k] w = w := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply]
        change φ^[2 * k] (φ (φ w)) = w
        rw [hφ2, ih]
    have hφ_odd : φ^[2 * s + 1] w = w + 1 := by
      rw [Function.iterate_succ_apply', hφ_even s]
      exact hw_eq
    have hφ_pow : ∀ m : ℕ, φ^[m] w = w ^ ((2 * suzukiQ0 s) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [φ]
        rw [← pow_mul, pow_succ]
    have hpow_id : w ^ ((2 * suzukiQ0 s) ^ (2 * s + 1)) = w := by
      have hexp : (2 * suzukiQ0 s) ^ (2 * s + 1) = (suzukiQ s) ^ (s + 1) := by
        rw [two_mul_suzukiQ0_eq_pow, suzukiQ_eq_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [hexp]
      have hq_iter : ∀ k : ℕ, w ^ ((suzukiQ s) ^ k) = w := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_mul, ih, pow_suzukiQ_eq_self hcard]
      exact hq_iter (s + 1)
    have hw_eq_add : w = w + 1 :=
      hpow_id.symm.trans ((hφ_pow (2 * s + 1)).symm.trans hφ_odd)
    have h01 : (0 : K) = 1 := by
      have h1 : w + w = w + 1 + w := congrArg (· + w) hw_eq_add
      rw [CharTwo.add_self_eq_zero, add_comm (w + 1) w, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add] at h1
      exact h1
    exact zero_ne_one h01

/-- Action of a scaling automorphism $\sigma_{a, 0, 0}$ on $h$. -/
private lemma decompAut_scale_suzukiH (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) (a : Kˣ) :
    decompAut hs hcard ⟨a, 0, 0⟩ (suzukiH K s) =
      algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) * suzukiH K s := by
  have ha_pow : ((a : K) ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s) =
      (a : K) ^ (2 * suzukiQ0 s + 2) :=
    pow_two_mul_q0_add_one_pow_two_mul_q0 hcard (a : K)
  have ha_powS :
      ((algebraMap K (SuzukiFunctionField K s) (a : K)) ^ (2 * suzukiQ0 s + 1)) ^
          (2 * suzukiQ0 s) =
        (algebraMap K (SuzukiFunctionField K s) (a : K)) ^ (2 * suzukiQ0 s + 2) := by
    rw [← map_pow, ← map_pow, ha_pow, map_pow]
  have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
  rw [suzukiH_eq]
  simp only [map_add, map_mul, map_pow, decompAut_suzukiX, decompAut_suzukiY, zero_pow hpos,
    zero_mul, mul_zero, map_zero, add_zero, mul_pow]
  rw [ha_powS]
  ring

/-- Conjugation of scaling elements by $\psi$:
$\psi \sigma_{a, 0, 0} \psi = \sigma_{a^{-1}, 0, 0}$. -/
private lemma suzukiInvolution_conj_scale (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (a : Kˣ) :
    suzukiInvolution hs hcard * decompAut hs hcard ⟨a, 0, 0⟩ * suzukiInvolution hs hcard =
      decompAut hs hcard ⟨a⁻¹, 0, 0⟩ := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hH_scale := decompAut_scale_suzukiH hs hcard a
  have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
  ext z
  have halg := suzukiFunctionField_algHom_ext hs hcard
    (φ₁ := (suzukiInvolution hs hcard * decompAut hs hcard ⟨a, 0, 0⟩ *
      suzukiInvolution hs hcard).toAlgHom)
    (φ₂ := (decompAut hs hcard ⟨a⁻¹, 0, 0⟩).toAlgHom)
    (by
      change suzukiInvolution hs hcard
          (decompAut hs hcard ⟨a, 0, 0⟩ (suzukiInvolution hs hcard (suzukiX K s))) =
        decompAut hs hcard ⟨a⁻¹, 0, 0⟩ (suzukiX K s)
      simp only [suzukiInvolution_suzukiX, map_div₀, decompAut_suzukiY, zero_pow hpos, zero_mul,
        mul_zero, map_zero, add_zero, hH_scale, decompAut_suzukiX, suzukiInvolution_suzukiY,
        suzukiInvolution_suzukiH, AlgEquiv.commutes, map_mul]
      have ha_pow_ne :
          algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K (SuzukiFunctionField K s)).injective
          (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ a.ne_zero))
      have hh_ne : suzukiH K s ≠ 0 := suzukiH_ne_zero hs
      have hdiv :
          algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 1)) /
            algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) =
          algebraMap K (SuzukiFunctionField K s) ((a⁻¹ : Kˣ) : K) := by
        rw [div_eq_iff ha_pow_ne, ← map_mul, Units.val_inv_eq_inv_val]
        congr 1
        rw [pow_succ' (a : K) (2 * suzukiQ0 s + 1), ← mul_assoc, inv_mul_cancel₀ a.ne_zero,
          one_mul]
      calc
        algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 1)) *
            (suzukiX K s / suzukiH K s) /
          (algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) *
            (suzukiH K s)⁻¹)
            = (algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 1)) /
                algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2))) *
              suzukiX K s := by field_simp [ha_pow_ne, hh_ne]
        _ = _ := by rw [hdiv])
    (by
      change suzukiInvolution hs hcard
          (decompAut hs hcard ⟨a, 0, 0⟩ (suzukiInvolution hs hcard (suzukiY K s))) =
        decompAut hs hcard ⟨a⁻¹, 0, 0⟩ (suzukiY K s)
      simp only [suzukiInvolution_suzukiY, map_div₀, decompAut_suzukiX, map_zero, add_zero,
        hH_scale, decompAut_suzukiY, zero_pow hpos, zero_mul, mul_zero, suzukiInvolution_suzukiX,
        suzukiInvolution_suzukiH, AlgEquiv.commutes, map_mul]
      have ha_pow_ne :
          algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K (SuzukiFunctionField K s)).injective
          (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ a.ne_zero))
      have hh_ne : suzukiH K s ≠ 0 := suzukiH_ne_zero hs
      have hdiv :
          algebraMap K (SuzukiFunctionField K s) (a : K) /
            algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) =
          algebraMap K (SuzukiFunctionField K s) (((a⁻¹ : Kˣ) : K) ^ (2 * suzukiQ0 s + 1)) := by
        rw [div_eq_iff ha_pow_ne, ← map_mul, Units.val_inv_eq_inv_val]
        congr 1
        rw [pow_succ' (a : K) (2 * suzukiQ0 s + 1), ← mul_assoc,
          mul_comm ((a : K)⁻¹ ^ (2 * suzukiQ0 s + 1)) (a : K), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ a.ne_zero, one_pow, mul_one]
      calc
        algebraMap K (SuzukiFunctionField K s) (a : K) * (suzukiY K s / suzukiH K s) /
          (algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2)) *
            (suzukiH K s)⁻¹)
            = (algebraMap K (SuzukiFunctionField K s) (a : K) /
                algebraMap K (SuzukiFunctionField K s) ((a : K) ^ (2 * suzukiQ0 s + 2))) *
              suzukiY K s := by field_simp [ha_pow_ne, hh_ne]
        _ = _ := by rw [hdiv])
  exact congrArg (fun f : SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s ↦ f z) halg

/-- Explicit action of $\sigma_{1, b, c}$ on $h$:
$\sigma_{1, b, c}(h) = h + (c + b^{2 q_0 + 1}) x + b y + h_0(b, c)$. -/
private lemma decompAut_unit_suzukiH (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) (b c : K) :
    let h0 := b * c + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s)
    decompAut hs hcard ⟨1, b, c⟩ (suzukiH K s) =
      suzukiH K s + algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
        suzukiX K s +
      algebraMap K (SuzukiFunctionField K s) b * suzukiY K s +
      algebraMap K (SuzukiFunctionField K s) h0 := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have hadd2q0 : ∀ u v : SuzukiFunctionField K s,
      (u + v) ^ (2 * suzukiQ0 s) = u ^ (2 * suzukiQ0 s) + v ^ (2 * suzukiQ0 s) :=
    add_pow_two_mul_suzukiQ0_charTwo s
  have hadd2 : ∀ u v : SuzukiFunctionField K s, (u + v) ^ 2 = u ^ 2 + v ^ 2 :=
    fun u v ↦ add_pow_char u v 2
  have hb_2q0_2q0 : (b ^ (2 * suzukiQ0 s)) ^ (2 * suzukiQ0 s) = b ^ 2 := by
    rw [← pow_mul]
    have he : 2 * suzukiQ0 s * (2 * suzukiQ0 s) = 2 * suzukiQ s := by
      rw [suzukiQ_eq_two_mul_sq]; ring
    rw [he, mul_comm 2 (suzukiQ s), pow_mul, pow_suzukiQ_eq_self hcard]
  have hdx : decompAut hs hcard ⟨1, b, c⟩ (suzukiX K s) =
      suzukiX K s + algebraMap K (SuzukiFunctionField K s) b := by
    simp [decompAut_suzukiX]
  have hdy : decompAut hs hcard ⟨1, b, c⟩ (suzukiY K s) =
      suzukiY K s +
        algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * suzukiX K s +
        algebraMap K (SuzukiFunctionField K s) c := by
    simp [decompAut_suzukiY]
  rw [suzukiH_eq, map_add, map_add, map_mul, map_pow, map_pow, hdx, hdy]
  rw [pow_add (suzukiX K s + _), hadd2q0, hadd2, hadd2q0, hadd2q0, mul_pow, ← map_pow, ← map_pow,
    ← map_pow, ← map_pow, hb_2q0_2q0]
  have hbp1 : b ^ (2 * suzukiQ0 s + 1) = b ^ (2 * suzukiQ0 s) * b := pow_succ _ _
  have hbp2 : b ^ (2 * suzukiQ0 s + 2) = b ^ (2 * suzukiQ0 s) * b ^ 2 := pow_add _ _ _
  have hxp2 : (suzukiX K s) ^ (2 * suzukiQ0 s + 2) =
      (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ 2 := pow_add _ _ _
  dsimp only
  rw [hbp1, hbp2, hxp2, map_add, map_add, map_add, map_mul, map_mul, map_mul]
  have hc1 :
      algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * (suzukiX K s) ^ 2 +
        algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * (suzukiX K s) ^ 2 = 0 :=
    CharTwo.add_self_eq_zero _
  have hc2 :
      algebraMap K (SuzukiFunctionField K s) (b ^ 2) * (suzukiX K s) ^ (2 * suzukiQ0 s) +
        algebraMap K (SuzukiFunctionField K s) (b ^ 2) * (suzukiX K s) ^ (2 * suzukiQ0 s) = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    (suzukiX K s + algebraMap K (SuzukiFunctionField K s) b) *
          (suzukiY K s +
            algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * suzukiX K s +
            algebraMap K (SuzukiFunctionField K s) c) +
        ((suzukiX K s) ^ (2 * suzukiQ0 s) +
          algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s))) *
          ((suzukiX K s) ^ 2 + algebraMap K (SuzukiFunctionField K s) (b ^ 2)) +
        ((suzukiY K s) ^ (2 * suzukiQ0 s) +
          algebraMap K (SuzukiFunctionField K s) (b ^ 2) * (suzukiX K s) ^ (2 * suzukiQ0 s) +
          algebraMap K (SuzukiFunctionField K s) (c ^ (2 * suzukiQ0 s)))
        = suzukiX K s * suzukiY K s + (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ 2 +
            (suzukiY K s) ^ (2 * suzukiQ0 s) +
            (algebraMap K (SuzukiFunctionField K s) c +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) *
                algebraMap K (SuzukiFunctionField K s) b) * suzukiX K s +
            algebraMap K (SuzukiFunctionField K s) b * suzukiY K s +
            (algebraMap K (SuzukiFunctionField K s) b * algebraMap K (SuzukiFunctionField K s) c +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) *
                algebraMap K (SuzukiFunctionField K s) (b ^ 2) +
              algebraMap K (SuzukiFunctionField K s) (c ^ (2 * suzukiQ0 s))) +
            (algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * (suzukiX K s) ^ 2 +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * (suzukiX K s) ^ 2) +
            (algebraMap K (SuzukiFunctionField K s) (b ^ 2) * (suzukiX K s) ^ (2 * suzukiQ0 s) +
              algebraMap K (SuzukiFunctionField K s) (b ^ 2) * (suzukiX K s) ^ (2 * suzukiQ0 s))
                := by
                ring
    _ = _ := by rw [hc1, hc2, add_zero, add_zero]

/-- Explicit Bruhat relation for $(b, c) \ne (0, 0)$:
$\psi \sigma_{1, b, c} \psi = \sigma_{a_1, b_1, c_1} \psi \sigma_{1, c / h_0, b / h_0}$. -/
private lemma suzukiInvolution_bruhat_unit (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    {b c : K} (hbc : b ≠ 0 ∨ c ≠ 0) :
    ∃ (g₁ : SuzukiDecomp K s) (u₂ : suzukiTwoSubgroup K s),
      suzukiInvolution hs hcard * decompAut hs hcard ⟨1, b, c⟩ * suzukiInvolution hs hcard =
        decompAut hs hcard g₁ * suzukiInvolution hs hcard * decompAut hs hcard u₂.1 := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  let h0 : K := b * c + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s)
  have hh0 : h0 ≠ 0 := suzukiH0_ne_zero hcard hbc
  -- Set a₁ = (h₀^(2q₀ - 2))⁻¹, b₁ = a₁ * (c + b^(2q₀+1)) / h₀, c₁ = c, b₂ = c/h₀, c₂ = b/h₀.
  have hq0_ge : 2 ≤ suzukiQ0 s := suzukiQ0_ge_two hs
  let a1Val : K := (h0 ^ (2 * suzukiQ0 s - 2))⁻¹
  have ha1_ne : a1Val ≠ 0 := inv_ne_zero (pow_ne_zero _ hh0)
  let a1 : Kˣ := Units.mk0 a1Val ha1_ne
  let b1 : K := a1Val * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹
  let g1 : SuzukiDecomp K s := ⟨a1, b1, c⟩
  let u2 : suzukiTwoSubgroup K s :=
    ⟨⟨1, c * h0⁻¹, b * h0⁻¹⟩, (mem_suzukiTwoSubgroup_iff _).mpr rfl⟩
  -- Key field identities for h₀, a₁, b₁ in K.
  have ha1_mul_2q0 : a1Val * h0 ^ (2 * suzukiQ0 s) = h0 ^ 2 := by
    dsimp only [a1Val]
    conv_lhs =>
      rw [show h0 ^ (2 * suzukiQ0 s) = h0 ^ (2 * suzukiQ0 s - 2) * h0 ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hh0), one_mul]
  have ha1_pow_2q01 : a1Val ^ (2 * suzukiQ0 s + 1) = h0 ^ (2 * suzukiQ0 s) := by
    have hmul :
        a1Val ^ (2 * suzukiQ0 s + 1) * (h0 ^ (2 * suzukiQ0 s - 2)) ^ (2 * suzukiQ0 s + 1) = 1 := by
      dsimp only [a1Val]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hh0))]
    have hexp :
        (h0 ^ (2 * suzukiQ0 s - 2)) ^ (2 * suzukiQ0 s + 1) =
          h0 ^ (2 * suzukiQ s - 2 * suzukiQ0 s - 2) := by
      rw [← pow_mul]
      congr 1
      rw [suzukiQ_eq_two_mul_sq]
      have hsub1 : 2 ≤ 2 * suzukiQ0 s := by omega
      have hsub2 : 2 * suzukiQ0 s ≤ 2 * (2 * suzukiQ0 s ^ 2) := by nlinarith
      have hsub3 : 2 ≤ 2 * (2 * suzukiQ0 s ^ 2) - 2 * suzukiQ0 s := by
        have : 2 * suzukiQ0 s + 2 ≤ 2 * (2 * suzukiQ0 s ^ 2) := by nlinarith
        omega
      zify [hsub1, hsub2, hsub3]
      ring
    have hinv_eq :
        h0 ^ (2 * suzukiQ0 s) * (h0 ^ (2 * suzukiQ0 s - 2)) ^ (2 * suzukiQ0 s + 1) = 1 := by
      rw [hexp, ← pow_add]
      have hsum : 2 * suzukiQ0 s + (2 * suzukiQ s - 2 * suzukiQ0 s - 2) = 2 * (suzukiQ s - 1) := by
        have h1 : 2 * suzukiQ0 s < suzukiQ s := two_mul_suzukiQ0_lt_suzukiQ hs
        have h2 : 8 ≤ suzukiQ s := suzukiQ_ge_eight hs
        omega
      rw [hsum, mul_comm 2 _, pow_mul]
      have hq1 : h0 ^ (suzukiQ s - 1) = 1 := by
        apply mul_right_cancel₀ hh0
        have hq : 1 ≤ suzukiQ s := by have := suzukiQ_ge_eight hs; omega
        rw [← pow_succ, Nat.sub_add_cancel hq, pow_suzukiQ_eq_self hcard, one_mul]
      rw [hq1, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hh0)) (hmul.trans hinv_eq.symm)
  have ha1_pow_2q02 : a1Val ^ (2 * suzukiQ0 s + 2) = h0 ^ 2 := by
    rw [pow_succ, ha1_pow_2q01, mul_comm, ha1_mul_2q0]
  have hh0_2q0 :
      h0 ^ (2 * suzukiQ0 s) =
        b ^ (2 * suzukiQ0 s) * c ^ (2 * suzukiQ0 s) + c ^ 2 + b ^ (4 * suzukiQ0 s + 2) := by
    dsimp only [h0]
    rw [add_pow_two_mul_suzukiQ0, add_pow_two_mul_suzukiQ0, mul_pow, ← pow_mul, ← pow_mul]
    have e1 : 2 * suzukiQ0 s * (2 * suzukiQ0 s) = 2 * suzukiQ s := by
      rw [suzukiQ_eq_two_mul_sq]; ring
    have e2 : (2 * suzukiQ0 s + 2) * (2 * suzukiQ0 s) = 2 * suzukiQ s + 4 * suzukiQ0 s := by
      rw [suzukiQ_eq_two_mul_sq]; ring
    have hb2q : b ^ (2 * suzukiQ s + 4 * suzukiQ0 s) = b ^ (4 * suzukiQ0 s + 2) := by
      rw [pow_add, mul_comm 2 (suzukiQ s), pow_mul, pow_suzukiQ_eq_self hcard, ← pow_add,
        add_comm 2 (4 * suzukiQ0 s)]
    have hc2q : c ^ (2 * suzukiQ s) = c ^ 2 := by
      rw [mul_comm 2 (suzukiQ s), pow_mul, pow_suzukiQ_eq_self hcard]
    rw [e1, e2, hb2q, hc2q]
    ring
  have hcb_pow :
      (c + b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s + 1) =
        h0 * c + b * h0 ^ (2 * suzukiQ0 s) := by
    have hb2q01_2q0 : (b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s) = b ^ (2 * suzukiQ0 s + 2) :=
      pow_two_mul_q0_add_one_pow_two_mul_q0 hcard b
    rw [pow_succ, add_pow_two_mul_suzukiQ0, hb2q01_2q0, hh0_2q0]
    have h4q0 : b ^ (2 * suzukiQ0 s + 2) * b ^ (2 * suzukiQ0 s + 1) =
        b * b ^ (4 * suzukiQ0 s + 2) := by
      rw [← pow_add, ← pow_succ']
      ring
    have hbc2 : c ^ (2 * suzukiQ0 s) * b ^ (2 * suzukiQ0 s + 1) =
        b * (b ^ (2 * suzukiQ0 s) * c ^ (2 * suzukiQ0 s)) := by
      rw [pow_succ]; ring
    have hcancel : b * c ^ 2 + b * c ^ 2 = 0 := CharTwo.add_self_eq_zero _
    dsimp only [h0]
    calc
      (c ^ (2 * suzukiQ0 s) + b ^ (2 * suzukiQ0 s + 2)) * (c + b ^ (2 * suzukiQ0 s + 1))
          = c ^ (2 * suzukiQ0 s) * c + c ^ (2 * suzukiQ0 s) * b ^ (2 * suzukiQ0 s + 1) +
              b ^ (2 * suzukiQ0 s + 2) * c +
              b ^ (2 * suzukiQ0 s + 2) * b ^ (2 * suzukiQ0 s + 1) +
              (b * c ^ 2 + b * c ^ 2) := by rw [hcancel, add_zero]; ring
      _ = _ := by rw [h4q0, hbc2]; ring
  have hb1_pow : b1 ^ (2 * suzukiQ0 s + 1) = c + b * h0 ^ (2 * suzukiQ0 s) * h0⁻¹ := by
    dsimp only [b1]
    rw [mul_pow, mul_pow, ha1_pow_2q01, hcb_pow, inv_pow]
    field_simp [hh0]
    rw [pow_succ]
    ring
  have hcoeff_x : a1Val * (c + b1 ^ (2 * suzukiQ0 s + 1)) = b * h0 := by
    rw [hb1_pow, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    calc
      a1Val * (b * h0 ^ (2 * suzukiQ0 s) * h0⁻¹)
          = b * (a1Val * h0 ^ (2 * suzukiQ0 s)) * h0⁻¹ := by ring
      _ = b * h0 ^ 2 * h0⁻¹ := by rw [ha1_mul_2q0]
      _ = b * h0 := by field_simp [hh0]
  have hcoeff_y : a1Val ^ (2 * suzukiQ0 s + 1) * b1 = h0 * (c + b ^ (2 * suzukiQ0 s + 1)) := by
    rw [ha1_pow_2q01]
    dsimp only [b1]
    calc
      h0 ^ (2 * suzukiQ0 s) * (a1Val * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹)
          = (a1Val * h0 ^ (2 * suzukiQ0 s)) * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹ := by ring
      _ = h0 ^ 2 * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹ := by rw [ha1_mul_2q0]
      _ = h0 * (c + b ^ (2 * suzukiQ0 s + 1)) := by field_simp [hh0]
  have hcoeff_1 : b1 * c + b1 ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s) = h0 := by
    have hb1_2q02 : b1 ^ (2 * suzukiQ0 s + 2) = b1 * b1 ^ (2 * suzukiQ0 s + 1) := pow_succ' _ _
    rw [hb1_2q02, hb1_pow]
    have hmul_b1 :
        b1 * c + b1 * (c + b * h0 ^ (2 * suzukiQ0 s) * h0⁻¹) =
          b * (c + b ^ (2 * suzukiQ0 s + 1)) := by
      calc
        b1 * c + b1 * (c + b * h0 ^ (2 * suzukiQ0 s) * h0⁻¹)
            = (b1 * c + b1 * c) + b1 * (b * h0 ^ (2 * suzukiQ0 s) * h0⁻¹) := by ring
        _ = b1 * (b * h0 ^ (2 * suzukiQ0 s) * h0⁻¹) := by rw [CharTwo.add_self_eq_zero, zero_add]
        _ = b * (c + b ^ (2 * suzukiQ0 s +
          1)) * ((a1Val * h0 ^ (2 * suzukiQ0 s)) * h0⁻¹ * h0⁻¹) := by
              dsimp only [b1]; ring
        _ = b * (c + b ^ (2 * suzukiQ0 s + 1)) * (h0 ^ 2 * h0⁻¹ * h0⁻¹) := by rw [ha1_mul_2q0]
        _ = b * (c + b ^ (2 * suzukiQ0 s + 1)) := by field_simp [hh0]
    rw [hmul_b1, mul_add, ← pow_succ']
  have ha1_b1_2q0 : a1Val * b1 ^ (2 * suzukiQ0 s) = h0 + b * c := by
    have hb2q01_2q0 : (b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s) = b ^ (2 * suzukiQ0 s + 2) :=
      pow_two_mul_q0_add_one_pow_two_mul_q0 hcard b
    dsimp only [b1]
    rw [mul_pow, mul_pow, add_pow_two_mul_suzukiQ0, hb2q01_2q0, ← mul_assoc,
      ← mul_assoc, ← pow_succ', ha1_pow_2q01, inv_pow, mul_comm (h0 ^ (2 * suzukiQ0 s)) _,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh0), mul_one]
    dsimp only [h0]
    calc
      c ^ (2 * suzukiQ0 s) + b ^ (2 * suzukiQ0 s + 2)
          = (b * c + b * c) + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s) := by
              rw [CharTwo.add_self_eq_zero, zero_add]; ring
      _ = _ := by ring
  -- Compute decompAut g1 (suzukiH K s) = h0 * D, where D = h0 * h + b * x + (c + b^(2q0+1)) * y +
  -- 1.
  let D : SuzukiFunctionField K s :=
    algebraMap K (SuzukiFunctionField K s) h0 * suzukiH K s +
      algebraMap K (SuzukiFunctionField K s) b * suzukiX K s +
      algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) * suzukiY K s + 1
  have hg1_decomp : g1 = ⟨a1, 0, 0⟩ * ⟨1, b1, c⟩ := by
    ext : 1 <;> simp [g1]
  have hg1_H :
      decompAut hs hcard g1 (suzukiH K s) = algebraMap K (SuzukiFunctionField K s) h0 * D := by
    have hsplit :
        decompAut hs hcard g1 = decompAut hs hcard ⟨a1, 0, 0⟩ * decompAut hs hcard ⟨1, b1, c⟩ := by
      simpa only [decompAutHom_apply, map_mul] using congrArg (decompAutHom hs hcard) hg1_decomp
    have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
    have hH_scale_a1 :
        decompAut hs hcard ⟨a1, 0, 0⟩ (suzukiH K s) =
          algebraMap K (SuzukiFunctionField K s) (a1Val ^ (2 * suzukiQ0 s + 2)) * suzukiH K s :=
      decompAut_scale_suzukiH hs hcard a1
    rw [hsplit, AlgEquiv.mul_apply, decompAut_unit_suzukiH hs hcard b1 c]
    simp only [map_add (decompAut hs hcard ⟨a1, 0, 0⟩), map_mul (decompAut hs hcard ⟨a1, 0, 0⟩),
      AlgEquiv.commutes, hH_scale_a1, decompAut_suzukiX, decompAut_suzukiY, zero_pow hpos,
      zero_mul, mul_zero, map_zero, add_zero, Units.val_mk0, a1, ha1_pow_2q02, hcoeff_1]
    have hx_t :
        algebraMap K (SuzukiFunctionField K s) (c + b1 ^ (2 * suzukiQ0 s + 1)) *
            (algebraMap K (SuzukiFunctionField K s) a1Val * suzukiX K s) =
          algebraMap K (SuzukiFunctionField K s) h0 *
            (algebraMap K (SuzukiFunctionField K s) b * suzukiX K s) := by
      rw [← mul_assoc, mul_comm (algebraMap K (SuzukiFunctionField K s) _) (algebraMap K _ a1Val),
        ← map_mul, hcoeff_x, map_mul]
      ring
    have hy_t :
        algebraMap K (SuzukiFunctionField K s) b1 *
            (algebraMap K (SuzukiFunctionField K s) (a1Val ^ (2 * suzukiQ0 s + 1)) * suzukiY K s) =
          algebraMap K (SuzukiFunctionField K s) h0 *
            (algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s +
              1)) * suzukiY K s) := by
      rw [← mul_assoc, mul_comm (algebraMap K (SuzukiFunctionField K s) b1) _,
        ← map_mul, hcoeff_y, map_mul]
      ring
    rw [hx_t, hy_t]
    dsimp only [D]
    rw [sq, map_mul]
    ring
  -- Also note D ≠ 0 because h₀ ≠ 0 and decompAut g1 (suzukiH) ≠ 0.
  have hD_ne : D ≠ 0 := by
    intro h0D
    rw [h0D, mul_zero] at hg1_H
    exact suzukiH_ne_zero hs ((decompAut hs hcard g1).injective (by rw [hg1_H, map_zero]))
  have hh0_alg_ne : algebraMap K (SuzukiFunctionField K s) h0 ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K (SuzukiFunctionField K s)).injective
      (mem_nonZeroDivisors_of_ne_zero hh0)
  -- Compare both automorphisms on suzukiX and suzukiY!
  refine ⟨g1, u2, ?_⟩
  ext z
  have halg := suzukiFunctionField_algHom_ext hs hcard
    (φ₁ := (suzukiInvolution hs hcard * decompAut hs hcard ⟨1, b, c⟩ *
      suzukiInvolution hs hcard).toAlgHom)
    (φ₂ := (decompAut hs hcard g1 * suzukiInvolution hs hcard *
      decompAut hs hcard u2.1).toAlgHom)
    (by
      -- Action on x:
      change suzukiInvolution hs hcard
          (decompAut hs hcard ⟨1, b, c⟩ (suzukiInvolution hs hcard (suzukiX K s))) =
        decompAut hs hcard g1
          (suzukiInvolution hs hcard (decompAut hs hcard u2.1 (suzukiX K s)))
      simp only [suzukiInvolution_suzukiX, map_div₀ (decompAut hs hcard ⟨1, b, c⟩),
        decompAut_suzukiY, decompAut_unit_suzukiH hs hcard b c,
        map_div₀ (suzukiInvolution hs hcard), map_add (suzukiInvolution hs hcard),
        map_mul (suzukiInvolution hs hcard), AlgEquiv.commutes (suzukiInvolution hs hcard),
        suzukiInvolution_suzukiY, suzukiInvolution_suzukiH,
        decompAut_suzukiX, map_add (decompAut hs hcard g1), map_div₀ (decompAut hs hcard g1),
        AlgEquiv.commutes (decompAut hs hcard g1), hg1_H, u2, g1, Units.val_one, one_pow,
        one_mul, map_one, Units.val_mk0, a1, ha1_pow_2q01, ha1_b1_2q0]
      have hh_ne : suzukiH K s ≠ 0 := suzukiH_ne_zero hs
      -- LHS simplifies to (x + b^(2q0) y + c h) / D.
      have hlhs :
          (suzukiX K s / suzukiH K s +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) *
                (suzukiY K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) c) /
            ((suzukiH K s)⁻¹ +
              algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
                (suzukiY K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) b * (suzukiX K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) h0) =
          (suzukiX K s +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * suzukiY K s +
              algebraMap K (SuzukiFunctionField K s) c * suzukiH K s) / D := by
        have hden :
            ((suzukiH K s)⁻¹ +
              algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
                (suzukiY K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) b * (suzukiX K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) h0) * suzukiH K s = D := by
          dsimp only [D]
          field_simp [hh_ne]
          ring
        have hnum :
            (suzukiX K s / suzukiH K s +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) *
                (suzukiY K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) c) * suzukiH K s =
            suzukiX K s +
              algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * suzukiY K s +
              algebraMap K (SuzukiFunctionField K s) c * suzukiH K s := by
          field_simp [hh_ne]
        rw [← mul_div_mul_right _ _ hh_ne, hnum, hden]
      rw [hlhs]
      -- RHS simplifies to the exact same quotient!
      have hY_coeff :
          h0 ^ (2 * suzukiQ0 s) + c * (c + b ^ (2 * suzukiQ0 s + 1)) =
            b ^ (2 * suzukiQ0 s) * h0 := by
        rw [hh0_2q0]
        dsimp only [h0]
        have h1 : b ^ (2 * suzukiQ0 s) * (b * c) = c * b ^ (2 * suzukiQ0 s + 1) := by
          rw [pow_succ]; ring
        have h2 : b ^ (2 * suzukiQ0 s) * b ^ (2 * suzukiQ0 s + 2) = b ^ (4 * suzukiQ0 s + 2) := by
          rw [← pow_add]; congr 1; ring
        have hc2 : c ^ 2 + c ^ 2 = 0 := CharTwo.add_self_eq_zero _
        calc
          b ^ (2 * suzukiQ0 s) * c ^ (2 * suzukiQ0 s) + c ^ 2 + b ^ (4 * suzukiQ0 s + 2) +
              c * (c + b ^ (2 * suzukiQ0 s + 1))
              = b ^ (2 * suzukiQ0 s) * c ^ (2 * suzukiQ0 s) + b ^ (4 * suzukiQ0 s + 2) +
                  c * b ^ (2 * suzukiQ0 s + 1) + (c ^ 2 + c ^ 2) := by ring
          _ = _ := by rw [hc2, add_zero, mul_add, mul_add, h1, h2]; ring
      have hX_coeff : (h0 + b * c) + c * b = h0 := by
        have hbc2 : b * c + b * c = 0 := CharTwo.add_self_eq_zero _
        calc
          (h0 + b * c) + c * b = h0 + (b * c + b * c) := by ring
          _ = h0 := by rw [hbc2, add_zero]
      field_simp [hD_ne, hh0_alg_ne]
      dsimp only [D]
      have halg_y :
          algebraMap K (SuzukiFunctionField K s) (h0 ^ (2 * suzukiQ0 s)) +
            algebraMap K (SuzukiFunctionField K s) c *
              algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) =
          algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) *
            algebraMap K (SuzukiFunctionField K s) h0 := by
        rw [← map_mul, ← map_add, hY_coeff, map_mul]
      have halg_x :
          algebraMap K (SuzukiFunctionField K s) (h0 + b * c) +
            algebraMap K (SuzukiFunctionField K s) c * algebraMap K (SuzukiFunctionField K s) b =
          algebraMap K (SuzukiFunctionField K s) h0 := by
        rw [← map_mul, ← map_add, hX_coeff]
      have halg_c :
          algebraMap K (SuzukiFunctionField K s) c + algebraMap K (SuzukiFunctionField K s) c = 0 :=
        CharTwo.add_self_eq_zero _
      have hinv_h0 :
          algebraMap K (SuzukiFunctionField K s) (c * h0⁻¹) *
              algebraMap K (SuzukiFunctionField K s) h0 =
            algebraMap K (SuzukiFunctionField K s) c := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hh0, mul_one]
      calc
        (suzukiX K s + algebraMap K (SuzukiFunctionField K s) (b ^ (2 * suzukiQ0 s)) * suzukiY K s +
            algebraMap K (SuzukiFunctionField K s) c * suzukiH K s) *
            algebraMap K (SuzukiFunctionField K s) h0
            = (algebraMap K (SuzukiFunctionField K s) (h0 + b * c) +
                  algebraMap K (SuzukiFunctionField K s) c *
                    algebraMap K (SuzukiFunctionField K s) b) *
                suzukiX K s +
              (algebraMap K (SuzukiFunctionField K s) (h0 ^ (2 * suzukiQ0 s)) +
                  algebraMap K (SuzukiFunctionField K s) c *
                    algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1))) *
                suzukiY K s +
              algebraMap K (SuzukiFunctionField K s) c *
                algebraMap K (SuzukiFunctionField K s) h0 * suzukiH K s +
              (algebraMap K (SuzukiFunctionField K s) c +
                algebraMap K (SuzukiFunctionField K s) c) := by
                  rw [halg_x, halg_y, halg_c, add_zero]; ring
        _ = (algebraMap K (SuzukiFunctionField K s) (h0 ^ (2 * suzukiQ0 s)) * suzukiY K s +
                algebraMap K (SuzukiFunctionField K s) (h0 + b * c) * suzukiX K s +
                algebraMap K (SuzukiFunctionField K s) c) +
              (algebraMap K (SuzukiFunctionField K s) (c * h0⁻¹) *
                algebraMap K (SuzukiFunctionField K s) h0) *
                (algebraMap K (SuzukiFunctionField K s) h0 * suzukiH K s +
                  algebraMap K (SuzukiFunctionField K s) b * suzukiX K s +
                  algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
                    suzukiY K s + 1) := by rw [hinv_h0]; ring
        _ = _ := by ring)
    (by
      -- Action on y:
      change suzukiInvolution hs hcard
          (decompAut hs hcard ⟨1, b, c⟩ (suzukiInvolution hs hcard (suzukiY K s))) =
        decompAut hs hcard g1
          (suzukiInvolution hs hcard (decompAut hs hcard u2.1 (suzukiY K s)))
      simp only [suzukiInvolution_suzukiY, map_div₀ (decompAut hs hcard ⟨1, b, c⟩),
        decompAut_suzukiX, decompAut_unit_suzukiH hs hcard b c,
        map_div₀ (suzukiInvolution hs hcard), map_add (suzukiInvolution hs hcard),
        map_mul (suzukiInvolution hs hcard), AlgEquiv.commutes (suzukiInvolution hs hcard),
        suzukiInvolution_suzukiX, suzukiInvolution_suzukiH,
        decompAut_suzukiY, map_add (decompAut hs hcard g1), map_mul (decompAut hs hcard g1),
        map_div₀ (decompAut hs hcard g1), AlgEquiv.commutes (decompAut hs hcard g1),
        hg1_H, u2, g1, Units.val_one, one_pow, one_mul, map_one, Units.val_mk0, a1,
        ha1_pow_2q01, ha1_b1_2q0]
      have hh_ne : suzukiH K s ≠ 0 := suzukiH_ne_zero hs
      have hlhs :
          (suzukiY K s / suzukiH K s + algebraMap K (SuzukiFunctionField K s) b) /
            ((suzukiH K s)⁻¹ +
              algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
                (suzukiY K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) b * (suzukiX K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) h0) =
          (suzukiY K s + algebraMap K (SuzukiFunctionField K s) b * suzukiH K s) / D := by
        have hden :
            ((suzukiH K s)⁻¹ +
              algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
                (suzukiY K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) b * (suzukiX K s / suzukiH K s) +
              algebraMap K (SuzukiFunctionField K s) h0) * suzukiH K s = D := by
          dsimp only [D]
          field_simp [hh_ne]
          ring
        have hnum :
            (suzukiY K s / suzukiH K s + algebraMap K (SuzukiFunctionField K s) b) * suzukiH K s =
            suzukiY K s + algebraMap K (SuzukiFunctionField K s) b * suzukiH K s := by
          field_simp [hh_ne]
        rw [← mul_div_mul_right _ _ hh_ne, hnum, hden]
      rw [hlhs]
      -- Check the three coefficient identities in K for y!
      have hX_zero :
          a1Val + (c * h0⁻¹) ^ (2 * suzukiQ0 s) * (h0 + b * c) + b ^ 2 = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero (2 * suzukiQ0 s) hh0)
        rw [zero_mul]
        have h1 : a1Val * h0 ^ (2 * suzukiQ0 s) = h0 ^ 2 := ha1_mul_2q0
        have h2 : (c * h0⁻¹) ^ (2 * suzukiQ0 s) * (h0 + b * c) * h0 ^ (2 * suzukiQ0 s) =
            c ^ (2 * suzukiQ0 s) * (h0 + b * c) := by
          rw [mul_pow, inv_pow]
          field_simp [hh0]
        have hh0_sq :
            h0 ^ 2 = b ^ 2 * c ^ 2 + b ^ (4 * suzukiQ0 s + 4) + c ^ (4 * suzukiQ0 s) := by
          dsimp only [h0]
          have hadd2 : ∀ u v : K, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ add_pow_char u v 2
          rw [hadd2, hadd2, mul_pow, ← pow_mul, ← pow_mul]
          have e1 : (2 * suzukiQ0 s + 2) * 2 = 4 * suzukiQ0 s + 4 := by ring
          have e2 : 2 * suzukiQ0 s * 2 = 4 * suzukiQ0 s := by ring
          rw [e1, e2]
        have hc4 : c ^ (2 * suzukiQ0 s) * c ^ (2 * suzukiQ0 s) = c ^ (4 * suzukiQ0 s) := by
          rw [← pow_add]; congr 1; ring
        have hb44 : b ^ 2 * b ^ (4 * suzukiQ0 s + 2) = b ^ (4 * suzukiQ0 s + 4) := by
          rw [← pow_add]; congr 1; ring
        have hbc_add : h0 + b * c = c ^ (2 * suzukiQ0 s) + b ^ (2 * suzukiQ0 s + 2) := by
          dsimp only [h0]
          calc
            b * c + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s) + b * c
                = (b * c + b * c) + b ^ (2 * suzukiQ0 s + 2) + c ^ (2 * suzukiQ0 s) := by ring
            _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]; ring
        have hb2_2q0 : b ^ 2 * b ^ (2 * suzukiQ0 s) = b ^ (2 * suzukiQ0 s + 2) := by
          rw [← pow_add]; congr 1; ring
        rw [add_mul, add_mul, h1, h2, hh0_sq, hh0_2q0, hbc_add, mul_add, hc4, mul_add, mul_add,
          hb44]
        calc
          b ^ 2 * c ^ 2 + b ^ (4 * suzukiQ0 s + 4) + c ^ (4 * suzukiQ0 s) +
              (c ^ (4 * suzukiQ0 s) + c ^ (2 * suzukiQ0 s) * b ^ (2 * suzukiQ0 s + 2)) +
              (b ^ 2 * (b ^ (2 * suzukiQ0 s) * c ^ (2 * suzukiQ0 s)) + b ^ 2 * c ^ 2 +
                b ^ (4 * suzukiQ0 s + 4))
              = (b ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) +
                (b ^ (4 * suzukiQ0 s + 4) + b ^ (4 * suzukiQ0 s + 4)) +
                (c ^ (4 * suzukiQ0 s) + c ^ (4 * suzukiQ0 s)) +
                (c ^ (2 * suzukiQ0 s) * b ^ (2 * suzukiQ0 s + 2) +
                  (b ^ 2 * b ^ (2 * suzukiQ0 s)) * c ^ (2 * suzukiQ0 s)) := by ring
          _ = 0 := by
                rw [hb2_2q0, mul_comm (b ^ (2 * suzukiQ0 s + 2)) _]
                simp only [CharTwo.add_self_eq_zero]
      have hY_one :
          (c * h0⁻¹) ^ (2 * suzukiQ0 s) * h0 ^ (2 * suzukiQ0 s) +
            b * (c + b ^ (2 * suzukiQ0 s + 1)) = h0 := by
        rw [mul_pow, inv_pow]
        have h1 : c ^ (2 * suzukiQ0 s) * (h0 ^ (2 * suzukiQ0 s))⁻¹ * h0 ^ (2 * suzukiQ0 s) =
            c ^ (2 * suzukiQ0 s) := by field_simp [hh0]
        rw [h1, mul_add, ← pow_succ']
        dsimp only [h0]
        ring
      have h1_zero :
          b1 + (c * h0⁻¹) ^ (2 * suzukiQ0 s) * c + b = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero (2 * suzukiQ0 s) hh0)
        rw [zero_mul]
        have h1 : b1 * h0 ^ (2 * suzukiQ0 s) = h0 * (c + b ^ (2 * suzukiQ0 s + 1)) := by
          dsimp only [b1]
          calc
            a1Val * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹ * h0 ^ (2 * suzukiQ0 s)
                = (a1Val * h0 ^ (2 * suzukiQ0 s)) * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹ := by
                    ring
            _ = h0 ^ 2 * (c + b ^ (2 * suzukiQ0 s + 1)) * h0⁻¹ := by rw [ha1_mul_2q0]
            _ = h0 * (c + b ^ (2 * suzukiQ0 s + 1)) := by field_simp [hh0]
        have h2 : (c * h0⁻¹) ^ (2 * suzukiQ0 s) * c * h0 ^ (2 * suzukiQ0 s) =
            c ^ (2 * suzukiQ0 s + 1) := by
          rw [mul_pow, inv_pow, pow_succ]
          field_simp [hh0]
        have hcb_alt :
            (c + b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s + 1) =
              c ^ (2 * suzukiQ0 s + 1) + b ^ (2 * suzukiQ0 s + 1) * h0 := by
          have hb2q01_2q0 : (b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s) =
              b ^ (2 * suzukiQ0 s + 2) :=
            pow_two_mul_q0_add_one_pow_two_mul_q0 hcard b
          rw [pow_succ, add_pow_two_mul_suzukiQ0, hb2q01_2q0]
          have hbc_e : b ^ (2 * suzukiQ0 s + 2) * c = b ^ (2 * suzukiQ0 s + 1) * (b * c) := by
            rw [pow_succ]; ring
          dsimp only [h0]
          rw [mul_add, mul_add, mul_add, ← hbc_e, pow_succ c (2 * suzukiQ0 s)]
          ring
        rw [add_mul, add_mul, h1, h2]
        calc
          h0 * (c + b ^ (2 * suzukiQ0 s + 1)) + c ^ (2 * suzukiQ0 s + 1) +
              b * h0 ^ (2 * suzukiQ0 s)
              = (h0 * c + b * h0 ^ (2 * suzukiQ0 s)) +
                  (c ^ (2 * suzukiQ0 s + 1) + b ^ (2 * suzukiQ0 s + 1) * h0) := by ring
          _ = (c + b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s + 1) +
                (c + b ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s + 1) := by
                  rw [← hcb_pow, ← hcb_alt]
          _ = 0 := CharTwo.add_self_eq_zero _
      field_simp [hD_ne, hh0_alg_ne]
      dsimp only [D]
      have hinv_b :
          algebraMap K (SuzukiFunctionField K s) (b * h0⁻¹) *
              algebraMap K (SuzukiFunctionField K s) h0 =
            algebraMap K (SuzukiFunctionField K s) b := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hh0, mul_one]
      have halg_X0 :
          algebraMap K (SuzukiFunctionField K s) a1Val +
            algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
              algebraMap K (SuzukiFunctionField K s) (h0 + b * c) +
            algebraMap K (SuzukiFunctionField K s) b *
              algebraMap K (SuzukiFunctionField K s) b = 0 := by
        rw [← map_mul, ← map_mul, ← sq, ← map_add, ← map_add, hX_zero, map_zero]
      have halg_Y1 :
          algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
              algebraMap K (SuzukiFunctionField K s) (h0 ^ (2 * suzukiQ0 s)) +
            algebraMap K (SuzukiFunctionField K s) b *
              algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) =
            algebraMap K (SuzukiFunctionField K s) h0 := by
        rw [← map_mul, ← map_mul, ← map_add, hY_one]
      have halg_10 :
          algebraMap K (SuzukiFunctionField K s) b1 +
            algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
              algebraMap K (SuzukiFunctionField K s) c +
            algebraMap K (SuzukiFunctionField K s) b = 0 := by
        rw [← map_mul, ← map_add, ← map_add, h1_zero, map_zero]
      calc
        (suzukiY K s + algebraMap K (SuzukiFunctionField K s) b * suzukiH K s) *
            algebraMap K (SuzukiFunctionField K s) h0
            = (algebraMap K (SuzukiFunctionField K s) a1Val +
                  algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
                    algebraMap K (SuzukiFunctionField K s) (h0 + b * c) +
                  algebraMap K (SuzukiFunctionField K s) b *
                    algebraMap K (SuzukiFunctionField K s) b) * suzukiX K s +
              (algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
                    algebraMap K (SuzukiFunctionField K s) (h0 ^ (2 * suzukiQ0 s)) +
                  algebraMap K (SuzukiFunctionField K s) b *
                    algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1))) *
                suzukiY K s +
              algebraMap K (SuzukiFunctionField K s) b *
                algebraMap K (SuzukiFunctionField K s) h0 * suzukiH K s +
              (algebraMap K (SuzukiFunctionField K s) b1 +
                algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
                  algebraMap K (SuzukiFunctionField K s) c +
                algebraMap K (SuzukiFunctionField K s) b) := by
                  rw [halg_X0, zero_mul, zero_add, halg_Y1, halg_10, add_zero]; ring
        _ = (algebraMap K (SuzukiFunctionField K s) a1Val * suzukiX K s +
                algebraMap K (SuzukiFunctionField K s) b1) +
              algebraMap K (SuzukiFunctionField K s) ((c * h0⁻¹) ^ (2 * suzukiQ0 s)) *
                (algebraMap K (SuzukiFunctionField K s) (h0 ^ (2 * suzukiQ0 s)) * suzukiY K s +
                  algebraMap K (SuzukiFunctionField K s) (h0 + b * c) * suzukiX K s +
                  algebraMap K (SuzukiFunctionField K s) c) +
              (algebraMap K (SuzukiFunctionField K s) (b * h0⁻¹) *
                algebraMap K (SuzukiFunctionField K s) h0) *
                (algebraMap K (SuzukiFunctionField K s) h0 * suzukiH K s +
                  algebraMap K (SuzukiFunctionField K s) b * suzukiX K s +
                  algebraMap K (SuzukiFunctionField K s) (c + b ^ (2 * suzukiQ0 s + 1)) *
                    suzukiY K s + 1) := by rw [hinv_b]; ring
        _ = _ := by ring)
  exact congrArg (fun f : SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s ↦ f z) halg

/-- The Suzuki automorphism subgroup $\langle A(P_\infty), \psi \rangle \le \mathrm{Aut}_K(S)$
(`paper.md:32, 50`). -/
public noncomputable def suzukiAutSubgroup (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Subgroup (SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s) :=
  Subgroup.closure
    (Set.range (decompAutHom (K := K) (s := s) hs hcard) ∪
      {suzukiInvolution (K := K) (s := s) hs hcard})

/-- Exact order $|\langle A(P_\infty), \psi \rangle| = (q^2 + 1) q^2 (q - 1)$ via the Bruhat
decomposition $\langle A(P_\infty), \psi \rangle = A(P_\infty) \sqcup A(P_\infty) \psi U(q)$
(`paper.md:32, 50`). -/
public theorem natCard_suzukiAutSubgroup (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Nat.card (suzukiAutSubgroup (K := K) (s := s) hs hcard) =
      ((suzukiQ s) ^ 2 + 1) * (suzukiQ s) ^ 2 * (suzukiQ s - 1) := by
  classical
  let ι := decompAutHom (K := K) (s := s) hs hcard
  let ψ := suzukiInvolution (K := K) (s := s) hs hcard
  have hψ2 : ψ * ψ = 1 := suzukiInvolution_mul_self hs hcard
  have hψ_inv : ψ⁻¹ = ψ := inv_eq_of_mul_eq_one_right hψ2
  have hι_inj : Function.Injective ι := decompAutHom_injective hs hcard
  have hψ_not_mem : ψ ∉ Set.range ι := suzukiInvolution_not_mem_range_decompAut hs hcard
  -- Helper: split any g ∈ A(P_∞) as S(g.a, 0, 0) * u with u ∈ U(q).
  have hsplit_g : ∀ g : SuzukiDecomp K s, ∃ u : suzukiTwoSubgroup K s, g = ⟨g.a, 0, 0⟩ * u.1 := by
    intro g
    refine ⟨⟨⟨1, g.b, g.c⟩, (mem_suzukiTwoSubgroup_iff _).mpr rfl⟩, ?_⟩
    ext : 1 <;> simp
  -- Bruhat carrier set S = A(P_∞) ∪ A(P_∞) * ψ * U(q).
  let S : Set (SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s) :=
    Set.range ι ∪ {e | ∃ (g : SuzukiDecomp K s) (u : suzukiTwoSubgroup K s), e = ι g * ψ * ι u.1}
  -- Show S is closed under right multiplication by ι h and by ψ.
  have hmul_ι : ∀ e ∈ S, ∀ h : SuzukiDecomp K s, e * ι h ∈ S := by
    intro e he h
    rcases he with ⟨g, rfl⟩ | ⟨g, u, rfl⟩
    · exact Or.inl ⟨g * h, map_mul ι g h⟩
    · obtain ⟨u', hu'⟩ := hsplit_g h
      -- u.1 * h = u.1 * S(h.a, 0, 0) * u' = S(h.a, 0, 0) * (S(h.a⁻¹, 0, 0) * u.1 * S(h.a, 0, 0)) *
      -- u'
      let uConj : suzukiTwoSubgroup K s :=
        ⟨⟨h.a⁻¹, 0, 0⟩ * u.1 * ⟨h.a, 0, 0⟩, by
          rw [mem_suzukiTwoSubgroup_iff]
          have hua : u.1.a = 1 := (mem_suzukiTwoSubgroup_iff _).mp u.2
          simp [hua]⟩
      have hu_eq : u.1 * h = ⟨h.a, 0, 0⟩ * (uConj.1 * u'.1) := by
        conv_lhs => rw [hu']
        dsimp only [uConj]
        have hinv_a : (⟨h.a, 0, 0⟩ : SuzukiDecomp K s) * ⟨h.a⁻¹, 0, 0⟩ = 1 := by
          ext : 1 <;> simp
        calc
          u.1 * (⟨h.a, 0, 0⟩ * u'.1)
              = 1 * u.1 * ⟨h.a, 0, 0⟩ * u'.1 := by group
          _ = (⟨h.a, 0, 0⟩ * ⟨h.a⁻¹, 0, 0⟩) * u.1 * ⟨h.a, 0, 0⟩ * u'.1 := by rw [hinv_a]
          _ = ⟨h.a, 0, 0⟩ * (⟨h.a⁻¹, 0, 0⟩ * u.1 * ⟨h.a, 0, 0⟩ * u'.1) := by group
      have hconj := suzukiInvolution_conj_scale hs hcard h.a
      have hψ_scale : ψ * ι ⟨h.a, 0, 0⟩ = ι ⟨h.a⁻¹, 0, 0⟩ * ψ := by
        calc
          ψ * ι ⟨h.a, 0, 0⟩ = ψ * ι ⟨h.a, 0, 0⟩ * (ψ * ψ) := by rw [hψ2, mul_one]
          _ = (ψ * ι ⟨h.a, 0, 0⟩ * ψ) * ψ := by group
          _ = ι ⟨h.a⁻¹, 0, 0⟩ * ψ := by
                simp only [ι, ψ, decompAutHom_apply, hconj]
      refine Or.inr ⟨g * ⟨h.a⁻¹, 0, 0⟩, uConj * u', ?_⟩
      calc
        ι g * ψ * ι u.1 * ι h = ι g * ψ * (ι u.1 * ι h) := by group
        _ = ι g * ψ * ι (u.1 * h) := by rw [← map_mul]
        _ = ι g * (ψ * ι ⟨h.a, 0, 0⟩) * ι (uConj * u').1 := by
              rw [hu_eq, Subgroup.coe_mul, map_mul]; group
        _ = ι g * (ι ⟨h.a⁻¹, 0, 0⟩ * ψ) * ι (uConj * u').1 := by rw [hψ_scale]
        _ = ι (g * ⟨h.a⁻¹, 0, 0⟩) * ψ * ι (uConj * u').1 := by rw [map_mul]; group
  have hmul_ψ : ∀ e ∈ S, e * ψ ∈ S := by
    intro e he
    rcases he with ⟨g, rfl⟩ | ⟨g, u, rfl⟩
    · exact Or.inr ⟨g, 1, by simp⟩
    · by_cases hu1 : u.1 = 1
      · refine Or.inl ⟨g, ?_⟩
        rw [hu1, map_one, mul_one, mul_assoc, hψ2, mul_one]
      · have hua : u.1.a = 1 := (mem_suzukiTwoSubgroup_iff _).mp u.2
        have hbc : u.1.b ≠ 0 ∨ u.1.c ≠ 0 := by
          by_contra hboth
          push Not at hboth
          exact hu1 (SuzukiDecomp.ext hua hboth.1 hboth.2)
        obtain ⟨g₁, u₂, hbruhat⟩ := suzukiInvolution_bruhat_unit hs hcard hbc
        have hu_mk : u.1 = ⟨1, u.1.b, u.1.c⟩ := SuzukiDecomp.ext hua rfl rfl
        refine Or.inr ⟨g * g₁, u₂, ?_⟩
        calc
          ι g * ψ * ι u.1 * ψ = ι g * (ψ * ι ⟨1, u.1.b, u.1.c⟩ * ψ) := by rw [← hu_mk]; group
          _ = ι g * (ι g₁ * ψ * ι u₂.1) := by
                simp only [ι, ψ, decompAutHom_apply, hbruhat]
          _ = ι (g * g₁) * ψ * ι u₂.1 := by rw [map_mul]; group
  -- Therefore S is a subgroup equal to suzukiAutSubgroup!
  have hS_mul : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ * e₂ ∈ S := by
    intro e₁ he₁ e₂ he₂
    rcases he₂ with ⟨h, rfl⟩ | ⟨h, u, rfl⟩
    · exact hmul_ι e₁ he₁ h
    · have h1 := hmul_ι e₁ he₁ h
      have h2 := hmul_ψ _ h1
      have h3 := hmul_ι _ h2 u.1
      simpa only [mul_assoc] using h3
  have hS_inv : ∀ e ∈ S, e⁻¹ ∈ S := by
    intro e he
    rcases he with ⟨g, rfl⟩ | ⟨g, u, rfl⟩
    · exact Or.inl ⟨g⁻¹, map_inv ι g⟩
    · have h1 : ι u.1⁻¹ ∈ S := Or.inl ⟨u.1⁻¹, rfl⟩
      have h2 := hmul_ψ _ h1
      have h3 := hmul_ι _ h2 g⁻¹
      have heq : (ι g * ψ * ι u.1)⁻¹ = ι u.1⁻¹ * ψ * ι g⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, hψ_inv, ← map_inv, ← map_inv, mul_assoc]
      simpa only [heq] using h3
  let Hsub : Subgroup (SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s) :=
    { carrier := S
      one_mem' := Or.inl ⟨1, map_one ι⟩
      mul_mem' := fun ha hb ↦ hS_mul _ ha _ hb
      inv_mem' := fun ha ↦ hS_inv _ ha }
  have hsub_eq : suzukiAutSubgroup (K := K) (s := s) hs hcard = Hsub := by
    apply le_antisymm
    · rw [suzukiAutSubgroup, Subgroup.closure_le]
      rintro e (⟨g, rfl⟩ | he)
      · exact Or.inl ⟨g, rfl⟩
      · rw [Set.mem_singleton_iff] at he
        subst he
        exact Or.inr ⟨1, 1, by simp [ψ]⟩
    · intro e he
      rcases he with ⟨g, rfl⟩ | ⟨g, u, rfl⟩
      · exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
      · exact Subgroup.mul_mem _
          (Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨g, rfl⟩))
            (Subgroup.subset_closure (Or.inr rfl)))
          (Subgroup.subset_closure (Or.inl ⟨u.1, rfl⟩))
  -- Build the exact bijection SuzukiDecomp ⊕ (SuzukiDecomp × suzukiTwoSubgroup) ≃ Hsub.
  let φ : SuzukiDecomp K s ⊕ (SuzukiDecomp K s × suzukiTwoSubgroup K s) → Hsub
    | Sum.inl g => ⟨ι g, Or.inl ⟨g, rfl⟩⟩
    | Sum.inr (g, u) => ⟨ι g * ψ * ι u.1, Or.inr ⟨g, u, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro (g₁ | ⟨g₁, u₁⟩) (g₂ | ⟨g₂, u₂⟩) heq
      · exact congrArg Sum.inl (hι_inj (congrArg Subtype.val heq))
      · exfalso
        have h1 : ι g₁ = ι g₂ * ψ * ι u₂.1 := congrArg Subtype.val heq
        have hψ_eq : ψ = ι (g₂⁻¹ * g₁ * u₂.1⁻¹) := by
          rw [map_mul, map_mul, map_inv, map_inv]
          calc
            ψ = (ι g₂)⁻¹ * (ι g₂ * ψ * ι u₂.1) * (ι u₂.1)⁻¹ := by group
            _ = (ι g₂)⁻¹ * ι g₁ * (ι u₂.1)⁻¹ := by rw [← h1]
        exact hψ_not_mem ⟨_, hψ_eq.symm⟩
      · exfalso
        have h1 : ι g₁ * ψ * ι u₁.1 = ι g₂ := congrArg Subtype.val heq
        have hψ_eq : ψ = ι (g₁⁻¹ * g₂ * u₁.1⁻¹) := by
          rw [map_mul, map_mul, map_inv, map_inv]
          calc
            ψ = (ι g₁)⁻¹ * (ι g₁ * ψ * ι u₁.1) * (ι u₁.1)⁻¹ := by group
            _ = (ι g₁)⁻¹ * ι g₂ * (ι u₁.1)⁻¹ := by rw [h1]
        exact hψ_not_mem ⟨_, hψ_eq.symm⟩
      · have h1 : ι g₁ * ψ * ι u₁.1 = ι g₂ * ψ * ι u₂.1 := congrArg Subtype.val heq
        have hu_eq : u₁ = u₂ := by
          by_contra hne
          let w : suzukiTwoSubgroup K s := u₁ * u₂⁻¹
          have hw1 : w.1 ≠ 1 := by
            intro h
            apply hne
            have h' : u₁ * u₂⁻¹ = 1 := Subtype.ext h
            exact mul_inv_eq_one.mp h'
          have hwa : w.1.a = 1 := (mem_suzukiTwoSubgroup_iff _).mp w.2
          have hbc : w.1.b ≠ 0 ∨ w.1.c ≠ 0 := by
            by_contra hboth
            push Not at hboth
            exact hw1 (SuzukiDecomp.ext hwa hboth.1 hboth.2)
          obtain ⟨g₃, u₃, hbruhat⟩ := suzukiInvolution_bruhat_unit hs hcard hbc
          have hbruhat' : ψ * ι ⟨1, w.1.b, w.1.c⟩ * ψ = ι g₃ * ψ * ι u₃.1 := by
            simpa only [ι, ψ, decompAutHom_apply] using hbruhat
          have hw_mk : w.1 = ⟨1, w.1.b, w.1.c⟩ := SuzukiDecomp.ext hwa rfl rfl
          have hconj_eq : ψ * ι w.1 * ψ = ι (g₁⁻¹ * g₂) := by
            have hw_val : w.1 = u₁.1 * u₂.1⁻¹ := rfl
            rw [hw_val, map_mul, map_mul, map_inv, map_inv]
            calc
              ψ * (ι u₁.1 * (ι u₂.1)⁻¹) * ψ
                  = (ι g₁)⁻¹ * (ι g₁ * ψ * ι u₁.1) * (ι u₂.1)⁻¹ * ψ := by group
              _ = (ι g₁)⁻¹ * (ι g₂ * ψ * ι u₂.1) * (ι u₂.1)⁻¹ * ψ := by rw [h1]
              _ = (ι g₁)⁻¹ * ι g₂ * (ψ * ψ) := by group
              _ = (ι g₁)⁻¹ * ι g₂ := by rw [hψ2, mul_one]
          rw [hw_mk, hbruhat'] at hconj_eq
          have hψ_eq : ψ = ι (g₃⁻¹ * (g₁⁻¹ * g₂) * u₃.1⁻¹) := by
            rw [map_mul, map_mul, map_inv, map_inv]
            calc
              ψ = (ι g₃)⁻¹ * (ι g₃ * ψ * ι u₃.1) * (ι u₃.1)⁻¹ := by group
              _ = (ι g₃)⁻¹ * ι (g₁⁻¹ * g₂) * (ι u₃.1)⁻¹ := by rw [hconj_eq]
          exact hψ_not_mem ⟨_, hψ_eq.symm⟩
        subst hu_eq
        have hg_eq : ι g₁ = ι g₂ := by
          have h2 := mul_right_cancel h1
          exact mul_right_cancel h2
        exact congrArg Sum.inr (Prod.ext (hι_inj hg_eq) rfl)
    · rintro ⟨e, he⟩
      rcases he with ⟨g, rfl⟩ | ⟨g, u, rfl⟩
      · exact ⟨Sum.inl g, rfl⟩
      · exact ⟨Sum.inr (g, u), rfl⟩
  rw [hsub_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_sum, Nat.card_prod,
    natCard_suzukiDecomp, natCard_suzukiTwoSubgroup, hcard]
  ring


end SuzukiBruhat

end Papers.arxiv_2504_07318

end
