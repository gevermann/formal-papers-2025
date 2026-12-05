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

public import Papers.arxiv_2504_07318.SuzukiFunctionField

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Suzuki Function Field Involution $\psi$

This module constructs the auxiliary denominator $h = x y + x^{2 q_0 + 2} + y^{2 q_0} \in S^\times$,
refutes the literal typo $\psi(x) = \psi(y) = y / h$ in `paper.md:45-46`, constructs the repaired
$K$-algebra involution $\psi(x) = y / h, \psi(y) = x / h$ in $\mathrm{Aut}_K(S)$, and proves
$\psi^2 = 1$ and $\psi \notin A(P_\infty)$.

## Main definitions

* `suzukiH`: the auxiliary element $h = x y + x^{2 q_0 + 2} + y^{2 q_0} \in S$.
* `suzukiInvolution`: the $K$-algebra involution $\psi \in \mathrm{Aut}_K(S)$ with
  $\psi(x) = y / h$ and $\psi(y) = x / h$.

## Main results

* `suzukiX_ne_suzukiY`, `suzukiH_ne_zero`: linear independence facts in $S = K(x, y)$.
* `refute_paper_psi_aut`: refutation of the literal involution formula in `paper.md:45-46`.
* `suzukiInvolution_mul_self`, `suzukiInvolution_not_mem_range_decompAut`: $\psi^2 = 1$ and
  $\psi \notin A(P_\infty)$.
-/

public section

namespace Papers.arxiv_2504_07318

section SuzukiInvolution

/-- The auxiliary denominator $h = x y + x^{2 q_0 + 2} + y^{2 q_0} \in S$ (`paper.md:49`). -/
public noncomputable def suzukiH (K : Type*) (s : ℕ) [Field K] : SuzukiFunctionField K s :=
  suzukiX K s * suzukiY K s + (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
    (suzukiY K s) ^ (2 * suzukiQ0 s)

/-- Explicit formula for `suzukiH K s`. -/
public theorem suzukiH_eq (K : Type*) (s : ℕ) [Field K] :
    suzukiH K s =
      suzukiX K s * suzukiY K s + (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
        (suzukiY K s) ^ (2 * suzukiQ0 s) := by
  rw [suzukiH]

variable {K : Type*} [Field K] {s : ℕ}

private lemma suzukiY_pow_linear_eq_zero (hs : 1 ≤ s) {c0 c1 c2 : RatFunc K}
    (h : AdjoinRoot.of (suzukiPoly K s) c0 +
      AdjoinRoot.of (suzukiPoly K s) c1 * suzukiY K s +
      AdjoinRoot.of (suzukiPoly K s) c2 * (suzukiY K s) ^ (2 * suzukiQ0 s) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hne : suzukiPoly K s ≠ 0 := (suzukiPoly_monic hs).ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = suzukiQ s := by
    rw [AdjoinRoot.powerBasis_dim, suzukiPoly_natDegree hs]
  have h2q0_lt : 2 * suzukiQ0 s < pb.dim := hdim ▸ two_mul_suzukiQ0_lt_suzukiQ hs
  have h1_lt : 1 < pb.dim := by
    have := suzukiQ0_ge_two hs
    omega
  have h0_lt : 0 < pb.dim := by omega
  let i0 : Fin pb.dim := ⟨0, h0_lt⟩
  let i1 : Fin pb.dim := ⟨1, h1_lt⟩
  let i2 : Fin pb.dim := ⟨2 * suzukiQ0 s, h2q0_lt⟩
  have hsmul : c0 • pb.basis i0 + c1 • pb.basis i1 + c2 • pb.basis i2 = 0 := by
    rw [suzukiY_eq] at h
    simpa only [PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq, pow_zero, mul_one, pow_one, i0, i1, i2] using h
  have hrepr := congrArg pb.basis.repr hsmul
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self] at hrepr
  have h01 : i0 ≠ i1 := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only [i0, i1] at hv; omega
  have h02 : i0 ≠ i2 := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only [i0, i2] at hv
    have := suzukiQ0_ge_two hs; omega
  have h12 : i1 ≠ i2 := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only [i1, i2] at hv
    have := suzukiQ0_ge_two hs; omega
  have h0 : c0 = 0 := by
    have := congrArg (fun f : Fin pb.dim →₀ RatFunc K ↦ f i0) hrepr
    simpa [Finsupp.single_apply, h01.symm, h02.symm] using this
  have h1 : c1 = 0 := by
    have := congrArg (fun f : Fin pb.dim →₀ RatFunc K ↦ f i1) hrepr
    simpa [Finsupp.single_apply, h01, h12.symm] using this
  have h2 : c2 = 0 := by
    have := congrArg (fun f : Fin pb.dim →₀ RatFunc K ↦ f i2) hrepr
    simpa [Finsupp.single_apply, h02, h12] using this
  exact ⟨h0, h1, h2⟩

/-- $x \ne y$ in `SuzukiFunctionField K s` for $s \ge 1$. -/
public theorem suzukiX_ne_suzukiY (hs : 1 ≤ s) : suzukiX K s ≠ suzukiY K s := by
  intro heq
  have h0 :
      AdjoinRoot.of (suzukiPoly K s) RatFunc.X +
        AdjoinRoot.of (suzukiPoly K s) (-1) * suzukiY K s +
        AdjoinRoot.of (suzukiPoly K s) 0 * (suzukiY K s) ^ (2 * suzukiQ0 s) = 0 := by
    simp only [map_neg, map_one, map_zero, zero_mul, add_zero, neg_mul, one_mul, ← suzukiX_eq,
      ← sub_eq_add_neg]
    exact sub_eq_zero.mpr heq
  have h1 := (suzukiY_pow_linear_eq_zero hs h0).2.1
  exact neg_ne_zero.mpr one_ne_zero h1

/-- $h = x y + x^{2 q_0 + 2} + y^{2 q_0}$ is nonzero in `SuzukiFunctionField K s`
(`paper.md:49`). -/
public theorem suzukiH_ne_zero (hs : 1 ≤ s) : suzukiH K s ≠ 0 := by
  intro h0
  have hlin :
      AdjoinRoot.of (suzukiPoly K s) (RatFunc.X ^ (2 * suzukiQ0 s + 2)) +
        AdjoinRoot.of (suzukiPoly K s) RatFunc.X * suzukiY K s +
        AdjoinRoot.of (suzukiPoly K s) 1 * (suzukiY K s) ^ (2 * suzukiQ0 s) = 0 := by
    simp only [map_pow, map_one, one_mul, ← suzukiX_eq]
    calc
      (suzukiX K s) ^ (2 * suzukiQ0 s + 2) + suzukiX K s * suzukiY K s +
          (suzukiY K s) ^ (2 * suzukiQ0 s)
          = suzukiH K s := by dsimp only [suzukiH]; ring
      _ = 0 := h0
  exact one_ne_zero (suzukiY_pow_linear_eq_zero hs hlin).2.2

variable [Fintype K] [CharP K 2]

/-- Refutation of the literal involution formula in `paper.md:45-46`:
no $K$-algebra automorphism $\psi$ of $S = K(x, y)$ can satisfy $\psi(x) = y / h$ and
$\psi(y) = y / h$, because $x \ne y$ in $S$. -/
public theorem refute_paper_psi_aut (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    ¬ ∃ ψ : SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s,
      ψ (suzukiX K s) = suzukiY K s / suzukiH K s ∧
      ψ (suzukiY K s) = suzukiY K s / suzukiH K s := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  rintro ⟨ψ, hx, hy⟩
  exact suzukiX_ne_suzukiY hs (ψ.injective (hx.trans hy.symm))

/-- Rearranged Suzuki curve identity $y^q = y + x^{q + 2 q_0} + x^{2 q_0 + 1}$ in characteristic
$2$. -/
private lemma suzukiY_pow_suzukiQ (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    (suzukiY K s) ^ suzukiQ s =
      suzukiY K s + (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s) +
        (suzukiX K s) ^ (2 * suzukiQ0 s + 1) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have hc := suzuki_curve_eq (K := K) (s := s)
  calc
    (suzukiY K s) ^ suzukiQ s
        = (suzukiY K s) ^ suzukiQ s + (suzukiY K s + suzukiY K s) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
    _ = (suzukiX K s) ^ (2 * suzukiQ0 s) * ((suzukiX K s) ^ suzukiQ s + suzukiX K s) +
          suzukiY K s := by rw [← add_assoc, hc]
    _ = suzukiY K s + (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s) +
          (suzukiX K s) ^ (2 * suzukiQ0 s + 1) := by
            rw [mul_add, ← pow_add, ← pow_succ, add_comm (2 * suzukiQ0 s) (suzukiQ s)]; ring

/-- Algebraic identity $h^{2 q_0} = x^{2 q_0} y^{2 q_0} + y^2 + x^{4 q_0 + 2}$ in $S$. -/
private lemma suzukiH_pow_two_mul_q0 (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    (suzukiH K s) ^ (2 * suzukiQ0 s) =
      (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
        (suzukiY K s) ^ 2 + (suzukiX K s) ^ (4 * suzukiQ0 s + 2) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have hadd2q0 : ∀ u v : SuzukiFunctionField K s,
      (u + v) ^ (2 * suzukiQ0 s) = u ^ (2 * suzukiQ0 s) + v ^ (2 * suzukiQ0 s) :=
    add_pow_two_mul_suzukiQ0_charTwo s
  have hadd2 : ∀ u v : SuzukiFunctionField K s, (u + v) ^ 2 = u ^ 2 + v ^ 2 :=
    fun u v ↦ add_pow_char u v 2
  have h2q : 2 * suzukiQ0 s * (2 * suzukiQ0 s) = 2 * suzukiQ s := by
    rw [suzukiQ_eq_two_mul_sq]; ring
  have h2q_exp : (2 * suzukiQ0 s + 2) * (2 * suzukiQ0 s) = 2 * suzukiQ s + 4 * suzukiQ0 s := by
    rw [suzukiQ_eq_two_mul_sq]; ring
  have hy2q :
      (suzukiY K s) ^ (2 * suzukiQ s) =
        (suzukiY K s) ^ 2 + (suzukiX K s) ^ (2 * suzukiQ s + 4 * suzukiQ0 s) +
          (suzukiX K s) ^ (4 * suzukiQ0 s + 2) := by
    conv_lhs => rw [mul_comm 2 (suzukiQ s), pow_mul]
    rw [suzukiY_pow_suzukiQ hs hcard, hadd2, hadd2, ← pow_mul, ← pow_mul]
    have e1 : (suzukiQ s + 2 * suzukiQ0 s) * 2 = 2 * suzukiQ s + 4 * suzukiQ0 s := by ring
    have e2 : (2 * suzukiQ0 s + 1) * 2 = 4 * suzukiQ0 s + 2 := by ring
    rw [e1, e2]
  dsimp only [suzukiH]
  rw [hadd2q0, hadd2q0, mul_pow, ← pow_mul, ← pow_mul, h2q_exp, h2q, hy2q]
  calc
    (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
        (suzukiX K s) ^ (2 * suzukiQ s + 4 * suzukiQ0 s) +
        ((suzukiY K s) ^ 2 + (suzukiX K s) ^ (2 * suzukiQ s + 4 * suzukiQ0 s) +
          (suzukiX K s) ^ (4 * suzukiQ0 s + 2))
        = (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
            (suzukiY K s) ^ 2 + (suzukiX K s) ^ (4 * suzukiQ0 s + 2) +
            ((suzukiX K s) ^ (2 * suzukiQ s + 4 * suzukiQ0 s) +
              (suzukiX K s) ^ (2 * suzukiQ s + 4 * suzukiQ0 s)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Algebraic identity $h^q = x^q y + x^{q + 2 q_0 + 1} + y^{2 q_0}$ in $S$. -/
private lemma suzukiH_pow_q (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    (suzukiH K s) ^ suzukiQ s =
      (suzukiX K s) ^ suzukiQ s * suzukiY K s +
        (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) +
        (suzukiY K s) ^ (2 * suzukiQ0 s) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have haddq0 : ∀ u v : SuzukiFunctionField K s,
      (u + v) ^ suzukiQ0 s = u ^ suzukiQ0 s + v ^ suzukiQ0 s :=
    add_pow_suzukiQ0_charTwo s
  have hmul_exp : 2 * suzukiQ0 s * suzukiQ0 s = suzukiQ s := by
    rw [suzukiQ_eq_two_mul_sq]; ring
  have hmul_exp2 : (4 * suzukiQ0 s + 2) * suzukiQ0 s = 2 * suzukiQ s + 2 * suzukiQ0 s := by
    rw [suzukiQ_eq_two_mul_sq]; ring
  rw [← hmul_exp, pow_mul, suzukiH_pow_two_mul_q0 hs hcard, haddq0, haddq0, mul_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, hmul_exp, hmul_exp2, suzukiY_pow_suzukiQ hs hcard]
  have hmul1 :
      (suzukiX K s) ^ suzukiQ s * (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s) =
        (suzukiX K s) ^ (2 * suzukiQ s + 2 * suzukiQ0 s) := by
    rw [← pow_add]
    congr 1
    ring
  have hmul2 :
      (suzukiX K s) ^ suzukiQ s * (suzukiX K s) ^ (2 * suzukiQ0 s + 1) =
        (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) := by
    rw [← pow_add, add_assoc]
  rw [mul_add, mul_add, hmul1, hmul2]
  calc
    (suzukiX K s) ^ suzukiQ s * suzukiY K s +
        (suzukiX K s) ^ (2 * suzukiQ s + 2 * suzukiQ0 s) +
        (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) +
        (suzukiY K s) ^ (2 * suzukiQ0 s) +
        (suzukiX K s) ^ (2 * suzukiQ s + 2 * suzukiQ0 s)
        = (suzukiX K s) ^ suzukiQ s * suzukiY K s +
            (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) +
            (suzukiY K s) ^ (2 * suzukiQ0 s) +
            ((suzukiX K s) ^ (2 * suzukiQ s + 2 * suzukiQ0 s) +
              (suzukiX K s) ^ (2 * suzukiQ s + 2 * suzukiQ0 s)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Key involution identity: $h(y / h, x / h) = h^{-1}$ in $S$. -/
private lemma suzukiH_involution_eval (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    let u := suzukiY K s / suzukiH K s
    let v := suzukiX K s / suzukiH K s
    u * v + u ^ (2 * suzukiQ0 s + 2) + v ^ (2 * suzukiQ0 s) = (suzukiH K s)⁻¹ := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have hh0 : suzukiH K s ≠ 0 := suzukiH_ne_zero hs
  have hadd2 : ∀ u v : SuzukiFunctionField K s, (u + v) ^ 2 = u ^ 2 + v ^ 2 :=
    fun u v ↦ add_pow_char u v 2
  have hsq : (suzukiH K s) ^ 2 =
      (suzukiX K s) ^ 2 * (suzukiY K s) ^ 2 + (suzukiX K s) ^ (4 * suzukiQ0 s + 4) +
        (suzukiY K s) ^ (4 * suzukiQ0 s) := by
    dsimp only [suzukiH]
    rw [hadd2, hadd2, mul_pow, ← pow_mul, ← pow_mul]
    have e1 : (2 * suzukiQ0 s + 2) * 2 = 4 * suzukiQ0 s + 4 := by ring
    have e2 : 2 * suzukiQ0 s * 2 = 4 * suzukiQ0 s := by ring
    rw [e1, e2]
  have hnum :
      suzukiX K s * suzukiY K s * (suzukiH K s) ^ (2 * suzukiQ0 s) +
          (suzukiY K s) ^ (2 * suzukiQ0 s + 2) +
          (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2 =
        suzukiH K s * (suzukiH K s) ^ (2 * suzukiQ0 s) := by
    rw [suzukiH_pow_two_mul_q0 hs hcard, hsq]
    have hx_p1 :
        (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ (4 * suzukiQ0 s + 4) =
          (suzukiX K s) ^ (2 * suzukiQ0 s + 2) * (suzukiX K s) ^ (4 * suzukiQ0 s + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hx_p2 :
        (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ 2 =
          (suzukiX K s) ^ (2 * suzukiQ0 s + 2) := by
      rw [← pow_add]
    have hy_p1 :
        (suzukiY K s) ^ (2 * suzukiQ0 s + 2) =
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ 2 := by
      rw [← pow_add]
    have hy_p2 :
        (suzukiY K s) ^ (4 * suzukiQ0 s) =
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s) := by
      rw [← pow_add, two_mul]; congr 1; ring
    have hmul_cancel :
        (suzukiX K s) ^ (2 * suzukiQ0 s + 2) *
            ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s)) +
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ (4 * suzukiQ0 s + 2) = 0 := by
      have he :
          (suzukiX K s) ^ (2 * suzukiQ0 s + 2) * (suzukiX K s) ^ (2 * suzukiQ0 s) =
            (suzukiX K s) ^ (4 * suzukiQ0 s + 2) := by
        rw [← pow_add]; congr 1; ring
      rw [← mul_assoc, he, mul_comm ((suzukiY K s) ^ (2 * suzukiQ0 s)) _]
      exact CharTwo.add_self_eq_zero _
    dsimp only [suzukiH]
    rw [hy_p1, hy_p2]
    calc
      suzukiX K s * suzukiY K s *
            ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
              (suzukiY K s) ^ 2 + (suzukiX K s) ^ (4 * suzukiQ0 s + 2)) +
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ 2 +
          (suzukiX K s) ^ (2 * suzukiQ0 s) *
            ((suzukiX K s) ^ 2 * (suzukiY K s) ^ 2 + (suzukiX K s) ^ (4 * suzukiQ0 s + 4) +
              (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s))
          = suzukiX K s * suzukiY K s *
              ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
                (suzukiY K s) ^ 2 + (suzukiX K s) ^ (4 * suzukiQ0 s + 2)) +
            (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ 2 +
            ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ 2) * (suzukiY K s) ^ 2 +
            (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ (4 * suzukiQ0 s + 4) +
            (suzukiX K s) ^ (2 * suzukiQ0 s) *
              ((suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s)) +
            ((suzukiX K s) ^ (2 * suzukiQ0 s + 2) *
                ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s)) +
              (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ (4 * suzukiQ0 s + 2)) := by
                rw [hmul_cancel, add_zero]; ring
      _ = _ := by rw [hx_p1, hx_p2]; ring
  dsimp only
  have hh_pow : (suzukiH K s) ^ (2 * suzukiQ0 s + 2) =
      (suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2 := pow_add _ _ _
  have hden_ne : (suzukiH K s) ^ (2 * suzukiQ0 s + 2) ≠ 0 := pow_ne_zero _ hh0
  apply mul_right_cancel₀ hden_ne
  rw [add_mul, add_mul, div_pow, div_pow, div_mul_cancel₀ _ hden_ne, hh_pow]
  have ht1 :
      (suzukiY K s / suzukiH K s) * (suzukiX K s / suzukiH K s) *
          ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2) =
        suzukiX K s * suzukiY K s * (suzukiH K s) ^ (2 * suzukiQ0 s) := by
    rw [div_mul_div_comm, ← sq, mul_comm ((suzukiH K s) ^ (2 * suzukiQ0 s)),
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hh0)]
    ring
  have ht3 :
      (suzukiX K s) ^ (2 * suzukiQ0 s) / (suzukiH K s) ^ (2 * suzukiQ0 s) *
          ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2) =
        (suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh0)]
  have hrhs :
      (suzukiH K s)⁻¹ * ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2) =
        suzukiH K s * (suzukiH K s) ^ (2 * suzukiQ0 s) := by
    rw [show (suzukiH K s)⁻¹ * ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ 2) =
        (suzukiH K s)⁻¹ * suzukiH K s * (suzukiH K s * (suzukiH K s) ^ (2 * suzukiQ0 s)) by ring,
      inv_mul_cancel₀ hh0, one_mul]
  rw [ht1, ht3, hrhs]
  exact hnum

/-- Key curve-preservation identity for $\psi(x) = y/h, \psi(y) = x/h$:
$(x/h)^q + (x/h) = (y/h)^{2 q_0} ((y/h)^q + (y/h))$. -/
private lemma suzukiInvolution_curve_eq (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    let u := suzukiY K s / suzukiH K s
    let v := suzukiX K s / suzukiH K s
    v ^ suzukiQ s + v = u ^ (2 * suzukiQ0 s) * (u ^ suzukiQ s + u) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hcharS : CharP (SuzukiFunctionField K s) 2 :=
    charP_of_injective_algebraMap (algebraMap K (SuzukiFunctionField K s)).injective 2
  have hh0 : suzukiH K s ≠ 0 := suzukiH_ne_zero hs
  -- Key factorization: x * h^(2q₀) + y^(2q₀+1) = (y + x^(2q₀+1)) * h.
  have hfac :
      suzukiX K s * (suzukiH K s) ^ (2 * suzukiQ0 s) + (suzukiY K s) ^ (2 * suzukiQ0 s + 1) =
        (suzukiY K s + (suzukiX K s) ^ (2 * suzukiQ0 s + 1)) * suzukiH K s := by
    rw [suzukiH_pow_two_mul_q0 hs hcard]
    dsimp only [suzukiH]
    have he1 : suzukiX K s * (suzukiX K s) ^ (2 * suzukiQ0 s) =
        (suzukiX K s) ^ (2 * suzukiQ0 s + 1) := by rw [pow_succ']
    have he2 : suzukiX K s * (suzukiX K s) ^ (4 * suzukiQ0 s + 2) =
        (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; ring
    have he3 : (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * suzukiX K s =
        (suzukiX K s) ^ (2 * suzukiQ0 s + 2) := by rw [← pow_succ]
    have he4 : (suzukiY K s) ^ (2 * suzukiQ0 s + 1) =
        suzukiY K s * (suzukiY K s) ^ (2 * suzukiQ0 s) := by rw [pow_succ']
    have hcancel :
        suzukiY K s * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
          (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s * suzukiY K s) = 0 := by
      calc
        suzukiY K s * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
            (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s * suzukiY K s)
            = suzukiY K s * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
                suzukiY K s * ((suzukiX K s) ^ (2 * suzukiQ0 s + 1) * suzukiX K s) := by ring
        _ = suzukiY K s * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
              suzukiY K s * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) := by rw [he3]
        _ = 0 := CharTwo.add_self_eq_zero _
    rw [mul_add, mul_add, he2, ← mul_assoc, he1, he4]
    calc
      (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
          suzukiX K s * (suzukiY K s) ^ 2 +
          (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
          suzukiY K s * (suzukiY K s) ^ (2 * suzukiQ0 s)
          = (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
              suzukiX K s * (suzukiY K s) ^ 2 +
              (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
              suzukiY K s * (suzukiY K s) ^ (2 * suzukiQ0 s) +
              (suzukiY K s * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
                (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s * suzukiY K s)) := by
                  rw [hcancel, add_zero]
      _ = _ := by ring
  -- Second identity: (y + x^(2q₀+1)) * h^q = x^q * h^(2q₀) + y^(2q₀) * y^q.
  have hmain :
      (suzukiY K s + (suzukiX K s) ^ (2 * suzukiQ0 s + 1)) * (suzukiH K s) ^ suzukiQ s =
        (suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) +
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s := by
    rw [suzukiH_pow_q hs hcard, suzukiH_pow_two_mul_q0 hs hcard, suzukiY_pow_suzukiQ hs hcard]
    have hx1 :
        (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s) ^ suzukiQ s =
          (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) := by
      rw [← pow_add]; congr 1; ring
    have hx2 :
        (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) =
          (suzukiX K s) ^ suzukiQ s * (suzukiX K s) ^ (4 * suzukiQ0 s + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hx3 :
        (suzukiX K s) ^ suzukiQ s * (suzukiX K s) ^ (2 * suzukiQ0 s) =
          (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s) := by
      rw [← pow_add]
    have hcancel_lhs :
        suzukiY K s * (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) +
          (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * ((suzukiX K s) ^ suzukiQ s * suzukiY K s) = 0 := by
      rw [← mul_assoc, hx1, mul_comm _ (suzukiY K s)]
      exact CharTwo.add_self_eq_zero _
    have hcancel_rhs :
        (suzukiX K s) ^ suzukiQ s *
            ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s)) +
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s) = 0 := by
      rw [← mul_assoc, hx3, mul_comm ((suzukiY K s) ^ (2 * suzukiQ0 s)) _]
      exact CharTwo.add_self_eq_zero _
    calc
      (suzukiY K s + (suzukiX K s) ^ (2 * suzukiQ0 s + 1)) *
          ((suzukiX K s) ^ suzukiQ s * suzukiY K s +
            (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) + (suzukiY K s) ^ (2 * suzukiQ0 s))
          = (suzukiX K s) ^ suzukiQ s * (suzukiY K s) ^ 2 +
              (suzukiY K s) ^ (2 * suzukiQ0 s) * suzukiY K s +
              (suzukiX K s) ^ (2 * suzukiQ0 s + 1) *
                (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) +
              (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
              (suzukiY K s * (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s + 1) +
                (suzukiX K s) ^ (2 * suzukiQ0 s + 1) *
                  ((suzukiX K s) ^ suzukiQ s * suzukiY K s)) := by ring
      _ = (suzukiX K s) ^ suzukiQ s * (suzukiY K s) ^ 2 +
            (suzukiY K s) ^ (2 * suzukiQ0 s) * suzukiY K s +
            (suzukiX K s) ^ suzukiQ s * (suzukiX K s) ^ (4 * suzukiQ0 s + 2) +
            (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiY K s) ^ (2 * suzukiQ0 s) := by
              rw [hcancel_lhs, add_zero, hx2]
      _ = (suzukiX K s) ^ suzukiQ s * (suzukiY K s) ^ 2 +
            (suzukiY K s) ^ (2 * suzukiQ0 s) * suzukiY K s +
            (suzukiX K s) ^ suzukiQ s * (suzukiX K s) ^ (4 * suzukiQ0 s + 2) +
            (suzukiX K s) ^ (2 * suzukiQ0 s + 1) * (suzukiY K s) ^ (2 * suzukiQ0 s) +
            ((suzukiX K s) ^ suzukiQ s *
                ((suzukiX K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ (2 * suzukiQ0 s)) +
              (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiX K s) ^ (suzukiQ s + 2 * suzukiQ0 s)) := by
                rw [hcancel_rhs, add_zero]
      _ = _ := by ring
  -- Combine hfac and hmain and clear denominators.
  have hcomb :
      ((suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) +
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s) * suzukiH K s =
        (suzukiX K s * (suzukiH K s) ^ (2 * suzukiQ0 s) +
          (suzukiY K s) ^ (2 * suzukiQ0 s + 1)) * (suzukiH K s) ^ suzukiQ s := by
    rw [hfac, ← hmain]
    ring
  dsimp only
  have h1 :
      (suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) * suzukiH K s +
          suzukiX K s * (suzukiH K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) =
        (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s * suzukiH K s +
          (suzukiY K s) ^ (2 * suzukiQ0 s + 1) * (suzukiH K s) ^ suzukiQ s := by
    have hdiff :
        ((suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) * suzukiH K s +
          suzukiX K s * (suzukiH K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s)) +
        ((suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s * suzukiH K s +
          (suzukiY K s) ^ (2 * suzukiQ0 s + 1) * (suzukiH K s) ^ suzukiQ s) = 0 := by
      calc
        _ = ((suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) +
              (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s) * suzukiH K s +
            (suzukiX K s * (suzukiH K s) ^ (2 * suzukiQ0 s) +
              (suzukiY K s) ^ (2 * suzukiQ0 s + 1)) * (suzukiH K s) ^ suzukiQ s := by ring
        _ = _ + _ := by rw [hcomb]
        _ = 0 := CharTwo.add_self_eq_zero _
    have := congrArg (· +
      ((suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s * suzukiH K s +
        (suzukiY K s) ^ (2 * suzukiQ0 s + 1) * (suzukiH K s) ^ suzukiQ s)) hdiff
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
  have hden_ne :
      (suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hh0)) hh0
  apply mul_right_cancel₀ hden_ne
  have hlhs :
      ((suzukiX K s / suzukiH K s) ^ suzukiQ s + suzukiX K s / suzukiH K s) *
          ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s) =
        (suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) * suzukiH K s +
          suzukiX K s * (suzukiH K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) := by
    rw [add_mul, div_pow]
    have hA :
        (suzukiX K s) ^ suzukiQ s / (suzukiH K s) ^ suzukiQ s *
            ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s) =
          (suzukiX K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) * suzukiH K s := by
      rw [show (suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s =
          (suzukiH K s) ^ suzukiQ s * ((suzukiH K s) ^ (2 * suzukiQ0 s) * suzukiH K s) by ring,
        ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh0), mul_assoc]
    have hB :
        suzukiX K s / suzukiH K s *
            ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s) =
          suzukiX K s * (suzukiH K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s) := by
      rw [show (suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s =
          suzukiH K s * ((suzukiH K s) ^ suzukiQ s * (suzukiH K s) ^ (2 * suzukiQ0 s)) by ring,
        ← mul_assoc, div_mul_cancel₀ _ hh0, mul_assoc]
    rw [hA, hB]
  have hrhs :
      (suzukiY K s / suzukiH K s) ^ (2 * suzukiQ0 s) *
          ((suzukiY K s / suzukiH K s) ^ suzukiQ s + suzukiY K s / suzukiH K s) *
          ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s) =
        (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s * suzukiH K s +
          (suzukiY K s) ^ (2 * suzukiQ0 s + 1) * (suzukiH K s) ^ suzukiQ s := by
    rw [div_pow, div_pow, mul_add, add_mul]
    have hC :
        (suzukiY K s) ^ (2 * suzukiQ0 s) / (suzukiH K s) ^ (2 * suzukiQ0 s) *
            ((suzukiY K s) ^ suzukiQ s / (suzukiH K s) ^ suzukiQ s) *
            ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s) =
          (suzukiY K s) ^ (2 * suzukiQ0 s) * (suzukiY K s) ^ suzukiQ s * suzukiH K s := by
      rw [div_mul_div_comm, ← mul_assoc,
        div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hh0))]
    have hD :
        (suzukiY K s) ^ (2 * suzukiQ0 s) / (suzukiH K s) ^ (2 * suzukiQ0 s) *
            (suzukiY K s / suzukiH K s) *
            ((suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s) =
          (suzukiY K s) ^ (2 * suzukiQ0 s + 1) * (suzukiH K s) ^ suzukiQ s := by
      rw [div_mul_div_comm, ← pow_succ,
        show (suzukiH K s) ^ (2 * suzukiQ0 s) * (suzukiH K s) ^ suzukiQ s * suzukiH K s =
          ((suzukiH K s) ^ (2 * suzukiQ0 s) * suzukiH K s) * (suzukiH K s) ^ suzukiQ s by ring,
        ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hh0) hh0)]
    rw [hC, hD]
  rw [hlhs, hrhs]
  exact h1

/-- Transcendence of $y / h$ over $K$ inside $S$. -/
private lemma aeval_suzukiY_div_suzukiH_ne_zero (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    {p : Polynomial K} (hp : p ≠ 0) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    Polynomial.aeval (suzukiY K s / suzukiH K s) p ≠ 0 := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  intro hzero
  let u : SuzukiFunctionField K s := suzukiY K s / suzukiH K s
  let v : SuzukiFunctionField K s := suzukiX K s / suzukiH K s
  have hu_alg : IsAlgebraic K u := ⟨p, hp, hzero⟩
  have hu_int : IsIntegral K u := hu_alg.isIntegral
  -- v is integral over K(u) because v^q + v - u^(2q₀)(u^q + u) = 0.
  let E := IntermediateField.adjoin K ({u} : Set (SuzukiFunctionField K s))
  have hfinE : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hu_int
  have hv_intE : IsIntegral E v := by
    let uE : E := ⟨u, IntermediateField.subset_adjoin K _ (Set.mem_singleton u)⟩
    let Q : Polynomial E :=
      Polynomial.X ^ suzukiQ s + Polynomial.X -
        Polynomial.C (uE ^ (2 * suzukiQ0 s) * (uE ^ suzukiQ s + uE))
    have hQ_monic : Q.Monic := by
      have hq : 2 ≤ suzukiQ s := by
        have := suzukiQ_ge_eight hs
        omega
      have h1 : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial E).Monic :=
        (Polynomial.monic_X_pow (suzukiQ s)).add_of_left
          (by rw [Polynomial.degree_X,
            Polynomial.degree_X_pow]; exact_mod_cast (show 1 < suzukiQ s by omega))
      have hdeg1 : (Polynomial.X ^ suzukiQ s + Polynomial.X : Polynomial E).degree =
          (suzukiQ s : WithBot ℕ) := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow _
        · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact_mod_cast (show 1 < suzukiQ s by omega)
      exact h1.sub_of_left (by
        rw [hdeg1]
        exact lt_of_le_of_lt Polynomial.degree_C_le
          (by exact_mod_cast (show 0 < suzukiQ s by omega)))
    refine ⟨Q, hQ_monic, ?_⟩
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr (suzukiInvolution_curve_eq hs hcard)
  let F := IntermediateField.adjoin E ({v} : Set (SuzukiFunctionField K s))
  have hfinF_E : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional hv_intE
  have hfinF_K : FiniteDimensional K F := Module.Finite.trans E F
  have hu_mem : u ∈ F :=
    IntermediateField.algebraMap_mem F ⟨u,
      IntermediateField.subset_adjoin K _ (Set.mem_singleton u)⟩
  have hv_mem : v ∈ F := IntermediateField.subset_adjoin E _ (Set.mem_singleton v)
  have hh_inv_mem : (suzukiH K s)⁻¹ ∈ F := by
    have hev : u * v + u ^ (2 * suzukiQ0 s + 2) + v ^ (2 * suzukiQ0 s) = (suzukiH K s)⁻¹ :=
      suzukiH_involution_eval hs hcard
    rw [← hev]
    exact F.add_mem
      (F.add_mem (F.mul_mem hu_mem hv_mem) (pow_mem hu_mem (2 * suzukiQ0 s + 2)))
      (pow_mem hv_mem (2 * suzukiQ0 s))
  have hh_mem : suzukiH K s ∈ F := by
    have := F.inv_mem hh_inv_mem
    rwa [inv_inv] at this
  have hx_mem : suzukiX K s ∈ F := by
    have hmul : v * suzukiH K s = suzukiX K s := div_mul_cancel₀ _ (suzukiH_ne_zero hs)
    rw [← hmul]
    exact F.mul_mem hv_mem hh_mem
  have hx_int : IsIntegral K (⟨suzukiX K s, hx_mem⟩ : F) := Algebra.IsIntegral.isIntegral _
  have hx_alg : IsAlgebraic K (suzukiX K s) := (hx_int.map (F.val.restrictScalars K)).isAlgebraic
  obtain ⟨r, hr0, hr_eval⟩ := hx_alg
  have hr_rat : algebraMap (Polynomial K) (RatFunc K) r = 0 := by
    apply (AdjoinRoot.of (suzukiPoly K s)).injective
    rw [map_zero, ← hr_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hr_sum :
        AdjoinRoot.of (suzukiPoly K s) (algebraMap (Polynomial K) (RatFunc K) r) =
          ∑ k ∈ Finset.range (r.natDegree + 1),
            algebraMap K (SuzukiFunctionField K s) (r.coeff k) * (suzukiX K s) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_range r]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        suzukiX_eq, AdjoinRoot.algebraMap_eq']
      rfl
    exact hr_sum
  exact hr0 (RatFunc.algebraMap_injective K (by simpa only [map_zero] using hr_rat))

private noncomputable def suzukiInvolutionBaseHom (hs : 1 ≤ s)
    (hcard : Fintype.card K = suzukiQ s) :
    RatFunc K →+* SuzukiFunctionField K s :=
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K))
    (g := (Polynomial.aeval (suzukiY K s / suzukiH K s)).toRingHom)
    (fun y ↦ (aeval_suzukiY_div_suzukiH_ne_zero hs hcard (nonZeroDivisors.ne_zero y.2)).isUnit)

private lemma suzukiInvolutionBaseHom_X (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    suzukiInvolutionBaseHom hs hcard RatFunc.X = suzukiY K s / suzukiH K s := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hX : (RatFunc.X : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) Polynomial.X := rfl
  rw [hX, suzukiInvolutionBaseHom, IsLocalization.lift_eq]
  simp

private lemma suzukiInvolutionBaseHom_C (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (c : K) :
    suzukiInvolutionBaseHom hs hcard (RatFunc.C c) = algebraMap K (SuzukiFunctionField K s) c := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hC : RatFunc.C c = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := rfl
  rw [hC, suzukiInvolutionBaseHom, IsLocalization.lift_eq]
  simp

private lemma suzukiInvolution_eval_zero (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    Polynomial.eval₂ (suzukiInvolutionBaseHom hs hcard) (suzukiX K s / suzukiH K s)
      (suzukiPoly K s) = 0 := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  rw [eval₂_suzukiPoly_eq_zero_iff]
  simp only [map_mul, map_pow, map_add, suzukiInvolutionBaseHom_X hs hcard]
  exact suzukiInvolution_curve_eq hs hcard

private noncomputable def suzukiInvolutionAlgHom (hs : 1 ≤ s)
    (hcard : Fintype.card K = suzukiQ s) :
    SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s :=
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  { AdjoinRoot.lift (suzukiInvolutionBaseHom hs hcard) (suzukiX K s / suzukiH K s)
      (suzukiInvolution_eval_zero hs hcard) with
    commutes' := fun c ↦ by
      rw [AdjoinRoot.algebraMap_eq']
      change AdjoinRoot.lift (suzukiInvolutionBaseHom hs hcard) (suzukiX K s / suzukiH K s)
        (suzukiInvolution_eval_zero hs hcard) (AdjoinRoot.of (suzukiPoly K s) (RatFunc.C c)) = _
      rw [AdjoinRoot.lift_of, suzukiInvolutionBaseHom_C hs hcard, AdjoinRoot.algebraMap_eq'] }

private lemma suzukiInvolutionAlgHom_suzukiX (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    suzukiInvolutionAlgHom hs hcard (suzukiX K s) = suzukiY K s / suzukiH K s := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  rw [suzukiX_eq]
  change AdjoinRoot.lift (suzukiInvolutionBaseHom hs hcard) (suzukiX K s / suzukiH K s)
    (suzukiInvolution_eval_zero hs hcard) (AdjoinRoot.of (suzukiPoly K s) RatFunc.X) = _
  rw [AdjoinRoot.lift_of, suzukiInvolutionBaseHom_X hs hcard]

private lemma suzukiInvolutionAlgHom_suzukiY (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    suzukiInvolutionAlgHom hs hcard (suzukiY K s) = suzukiX K s / suzukiH K s := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  rw [suzukiY_eq]
  change AdjoinRoot.lift (suzukiInvolutionBaseHom hs hcard) (suzukiX K s / suzukiH K s)
    (suzukiInvolution_eval_zero hs hcard) (AdjoinRoot.root (suzukiPoly K s)) = _
  exact AdjoinRoot.lift_root _

/-- The repaired involution $\psi \in \mathrm{Aut}_K(S)$ given by $\psi(x) = y / h$ and
$\psi(y) = x / h$ (`paper.md:42-50`). -/
public noncomputable def suzukiInvolution (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s :=
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  have hpsi_H : suzukiInvolutionAlgHom hs hcard (suzukiH K s) = (suzukiH K s)⁻¹ := by
    rw [suzukiH_eq]
    simp only [map_add, map_mul, map_pow, suzukiInvolutionAlgHom_suzukiX hs hcard,
      suzukiInvolutionAlgHom_suzukiY hs hcard]
    exact suzukiH_involution_eval hs hcard
  have hcomp :
      (suzukiInvolutionAlgHom hs hcard).comp (suzukiInvolutionAlgHom hs hcard) =
        AlgHom.id K (SuzukiFunctionField K s) := by
    apply suzukiFunctionField_algHom_ext hs hcard
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, suzukiInvolutionAlgHom_suzukiX hs hcard,
        map_div₀, suzukiInvolutionAlgHom_suzukiY hs hcard, hpsi_H]
      field_simp [suzukiH_ne_zero hs]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, suzukiInvolutionAlgHom_suzukiY hs hcard,
        map_div₀, suzukiInvolutionAlgHom_suzukiX hs hcard, hpsi_H]
      field_simp [suzukiH_ne_zero hs]
  AlgEquiv.ofAlgHom (suzukiInvolutionAlgHom hs hcard) (suzukiInvolutionAlgHom hs hcard)
    hcomp hcomp

/-- Action of the repaired involution $\psi$ on $x$: $\psi(x) = y / h$ (`paper.md:45`). -/
@[simp]
public theorem suzukiInvolution_suzukiX (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    suzukiInvolution hs hcard (suzukiX K s) = suzukiY K s / suzukiH K s := by
  dsimp only
  exact suzukiInvolutionAlgHom_suzukiX hs hcard

/-- Action of the repaired involution $\psi$ on $y$: $\psi(y) = x / h$ (repair of `paper.md:46`). -/
@[simp]
public theorem suzukiInvolution_suzukiY (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    suzukiInvolution hs hcard (suzukiY K s) = suzukiX K s / suzukiH K s := by
  dsimp only
  exact suzukiInvolutionAlgHom_suzukiY hs hcard

/-- Action of $\psi$ on $h$: $\psi(h) = h^{-1}$. -/
@[simp]
public theorem suzukiInvolution_suzukiH (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
    suzukiInvolution hs hcard (suzukiH K s) = (suzukiH K s)⁻¹ := by
  dsimp only
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  rw [suzukiH_eq]
  simp only [map_add, map_mul, map_pow, suzukiInvolution_suzukiX hs hcard,
    suzukiInvolution_suzukiY hs hcard]
  exact suzukiH_involution_eval hs hcard

/-- $\psi$ is an involution: $\psi^2 = 1$ (`paper.md:42`). -/
public theorem suzukiInvolution_mul_self (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    suzukiInvolution (K := K) (s := s) hs hcard *
      suzukiInvolution (K := K) (s := s) hs hcard = 1 := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  ext z
  exact congrArg (fun f : SuzukiFunctionField K s →ₐ[K] SuzukiFunctionField K s ↦ f z)
    (suzukiFunctionField_algHom_ext hs hcard
      (φ₁ := (suzukiInvolution hs hcard * suzukiInvolution hs hcard).toAlgHom)
      (φ₂ := AlgHom.id K (SuzukiFunctionField K s))
      (by
        change suzukiInvolution hs hcard (suzukiInvolution hs hcard (suzukiX K s)) = suzukiX K s
        rw [suzukiInvolution_suzukiX hs hcard, map_div₀, suzukiInvolution_suzukiY hs hcard,
          suzukiInvolution_suzukiH hs hcard]
        field_simp [suzukiH_ne_zero hs])
      (by
        change suzukiInvolution hs hcard (suzukiInvolution hs hcard (suzukiY K s)) = suzukiY K s
        rw [suzukiInvolution_suzukiY hs hcard, map_div₀, suzukiInvolution_suzukiX hs hcard,
          suzukiInvolution_suzukiH hs hcard]
        field_simp [suzukiH_ne_zero hs]))

/-- $\psi \notin A(P_\infty)$: $\psi$ does not belong to the decomposition subgroup. -/
public theorem suzukiInvolution_not_mem_range_decompAut (hs : 1 ≤ s)
    (hcard : Fintype.card K = suzukiQ s) :
    suzukiInvolution (K := K) (s := s) hs hcard ∉
      Set.range (decompAutHom (K := K) (s := s) hs hcard) := by
  let _ : Field (SuzukiFunctionField K s) := suzukiFunctionFieldField hs hcard
  rintro ⟨g, hg⟩
  have hx := congrArg (fun e : SuzukiFunctionField K s ≃ₐ[K] SuzukiFunctionField K s ↦
    e (suzukiX K s)) hg
  simp only [decompAutHom_apply, decompAut_suzukiX, suzukiInvolution_suzukiX] at hx
  let r : RatFunc K := algebraMap K (RatFunc K) (g.a : K) * RatFunc.X + algebraMap K (RatFunc K) g.b
  have hmul : AdjoinRoot.of (suzukiPoly K s) r * suzukiH K s = suzukiY K s := by
    have hr_eq : AdjoinRoot.of (suzukiPoly K s) r = suzukiY K s / suzukiH K s := by
      dsimp only [r]
      rw [map_add, map_mul]
      simpa only [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, suzukiX_eq] using hx
    rw [hr_eq, div_mul_cancel₀ _ (suzukiH_ne_zero hs)]
  have hlin :
      AdjoinRoot.of (suzukiPoly K s) (r * RatFunc.X ^ (2 * suzukiQ0 s + 2)) +
        AdjoinRoot.of (suzukiPoly K s) (r * RatFunc.X - 1) * suzukiY K s +
        AdjoinRoot.of (suzukiPoly K s) r * (suzukiY K s) ^ (2 * suzukiQ0 s) = 0 := by
    simp only [map_mul, map_pow, map_sub, map_one, ← suzukiX_eq]
    calc
      AdjoinRoot.of (suzukiPoly K s) r * (suzukiX K s) ^ (2 * suzukiQ0 s + 2) +
          (AdjoinRoot.of (suzukiPoly K s) r * suzukiX K s - 1) * suzukiY K s +
          AdjoinRoot.of (suzukiPoly K s) r * (suzukiY K s) ^ (2 * suzukiQ0 s)
          = AdjoinRoot.of (suzukiPoly K s) r * suzukiH K s - suzukiY K s := by
              rw [suzukiH_eq]; ring
      _ = 0 := sub_eq_zero.mpr hmul
  have hr0 : r = 0 := (suzukiY_pow_linear_eq_zero hs hlin).2.2
  have hpoly0 : Polynomial.C (g.a : K) * Polynomial.X + Polynomial.C g.b = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_add, map_mul, map_zero]
    exact hr0
  have ha0 : (g.a : K) = 0 := by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly0
    simp at this
  exact g.a.ne_zero ha0


end SuzukiInvolution

end Papers.arxiv_2504_07318

end
