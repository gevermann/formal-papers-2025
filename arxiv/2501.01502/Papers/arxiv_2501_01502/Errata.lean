module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Willenborg,
   "Block components of generalized quaternion group codes",
   arXiv:2501.01502 (v1), https://arxiv.org/abs/2501.01502. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01502.InducedCodes

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Formalized Source Discrepancies and Counterexamples (`arXiv:2501.01502v1`)

This module formalizes concrete counterexamples on genuine carriers (satisfying every standing
assumption of the paper) together with references to the repaired theorems for the six errata
identified in the compiled source of Nadja Willenborg, *"Block components of generalized
quaternion group codes"* (`arXiv:2501.01502v1`,
`CBCrypto_the_really_current_filenew.tex`):

1. **Erratum 1 (Section 1, Eq. `\eqref{eq:genidem}`, line 237)**:
   The formula $e_g(x) = -\frac{[(g(x)^*)']^*}{2n} \cdot \frac{x^{2n} - 1}{g(x)}$ is not
   idempotent for $g(x) = x - 1$ over $\mathbb{F}_3$ ($n = 1$) and degenerates when $(g^*)'(0) = 0$
   (e.g. $g(x) = x^2 + 1$ over $\mathbb{F}_5$, $n = 2$). Repaired by
   `Papers.arxiv_2501_01502.genIdem` (`Papers.arxiv_2501_01502.genIdem_isIdempotentElem`,
   `Papers.arxiv_2501_01502.ideal_span_genIdem`).
2. **Erratum 2 (Section 1, line 320)**:
   Setting $B_i = \mathbb{F}_q \oplus \mathbb{F}_q$ for $1 \le i \le \mu(n)$ fails when $n$ is odd
   and $q \equiv 3 \pmod 4$ (e.g. $\mathbb{F}_7[Q_{12}]$, $n = 3$), where $-1$ is not a square in
   $\mathbb{F}_q$ and $B_1 \simeq \mathbb{F}_q[y]/(y^2 + 1)$ is a field admitting no ring
   homomorphism to $\mathbb{F}_q \oplus \mathbb{F}_q$. Repaired by
   `Papers.arxiv_2501_01502.BlockAlgB` (`Papers.arxiv_2501_01502.blockAlgBEquivQuad`,
   `Papers.arxiv_2501_01502.wedderburnEquiv`).
3. **Erratum 3 (Section 2, line 412, and Theorem 2.1 `(iv)`–`(v)`, lines 377–397)**:
   The partition of unity on line 412 writes $-$ signs before the $g_i$ and $g_i^*$ sums instead of
   $+$ signs, and Theorem 2.1 `(iv)`–`(v)` writes $\psi_i = -e_{g_i}(x)$ instead of $+e_{g_i}(x)$
   (refuted on $\mathbb{F}_5[Q_4]$ with $\lambda = 1$) and omits
   $e_{g_i}(x)$ multiplying $y$ in the $q \equiv 1 \pmod 4$ split formulas. Repaired by
   `Papers.arxiv_2501_01502.sum_idem_eq_one`,
   `Papers.arxiv_2501_01502.main_theorem_part4_of_isSquare`,
   `Papers.arxiv_2501_01502.main_theorem_part4_of_not_isSquare`, and
   `Papers.arxiv_2501_01502.main_theorem_part5`.
4. **Erratum 4 (Theorem 2.1 `(ii)` and `(v)`, lines 363–367 and 393–397)**:
   Claiming $C_j \in \{0, A_j\}$ for $\delta(n) + 1 \le j \le r$ and $C'_i \in \{0, B_i\}$ for
   $\mu(n) + 1 \le i \le t$ overlooks rank-1 idempotents in $\mathrm{Mat}_2(F_j)$ and
   $\mathrm{Mat}_2(L_i)$ (refuted on $\mathbb{F}_5[Q_{12}]$, $n = 3$, where $r = t = 2$).
   Repaired by `Papers.arxiv_2501_01502.main_theorem_part2` and
   `Papers.arxiv_2501_01502.main_theorem_part5`.
5. **Erratum 5 (Theorem 2.1 `(iii)` and `(vi)`, lines 368–376, 398–407, 434–437)**:
   The first branch omits the $\det = 0$ condition (refuted on $\mathbb{F}_5[Q_8]$, $n = 2$,
   with $\lambda = 1$), the fourth branch writes $\tilde{u}_j = e_{f_j}(x)$ and
   $\tilde{u}_i = e_{g_i}(x)$ instead of $e_{f_j^*}(x)$ and $e_{g_i^*}(x)$, and `(vi)` has a
   sign error in the $(0, 1)$-entry of $\eta_i(\lambda)$ giving
   $J_i(\tilde{v}_i(\beta_i^{-1}), -u_i(\beta_i))$ instead of
   $J_i(\tilde{v}_i(\beta_i^{-1}), +u_i(\beta_i))$ (refuted by a rank-1 idempotent in
   $\mathbb{F}_5[Q_8]$). Repaired by `Papers.arxiv_2501_01502.main_theorem_part3` and
   `Papers.arxiv_2501_01502.main_theorem_part6`.
6. **Erratum 6 (Section 3, Lemma 3.1 item 4, lines 491–492)**:
   The second display for $\hat{e}_{\hat{g}_i^*}(x^\ell)$ simultaneously swaps
   $e_{f_j} \leftrightarrow e_{f_j^*}$ and $e_{g_j} \leftrightarrow e_{g_j^*}$ while also
   replacing $\hat{g}_i(x^\ell)$ by $\hat{g}_i^*(x^\ell)$ in the divisibility predicates,
   evaluating to $\hat{e}_{\hat{g}_i}(x^\ell) \neq \hat{e}_{\hat{g}_i^*}(x^\ell)$ (refuted on
   $\mathbb{F}_5[Q_8]$, $n = 2$, $\ell = 1$). Repaired by
   `Papers.arxiv_2501_01502.lem_idem_g_pair`.
-/

@[expose] public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

local instance instFactPrime5Errata : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7Errata : Fact (Nat.Prime 7) := ⟨by decide⟩

section Erratum1

/-- The literal formula written in Equation `\eqref{eq:genidem}` (line 237) of the paper:
$e_g(x) = -\frac{[(g(x)^*)']^*}{2n} \cdot \frac{x^{2n} - 1}{g(x)} \bmod (x^m - 1)$. -/
noncomputable def paperEqGenIdem (F : Type*) [Field F] (m : ℕ) (g : F[X]) :
    CyclicQuotAlgebra F m :=
  cyclicMk F m (-Polynomial.C (m : F)⁻¹ * reciprocal ((reciprocal g).derivative) *
    ((Polynomial.X ^ m - 1) / g))

private lemma cyclicMk_eq_iff {F : Type*} [Field F] {m : ℕ} {p q : F[X]} :
    cyclicMk F m p = cyclicMk F m q ↔ Polynomial.X ^ m - 1 ∣ p - q := by
  rw [cyclicMk_def, cyclicMk_def, Ideal.Quotient.eq, Ideal.mem_span_singleton]

private lemma not_dvd_of_ne_zero_of_natDegree_lt {F : Type*} [Field F] {a b : F[X]}
    (hb : b ≠ 0) (hlt : b.natDegree < a.natDegree) : ¬ (a ∣ b) := by
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hb
  omega

/-- **Erratum 1 (counterexample 1, non-idempotence)**: over $\mathbb{F}_3$ with $n = 1$
($m = 2n = 2$, $\gcd(4n, 3) = 1$), for the monic divisor $g(x) = x - 1 \mid x^2 - 1$, Equation
`\eqref{eq:genidem}` evaluates to $x + 1 \bmod (x^2 - 1)$, whose square is
$2x + 2 \not\equiv x + 1 \pmod{x^2 - 1}$. -/
theorem erratum1_not_idempotent_zmod3 :
    let g : (ZMod 3)[X] := Polynomial.X - 1
    ((4 * 1 : ℕ) : ZMod 3) ≠ 0 ∧ g.Monic ∧ g ∣ Polynomial.X ^ 2 - 1 ∧
      ¬ IsIdempotentElem (paperEqGenIdem (ZMod 3) 2 g) := by
  refine ⟨by decide, Polynomial.monic_X_sub_C 1,
    ⟨Polynomial.X + 1, by ring⟩, ?_⟩
  have hdiv : ((Polynomial.X : (ZMod 3)[X]) ^ 2 - 1) / (Polynomial.X - 1) = Polynomial.X + 1 := by
    have hmul : (Polynomial.X - 1 : (ZMod 3)[X]) * (Polynomial.X + 1) = Polynomial.X ^ 2 - 1 := by
      ring
    rw [← hmul, mul_div_cancel_left₀ _ (Polynomial.X_sub_C_ne_zero 1)]
  have hder : (reciprocal ((Polynomial.X : (ZMod 3)[X]) - 1)).derivative = 1 := by
    rw [reciprocal_X_sub_one, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, sub_zero]
  have hinv : -((2 : ℕ) : ZMod 3)⁻¹ = 1 := by
    rw [Nat.cast_ofNat, inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 3) * 2 = 1)]
    decide
  have heq : paperEqGenIdem (ZMod 3) 2 (Polynomial.X - 1) =
      cyclicMk (ZMod 3) 2 (Polynomial.X + 1) := by
    dsimp only [paperEqGenIdem]
    rw [hdiv, hder, reciprocal_one, mul_one, ← Polynomial.C_neg, hinv, Polynomial.C_1, one_mul]
  intro hidem
  have hsq : cyclicMk (ZMod 3) 2 ((Polynomial.X + 1) ^ 2) =
      cyclicMk (ZMod 3) 2 (Polynomial.X + 1) := by
    rw [map_pow, ← heq, sq]
    exact hidem.eq
  rw [cyclicMk_eq_iff] at hsq
  have hdiff : ((Polynomial.X : (ZMod 3)[X]) + 1) ^ 2 - (Polynomial.X + 1) =
      (Polynomial.X ^ 2 - 1) + (Polynomial.X + 1) := by
    ring
  rw [hdiff, dvd_add_self_left] at hsq
  have hne : (Polynomial.X : (ZMod 3)[X]) + 1 ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_add_C_ne_zero 1
  have hdeg : ((Polynomial.X : (ZMod 3)[X]) + 1).natDegree <
      ((Polynomial.X : (ZMod 3)[X]) ^ 2 - 1).natDegree := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_pow_sub_C]
    omega
  exact not_dvd_of_ne_zero_of_natDegree_lt hne hdeg hsq

/-- **Erratum 1 (counterexample 2, vanishing constant term & degenerate zero output)**: over
$\mathbb{F}_5$ with $n = 2$ ($m = 2n = 4$, $\gcd(8, 5) = 1$), for $g(x) = x^2 + 1 \mid x^4 - 1$,
$(g^*)'(x) = 2x$ has constant term $0$ (outside the domain $h(0) \neq 0$ of $[\cdot]^*$), and
the totalized formula yields $0$ rather than a generator of $((x^4 - 1)/(x^2 + 1))$. -/
theorem erratum1_degenerate_zmod5 :
    let g : (ZMod 5)[X] := Polynomial.X ^ 2 + 1
    ((4 * 2 : ℕ) : ZMod 5) ≠ 0 ∧ g.Monic ∧ g ∣ Polynomial.X ^ 4 - 1 ∧
      (reciprocal g).derivative.coeff 0 = 0 ∧
      paperEqGenIdem (ZMod 5) 4 g = 0 := by
  have hg_mon : ((Polynomial.X : (ZMod 5)[X]) ^ 2 + 1).Monic :=
    Polynomial.monic_X_pow_add_C 1 (by omega)
  have hg_dvd : (Polynomial.X : (ZMod 5)[X]) ^ 2 + 1 ∣ Polynomial.X ^ 4 - 1 :=
    ⟨Polynomial.X ^ 2 - 1, by ring⟩
  have hrec : reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 + 1) = Polynomial.X ^ 2 + 1 :=
    reciprocal_X_pow_add_one (by omega)
  have hder : (reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 + 1)).derivative =
      2 * Polynomial.X := by
    rw [hrec]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]
  have hcoeff0 : (reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 + 1)).derivative.coeff 0 = 0 := by
    rw [hder]; simp
  refine ⟨by decide, hg_mon, hg_dvd, hcoeff0, ?_⟩
  dsimp only [paperEqGenIdem]
  have hrec0 : reciprocal ((reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 + 1)).derivative) = 0 := by
    rw [reciprocal_def, hcoeff0, inv_zero, map_zero, zero_mul]
  rw [hrec0, mul_zero, zero_mul, map_zero]

/-- **Erratum 1 (repaired)**: `Papers.arxiv_2501_01502.genIdem` is idempotent and generates
$((x^m - 1)/g(x))$ for every divisor $g \mid x^m - 1$ whenever $m > 0$ and $(m : F) \neq 0$. -/
theorem erratum1_repaired {F : Type*} [Field F] {m : ℕ} (hm : 0 < m) (hmF : (m : F) ≠ 0)
    {g : F[X]} (hg : g ∣ Polynomial.X ^ m - 1) :
    IsIdempotentElem (genIdem F m g) ∧
      Ideal.span ({genIdem F m g} : Set (CyclicQuotAlgebra F m)) =
        Ideal.span ({cyclicMk F m ((Polynomial.X ^ m - 1) / g)} : Set (CyclicQuotAlgebra F m)) :=
  ⟨genIdem_isIdempotentElem hm hmF hg, ideal_span_genIdem hm hmF hg⟩

end Erratum1

section Erratum2

/-- **Erratum 2 (counterexample)**: whenever $-1$ is not a square in $F$ (in particular, for
every finite field $\mathbb{F}_q$ with $q \equiv 3 \pmod 4$), the quadratic extension field
$F[y]/(y^2 + 1)$ (`QuadNegOneField F`) admits **no** ring homomorphism (and hence no $F$-algebra
isomorphism) to $F \times F$. In particular, for odd $n$ and $q \equiv 3 \pmod 4$, the Wedderburn
component $B_1$ of $\mathbb{F}_q[Q_{4n}]$ (`BlockAlgB S ⟨0, _⟩`) is not isomorphic to
$\mathbb{F}_q \oplus \mathbb{F}_q$. -/
theorem erratum2_no_ringHom_to_prod (F : Type*) [Field F] (hq : ¬ IsSquare (-1 : F)) :
    IsEmpty (QuadNegOneField F →+* F × F) := by
  refine ⟨fun φ ↦ hq ⟨(φ (AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1))).1, ?_⟩⟩
  have hroot : (AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1)) *
      (AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1)) + 1 = 0 := by
    have hr : Polynomial.aeval (AdjoinRoot.root ((Polynomial.X : F[X]) ^ 2 + 1))
        ((Polynomial.X : F[X]) ^ 2 + 1) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at hr; rwa [← sq]
  have hmap := congrArg (fun z : QuadNegOneField F => (φ z).1) hroot
  simp only [map_add, map_mul, map_one, map_zero, Prod.fst_add, Prod.fst_mul, Prod.fst_one] at hmap
  exact (eq_neg_of_add_eq_zero_left hmap).symm

/-- Concrete instantiation of Erratum 2 on $\mathbb{F}_7[Q_{12}]$ ($n = 3$,
$q = 7 \equiv 3 \pmod 4$, $\gcd(12, 7) = 1$, $\mu(3) = 1$): the Wedderburn block $B_1$ admits no
ring homomorphism to $\mathbb{F}_7 \times \mathbb{F}_7$. -/
theorem erratum2_counterexample_zmod7_three :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 7) 3) (h0 : 0 < S.t + S.k),
      (0 : ℕ) < mu 3 ∧ IsEmpty (BlockAlgB S ⟨0, h0⟩ →+* ZMod 7 × ZMod 7) := by
  obtain ⟨S⟩ := nonempty_split_zmod7_three
  have hmu : (0 : ℕ) < mu 3 := by rw [mu_of_odd (by decide : Odd 3)]; omega
  have h0 : 0 < S.t + S.k := lt_of_lt_of_le hmu (Nat.le_add_right_of_le S.mu_le_t)
  have hnsq : ¬ IsSquare (-1 : ZMod 7) := by
    rw [not_isSquare_neg_one_iff_natCard_mod_four (by decide)]
    simp
  let eqv := blockAlgBEquivQuad S ⟨0, h0⟩ hmu hnsq
  refine ⟨S, h0, hmu, ⟨fun ψ ↦ ?_⟩⟩
  exact (erratum2_no_ringHom_to_prod (ZMod 7) hnsq).false (ψ.comp eqv.symm.toRingHom)

/-- **Erratum 2 (repaired)**: for $i < \mu(n)$ when $-1$ is not a square in $F$,
`BlockAlgB S i` is canonically $F$-algebra isomorphic to the field `QuadNegOneField F`
($F[y]/(y^2 + 1)$). -/
noncomputable def erratum2_repaired {F : Type*} [Field F] {n : ℕ}
    (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) (hq : ¬ IsSquare (-1 : F)) :
    BlockAlgB S i ≃ₐ[F] QuadNegOneField F :=
  blockAlgBEquivQuad S i hi hq

end Erratum2

section Erratum3

private lemma genIdem_mul_eq_zero_of_monic_irreducible_ne {F : Type*} [Field F] {m : ℕ}
    (hm : 0 < m) (hmF : (m : F) ≠ 0) (h2 : (2 : F) ≠ 0) {p q : F[X]}
    (hp_mon : p.Monic) (hp_irr : Irreducible p) (hp_dvd : p ∣ Polynomial.X ^ m - 1)
    (hq_mon : q.Monic) (hq_irr : Irreducible q) (hq_dvd : q ∣ Polynomial.X ^ m - 1)
    (hne : p ≠ q) :
    genIdem F m p * genIdem F m q = 0 := by
  have hndvd : ¬ (q ∣ p) := by
    intro hdvd
    rcases hp_irr.dvd_iff.mp hdvd with hu | hassoc
    · exact hq_irr.not_isUnit hu
    · exact hne (Polynomial.eq_of_monic_of_associated hp_mon hq_mon hassoc)
  have hcop : IsCoprime p q := (hq_irr.coprime_iff_not_dvd.mpr hndvd).symm
  exact genIdem_mul_eq_zero_of_mul_dvd hm hmF h2 (hcop.mul_dvd hp_dvd hq_dvd)

/-- **Erratum 3 (counterexample 1, sign error in $\psi_i = -e_{g_i}(x)$ in Theorem 2.1 `(iv)`–`(v)`
and partition of unity on line 412)**: on $\mathbb{F}_5[Q_4]$ ($n = 1$, $q = 5 \equiv 1 \pmod 4$,
$\gcd(4, 5) = 1$, $\mu(1) = 1$) with full code $C = \mathbb{F}_5[Q_4]$ ($\lambda = 1$), the first
$B$-block satisfies $C'_1 = B_1 = \top$ and $\psi_1 = +e_{g_1}(x) \neq -e_{g_1}(x)$. Moreover, the
alternating sum on line 412 of the paper does not equal $1 \in \mathbb{F}_5[Q_4]$. -/
theorem erratum3_sign_counterexample_zmod5_one :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 1) (h0 : 0 < S.t + S.k),
      let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
      let C : Ideal (QGroupAlg (ZMod 5) 1) := Ideal.span ({(1 : QGroupAlg (ZMod 5) 1)} : Set _)
      codeBlockB (by omega) (by decide) S C i₀ = ⊤ ∧
      codePsi (1 : QGroupAlg (ZMod 5) 1) S i₀ ≠ -idemG S i₀ ∧
      ((∑ j : Fin S.r, idemF S ⟨j, Nat.lt_add_right S.s j.2⟩) +
        (∑ j : Fin S.s, (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ +
          idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) -
        (∑ i : Fin S.t, idemG S ⟨i, Nat.lt_add_right S.k i.2⟩) -
        (∑ i : Fin S.k, (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
          idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩))) ≠ 1 := by
  obtain ⟨S⟩ := nonempty_reciprocalCyclotomicSplit (ZMod 5) 1 (by omega) (by decide)
  have h2n : ((2 * 1 : ℕ) : ZMod 5) ≠ 0 := by decide
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  have hmu : (0 : ℕ) < mu 1 := by rw [mu_of_odd (by decide : Odd 1)]; omega
  have h0 : 0 < S.t + S.k := lt_of_lt_of_le hmu (Nat.le_add_right_of_le S.mu_le_t)
  let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
  have hpsi1 : codePsi (1 : QGroupAlg (ZMod 5) 1) S i₀ = idemG S i₀ := by
    rw [codePsi_def, one_mul]
  have hidem_ne : idemG S i₀ ≠ 0 := by
    intro hzero
    have hev := congrArg
      (fun x => blockAlgBEquivProd S i₀ hmu hsq (wedderburnEta (by omega) h2n S i₀ x)) hzero
    rw [blockAlgBEquivProd_wedderburnEta_idemG (by omega) h2n S i₀ hmu hsq,
      map_zero, map_zero] at hev
    exact one_ne_zero (congrArg Prod.fst hev)
  have hne_neg : codePsi (1 : QGroupAlg (ZMod 5) 1) S i₀ ≠ -idemG S i₀ := by
    rw [hpsi1]
    intro heq
    have h2 : algebraMap (ZMod 5) (QGroupAlg (ZMod 5) 1) 2 * idemG S i₀ = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        show (2 : ZMod 5) = (1 : ZMod 5) + 1 by norm_num, add_smul, one_smul]
      exact add_eq_zero_iff_eq_neg.mpr heq
    have hunit : IsUnit (algebraMap (ZMod 5) (QGroupAlg (ZMod 5) 1) 2) :=
      (isUnit_iff_ne_zero.mpr (by decide : (2 : ZMod 5) ≠ 0)).map (algebraMap (ZMod 5) _)
    exact hidem_ne (hunit.mul_right_eq_zero.mp h2)
  have h1idem : IsIdempotentElem (1 : QGroupAlg (ZMod 5) 1) := by
    rw [IsIdempotentElem, one_mul]
  have htop : codeBlockB (by omega) h2n S
      (Ideal.span ({(1 : QGroupAlg (ZMod 5) 1)} : Set _)) i₀ = ⊤ :=
    (main_theorem_part4_of_isSquare (by omega) h2n S 1 h1idem i₀ hmu hsq).1.2.2.2.mp
      hpsi1
  refine ⟨S, h0, htop, hne_neg, ?_⟩
  intro halt
  have hsum1 := sum_idem_eq_one (by omega) h2n S
  set sumF := (∑ j : Fin S.r, idemF S ⟨j, Nat.lt_add_right S.s j.2⟩) +
    (∑ j : Fin S.s, (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ +
      idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩))
  set sumG := (∑ i : Fin S.t, idemG S ⟨i, Nat.lt_add_right S.k i.2⟩) +
    (∑ i : Fin S.k, (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
      idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩))
  have hsum1' : sumF + sumG = 1 := by
    dsimp only [sumF, sumG]; rw [← add_assoc]; exact hsum1
  have halt' : sumF - sumG = 1 := by
    dsimp only [sumF, sumG]; rw [sub_add_eq_sub_sub]; exact halt
  have h2sumG : algebraMap (ZMod 5) (QGroupAlg (ZMod 5) 1) 2 * sumG = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      show (2 : ZMod 5) = (1 : ZMod 5) + 1 by norm_num, add_smul, one_smul]
    have hsub : (sumF + sumG) - (sumF - sumG) = 1 - 1 := congrArg₂ (· - ·) hsum1' halt'
    simpa [sub_self] using hsub
  have hunit : IsUnit (algebraMap (ZMod 5) (QGroupAlg (ZMod 5) 1) 2) :=
    (isUnit_iff_ne_zero.mpr (by decide : (2 : ZMod 5) ≠ 0)).map (algebraMap (ZMod 5) _)
  have hsumG0 : sumG = 0 := hunit.mul_right_eq_zero.mp h2sumG
  have hsumF1 : sumF = 1 := by simpa [hsumG0] using hsum1'
  have hprod0 : idemG S i₀ * sumF = 0 := by
    dsimp only [sumF]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ j : Fin S.r, idemG S i₀ * idemF S ⟨j, Nat.lt_add_right S.s j.2⟩ = 0 := fun j ↦ by
      rw [idemG_def, idemF_def, ← map_mul,
        genIdem_mul_eq_zero_of_monic_irreducible_ne (by omega) h2n (by decide)
          (S.g_monic i₀) (S.g_irreducible i₀) (S.g_dvd_X_pow_two_mul_sub_one i₀)
          (S.f_monic _) (S.f_irreducible _) (S.f_dvd_X_pow_two_mul_sub_one _)
          (f_ne_g_and_reciprocal_g (by omega) h2n S _ i₀).1.symm, map_zero]
    have h2 : ∀ j : Fin S.s, idemG S i₀ *
        (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ +
          idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) = 0 := fun j ↦ by
      rw [mul_add, idemG_def, idemF_def, idemFRec_def, ← map_mul, ← map_mul]
      have hrf_mem := reciprocal_f_mem_allFactorsList S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩
        (Nat.le_add_right S.r j)
      have hrf_mi := allFactorsList_monic_and_irreducible (by omega) S hrf_mem
      have hrf_dvd := allFactorsList_dvd_X_pow_sub_one S hrf_mem
      have hne_rf : S.g i₀ ≠ reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) := by
        intro heq
        have hrec := congrArg reciprocal heq
        have hf0 : (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩).coeff 0 ≠ 0 :=
          f_coeff_zero_ne_zero (by omega) S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩
        rw [reciprocal_reciprocal (S.f_monic _) hf0] at hrec
        exact (f_ne_g_and_reciprocal_g (by omega) h2n S
          ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ i₀).2 hrec.symm
      rw [genIdem_mul_eq_zero_of_monic_irreducible_ne (by omega) h2n (by decide)
          (S.g_monic i₀) (S.g_irreducible i₀) (S.g_dvd_X_pow_two_mul_sub_one i₀)
          (S.f_monic _) (S.f_irreducible _) (S.f_dvd_X_pow_two_mul_sub_one _)
          (f_ne_g_and_reciprocal_g (by omega) h2n S _ i₀).1.symm,
        genIdem_mul_eq_zero_of_monic_irreducible_ne (by omega) h2n (by decide)
          (S.g_monic i₀) (S.g_irreducible i₀) (S.g_dvd_X_pow_two_mul_sub_one i₀)
          hrf_mi.1 hrf_mi.2 hrf_dvd hne_rf,
        map_zero, add_zero]
    simp [h1, h2]
  rw [hsumF1, mul_one] at hprod0
  exact hidem_ne hprod0

/-- **Erratum 3 (counterexample 2, missing $e_{g_i}(x)$ factor multiplying $y$ in Theorem 2.1
`(iv)`, lines 380–381)**: in $\mathbb{F}_5[Q_4]$ ($n = 1$, $\sqrt{-1} = 2$), the paper's expression
$-\left(\frac{e_{g_1}(x) - 2y}{2}\right)$ does not vanish in the $A$-blocks ($\tau_1 \neq 0$),
whereas every $\psi_1 = \lambda e_{g_1}(x)$ has $\tau_1(\psi_1) = 0$. -/
theorem erratum3_missing_idem_factor_zmod5_one :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 1) (h0 : 0 < S.t + S.k) (hj0 : 0 < S.r + S.s),
      let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
      let j₀ : Fin (S.r + S.s) := ⟨0, hj0⟩
      let ePaperPlus : QGroupAlg (ZMod 5) 1 :=
        -((idemG S i₀ - algebraMap (ZMod 5) (QGroupAlg (ZMod 5) 1) 2 * qRef (ZMod 5) 1) *
          algebraMap (ZMod 5) (QGroupAlg (ZMod 5) 1) (2 : ZMod 5)⁻¹)
      (∀ lam : QGroupAlg (ZMod 5) 1,
        wedderburnTau (by omega) (by decide) S j₀ (codePsi lam S i₀) = 0) ∧
        wedderburnTau (by omega) (by decide) S j₀ ePaperPlus ≠ 0 := by
  obtain ⟨S⟩ := nonempty_reciprocalCyclotomicSplit (ZMod 5) 1 (by omega) (by decide)
  have h2n : ((2 * 1 : ℕ) : ZMod 5) ≠ 0 := by decide
  have hmu : (0 : ℕ) < mu 1 := by rw [mu_of_odd (by decide : Odd 1)]; omega
  have h0 : 0 < S.t + S.k := lt_of_lt_of_le hmu (Nat.le_add_right_of_le S.mu_le_t)
  have hj0 : 0 < S.r + S.s := lt_of_lt_of_le (delta_pos 1) (Nat.le_add_right_of_le S.delta_le_r)
  let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
  let j₀ : Fin (S.r + S.s) := ⟨0, hj0⟩
  have htau_idemG : wedderburnTau (by omega) h2n S j₀ (idemG S i₀) = 0 := by
    have h1 : wedderburnTau (by omega) h2n S j₀ (blockIdemA S j₀) = 1 := by
      rw [wedderburnTau_blockIdemA]; simp
    have h2 : blockIdemA S j₀ = idemF S j₀ :=
      blockIdemA_of_lt_r S j₀ (lt_of_lt_of_le (delta_pos 1) S.delta_le_r)
    have hmul0 : idemG S i₀ * idemF S j₀ = 0 := by
      rw [idemG_def, idemF_def, ← map_mul,
        genIdem_mul_eq_zero_of_monic_irreducible_ne (by omega) h2n (by decide)
          (S.g_monic i₀) (S.g_irreducible i₀) (S.g_dvd_X_pow_two_mul_sub_one i₀)
          (S.f_monic j₀) (S.f_irreducible j₀) (S.f_dvd_X_pow_two_mul_sub_one j₀)
          (f_ne_g_and_reciprocal_g (by omega) h2n S j₀ i₀).1.symm,
        map_zero]
    calc wedderburnTau (by omega) h2n S j₀ (idemG S i₀)
        = wedderburnTau (by omega) h2n S j₀ (idemG S i₀) *
            wedderburnTau (by omega) h2n S j₀ (blockIdemA S j₀) := by rw [h1, mul_one]
      _ = wedderburnTau (by omega) h2n S j₀ (idemG S i₀ * idemF S j₀) := by rw [← map_mul, h2]
      _ = 0 := by rw [hmul0, map_zero]
  refine ⟨S, h0, hj0, fun lam ↦ ?_, ?_⟩
  · rw [codePsi_def, map_mul, htau_idemG, mul_zero]
  · intro hzero
    dsimp only [i₀, j₀] at hzero htau_idemG
    have hqref := blockAlgAEquivProd_wedderburnTau_qRef (by omega) h2n S ⟨0, hj0⟩ (delta_pos 1)
    have hev := congrArg (blockAlgAEquivProd S ⟨0, hj0⟩ (delta_pos 1)) hzero
    simp only [map_neg, map_mul, map_sub, map_zero, AlgHom.commutes, AlgEquiv.commutes] at hev
    rw [htau_idemG, map_zero, hqref] at hev
    have h1 := congrArg Prod.fst hev
    simp only [Prod.fst_zero, Prod.fst_neg, Prod.fst_mul, Prod.fst_sub, Prod.smul_fst,
      smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, Prod.fst_one] at h1
    have hinv : ((2 : ZMod 5)⁻¹) = 3 :=
      inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 5) * 3 = 1)
    rw [hinv] at h1
    exact absurd h1 (by decide)

/-- **Erratum 3 (repaired)**: `Papers.arxiv_2501_01502.sum_idem_eq_one`,
`Papers.arxiv_2501_01502.main_theorem_part4_of_isSquare`,
`Papers.arxiv_2501_01502.main_theorem_part4_of_not_isSquare`, and
`Papers.arxiv_2501_01502.main_theorem_part5`. -/
theorem erratum3_repaired {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (lam : QGroupAlg F n) (hlam : IsIdempotentElem lam)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < mu n) :
    codePsi lam S i = idemG S i ↔
      codeBlockB hn h2n S (Ideal.span ({lam} : Set (QGroupAlg F n))) i = ⊤ := by
  by_cases hq : IsSquare (-1 : F)
  · exact (main_theorem_part4_of_isSquare hn h2n S lam hlam i hi hq).1.2.2.2
  · exact (main_theorem_part4_of_not_isSquare hn h2n S lam hlam i hi hq).1.2

end Erratum3

section Erratum4

private lemma irreducible_X_sq_add_X_add_one_zmod5 :
    Irreducible ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1) := by
  have hno : ∀ x : ZMod 5, x ^ 2 + x + 1 ≠ 0 := by decide
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by
      have hd : ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      rw [hd]; decide) fun x hx ↦ ?_
  apply hno x
  simpa [Polynomial.IsRoot] using hx

private lemma irreducible_X_sq_sub_X_add_one_zmod5 :
    Irreducible ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1) := by
  have hno : ∀ x : ZMod 5, x ^ 2 - x + 1 ≠ 0 := by decide
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by
      have hd : ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      rw [hd]; decide) fun x hx ↦ ?_
  apply hno x
  simpa [Polynomial.IsRoot] using hx

private lemma reciprocal_X_sq_add_X_add_one_zmod5 :
    reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1) =
      Polynomial.X ^ 2 + Polynomial.X + 1 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [reciprocal_def, Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
      Polynomial.coeff_X,
      show ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 by compute_degree!]
  · simp [reciprocal_def, Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
      Polynomial.coeff_X,
      show ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 by compute_degree!]
  · simp [reciprocal_def, Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
      Polynomial.coeff_X,
      show ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 by compute_degree!]
  · have hdeg1 : (reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1)).natDegree <
        k + 3 := by
      rw [natDegree_reciprocal (by simp)]
      have : ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      omega
    have hdeg2 : ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree < k + 3 := by
      have : ((Polynomial.X : (ZMod 5)[X]) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2]

private lemma reciprocal_X_sq_sub_X_add_one_zmod5 :
    reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1) =
      Polynomial.X ^ 2 - Polynomial.X + 1 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [reciprocal_def, Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
      Polynomial.coeff_X,
      show ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree = 2 by compute_degree!]
  · simp [reciprocal_def, Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
      Polynomial.coeff_X,
      show ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree = 2 by compute_degree!]
  · simp [reciprocal_def, Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
      Polynomial.coeff_X,
      show ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree = 2 by compute_degree!]
  · have hdeg1 : (reciprocal ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1)).natDegree <
        k + 3 := by
      rw [natDegree_reciprocal (by simp)]
      have : ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      omega
    have hdeg2 : ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree < k + 3 := by
      have : ((Polynomial.X : (ZMod 5)[X]) ^ 2 - Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2]

private lemma split_zmod5_three_counts (S : ReciprocalCyclotomicSplit (ZMod 5) 3) :
    (S.r = 2 ∧ S.s = 0) ∧ (S.t = 2 ∧ S.k = 0) := by
  have h2n : ((2 * 3 : ℕ) : ZMod 5) ≠ 0 := by decide
  let qF : (ZMod 5)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hqF_mon : qF.Monic := by
    dsimp only [qF]; rw [add_assoc]
    exact Polynomial.monic_X_pow_add (n := 2)
      (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (by compute_degree!) (by compute_degree!)))
  have hqF_irr : Irreducible qF := irreducible_X_sq_add_X_add_one_zmod5
  have hfacF : (Polynomial.X - 1 : (ZMod 5)[X]) * qF = Polynomial.X ^ 3 - 1 := by
    dsimp only [qF]; ring
  have hf_mem : ∀ j : Fin (S.r + S.s), S.f j = Polynomial.X - 1 ∨ S.f j = qF := fun j ↦ by
    have hdvd : S.f j ∣ (Polynomial.X - 1) * qF := hfacF.symm ▸ S.f_dvd_X_pow_sub_one j
    rcases (S.f_irreducible j).prime.dvd_mul.mp hdvd with h1 | h2
    · left
      rcases (Polynomial.irreducible_X_sub_C (1 : ZMod 5)).dvd_iff.mp h1 with hu | hassoc
      · exact ((S.f_irreducible j).not_isUnit hu).elim
      · exact Polynomial.eq_of_monic_of_associated (S.f_monic j)
          (Polynomial.monic_X_sub_C 1) hassoc.symm
    · right
      rcases hqF_irr.dvd_iff.mp h2 with hu | hassoc
      · exact ((S.f_irreducible j).not_isUnit hu).elim
      · exact Polynomial.eq_of_monic_of_associated (S.f_monic j) hqF_mon hassoc.symm
  have hrs_le : S.r + S.s ≤ 2 := by
    by_contra hgt
    have h01 : S.f ⟨0, by omega⟩ ≠ S.f ⟨1, by omega⟩ := by
      intro heq
      have hv : (0 : ℕ) = 1 :=
        congrArg Fin.val ((f_eq_iff (by omega) h2n S ⟨0, by omega⟩ ⟨1, by omega⟩).mp heq)
      omega
    have h02 : S.f ⟨0, by omega⟩ ≠ S.f ⟨2, by omega⟩ := by
      intro heq
      have hv : (0 : ℕ) = 2 :=
        congrArg Fin.val ((f_eq_iff (by omega) h2n S ⟨0, by omega⟩ ⟨2, by omega⟩).mp heq)
      omega
    have h12 : S.f ⟨1, by omega⟩ ≠ S.f ⟨2, by omega⟩ := by
      intro heq
      have hv : (1 : ℕ) = 2 :=
        congrArg Fin.val ((f_eq_iff (by omega) h2n S ⟨1, by omega⟩ ⟨2, by omega⟩).mp heq)
      omega
    rcases hf_mem ⟨0, by omega⟩ with c0 | c0 <;>
      rcases hf_mem ⟨1, by omega⟩ with c1 | c1 <;>
      rcases hf_mem ⟨2, by omega⟩ with c2 | c2
    · exact h01 (c0.trans c1.symm)
    · exact h01 (c0.trans c1.symm)
    · exact h02 (c0.trans c2.symm)
    · exact h12 (c1.trans c2.symm)
    · exact h12 (c1.trans c2.symm)
    · exact h02 (c0.trans c2.symm)
    · exact h01 (c0.trans c1.symm)
    · exact h01 (c0.trans c1.symm)
  have hr_ge : 1 ≤ S.r := by
    have h := S.delta_le_r; rw [delta_of_odd (by decide : Odd 3)] at h; exact h
  have hrs_ne1 : S.r + S.s ≠ 1 := by
    intro h1
    have hr1 : S.r = 1 := by omega
    have hs0 : S.s = 0 := by omega
    have hp := S.prod_f_eq
    have hprod_r : (∏ j : Fin S.r, S.f ⟨j, Nat.lt_add_right S.s j.2⟩) =
        S.f ⟨0, lt_of_lt_of_le (delta_pos 3) (Nat.le_add_right_of_le S.delta_le_r)⟩ := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · intro b _ hb; exfalso; apply hb; ext; dsimp; omega
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hprod_s : (∏ j : Fin S.s, S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ *
        reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) = 1 :=
      Finset.prod_eq_one fun x _ ↦ by exfalso; exact absurd x.2 (by omega)
    rw [hprod_r, hprod_s, mul_one, S.f_zero] at hp
    have hd := congrArg Polynomial.natDegree hp
    have hd1 : ((Polynomial.X : (ZMod 5)[X]) - 1).natDegree = 1 := by compute_degree!
    have hd3 : ((Polynomial.X : (ZMod 5)[X]) ^ 3 - 1).natDegree = 3 := by compute_degree!
    rw [hd1, hd3] at hd
    omega
  have hrs2 : S.r + S.s = 2 := by omega
  have hs0 : S.s = 0 := by
    by_contra hs_ne
    have hr1 : S.r = 1 := by omega
    let j₁ : Fin (S.r + S.s) := ⟨1, by omega⟩
    have hne0 : S.f j₁ ≠ S.f ⟨0, by omega⟩ := by
      intro heq
      have hv : (1 : ℕ) = 0 :=
        congrArg Fin.val ((f_eq_iff (by omega) h2n S j₁ ⟨0, by omega⟩).mp heq)
      omega
    have hfj1 : S.f j₁ = qF := by
      rcases hf_mem j₁ with h1 | h2
      · exfalso; apply hne0
        have hf0 := S.f_zero
        exact h1.trans hf0.symm
      · exact h2
    have hrec_eq : reciprocal (S.f j₁) = S.f j₁ := by
      rw [hfj1]; exact reciprocal_X_sq_add_X_add_one_zmod5
    exact f_ne_reciprocal_f_of_r_le (by omega) h2n S j₁ (by dsimp [j₁]; omega) hrec_eq
  let qG : (ZMod 5)[X] := Polynomial.X ^ 2 - Polynomial.X + 1
  have hqG_mon : qG.Monic := by
    dsimp only [qG]
    rw [sub_eq_add_neg, add_assoc]
    exact Polynomial.monic_X_pow_add (n := 2)
      (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (by rw [Polynomial.degree_neg]; compute_degree!) (by compute_degree!)))
  have hqG_irr : Irreducible qG := irreducible_X_sq_sub_X_add_one_zmod5
  have hfacG : (Polynomial.X + 1 : (ZMod 5)[X]) * qG = Polynomial.X ^ 3 + 1 := by
    dsimp only [qG]; ring
  have hirr_Xp1 : Irreducible ((Polynomial.X : (ZMod 5)[X]) + 1) := by
    simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ZMod 5)
  have hg_mem : ∀ i : Fin (S.t + S.k), S.g i = Polynomial.X + 1 ∨ S.g i = qG := fun i ↦ by
    have hdvd : S.g i ∣ (Polynomial.X + 1) * qG := hfacG.symm ▸ S.g_dvd_X_pow_add_one i
    rcases (S.g_irreducible i).prime.dvd_mul.mp hdvd with h1 | h2
    · left
      rcases hirr_Xp1.dvd_iff.mp h1 with hu | hassoc
      · exact ((S.g_irreducible i).not_isUnit hu).elim
      · exact Polynomial.eq_of_monic_of_associated (S.g_monic i)
          (Polynomial.monic_X_add_C 1) hassoc.symm
    · right
      rcases hqG_irr.dvd_iff.mp h2 with hu | hassoc
      · exact ((S.g_irreducible i).not_isUnit hu).elim
      · exact Polynomial.eq_of_monic_of_associated (S.g_monic i) hqG_mon hassoc.symm
  have htk_le : S.t + S.k ≤ 2 := by
    by_contra hgt
    have h01 : S.g ⟨0, by omega⟩ ≠ S.g ⟨1, by omega⟩ := by
      intro heq
      have hv : (0 : ℕ) = 1 :=
        congrArg Fin.val ((g_eq_iff (by omega) h2n S ⟨0, by omega⟩ ⟨1, by omega⟩).mp heq)
      omega
    have h02 : S.g ⟨0, by omega⟩ ≠ S.g ⟨2, by omega⟩ := by
      intro heq
      have hv : (0 : ℕ) = 2 :=
        congrArg Fin.val ((g_eq_iff (by omega) h2n S ⟨0, by omega⟩ ⟨2, by omega⟩).mp heq)
      omega
    have h12 : S.g ⟨1, by omega⟩ ≠ S.g ⟨2, by omega⟩ := by
      intro heq
      have hv : (1 : ℕ) = 2 :=
        congrArg Fin.val ((g_eq_iff (by omega) h2n S ⟨1, by omega⟩ ⟨2, by omega⟩).mp heq)
      omega
    rcases hg_mem ⟨0, by omega⟩ with c0 | c0 <;>
      rcases hg_mem ⟨1, by omega⟩ with c1 | c1 <;>
      rcases hg_mem ⟨2, by omega⟩ with c2 | c2
    · exact h01 (c0.trans c1.symm)
    · exact h01 (c0.trans c1.symm)
    · exact h02 (c0.trans c2.symm)
    · exact h12 (c1.trans c2.symm)
    · exact h12 (c1.trans c2.symm)
    · exact h02 (c0.trans c2.symm)
    · exact h01 (c0.trans c1.symm)
    · exact h01 (c0.trans c1.symm)
  have ht_ge : 1 ≤ S.t := by
    have h := S.mu_le_t; rw [mu_of_odd (by decide : Odd 3)] at h; exact h
  have htk_ne1 : S.t + S.k ≠ 1 := by
    intro h1
    have ht1 : S.t = 1 := by omega
    have hk0 : S.k = 0 := by omega
    have hp := S.prod_g_eq
    have h0_lt : 0 < S.t + S.k := by omega
    have hprod_t : (∏ i : Fin S.t, S.g ⟨i, Nat.lt_add_right S.k i.2⟩) = S.g ⟨0, h0_lt⟩ := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · intro b _ hb; exfalso; apply hb; ext; dsimp; omega
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hprod_k : (∏ i : Fin S.k, S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
        reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)) = 1 :=
      Finset.prod_eq_one fun x _ ↦ by exfalso; exact absurd x.2 (by omega)
    rw [hprod_t, hprod_k, mul_one, S.g_zero_of_odd (by decide : Odd 3) h0_lt] at hp
    have hd := congrArg Polynomial.natDegree hp
    have hd1 : ((Polynomial.X : (ZMod 5)[X]) + 1).natDegree = 1 := by compute_degree!
    have hd3 : ((Polynomial.X : (ZMod 5)[X]) ^ 3 + 1).natDegree = 3 := by compute_degree!
    rw [hd1, hd3] at hd
    omega
  have htk2 : S.t + S.k = 2 := by omega
  have hk0 : S.k = 0 := by
    by_contra hk_ne
    let i₁ : Fin (S.t + S.k) := ⟨1, by omega⟩
    have hne0 : S.g i₁ ≠ S.g ⟨0, by omega⟩ := by
      intro heq
      have hv : (1 : ℕ) = 0 :=
        congrArg Fin.val ((g_eq_iff (by omega) h2n S i₁ ⟨0, by omega⟩).mp heq)
      omega
    have hgi1 : S.g i₁ = qG := by
      rcases hg_mem i₁ with h1 | h2
      · exfalso; apply hne0
        have hg0 := S.g_zero_of_odd (by decide : Odd 3) (by omega : 0 < S.t + S.k)
        exact h1.trans hg0.symm
      · exact h2
    have hrec_eq : reciprocal (S.g i₁) = S.g i₁ := by
      rw [hgi1]; exact reciprocal_X_sq_sub_X_add_one_zmod5
    exact g_ne_reciprocal_g_of_t_le (by omega) h2n S i₁ (by dsimp [i₁]; omega) hrec_eq
  exact ⟨⟨by omega, hs0⟩, ⟨by omega, hk0⟩⟩

/-- **Erratum 4 (counterexample)**: in $\mathbb{F}_5[Q_{12}]$ ($n = 3$, $q = 5$, $\gcd(12, 5) = 1$,
$\delta(3) = \mu(3) = 1$), we have $r = 2 > \delta(3)$ and $t = 2 > \mu(3)$. Lifting the rank-1
idempotent $\mathrm{diag}(1, 0)$ yields idempotents $\lambda_A, \lambda_B \in \mathbb{F}_5[Q_{12}]$
whose block components $C_2 \subseteq A_2$ and $C'_2 \subseteq B_2$ are proper nonzero left ideals
($C_2 \notin \{0, A_2\}$ and $C'_2 \notin \{0, B_2\}$), refuting Theorem 2.1 `(ii)` and `(v)`. -/
theorem erratum4_rank1_counterexample_zmod5_three :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 3)
      (j₁ : Fin (S.r + S.s)) (i₁ : Fin (S.t + S.k))
      (lamA lamB : QGroupAlg (ZMod 5) 3),
      ¬ ((j₁ : ℕ) < delta 3) ∧ (j₁ : ℕ) < S.r ∧
      ¬ ((i₁ : ℕ) < mu 3) ∧ (i₁ : ℕ) < S.t ∧
      IsIdempotentElem lamA ∧ IsIdempotentElem lamB ∧
      codeBlockA (by omega) (by decide) S (Ideal.span ({lamA} : Set _)) j₁ ≠ ⊥ ∧
      codeBlockA (by omega) (by decide) S (Ideal.span ({lamA} : Set _)) j₁ ≠ ⊤ ∧
      codeBlockB (by omega) (by decide) S (Ideal.span ({lamB} : Set _)) i₁ ≠ ⊥ ∧
      codeBlockB (by omega) (by decide) S (Ideal.span ({lamB} : Set _)) i₁ ≠ ⊤ := by
  obtain ⟨S⟩ := nonempty_reciprocalCyclotomicSplit (ZMod 5) 3 (by omega) (by decide)
  obtain ⟨⟨hr2, _⟩, ⟨ht2, _⟩⟩ := split_zmod5_three_counts S
  have h2n : ((2 * 3 : ℕ) : ZMod 5) ≠ 0 := by decide
  let j₁ : Fin (S.r + S.s) := ⟨1, by omega⟩
  let i₁ : Fin (S.t + S.k) := ⟨1, by omega⟩
  have hj1_nd : ¬ ((j₁ : ℕ) < delta 3) := by
    dsimp [j₁]; rw [delta_of_odd (by decide : Odd 3)]; omega
  have hj1_r : (j₁ : ℕ) < S.r := by dsimp [j₁]; omega
  have hi1_nm : ¬ ((i₁ : ℕ) < mu 3) := by
    dsimp [i₁]; rw [mu_of_odd (by decide : Odd 3)]; omega
  have hi1_t : (i₁ : ℕ) < S.t := by dsimp [i₁]; omega
  let eqvA := blockAlgAEquivMat S j₁ hj1_nd
  let eqvB := blockAlgBEquivMat S i₁ hi1_nm
  let E_A : Matrix (Fin 2) (Fin 2) (blockFieldF S j₁) :=
    Matrix.of fun r c => if r = c then (if r = 0 then 1 else 0) else 0
  let E_B : Matrix (Fin 2) (Fin 2) (blockFieldL S i₁) :=
    Matrix.of fun r c => if r = c then (if r = 0 then 1 else 0) else 0
  have hEA_idem : IsIdempotentElem E_A := by
    rw [IsIdempotentElem]
    ext r c; fin_cases r <;> fin_cases c <;> simp [E_A, Matrix.mul_apply]
  have hEB_idem : IsIdempotentElem E_B := by
    rw [IsIdempotentElem]
    ext r c; fin_cases r <;> fin_cases c <;> simp [E_B, Matrix.mul_apply]
  let wA : WedderburnAlgebra S := (Pi.single j₁ (eqvA.symm E_A), 0)
  let wB : WedderburnAlgebra S := (0, Pi.single i₁ (eqvB.symm E_B))
  have hwA_idem : IsIdempotentElem wA := by
    rw [IsIdempotentElem]
    ext j' : 2
    · by_cases h : j' = j₁
      · subst h; simp [wA, ← map_mul, hEA_idem.eq]
      · simp [wA, h]
    · simp [wA]
  have hwB_idem : IsIdempotentElem wB := by
    rw [IsIdempotentElem]
    ext i' : 2
    · simp [wB]
    · by_cases h : i' = i₁
      · subst h; simp [wB, ← map_mul, hEB_idem.eq]
      · simp [wB, h]
  let lamA : QGroupAlg (ZMod 5) 3 := (wedderburnEquiv (by omega) h2n S).symm wA
  let lamB : QGroupAlg (ZMod 5) 3 := (wedderburnEquiv (by omega) h2n S).symm wB
  have hlamA : IsIdempotentElem lamA := hwA_idem.map (wedderburnEquiv (by omega) h2n S).symm
  have hlamB : IsIdempotentElem lamB := hwB_idem.map (wedderburnEquiv (by omega) h2n S).symm
  have htauA : eqvA (wedderburnTau (by omega) h2n S j₁ lamA) = E_A := by
    have h : wedderburnTau (by omega) h2n S j₁ lamA = eqvA.symm E_A := by
      have h' := congrArg (fun p : WedderburnAlgebra S => p.1 j₁)
        ((wedderburnEquiv (by omega) h2n S).apply_symm_apply wA)
      rw [wedderburnEquiv_apply, wedderburnHom_apply] at h'
      dsimp only [wA] at h'
      rw [Pi.single_eq_same] at h'
      exact h'
    rw [h, AlgEquiv.apply_symm_apply]
  have hetaB : eqvB (wedderburnEta (by omega) h2n S i₁ lamB) = E_B := by
    have h : wedderburnEta (by omega) h2n S i₁ lamB = eqvB.symm E_B := by
      have h' := congrArg (fun p : WedderburnAlgebra S => p.2 i₁)
        ((wedderburnEquiv (by omega) h2n S).apply_symm_apply wB)
      rw [wedderburnEquiv_apply, wedderburnHom_apply] at h'
      dsimp only [wB] at h'
      rw [Pi.single_eq_same] at h'
      exact h'
    rw [h, AlgEquiv.apply_symm_apply]
  dsimp only [eqvA] at htauA
  dsimp only [eqvB] at hetaB
  have hmpA := (main_theorem_part2 (by omega) h2n S lamA hlamA j₁ hj1_nd hj1_r).2.2
    (by
      intro h0
      have h' := congrArg (fun z => eqvA (wedderburnTau (by omega) h2n S j₁ z)) h0
      dsimp only [eqvA] at h' ⊢
      simp only [codePhi_def, map_mul, htauA,
        blockAlgAEquivMat_wedderburnTau_idemF_of_lt_r (by omega) h2n S j₁ hj1_nd hj1_r,
        mul_one, map_zero] at h'
      exact one_ne_zero (congrFun (congrFun h' 0) 0))
    (by
      intro h1
      have h' := congrArg (fun z => eqvA (wedderburnTau (by omega) h2n S j₁ z)) h1
      dsimp only [eqvA] at h' ⊢
      simp only [codePhi_def, map_mul, htauA,
        blockAlgAEquivMat_wedderburnTau_idemF_of_lt_r (by omega) h2n S j₁ hj1_nd hj1_r,
        mul_one] at h'
      exact one_ne_zero (congrFun (congrFun h' 1) 1).symm)
  have hmpB := (main_theorem_part5 (by omega) h2n S lamB hlamB i₁ hi1_nm hi1_t).2.2
    (by
      intro h0
      have h' := congrArg (fun z => eqvB (wedderburnEta (by omega) h2n S i₁ z)) h0
      dsimp only [eqvB] at h' ⊢
      simp only [codePsi_def, map_mul, hetaB,
        blockAlgBEquivMat_wedderburnEta_idemG_of_lt_t (by omega) h2n S i₁ hi1_nm hi1_t,
        mul_one, map_zero] at h'
      exact one_ne_zero (congrFun (congrFun h' 0) 0))
    (by
      intro h1
      have h' := congrArg (fun z => eqvB (wedderburnEta (by omega) h2n S i₁ z)) h1
      dsimp only [eqvB] at h' ⊢
      simp only [codePsi_def, map_mul, hetaB,
        blockAlgBEquivMat_wedderburnEta_idemG_of_lt_t (by omega) h2n S i₁ hi1_nm hi1_t,
        mul_one] at h'
      exact one_ne_zero (congrFun (congrFun h' 1) 1).symm)
  have hA_eq : codeBlockA (by omega) h2n S (Ideal.span ({lamA} : Set _)) j₁ =
      leftIdealI S j₁ 0 (-1) := by
    rcases hmpA.2 with ⟨_, h⟩ | ⟨⟨_, h00⟩, _, _⟩
    · simpa [htauA, E_A] using h
    · exfalso; rw [htauA] at h00; exact one_ne_zero h00
  have hB_eq : codeBlockB (by omega) h2n S (Ideal.span ({lamB} : Set _)) i₁ =
      leftIdealJ S i₁ 0 (-1) := by
    rcases hmpB.2 with ⟨_, h⟩ | ⟨⟨_, h00⟩, _, _⟩
    · simpa [hetaB, E_B] using h
    · exfalso; rw [hetaB] at h00; exact one_ne_zero h00
  have hcinjA := comap_ideal_inj_of_bijective eqvA.toRingHom eqvA.bijective
  have hcinjB := comap_ideal_inj_of_bijective eqvB.toRingHom eqvB.bijective
  refine ⟨S, j₁, i₁, lamA, lamB, hj1_nd, hj1_r, hi1_nm, hi1_t, hlamA, hlamB, ?_, ?_, ?_, ?_⟩
  · rw [hA_eq, leftIdealI_of_not_lt_delta S j₁ hj1_nd,
      ← Ideal.comap_bot_of_injective (blockAlgAEquivMat S j₁ hj1_nd).toRingHom
        (blockAlgAEquivMat S j₁ hj1_nd).injective]
    refine mt (hcinjA _ _).mp fun hbot ↦ ?_
    have hmem : (Matrix.of fun r c : Fin 2 =>
        if r = 0 then (if c = 0 then (-1 : blockFieldF S j₁) else -0) else 0) ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span rfl
    have heq0 := Ideal.mem_bot.mp hmem
    have h0 := congrFun (congrFun heq0 0) 0
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.zero_apply, neg_eq_zero, one_ne_zero] at h0
  · rw [hA_eq, leftIdealI_of_not_lt_delta S j₁ hj1_nd,
      ← Ideal.comap_top (f := (blockAlgAEquivMat S j₁ hj1_nd).toRingHom)]
    exact mt (hcinjA _ _).mp (matLeftIdeal_ne_top (0 : blockFieldF S j₁) (-1))
  · rw [hB_eq, leftIdealJ_of_not_lt_mu S i₁ hi1_nm,
      ← Ideal.comap_bot_of_injective (blockAlgBEquivMat S i₁ hi1_nm).toRingHom
        (blockAlgBEquivMat S i₁ hi1_nm).injective]
    refine mt (hcinjB _ _).mp fun hbot ↦ ?_
    have hmem : (Matrix.of fun r c : Fin 2 =>
        if r = 0 then (if c = 0 then (-1 : blockFieldL S i₁) else -0) else 0) ∈ (⊥ : Ideal _) :=
      hbot ▸ Ideal.subset_span rfl
    have heq0 := Ideal.mem_bot.mp hmem
    have h0 := congrFun (congrFun heq0 0) 0
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.zero_apply, neg_eq_zero, one_ne_zero] at h0
  · rw [hB_eq, leftIdealJ_of_not_lt_mu S i₁ hi1_nm,
      ← Ideal.comap_top (f := (blockAlgBEquivMat S i₁ hi1_nm).toRingHom)]
    exact mt (hcinjB _ _).mp (matLeftIdeal_ne_top (0 : blockFieldL S i₁) (-1))

/-- **Erratum 4 (repaired)**: `Papers.arxiv_2501_01502.main_theorem_part2` and
`Papers.arxiv_2501_01502.main_theorem_part5` classify all rank-0, rank-1, and rank-2 idempotent
block components for $\delta(n) + 1 \le j \le r$ and $\mu(n) + 1 \le i \le t$. -/
theorem erratum4_repaired {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (lam : QGroupAlg F n) (hlam : IsIdempotentElem lam)
    (j : Fin (S.r + S.s)) (hj1 : ¬ (j : ℕ) < delta n) (hj2 : (j : ℕ) < S.r) :
    codePhi lam S j ≠ 0 → codePhi lam S j ≠ idemF S j →
      (blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j lam)) 0 0 *
          (blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j lam)) 1 1 -
        (blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j lam)) 0 1 *
          (blockAlgAEquivMat S j hj1 (wedderburnTau hn h2n S j lam)) 1 0 = 0 :=
  fun h0 h1 ↦ (main_theorem_part2 hn h2n S lam hlam j hj1 hj2).2.2 h0 h1 |>.1

end Erratum4

section Erratum5

private lemma split_zmod5_two_g_counts (S : ReciprocalCyclotomicSplit (ZMod 5) 2) :
    S.t = 0 ∧ S.k = 1 := by
  have h2n : ((2 * 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have hfac : ((Polynomial.X : (ZMod 5)[X]) - 2) * (Polynomial.X - 3) =
      Polynomial.X ^ 2 + 1 := by
    have h5 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← map_ofNat Polynomial.C 5, show (5 : ZMod 5) = 0 by decide, map_zero]
    calc ((Polynomial.X : (ZMod 5)[X]) - 2) * (Polynomial.X - 3)
        = Polynomial.X ^ 2 + 1 - 5 * (Polynomial.X - 1) := by ring
      _ = Polynomial.X ^ 2 + 1 := by rw [h5, zero_mul, sub_zero]
  have hrec2 : reciprocal ((Polynomial.X : (ZMod 5)[X]) - 2) = Polynomial.X - 3 := by
    have hinv : (2 : ZMod 5)⁻¹ = 3 :=
      inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 5) * 3 = 1)
    rw [← map_ofNat Polynomial.C 2, ← map_ofNat Polynomial.C 3,
      reciprocal_X_sub_C (by decide), hinv]
  have hrec3 : reciprocal ((Polynomial.X : (ZMod 5)[X]) - 3) = Polynomial.X - 2 := by
    have hinv : (3 : ZMod 5)⁻¹ = 2 :=
      inv_eq_of_mul_eq_one_right (by decide : (3 : ZMod 5) * 2 = 1)
    rw [← map_ofNat Polynomial.C 3, ← map_ofNat Polynomial.C 2,
      reciprocal_X_sub_C (by decide), hinv]
  have hne23 : (Polynomial.X : (ZMod 5)[X]) - 2 ≠ Polynomial.X - 3 := by
    intro h
    have h0 := congrArg (fun p : (ZMod 5)[X] => p.coeff 0) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub,
      ← map_ofNat Polynomial.C, Polynomial.coeff_C_zero] at h0
    exact absurd h0 (by decide)
  have hg_mem : ∀ i : Fin (S.t + S.k), S.g i = Polynomial.X - 2 ∨ S.g i = Polynomial.X - 3 :=
    fun i ↦ by
      have hdvd : S.g i ∣ (Polynomial.X - 2) * (Polynomial.X - 3) :=
        hfac.symm ▸ S.g_dvd_X_pow_add_one i
      rcases (S.g_irreducible i).prime.dvd_mul.mp hdvd with h1 | h2
      · left
        rcases (Polynomial.irreducible_X_sub_C (2 : ZMod 5)).dvd_iff.mp h1 with hu | hassoc
        · exact ((S.g_irreducible i).not_isUnit hu).elim
        · exact Polynomial.eq_of_monic_of_associated (S.g_monic i)
            (Polynomial.monic_X_sub_C 2) hassoc.symm
      · right
        rcases (Polynomial.irreducible_X_sub_C (3 : ZMod 5)).dvd_iff.mp h2 with hu | hassoc
        · exact ((S.g_irreducible i).not_isUnit hu).elim
        · exact Polynomial.eq_of_monic_of_associated (S.g_monic i)
            (Polynomial.monic_X_sub_C 3) hassoc.symm
  have ht0 : S.t = 0 := by
    by_contra ht_ne
    have hself := S.g_selfReciprocal ⟨0, by omega⟩ (by dsimp; omega)
    rcases hg_mem ⟨0, by omega⟩ with h2 | h3
    · rw [isSelfReciprocal_iff, h2, hrec2] at hself; exact hne23 hself.symm
    · rw [isSelfReciprocal_iff, h3, hrec3] at hself; exact hne23 hself
  have hk_ne0 : S.k ≠ 0 := by
    intro hk0
    have hp := S.prod_g_eq
    have hprod_t : (∏ i : Fin S.t, S.g ⟨i, Nat.lt_add_right S.k i.2⟩) = 1 :=
      Finset.prod_eq_one fun x _ ↦ by exfalso; exact absurd x.2 (by omega)
    have hprod_k : (∏ i : Fin S.k, S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
        reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)) = 1 :=
      Finset.prod_eq_one fun x _ ↦ by exfalso; exact absurd x.2 (by omega)
    rw [hprod_t, hprod_k, mul_one] at hp
    have hd := congrArg Polynomial.natDegree hp
    have hd2 : ((Polynomial.X : (ZMod 5)[X]) ^ 2 + 1).natDegree = 2 := by compute_degree!
    rw [Polynomial.natDegree_one, hd2] at hd
    exact absurd hd (by decide)
  have hk_le1 : S.k ≤ 1 := by
    by_contra hk2
    have hne01 : S.g ⟨0, by omega⟩ ≠ S.g ⟨1, by omega⟩ := by
      intro heq
      have hv : (0 : ℕ) = 1 :=
        congrArg Fin.val ((g_eq_iff (by omega) h2n S ⟨0, by omega⟩ ⟨1, by omega⟩).mp heq)
      omega
    rcases hg_mem ⟨0, by omega⟩ with h0 | h0 <;> rcases hg_mem ⟨1, by omega⟩ with h1 | h1
    · exact hne01 (h0.trans h1.symm)
    · have hrec_eq : reciprocal (S.g ⟨0, by omega⟩) = S.g ⟨1, by omega⟩ := by
        rw [h0, h1, hrec2]
      exact g_ne_reciprocal_g_of_t_le_ne (by omega) h2n S
        (i := ⟨1, by omega⟩) (i' := ⟨0, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        hrec_eq.symm
    · have hrec_eq : reciprocal (S.g ⟨0, by omega⟩) = S.g ⟨1, by omega⟩ := by
        rw [h0, h1, hrec3]
      exact g_ne_reciprocal_g_of_t_le_ne (by omega) h2n S
        (i := ⟨1, by omega⟩) (i' := ⟨0, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        hrec_eq.symm
    · exact hne01 (h0.trans h1.symm)
  exact ⟨ht0, by omega⟩

/-- **Erratum 5 (counterexamples 1 & 3, missing $\det = 0$ guard and typo $\tilde{u}_i =
e_{g_i}$)**: in $\mathbb{F}_5[Q_8]$ ($n = 2$, $q = 5$, $\gcd(8, 5) = 1$, $t = 0$, $k = 1$), for
the full code $C = \mathbb{F}_5[Q_8]$ ($\lambda = 1$) at $i_0 = 0 \ge t = 0$, we have
$v_1 = \tilde{v}_1 = 0$ and $(\tilde{v}_1(\beta_1^{-1}), u_1(\beta_1)) = (0, 1) \neq (0, 0)$, yet
$C'_1 = B_1 = \top \neq J_1(0, -1)$, and $\tilde{\psi}_1 = e_{g_1^*}(x) \neq e_{g_1}(x)$. -/
theorem erratum5_det_and_typo_counterexample_zmod5_two :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 2) (h0 : 0 < S.t + S.k)
      (u uTilde : (ZMod 5)[X]),
      let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
      let β : blockFieldL S i₀ := ⟨rootG S i₀, by
        rw [blockFieldL_of_t_le S i₀ (by have ht0 := (split_zmod5_two_g_counts S).1; omega)]
        exact IntermediateField.mem_adjoin_simple_self (ZMod 5) _⟩
      codePsi (1 : QGroupAlg (ZMod 5) 2) S i₀ =
        Polynomial.aeval (qRot (ZMod 5) 2) u +
          qRef (ZMod 5) 2 * Polynomial.aeval (qRot (ZMod 5) 2) (0 : (ZMod 5)[X]) ∧
      codePsiTilde (1 : QGroupAlg (ZMod 5) 2) S i₀ =
        Polynomial.aeval (qRot (ZMod 5) 2) uTilde +
          qRef (ZMod 5) 2 * Polynomial.aeval (qRot (ZMod 5) 2) (0 : (ZMod 5)[X]) ∧
      (Polynomial.aeval β⁻¹ (0 : (ZMod 5)[X]), Polynomial.aeval β u) ≠ (0, 0) ∧
      codeBlockB (by omega) (by decide) S
        (Ideal.span ({(1 : QGroupAlg (ZMod 5) 2)} : Set _)) i₀ = ⊤ ∧
      codeBlockB (by omega) (by decide) S
        (Ideal.span ({(1 : QGroupAlg (ZMod 5) 2)} : Set _)) i₀ ≠
        leftIdealJ S i₀ (Polynomial.aeval β⁻¹ (0 : (ZMod 5)[X])) (-Polynomial.aeval β u) ∧
      codePsiTilde (1 : QGroupAlg (ZMod 5) 2) S i₀ ≠ idemG S i₀ := by
  obtain ⟨S⟩ := nonempty_split_zmod5_two
  obtain ⟨ht0, hk1⟩ := split_zmod5_two_g_counts S
  have h2n : ((2 * 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have h0 : 0 < S.t + S.k := by omega
  let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
  have hit : S.t ≤ (i₀ : ℕ) := by dsimp [i₀]; omega
  have hi1 : ¬ ((i₀ : ℕ) < mu 2) := by rw [mu_of_even (by decide : Even 2)]; omega
  let u : (ZMod 5)[X] :=
    Polynomial.C ((4 : ℕ) : ZMod 5)⁻¹ * (Polynomial.X * (S.g i₀).derivative) *
      ((Polynomial.X ^ 4 - 1) / S.g i₀)
  let uTilde : (ZMod 5)[X] :=
    Polynomial.C ((4 : ℕ) : ZMod 5)⁻¹ * (Polynomial.X * (reciprocal (S.g i₀)).derivative) *
      ((Polynomial.X ^ 4 - 1) / reciprocal (S.g i₀))
  have hpsi : codePsi (1 : QGroupAlg (ZMod 5) 2) S i₀ =
      Polynomial.aeval (qRot (ZMod 5) 2) u +
        qRef (ZMod 5) 2 * Polynomial.aeval (qRot (ZMod 5) 2) (0 : (ZMod 5)[X]) := by
    rw [codePsi_def, one_mul, idemG_def, genIdem_def, cyclicToQAlg_cyclicMk, map_zero, mul_zero,
      add_zero]
  have hpsiT : codePsiTilde (1 : QGroupAlg (ZMod 5) 2) S i₀ =
      Polynomial.aeval (qRot (ZMod 5) 2) uTilde +
        qRef (ZMod 5) 2 * Polynomial.aeval (qRot (ZMod 5) 2) (0 : (ZMod 5)[X]) := by
    rw [codePsiTilde_def, one_mul, idemGRec_def, genIdem_def, cyclicToQAlg_cyclicMk, map_zero,
      mul_zero, add_zero]
  let β : blockFieldL S i₀ := ⟨rootG S i₀, by
    rw [blockFieldL_of_t_le S i₀ hit]
    exact IntermediateField.mem_adjoin_simple_self (ZMod 5) _⟩
  have hu_eval : Polynomial.aeval β u = 1 := by
    have hsub : (algebraMap (blockFieldL S i₀) (SplitField (ZMod 5) 2)) (Polynomial.aeval β u) =
        algebraMap (blockFieldL S i₀) (SplitField (ZMod 5) 2) 1 := by
      have ha : Polynomial.aeval (rootG S i₀) u = 1 := by
        have h := evalCyclicQuot_genIdem_of_aeval_eq_zero (F := ZMod 5) (m := 4) (by omega) h2n
          (S.g_dvd_X_pow_two_mul_sub_one i₀)
          (by rw [show 4 = 2 * 2 from rfl, pow_mul, rootG_pow_n (by omega) S i₀]; norm_num)
          (aeval_rootG (by omega) S i₀)
        simpa [evalCyclicQuot_cyclicMk, genIdem_def, u] using h
      have hcoe : algebraMap (blockFieldL S i₀) (SplitField (ZMod 5) 2) (Polynomial.aeval β u) =
          Polynomial.aeval ((algebraMap (blockFieldL S i₀) (SplitField (ZMod 5) 2)) β) u :=
        (Polynomial.aeval_algebraMap_apply (SplitField (ZMod 5) 2) β u).symm
      rw [hcoe, map_one]
      exact ha
    exact (algebraMap (blockFieldL S i₀) (SplitField (ZMod 5) 2)).injective hsub
  have h1idem : IsIdempotentElem (1 : QGroupAlg (ZMod 5) 2) := by
    rw [IsIdempotentElem, one_mul]
  have hmp := main_theorem_part6 (by omega) h2n S 1 h1idem i₀ hit u 0 uTilde 0
    hpsi hpsiT
  have htop : codeBlockB (by omega) h2n S
      (Ideal.span ({(1 : QGroupAlg (ZMod 5) 2)} : Set _)) i₀ = ⊤ :=
    hmp.2.2.2.mpr ⟨by rw [codePsi_def, one_mul], by rw [codePsiTilde_def, one_mul]⟩
  let eqv := blockAlgBEquivMat S i₀ hi1
  have hcinj := comap_ideal_inj_of_bijective eqv.toRingHom eqv.bijective
  refine ⟨S, h0, u, uTilde, hpsi, hpsiT,
    fun h0' ↦ one_ne_zero (hu_eval.symm.trans (Prod.mk.inj h0').2), htop, ?_, ?_⟩
  · rw [htop, leftIdealJ_of_not_lt_mu S i₀ hi1,
      ← Ideal.comap_top (f := (blockAlgBEquivMat S i₀ hi1).toRingHom)]
    exact mt (hcinj _ _).mp (matLeftIdeal_ne_top _ _).symm
  · intro heq
    rw [codePsiTilde_def, one_mul] at heq
    have h' := congrArg
      (fun z => blockAlgBEquivMat S i₀ hi1 (wedderburnEta (by omega) h2n S i₀ z)) heq
    rw [blockAlgBEquivMat_wedderburnEta_idemGRec (by omega) h2n S i₀ hi1 hit,
      blockAlgBEquivMat_wedderburnEta_idemG_of_t_le (by omega) h2n S i₀ hi1 hit] at h'
    exact one_ne_zero (congrFun (congrFun h' 0) 0).symm

/-- **Erratum 5 (counterexample 2, sign error in the $(0, 1)$-entry of $\eta_i(\lambda)$ in
Theorem 2.1 `(vi)`, lines 402 and 435)**: lifting the rank-1 idempotent
$E_0 = \begin{pmatrix} 3 & 3 \\ 3 & 3 \end{pmatrix} \in \mathrm{Mat}_2(L_1)$ to
$\mathbb{F}_5[Q_8]$ ($n = 2$, $i_0 = 0$) gives an idempotent $\lambda$ with
$\det \eta_1(\lambda) = 0$, $u_1(\beta_1) = 3 \neq 0$, and $\tilde{v}_1(\beta_1^{-1}) = 2 \neq 0$,
for which the actual block is $C'_1 = J_1(\tilde{v}_1(\beta_1^{-1}), +u_1(\beta_1)) = J_1(2, 3)$,
whereas the paper's formula $J_1(\tilde{v}_1(\beta_1^{-1}), -u_1(\beta_1)) = J_1(2, -3)$ is a
distinct left ideal. -/
theorem erratum5_eta_sign_counterexample_zmod5_two :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 2) (h0 : 0 < S.t + S.k)
      (lam : QGroupAlg (ZMod 5) 2) (u v uTilde vTilde : (ZMod 5)[X]),
      let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
      let β : blockFieldL S i₀ := ⟨rootG S i₀, by
        rw [blockFieldL_of_t_le S i₀ (by have ht0 := (split_zmod5_two_g_counts S).1; omega)]
        exact IntermediateField.mem_adjoin_simple_self (ZMod 5) _⟩
      IsIdempotentElem lam ∧
      codePsi lam S i₀ =
        Polynomial.aeval (qRot (ZMod 5) 2) u +
          qRef (ZMod 5) 2 * Polynomial.aeval (qRot (ZMod 5) 2) v ∧
      codePsiTilde lam S i₀ =
        Polynomial.aeval (qRot (ZMod 5) 2) uTilde +
          qRef (ZMod 5) 2 * Polynomial.aeval (qRot (ZMod 5) 2) vTilde ∧
      Polynomial.aeval β u * Polynomial.aeval β⁻¹ uTilde +
        Polynomial.aeval β⁻¹ vTilde * Polynomial.aeval β v = 0 ∧
      (Polynomial.aeval β⁻¹ vTilde, Polynomial.aeval β u) ≠ (0, 0) ∧
      codeBlockB (by omega) (by decide) S (Ideal.span ({lam} : Set _)) i₀ =
        leftIdealJ S i₀ (Polynomial.aeval β⁻¹ vTilde) (Polynomial.aeval β u) ∧
      codeBlockB (by omega) (by decide) S (Ideal.span ({lam} : Set _)) i₀ ≠
        leftIdealJ S i₀ (Polynomial.aeval β⁻¹ vTilde) (-Polynomial.aeval β u) := by
  obtain ⟨S⟩ := nonempty_split_zmod5_two
  obtain ⟨ht0, hk1⟩ := split_zmod5_two_g_counts S
  have h2n : ((2 * 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have h0 : 0 < S.t + S.k := by omega
  let i₀ : Fin (S.t + S.k) := ⟨0, h0⟩
  have hit : S.t ≤ (i₀ : ℕ) := by dsimp [i₀]; omega
  have hi1 : ¬ ((i₀ : ℕ) < mu 2) := by rw [mu_of_even (by decide : Even 2)]; omega
  let eqv := blockAlgBEquivMat S i₀ hi1
  let E₀ : Matrix (Fin 2) (Fin 2) (blockFieldL S i₀) := Matrix.of fun _ _ => 3
  have h29 : (2 : blockFieldL S i₀) * (3 * 3) = 3 := by
    simpa [map_ofNat] using congrArg (algebraMap (ZMod 5) (blockFieldL S i₀))
      (by decide : (2 : ZMod 5) * (3 * 3) = 3)
  have hE₀_idem : IsIdempotentElem E₀ := by
    rw [IsIdempotentElem]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [E₀, Matrix.mul_apply, h29]
  let w : WedderburnAlgebra S := (0, Pi.single i₀ (eqv.symm E₀))
  have hw_idem : IsIdempotentElem w := by
    rw [IsIdempotentElem]
    ext i' : 2
    · simp [w]
    · by_cases h : i' = i₀
      · subst h; simp [w, ← map_mul, hE₀_idem.eq]
      · simp [w, h]
  let lam : QGroupAlg (ZMod 5) 2 := (wedderburnEquiv (by omega) h2n S).symm w
  have hlam : IsIdempotentElem lam := hw_idem.map (wedderburnEquiv (by omega) h2n S).symm
  have heta : eqv (wedderburnEta (by omega) h2n S i₀ lam) = E₀ := by
    have h : wedderburnEta (by omega) h2n S i₀ lam = eqv.symm E₀ := by
      have h' := congrArg (fun p : WedderburnAlgebra S => p.2 i₀)
        ((wedderburnEquiv (by omega) h2n S).apply_symm_apply w)
      rw [wedderburnEquiv_apply, wedderburnHom_apply] at h'
      dsimp only [w] at h'
      rw [Pi.single_eq_same] at h'
      exact h'
    rw [h, AlgEquiv.apply_symm_apply]
  obtain ⟨u, v, hpsi⟩ := qGroupAlg_eq_add_qRef_mul (by omega : 0 < 2) (codePsi lam S i₀)
  obtain ⟨uTilde, vTilde, hpsiT⟩ :=
    qGroupAlg_eq_add_qRef_mul (by omega : 0 < 2) (codePsiTilde lam S i₀)
  let β : blockFieldL S i₀ := ⟨rootG S i₀, by
    rw [blockFieldL_of_t_le S i₀ hit]
    exact IntermediateField.mem_adjoin_simple_self (ZMod 5) _⟩
  have hpsi_eval : eqv (wedderburnEta (by omega) h2n S i₀ (codePsi lam S i₀)) =
      E₀ * diagMat 1 0 := by
    simp only [codePsi_def, map_mul, heta, eqv,
      blockAlgBEquivMat_wedderburnEta_idemG_of_t_le (by omega) h2n S i₀ hi1 hit]
  have hpsiT_eval : eqv (wedderburnEta (by omega) h2n S i₀ (codePsiTilde lam S i₀)) =
      E₀ * diagMat 0 1 := by
    simp only [codePsiTilde_def, map_mul, heta, eqv,
      blockAlgBEquivMat_wedderburnEta_idemGRec (by omega) h2n S i₀ hi1 hit]
  have hu_val : Polynomial.aeval β u = 3 := by
    have h1 := congrFun (congrFun hpsi_eval 0) 0
    rw [hpsi, blockAlgBEquivMat_wedderburnEta_eval (by omega) h2n S i₀ hi1 hit u v] at h1
    simpa [E₀, Matrix.mul_apply] using h1
  have hv_val : Polynomial.aeval β v = 3 := by
    have h1 := congrFun (congrFun hpsi_eval 1) 0
    rw [hpsi, blockAlgBEquivMat_wedderburnEta_eval (by omega) h2n S i₀ hi1 hit u v] at h1
    simpa [E₀, Matrix.mul_apply] using h1
  have hvT_val : Polynomial.aeval β⁻¹ vTilde = -3 := by
    have h1 := congrFun (congrFun hpsiT_eval 0) 1
    rw [hpsiT,
      blockAlgBEquivMat_wedderburnEta_eval (by omega) h2n S i₀ hi1 hit uTilde vTilde] at h1
    have h1' : -Polynomial.aeval β⁻¹ vTilde = 3 := by
      simpa [E₀, Matrix.mul_apply] using h1
    exact neg_eq_iff_eq_neg.mp h1'
  have huT_val : Polynomial.aeval β⁻¹ uTilde = 3 := by
    have h1 := congrFun (congrFun hpsiT_eval 1) 1
    rw [hpsiT,
      blockAlgBEquivMat_wedderburnEta_eval (by omega) h2n S i₀ hi1 hit uTilde vTilde] at h1
    simpa [E₀, Matrix.mul_apply] using h1
  have hdet : Polynomial.aeval β u * Polynomial.aeval β⁻¹ uTilde +
      Polynomial.aeval β⁻¹ vTilde * Polynomial.aeval β v = 0 := by
    rw [hu_val, huT_val, hvT_val, hv_val]; ring
  have hne : (Polynomial.aeval β⁻¹ vTilde, Polynomial.aeval β u) ≠ (0, 0) := by
    intro h0'
    have h3 : (3 : blockFieldL S i₀) = 0 := hu_val.symm.trans (Prod.mk.inj h0').2
    have h3' : algebraMap (ZMod 5) (blockFieldL S i₀) 3 =
        algebraMap (ZMod 5) (blockFieldL S i₀) 0 := by
      rw [map_ofNat, map_zero]; exact h3
    exact absurd ((algebraMap (ZMod 5) (blockFieldL S i₀)).injective h3') (by decide)
  have hmp := main_theorem_part6 (by omega) h2n S lam hlam i₀ hit u v uTilde vTilde hpsi hpsiT
  have hblock := hmp.1 hdet hne
  refine ⟨S, h0, lam, u, v, uTilde, vTilde, hlam, hpsi, hpsiT, hdet, hne, hblock, ?_⟩
  rw [hblock, leftIdealJ_of_not_lt_mu S i₀ hi1, leftIdealJ_of_not_lt_mu S i₀ hi1]
  refine mt (comap_ideal_inj_of_bijective
    (blockAlgBEquivMat S i₀ hi1).toRingHom (blockAlgBEquivMat S i₀ hi1).bijective _ _).mp
    fun heq ↦ ?_
  let gen : Matrix (Fin 2) (Fin 2) (blockFieldL S i₀) :=
    Matrix.of fun r c => if r = 0 then (if c = 0 then Polynomial.aeval β u
      else -Polynomial.aeval β⁻¹ vTilde) else 0
  have hmem : gen ∈ matLeftIdeal (Polynomial.aeval β⁻¹ vTilde) (-Polynomial.aeval β u) :=
    heq ▸ Ideal.subset_span rfl
  obtain ⟨a, b, hab⟩ := mem_matLeftIdeal_iff.mp hmem
  have h00 := congrFun (congrFun hab 0) 0
  have h01 := congrFun (congrFun hab 0) 1
  simp only [gen, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h00 h01
  rw [hu_val] at h00
  rw [hvT_val] at h01
  have hsum : (3 : blockFieldL S i₀) + -(-3) = 0 := by
    calc (3 : blockFieldL S i₀) + -(-3)
        = a * -3 + (-a * -3) := by rw [← h00, ← h01]
      _ = 0 := by ring
  have h6 : algebraMap (ZMod 5) (blockFieldL S i₀) 6 =
      algebraMap (ZMod 5) (blockFieldL S i₀) 0 := by
    rw [map_ofNat, map_zero, ← hsum]
    ring
  exact absurd ((algebraMap (ZMod 5) (blockFieldL S i₀)).injective h6) (by decide)

/-- **Erratum 5 (repaired)**: `Papers.arxiv_2501_01502.main_theorem_part3` and
`Papers.arxiv_2501_01502.main_theorem_part6` include the determinant-zero condition, the corrected
$(0, 1)$-entry sign $-\tilde{v}_i(\beta_i^{-1})$, and $\tilde{u}_j = e_{f_j^*}(x)$ /
$\tilde{u}_i = e_{g_i^*}(x)$. -/
theorem erratum5_repaired {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) (S : ReciprocalCyclotomicSplit F n)
    (lam : QGroupAlg F n) (hlam : IsIdempotentElem lam)
    (i : Fin (S.t + S.k)) (hi : S.t ≤ (i : ℕ)) :
    codeBlockB hn h2n S (Ideal.span ({lam} : Set (QGroupAlg F n))) i = ⊤ ↔
      (codePsi lam S i = idemG S i ∧ codePsiTilde lam S i = idemGRec S i) :=
  full_blockB_iff_pair_eq_idem hn h2n S lam hlam i hi

end Erratum5

section Erratum6

/-- **Erratum 6 (counterexample, double reciprocal swap in Lemma 3.1 item 4, lines 491–492)**:
in $\mathbb{F}_5[Q_8]$ ($n = 2$, $q = 5$, $\gcd(8, 5) = 1$, $\ell = 1 \mid 4$, $t = 0$, $k = 1$),
equipped with the canonical cyclic reciprocal factorization $\hat{S}$ of $\hat{x}^4 - 1$ induced
by $S$ (`CyclicReciprocalSplit.ofReciprocalCyclotomicSplit S`), the second display of Lemma 3.1
item 4 (lines 491–492) simultaneously swaps $e_{f_j} \leftrightarrow e_{f_j^*}$ and
$e_{g_j} \leftrightarrow e_{g_j^*}$ while also replacing $\hat{g}_i(x^\ell)$ by
$\hat{g}_i^*(x^\ell)$ in the divisibility predicates, yielding $\hat{e}_{\hat{g}_1}(x)$ rather
than $\hat{e}_{\hat{g}_1^*}(x)$. -/
theorem erratum6_lem_idem_g_pair_counterexample_zmod5_two :
    ∃ (S : ReciprocalCyclotomicSplit (ZMod 5) 2),
      let hℓ : (1 : ℕ) ∣ 2 * 2 := one_dvd _
      let SHat : CyclicReciprocalSplit (ZMod 5) (2 * 2 / 1) :=
        CyclicReciprocalSplit.ofReciprocalCyclotomicSplit S
      ∃ (i₀ : Fin (SHat.tHat + SHat.kHat)),
        SHat.tHat ≤ (i₀ : ℕ) ∧
        let paperRHS : QGroupAlg (ZMod 5) 2 :=
          (∑ j : Fin S.s,
            @ite _ (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
                (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
              (Classical.propDecidable _) (idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
          (∑ j : Fin S.s,
            @ite _ (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
                (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
              (Classical.propDecidable _) (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
          (∑ j : Fin S.k,
            @ite _ (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
                (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
              (Classical.propDecidable _) (idemGRec S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) +
          (∑ j : Fin S.k,
            @ite _ (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
                (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
              (Classical.propDecidable _) (idemG S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0)
        cyclicEmbedHom (ZMod 5) hℓ (genIdem (ZMod 5) (2 * 2 / 1) (reciprocal (SHat.gHat i₀))) ≠
          paperRHS := by
  classical
  obtain ⟨S⟩ := nonempty_split_zmod5_two
  obtain ⟨ht0, hk1⟩ := split_zmod5_two_g_counts S
  have h2n : ((2 * 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  let hℓ : (1 : ℕ) ∣ 2 * 2 := one_dvd _
  let SHat : CyclicReciprocalSplit (ZMod 5) (2 * 2 / 1) :=
    CyclicReciprocalSplit.ofReciprocalCyclotomicSplit S
  have h0 : 0 < SHat.tHat + SHat.kHat := by
    change 0 < S.t + S.k; omega
  let i₀ : Fin (SHat.tHat + SHat.kHat) := ⟨0, h0⟩
  have hit : SHat.tHat ≤ (i₀ : ℕ) := by
    change S.t ≤ 0; omega
  refine ⟨S, i₀, hit, ?_⟩
  let iS : Fin (S.t + S.k) := ⟨0, by omega⟩
  have hiS_t : S.t ≤ (iS : ℕ) := by dsimp [iS]; omega
  have hiS_mu : ¬ ((iS : ℕ) < mu 2) := by rw [mu_of_even (by decide : Even 2)]; omega
  have hg0 : (SHat.gHat i₀).coeff 0 ≠ 0 := g_coeff_zero_ne_zero (by omega) S iS
  have hf1 : ∀ j : Fin S.s,
      (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
        (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ))) ↔
      (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
        (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ))) := fun j ↦ by
    have hcomp1 : (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)) =
        reciprocal (SHat.gHat i₀) := by simp
    have hcomp2 : (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ)) = SHat.gHat i₀ := by simp
    rw [hcomp1, hcomp2,
      ← reciprocal_dvd_reciprocal_iff (f_coeff_zero_ne_zero (by omega) S _)
        (by rw [coeff_zero_reciprocal (SHat.gHat_monic i₀)]; exact inv_ne_zero hg0),
      reciprocal_reciprocal (SHat.gHat_monic i₀) hg0]
  have hf2 : ∀ j : Fin S.s,
      (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
        (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ))) ↔
      (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
        (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ))) := fun j ↦ by
    have hcomp1 : (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)) =
        reciprocal (SHat.gHat i₀) := by simp
    have hcomp2 : (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ)) = SHat.gHat i₀ := by simp
    have hf0 := f_coeff_zero_ne_zero (by omega) S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩
    rw [hcomp1, hcomp2,
      reciprocal_dvd_reciprocal_iff hf0 hg0]
  have hg1 : ∀ j : Fin S.k,
      (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
        (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ))) ↔
      (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
        (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ))) := fun j ↦ by
    have hcomp1 : (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)) =
        reciprocal (SHat.gHat i₀) := by simp
    have hcomp2 : (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ)) = SHat.gHat i₀ := by simp
    rw [hcomp1, hcomp2,
      ← reciprocal_dvd_reciprocal_iff (g_coeff_zero_ne_zero (by omega) S _)
        (by rw [coeff_zero_reciprocal (SHat.gHat_monic i₀)]; exact inv_ne_zero hg0),
      reciprocal_reciprocal (SHat.gHat_monic i₀) hg0]
  have hg2 : ∀ j : Fin S.k,
      (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
        (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ))) ↔
      (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
        (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ))) := fun j ↦ by
    have hcomp1 : (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)) =
        reciprocal (SHat.gHat i₀) := by simp
    have hcomp2 : (SHat.gHat i₀).comp (Polynomial.X ^ (1 : ℕ)) = SHat.gHat i₀ := by simp
    have hgj0 := g_coeff_zero_ne_zero (by omega) S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩
    rw [hcomp1, hcomp2, reciprocal_dvd_reciprocal_iff hgj0 hg0]
  have hpaper_eq :
      ((∑ j : Fin S.s,
          @ite _ (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
              (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
            (Classical.propDecidable _) (idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
        (∑ j : Fin S.s,
          @ite _ (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
              (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
            (Classical.propDecidable _) (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
        (∑ j : Fin S.k,
          @ite _ (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
              (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
            (Classical.propDecidable _) (idemGRec S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) +
        (∑ j : Fin S.k,
          @ite _ (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
              (reciprocal (SHat.gHat i₀)).comp (Polynomial.X ^ (1 : ℕ)))
            (Classical.propDecidable _) (idemG S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0)) =
      cyclicEmbedHom (ZMod 5) hℓ (genIdem (ZMod 5) (2 * 2 / 1) (SHat.gHat i₀)) := by
    rw [(lem_idem_g_pair (by omega) (by omega) hℓ h2n S SHat i₀ hit).1]
    simp_rw [hf1, hf2, hg1, hg2]
    abel
  dsimp only
  intro heq
  change cyclicEmbedHom (ZMod 5) hℓ
      (genIdem (ZMod 5) (2 * 2 / 1) (reciprocal (SHat.gHat i₀))) = _ at heq
  rw [hpaper_eq] at heq
  have hlhs : cyclicEmbedHom (ZMod 5) hℓ
      (genIdem (ZMod 5) (2 * 2 / 1) (reciprocal (SHat.gHat i₀))) = idemGRec S iS := by
    have hrg_dvd : reciprocal (S.g iS) ∣ Polynomial.X ^ 4 - 1 :=
      allFactorsList_dvd_X_pow_sub_one S (reciprocal_g_mem_allFactorsList S iS hiS_t)
    change cyclicEmbedHom (ZMod 5) hℓ (genIdem (ZMod 5) (2 * 2 / 1) (reciprocal (S.g iS))) =
      idemGRec S iS
    rw [cyclicEmbedHom_genIdem (by omega) (by omega) hℓ h2n hrg_dvd, pow_one, Polynomial.comp_X,
      idemGRec_def]
  have hrhs : cyclicEmbedHom (ZMod 5) hℓ (genIdem (ZMod 5) (2 * 2 / 1) (SHat.gHat i₀)) =
      idemG S iS := by
    have hg_dvd : S.g iS ∣ Polynomial.X ^ 4 - 1 := S.g_dvd_X_pow_two_mul_sub_one iS
    change cyclicEmbedHom (ZMod 5) hℓ (genIdem (ZMod 5) (2 * 2 / 1) (S.g iS)) = idemG S iS
    rw [cyclicEmbedHom_genIdem (by omega) (by omega) hℓ h2n hg_dvd, pow_one, Polynomial.comp_X,
      idemG_def]
  rw [hlhs, hrhs] at heq
  have hmat := congrArg
    (fun z => blockAlgBEquivMat S iS hiS_mu (wedderburnEta (by omega) h2n S iS z)) heq
  rw [blockAlgBEquivMat_wedderburnEta_idemGRec (by omega) h2n S iS hiS_mu hiS_t,
    blockAlgBEquivMat_wedderburnEta_idemG_of_t_le (by omega) h2n S iS hiS_mu hiS_t] at hmat
  exact one_ne_zero (congrFun (congrFun hmat 0) 0).symm

/-- **Erratum 6 (repaired)**: `Papers.arxiv_2501_01502.lem_idem_g_pair` expands
$\hat{e}_{\hat{g}_i^*}(x^\ell)$ with divisibility tested against $\hat{g}_i(x^\ell)$. -/
theorem erratum6_repaired {F : Type*} [Field F] {n ℓ : ℕ} (hn : 0 < n) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ∣ 2 * n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (SHat : CyclicReciprocalSplit F (2 * n / ℓ))
    (i : Fin (SHat.tHat + SHat.kHat)) (hi : SHat.tHat ≤ (i : ℕ)) :
    cyclicEmbedHom F hℓ (genIdem F (2 * n / ℓ) (reciprocal (SHat.gHat i))) =
      (∑ j : Fin S.s,
        @ite _ (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ j : Fin S.s,
        @ite _ (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩ ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemGRec S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) +
      (∑ j : Fin S.k,
        @ite _ (reciprocal (S.g ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) ∣
            (SHat.gHat i).comp (Polynomial.X ^ ℓ))
          (Classical.propDecidable _) (idemG S ⟨S.t + j, Nat.add_lt_add_left j.2 S.t⟩) 0) :=
  (lem_idem_g_pair hn hℓ0 hℓ h2n S SHat i hi).2

end Erratum6

end Papers.arxiv_2501_01502
