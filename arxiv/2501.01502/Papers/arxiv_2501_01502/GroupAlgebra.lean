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

public import Papers.arxiv_2501_01502.CyclotomicSplit
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generalized Quaternion Group Algebra and Cyclotomic Idempotents (`arXiv:2501.01502v1`)

This module formalizes the generalized quaternion group algebra $F[Q_{4n}]$, the canonical
embedding $F[X]/(X^{2n} - 1) \hookrightarrow F[Q_{4n}]$, the cyclotomic factor idempotents
$e_{f_j}(x)$, $e_{f_j^*}(x)$, $e_{g_i}(x)$, $e_{g_i^*}(x)$, the central block idempotents
$e_j$ and $e'_i$, and the root/factor separation properties used in the Wedderburn decomposition
of Nadja Willenborg, *"Block components of generalized quaternion group codes"*
(`arXiv:2501.01502v1`).

## Main declarations

- `Papers.arxiv_2501_01502.QGroupAlg`, `Papers.arxiv_2501_01502.qRot`,
  `Papers.arxiv_2501_01502.qRef`: the generalized quaternion group algebra $F[Q_{4n}]$ and its
  standard generators $x, y$.
- `Papers.arxiv_2501_01502.qGroupAlgLift`: universal $F$-algebra homomorphism out of
  $F[Q_{4n}]$.
- `Papers.arxiv_2501_01502.cyclicToQAlg`: canonical $F$-algebra embedding
  $F[X]/(X^{2n} - 1) \hookrightarrow F[Q_{4n}]$ sending $\bar{X} \mapsto x$.
- `Papers.arxiv_2501_01502.idemF`, `Papers.arxiv_2501_01502.idemFRec`,
  `Papers.arxiv_2501_01502.idemG`, `Papers.arxiv_2501_01502.idemGRec`: the cyclotomic factor
  idempotents in $F[Q_{4n}]$ and their partition of unity
  `Papers.arxiv_2501_01502.sum_idem_eq_one`.
- `Papers.arxiv_2501_01502.blockIdemA`, `Papers.arxiv_2501_01502.blockIdemB`: the central
  irreducible idempotents $e_j$ and $e'_i$, with centrality
  `Papers.arxiv_2501_01502.blockIdemA_commute`, `Papers.arxiv_2501_01502.blockIdemB_commute`
  and partition of unity `Papers.arxiv_2501_01502.sum_blockIdem_eq_one`.
- `Papers.arxiv_2501_01502.allFactorsList`: flat list of all irreducible factors of
  $X^{2n} - 1$, with distinctness and root-evaluation characterizations.

## Source correspondence

- `CBCrypto_the_really_current_filenew.tex`:
  - Section 1 (`Q_{4n}` presentation and `\eqref{eq:idemj}`, `\eqref{eq:idemi}`):
    `Papers.arxiv_2501_01502.QGroupAlg`, `Papers.arxiv_2501_01502.qRot`,
    `Papers.arxiv_2501_01502.qRef`, `Papers.arxiv_2501_01502.blockIdemA`,
    `Papers.arxiv_2501_01502.blockIdemB`.
  - Section 2 (line 412 partition of unity): `Papers.arxiv_2501_01502.sum_idem_eq_one`.

## Formalization Notes

- In Section 2 (line 412), the partition of unity in $\mathbb{F}_q[Q_{4n}]$ has $+$ signs before
  the $g_i$ and $g_i^*$ sums rather than $-$ signs (`Papers.arxiv_2501_01502.sum_idem_eq_one`).
-/

@[expose] public section

open scoped Polynomial IntermediateField BigOperators

namespace Papers.arxiv_2501_01502

section GroupAlg

/-- The generalized quaternion group algebra $F[Q_{4n}]$. -/
abbrev QGroupAlg (F : Type*) [Field F] (n : ℕ) : Type _ :=
  MonoidAlgebra F (QuaternionGroup n)

/-- The rotation generator $x = a_1 \in F[Q_{4n}]$. -/
noncomputable def qRot (F : Type*) [Field F] (n : ℕ) : QGroupAlg F n :=
  MonoidAlgebra.of F (QuaternionGroup n) (QuaternionGroup.a 1)

/-- The reflection generator $y = x a_0 \in F[Q_{4n}]$. -/
noncomputable def qRef (F : Type*) [Field F] (n : ℕ) : QGroupAlg F n :=
  MonoidAlgebra.of F (QuaternionGroup n) (QuaternionGroup.xa 0)

private lemma quat_a_pow {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (QuaternionGroup.a i : QuaternionGroup n) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * n))) := by
  induction k with
  | zero => rw [pow_zero, QuaternionGroup.one_def, Nat.cast_zero, mul_zero]
  | succ k ih =>
    rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- The rotation generator $x \in F[Q_{4n}]$ satisfies $x^{2n} = 1$. -/
@[simp]
theorem qRot_pow_two_mul {F : Type*} [Field F] (n : ℕ) : (qRot F n) ^ (2 * n) = 1 := by
  rw [qRot, ← map_pow]
  have ha : (QuaternionGroup.a 1 : QuaternionGroup n) ^ (2 * n) = 1 := by
    rw [quat_a_pow, one_mul, ZMod.natCast_self, QuaternionGroup.a_zero]
  rw [ha, map_one]

/-- Canonical $F$-algebra homomorphism $F[X]/(X^{2n} - 1) \to_a[F] F[Q_{4n}]$ sending
$\bar{X} \mapsto x$. -/
noncomputable def cyclicToQAlg (F : Type*) [Field F] (n : ℕ) :
    CyclicQuotAlgebra F (2 * n) →ₐ[F] QGroupAlg F n :=
  Ideal.Quotient.liftₐ (Ideal.span ({(Polynomial.X : F[X]) ^ (2 * n) - 1} : Set F[X]))
    (Polynomial.aeval (qRot F n)) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [map_mul, map_sub, map_pow, qRot_pow_two_mul]

/-- `cyclicToQAlg` evaluates a residue class $\overline{p(X)}$ at the generator $x$. -/
@[simp]
theorem cyclicToQAlg_cyclicMk {F : Type*} [Field F] (n : ℕ) (p : F[X]) :
    cyclicToQAlg F n (cyclicMk F (2 * n) p) = Polynomial.aeval (qRot F n) p := rfl

variable {F : Type*} [Field F]

/-- The reflection generator $y \in F[Q_{4n}]$ satisfies $y^2 = x^n$. -/
theorem qRef_sq (n : ℕ) : (qRef F n) ^ 2 = (qRot F n) ^ n := by
  rw [qRef, qRot, ← map_pow, ← map_pow, sq, QuaternionGroup.xa_mul_xa, add_zero, sub_zero,
    quat_a_pow, one_mul]

/-- The generators $x, y \in F[Q_{4n}]$ satisfy $y x = x^{2n - 1} y$. -/
theorem qRef_mul_qRot {n : ℕ} (hn : 0 < n) :
    qRef F n * qRot F n = (qRot F n) ^ (2 * n - 1) * qRef F n := by
  rw [qRef, qRot, ← map_pow, ← map_mul, ← map_mul, QuaternionGroup.xa_mul_a, quat_a_pow,
    QuaternionGroup.a_mul_xa, zero_add, one_mul, zero_sub]
  congr 2
  have h1 : 1 ≤ 2 * n := by omega
  have hcast : ((2 * n - 1 : ℕ) : ZMod (2 * n)) + ((1 : ℕ) : ZMod (2 * n)) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel h1, ZMod.natCast_self]
  rw [Nat.cast_one] at hcast
  exact (neg_eq_of_add_eq_zero_right hcast).symm

/-- Universal $F$-algebra homomorphism out of $F[Q_{4n}]$ from units $c, x \in A^\times$
satisfying $c^{2n} = 1$, $x^2 = c^n$, and $x c x^{-1} = c^{-1}$. -/
noncomputable def qGroupAlgLift {A : Type*} [Ring A] [Algebra F A] {n : ℕ}
    {c x : Aˣ} (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    QGroupAlg F n →ₐ[F] A :=
  MonoidAlgebra.lift F A (QuaternionGroup n)
    ((Units.coeHom A).comp (QuaternionGroup.liftHom hc hx hconj))

/-- `qGroupAlgLift` maps the rotation generator $x$ to $c$. -/
@[simp]
theorem qGroupAlgLift_qRot {A : Type*} [Ring A] [Algebra F A] {n : ℕ}
    {c x : Aˣ} (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    qGroupAlgLift hc hx hconj (qRot F n) = (c : A) := by
  rw [qGroupAlgLift, qRot, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    QuaternionGroup.liftHom_a_one hc hx hconj, Units.coeHom_apply]

/-- `qGroupAlgLift` maps the reflection generator $y$ to $x$. -/
@[simp]
theorem qGroupAlgLift_qRef {A : Type*} [Ring A] [Algebra F A] {n : ℕ}
    {c x : Aˣ} (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    qGroupAlgLift hc hx hconj (qRef F n) = (x : A) := by
  rw [qGroupAlgLift, qRef, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    QuaternionGroup.liftHom_xa_zero hc hx hconj, Units.coeHom_apply]

/-- Every group basis element of $F[Q_{4n}]$ has the form $x^k$ or $y x^k$ with $k < 2n$. -/
theorem qGroupAlg_of_eq_pow {n : ℕ} (hn : 0 < n) (g : QuaternionGroup n) :
    (∃ k < 2 * n, MonoidAlgebra.of F (QuaternionGroup n) g = (qRot F n) ^ k) ∨
      (∃ k < 2 * n, MonoidAlgebra.of F (QuaternionGroup n) g = qRef F n * (qRot F n) ^ k) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rcases g with i | i
  · left
    refine ⟨i.val, ZMod.val_lt i, ?_⟩
    rw [qRot, ← map_pow, quat_a_pow, one_mul, ZMod.natCast_zmod_val]
  · right
    refine ⟨i.val, ZMod.val_lt i, ?_⟩
    rw [qRef, qRot, ← map_pow, ← map_mul, quat_a_pow, one_mul, ZMod.natCast_zmod_val,
      QuaternionGroup.xa_mul_a, zero_add]

/-- Every element of $F[Q_{4n}]$ decomposes as $u(x) + y v(x)$ for polynomials $u, v \in F[X]$. -/
theorem qGroupAlg_eq_add_qRef_mul {n : ℕ} (hn : 0 < n) (w : QGroupAlg F n) :
    ∃ u v : F[X],
      w = Polynomial.aeval (qRot F n) u + qRef F n * Polynomial.aeval (qRot F n) v := by
  induction w using MonoidAlgebra.induction_on with
  | of g =>
    rcases qGroupAlg_of_eq_pow (F := F) hn g with ⟨k, _, hk⟩ | ⟨k, _, hk⟩
    · refine ⟨Polynomial.X ^ k, 0, ?_⟩
      simp [hk]
    · refine ⟨0, Polynomial.X ^ k, ?_⟩
      simp [hk]
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨u₁, v₁, rfl⟩ := ih₁
    obtain ⟨u₂, v₂, rfl⟩ := ih₂
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    simp only [map_add, mul_add]
    abel
  | smul r w ih =>
    obtain ⟨u, v, rfl⟩ := ih
    refine ⟨Polynomial.C r * u, Polynomial.C r * v, ?_⟩
    simp only [map_mul, Polynomial.aeval_C, Algebra.smul_def, mul_add]
    congr 1
    rw [← mul_assoc, Algebra.commutes, mul_assoc]

/-- For $n > 0$, $F[Q_{4n}]$ is finite-dimensional over $F$. -/
theorem finite_qGroupAlg {n : ℕ} (hn : 0 < n) : Module.Finite F (QGroupAlg F n) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact Module.Finite.of_basis (MonoidAlgebra.basis (QuaternionGroup n) F)

/-- For $n > 0$, $\dim_F F[Q_{4n}] = 4n$. -/
theorem finrank_qGroupAlg {n : ℕ} (hn : 0 < n) :
    Module.finrank F (QGroupAlg F n) = 4 * n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (QuaternionGroup n) F),
    QuaternionGroup.card]

/-- Conjugation by $y$ sends $p(x)$ to $p(x^{2n-1}) y$. -/
theorem qRef_mul_aeval_qRot {n : ℕ} (hn : 0 < n) (p : F[X]) :
    qRef F n * Polynomial.aeval (qRot F n) p =
      Polynomial.aeval (qRot F n) (p.comp (Polynomial.X ^ (2 * n - 1))) * qRef F n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, mul_add, ih₁, ih₂, Polynomial.add_comp, map_add, add_mul]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    rw [← mul_assoc, ← Algebra.commutes c (qRef F n), mul_assoc, mul_assoc]
    refine congrArg (algebraMap F (QGroupAlg F n) c * ·) ?_
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ k ih =>
      calc qRef F n * (qRot F n) ^ (k + 1)
          = qRef F n * ((qRot F n) ^ k * qRot F n) := by rw [pow_succ]
        _ = (qRef F n * (qRot F n) ^ k) * qRot F n := (mul_assoc _ _ _).symm
        _ = (((qRot F n) ^ (2 * n - 1)) ^ k * qRef F n) * qRot F n := by rw [ih]
        _ = ((qRot F n) ^ (2 * n - 1)) ^ k * (qRef F n * qRot F n) := mul_assoc _ _ _
        _ = ((qRot F n) ^ (2 * n - 1)) ^ k * ((qRot F n) ^ (2 * n - 1) * qRef F n) := by
          rw [qRef_mul_qRot hn]
        _ = ((qRot F n) ^ (2 * n - 1)) ^ (k + 1) * qRef F n := by rw [← mul_assoc, ← pow_succ]

/-- Conjugation by $y$ intertwines `cyclicToQAlg` with `cyclicRevHom`. -/
theorem qRef_mul_cyclicToQAlg {n : ℕ} (hn : 0 < n) (z : CyclicQuotAlgebra F (2 * n)) :
    qRef F n * cyclicToQAlg F n z =
      cyclicToQAlg F n (cyclicRevHom F (2 * n) z) * qRef F n := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change qRef F n * cyclicToQAlg F n (cyclicMk F (2 * n) p) =
    cyclicToQAlg F n (cyclicRevHom F (2 * n) (cyclicMk F (2 * n) p)) * qRef F n
  rw [cyclicRevHom_cyclicMk, cyclicToQAlg_cyclicMk, cyclicToQAlg_cyclicMk,
    qRef_mul_aeval_qRot hn]

private lemma commute_cyclicToQAlg_of_rev {n : ℕ} (hn : 0 < n) (z : CyclicQuotAlgebra F (2 * n))
    (hrev : cyclicRevHom F (2 * n) z = z) (w : QGroupAlg F n) :
    w * cyclicToQAlg F n z = cyclicToQAlg F n z * w := by
  obtain ⟨u, v, rfl⟩ := qGroupAlg_eq_add_qRef_mul (F := F) hn w
  have hu : Polynomial.aeval (qRot F n) u * cyclicToQAlg F n z =
      cyclicToQAlg F n z * Polynomial.aeval (qRot F n) u := by
    change cyclicToQAlg F n (cyclicMk F (2 * n) u) * cyclicToQAlg F n z =
      cyclicToQAlg F n z * cyclicToQAlg F n (cyclicMk F (2 * n) u)
    rw [← map_mul, ← map_mul]
    exact congrArg (cyclicToQAlg F n) (mul_comm _ _)
  have hv_ref : qRef F n * cyclicToQAlg F n z = cyclicToQAlg F n z * qRef F n := by
    rw [qRef_mul_cyclicToQAlg hn, hrev]
  have hv : (qRef F n * Polynomial.aeval (qRot F n) v) * cyclicToQAlg F n z =
      cyclicToQAlg F n z * (qRef F n * Polynomial.aeval (qRot F n) v) := by
    have hcomm : cyclicToQAlg F n (cyclicMk F (2 * n) v) * cyclicToQAlg F n z =
        cyclicToQAlg F n z * cyclicToQAlg F n (cyclicMk F (2 * n) v) := by
      rw [← map_mul, ← map_mul]
      exact congrArg (cyclicToQAlg F n) (mul_comm _ _)
    change (qRef F n * cyclicToQAlg F n (cyclicMk F (2 * n) v)) * cyclicToQAlg F n z =
      cyclicToQAlg F n z * (qRef F n * cyclicToQAlg F n (cyclicMk F (2 * n) v))
    rw [mul_assoc, hcomm, ← mul_assoc, hv_ref, mul_assoc]
  rw [add_mul, mul_add, hu, hv]

/-- For a self-reciprocal divisor $g \mid X^{2n} - 1$, $e_g(x)$ is central in $F[Q_{4n}]$. -/
theorem commute_cyclicToQAlg_of_isSelfReciprocal {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) {g : F[X]} (hg : g ∣ Polynomial.X ^ (2 * n) - 1)
    (hself : IsSelfReciprocal g) (w : QGroupAlg F n) :
    w * cyclicToQAlg F n (genIdem F (2 * n) g) =
      cyclicToQAlg F n (genIdem F (2 * n) g) * w :=
  commute_cyclicToQAlg_of_rev hn _
    (by rw [cyclicRevHom_genIdem (by omega) h2n hg, hself]) w

/-- For any divisor $g \mid X^{2n} - 1$, $e_g(x) + e_{g^*}(x)$ is central in $F[Q_{4n}]$. -/
theorem commute_cyclicToQAlg_add_reciprocal {n : ℕ} (hn : 0 < n)
    (h2n : ((2 * n : ℕ) : F) ≠ 0) {g : F[X]} (hg : g ∣ Polynomial.X ^ (2 * n) - 1)
    (w : QGroupAlg F n) :
    w * cyclicToQAlg F n (genIdem F (2 * n) g + genIdem F (2 * n) (reciprocal g)) =
      cyclicToQAlg F n (genIdem F (2 * n) g + genIdem F (2 * n) (reciprocal g)) * w := by
  refine commute_cyclicToQAlg_of_rev hn _ ?_ w
  have h1 : cyclicRevHom F (2 * n) (genIdem F (2 * n) g) = genIdem F (2 * n) (reciprocal g) :=
    cyclicRevHom_genIdem (by omega) h2n hg
  rw [map_add, h1, ← h1, cyclicRevHom_invol (by omega), add_comm]

/-- Cyclotomic idempotent $e_{f_j}(x) \in F[Q_{4n}]$. -/
noncomputable def idemF {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : QGroupAlg F n :=
  cyclicToQAlg F n (genIdem F (2 * n) (S.f j))

/-- Defining equation for `idemF`. -/
theorem idemF_def {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    idemF S j = cyclicToQAlg F n (genIdem F (2 * n) (S.f j)) := rfl

/-- Reciprocal cyclotomic idempotent $e_{f_j^*}(x) \in F[Q_{4n}]$. -/
noncomputable def idemFRec {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : QGroupAlg F n :=
  cyclicToQAlg F n (genIdem F (2 * n) (reciprocal (S.f j)))

/-- Defining equation for `idemFRec`. -/
theorem idemFRec_def {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) :
    idemFRec S j = cyclicToQAlg F n (genIdem F (2 * n) (reciprocal (S.f j))) := rfl

/-- Cyclotomic idempotent $e_{g_i}(x) \in F[Q_{4n}]$. -/
noncomputable def idemG {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : QGroupAlg F n :=
  cyclicToQAlg F n (genIdem F (2 * n) (S.g i))

/-- Defining equation for `idemG`. -/
theorem idemG_def {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    idemG S i = cyclicToQAlg F n (genIdem F (2 * n) (S.g i)) := rfl

/-- Reciprocal cyclotomic idempotent $e_{g_i^*}(x) \in F[Q_{4n}]$. -/
noncomputable def idemGRec {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : QGroupAlg F n :=
  cyclicToQAlg F n (genIdem F (2 * n) (reciprocal (S.g i)))

/-- Defining equation for `idemGRec`. -/
theorem idemGRec_def {n : ℕ} (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    idemGRec S i = cyclicToQAlg F n (genIdem F (2 * n) (reciprocal (S.g i))) := rfl

/-- Central irreducible idempotent $e_j \in F[Q_{4n}]$ for $0 \le j < r + s$:
$e_j = e_{f_j}(x)$ for $j < r$ and $e_j = e_{f_j}(x) + e_{f_j^*}(x)$ for $r \le j < r + s$. -/
noncomputable def blockIdemA {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : QGroupAlg F n :=
  if (j : ℕ) < S.r then idemF S j else idemF S j + idemFRec S j

/-- Central irreducible idempotent $e'_i \in F[Q_{4n}]$ for $0 \le i < t + k$:
$e'_i = e_{g_i}(x)$ for $i < t$ and $e'_i = e_{g_i}(x) + e_{g_i^*}(x)$ for $t \le i < t + k$. -/
noncomputable def blockIdemB {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : QGroupAlg F n :=
  if (i : ℕ) < S.t then idemG S i else idemG S i + idemGRec S i

/-- For $j < r$, the central block idempotent $e_j$ equals $e_{f_j}(x)$. -/
theorem blockIdemA_of_lt_r {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : (j : ℕ) < S.r) :
    blockIdemA S j = idemF S j := by
  rw [blockIdemA, ite_eq_left hj]

/-- For $r \le j < r + s$, the central block idempotent $e_j$ equals $e_{f_j}(x) + e_{f_j^*}(x)$. -/
theorem blockIdemA_of_r_le {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : S.r ≤ (j : ℕ)) :
    blockIdemA S j = idemF S j + idemFRec S j := by
  rw [blockIdemA, ite_eq_right (not_lt.mpr hj)]

/-- For $i < t$, the central block idempotent $e'_i$ equals $e_{g_i}(x)$. -/
theorem blockIdemB_of_lt_t {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : (i : ℕ) < S.t) :
    blockIdemB S i = idemG S i := by
  rw [blockIdemB, ite_eq_left hi]

/-- For $t \le i < t + k$, the central block idempotent $e'_i$ equals
$e_{g_i}(x) + e_{g_i^*}(x)$. -/
theorem blockIdemB_of_t_le {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : S.t ≤ (i : ℕ)) :
    blockIdemB S i = idemG S i + idemGRec S i := by
  rw [blockIdemB, ite_eq_right (not_lt.mpr hi)]

/-- Each block idempotent $e_j$ commutes with all elements of $F[Q_{4n}]$. -/
theorem blockIdemA_commute {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (w : QGroupAlg F n) :
    w * blockIdemA S j = blockIdemA S j * w := by
  by_cases hj : (j : ℕ) < S.r
  · rw [blockIdemA_of_lt_r S j hj, idemF]
    exact commute_cyclicToQAlg_of_isSelfReciprocal hn h2n
      (S.f_dvd_X_pow_two_mul_sub_one j) (S.f_selfReciprocal j hj) w
  · rw [blockIdemA_of_r_le S j (not_lt.mp hj), idemF, idemFRec, ← map_add]
    exact commute_cyclicToQAlg_add_reciprocal hn h2n (S.f_dvd_X_pow_two_mul_sub_one j) w

/-- Each block idempotent $e'_i$ commutes with all elements of $F[Q_{4n}]$. -/
theorem blockIdemB_commute {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (w : QGroupAlg F n) :
    w * blockIdemB S i = blockIdemB S i * w := by
  by_cases hi : (i : ℕ) < S.t
  · rw [blockIdemB_of_lt_t S i hi, idemG]
    exact commute_cyclicToQAlg_of_isSelfReciprocal hn h2n
      (S.g_dvd_X_pow_two_mul_sub_one i) (S.g_selfReciprocal i hi) w
  · rw [blockIdemB_of_t_le S i (not_lt.mp hi), idemG, idemGRec, ← map_add]
    exact commute_cyclicToQAlg_add_reciprocal hn h2n (S.g_dvd_X_pow_two_mul_sub_one i) w

/-- Partition of unity of the cyclotomic factor idempotents in $F[Q_{4n}]$:
$$\sum_{j=1}^r e_{f_j} + \sum_{j=r+1}^{r+s} (e_{f_j} + e_{f_j^*}) +
  \sum_{i=1}^t e_{g_i} + \sum_{i=t+1}^{t+k} (e_{g_i} + e_{g_i^*}) = 1.$$ -/
theorem sum_idem_eq_one {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    (∑ j : Fin S.r, idemF S ⟨j, Nat.lt_add_right S.s j.2⟩) +
      (∑ j : Fin S.s, (idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ +
        idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) +
      (∑ i : Fin S.t, idemG S ⟨i, Nat.lt_add_right S.k i.2⟩) +
      (∑ i : Fin S.k, (idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
        idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)) = 1 := by
  have hm : 0 < 2 * n := by omega
  have hprod2n : ((Polynomial.X : F[X]) ^ n - 1) * (Polynomial.X ^ n + 1) =
      Polynomial.X ^ (2 * n) - 1 := by
    rw [two_mul, pow_add]; ring
  have hdvd_f : (Polynomial.X : F[X]) ^ n - 1 ∣ Polynomial.X ^ (2 * n) - 1 :=
    ⟨Polynomial.X ^ n + 1, hprod2n.symm⟩
  have hdvd_g : (Polynomial.X : F[X]) ^ n + 1 ∣ Polynomial.X ^ (2 * n) - 1 :=
    ⟨Polynomial.X ^ n - 1, by rw [← hprod2n, mul_comm]⟩
  have hf_sum : (∑ j : Fin S.r, genIdem F (2 * n) (S.f ⟨j, Nat.lt_add_right S.s j.2⟩)) +
      (∑ j : Fin S.s, (genIdem F (2 * n) (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) +
        genIdem F (2 * n) (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)))) =
      genIdem F (2 * n) (Polynomial.X ^ n - 1) := by
    have h1 : (∏ j : Fin S.r, S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ∣ Polynomial.X ^ (2 * n) - 1 :=
      dvd_trans ⟨_, S.prod_f_eq.symm⟩ hdvd_f
    let pf : Fin S.s → F[X] := fun j ↦ S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ *
      reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)
    have h2 : (∏ j : Fin S.s, pf j) ∣ Polynomial.X ^ (2 * n) - 1 :=
      dvd_trans ⟨_, by rw [← S.prod_f_eq, mul_comm]⟩ hdvd_f
    have hpair : ∀ j : Fin S.s,
        genIdem F (2 * n) (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) +
          genIdem F (2 * n) (reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) =
        genIdem F (2 * n) (pf j) := fun j ↦
      (genIdem_mul hm (dvd_trans (Finset.dvd_prod_of_mem pf (Finset.mem_univ j)) h2)).symm
    simp_rw [hpair]
    rw [sum_genIdem_eq_genIdem_prod Finset.univ hm _ h1,
      sum_genIdem_eq_genIdem_prod Finset.univ hm pf h2,
      ← genIdem_mul hm (by rw [S.prod_f_eq]; exact hdvd_f), S.prod_f_eq]
  have hg_sum : (∑ i : Fin S.t, genIdem F (2 * n) (S.g ⟨i, Nat.lt_add_right S.k i.2⟩)) +
      (∑ i : Fin S.k, (genIdem F (2 * n) (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) +
        genIdem F (2 * n) (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)))) =
      genIdem F (2 * n) (Polynomial.X ^ n + 1) := by
    have h1 : (∏ i : Fin S.t, S.g ⟨i, Nat.lt_add_right S.k i.2⟩) ∣ Polynomial.X ^ (2 * n) - 1 :=
      dvd_trans ⟨_, S.prod_g_eq.symm⟩ hdvd_g
    let pg : Fin S.k → F[X] := fun i ↦ S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
      reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)
    have h2 : (∏ i : Fin S.k, pg i) ∣ Polynomial.X ^ (2 * n) - 1 :=
      dvd_trans ⟨_, by rw [← S.prod_g_eq, mul_comm]⟩ hdvd_g
    have hpair : ∀ i : Fin S.k,
        genIdem F (2 * n) (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) +
          genIdem F (2 * n) (reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)) =
        genIdem F (2 * n) (pg i) := fun i ↦
      (genIdem_mul hm (dvd_trans (Finset.dvd_prod_of_mem pg (Finset.mem_univ i)) h2)).symm
    simp_rw [hpair]
    rw [sum_genIdem_eq_genIdem_prod Finset.univ hm _ h1,
      sum_genIdem_eq_genIdem_prod Finset.univ hm pg h2,
      ← genIdem_mul hm (by rw [S.prod_g_eq]; exact hdvd_g), S.prod_g_eq]
  have htotal : genIdem F (2 * n) (Polynomial.X ^ n - 1) +
      genIdem F (2 * n) (Polynomial.X ^ n + 1) = 1 := by
    rw [← genIdem_mul hm (by rw [hprod2n]), hprod2n, genIdem_X_pow_sub_one hm h2n]
  simp only [idemF, idemFRec, idemG, idemGRec, ← map_sum, ← map_add]
  rw [add_assoc _ (∑ i : Fin S.t, _) _, hg_sum, hf_sum, htotal, map_one]

/-- The central block idempotents sum to $1$: $\sum_j e_j + \sum_i e'_i = 1$. -/
theorem sum_blockIdem_eq_one {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    (∑ j : Fin (S.r + S.s), blockIdemA S j) + (∑ i : Fin (S.t + S.k), blockIdemB S i) = 1 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∀ j : Fin S.r, blockIdemA S (Fin.castAdd S.s j) =
      idemF S ⟨j, Nat.lt_add_right S.s j.2⟩ := fun j ↦
    blockIdemA_of_lt_r S (Fin.castAdd S.s j) j.2
  have h2 : ∀ j : Fin S.s, blockIdemA S (Fin.natAdd S.r j) =
      idemF S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ +
        idemFRec S ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ := fun j ↦
    blockIdemA_of_r_le S (Fin.natAdd S.r j) (Nat.le_add_right S.r j)
  have h3 : ∀ i : Fin S.t, blockIdemB S (Fin.castAdd S.k i) =
      idemG S ⟨i, Nat.lt_add_right S.k i.2⟩ := fun i ↦
    blockIdemB_of_lt_t S (Fin.castAdd S.k i) i.2
  have h4 : ∀ i : Fin S.k, blockIdemB S (Fin.natAdd S.t i) =
      idemG S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ +
        idemGRec S ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ := fun i ↦
    blockIdemB_of_t_le S (Fin.natAdd S.t i) (Nat.le_add_right S.t i)
  simp_rw [h1, h2, h3, h4]
  rw [← add_assoc]
  exact sum_idem_eq_one hn h2n S

end GroupAlg

section Factors

variable {F : Type*} [Field F]

private lemma eq_of_monic_of_irreducible_of_aeval_eq_zero {E : Type*} [Field E] [Algebra F E]
    {h₁ h₂ : F[X]} (hm₁ : h₁.Monic) (hi₁ : Irreducible h₁)
    (hm₂ : h₂.Monic) (hi₂ : Irreducible h₂)
    {α : E} (ha₁ : Polynomial.aeval α h₁ = 0) (ha₂ : Polynomial.aeval α h₂ = 0) :
    h₁ = h₂ := by
  have h1 := minpoly.eq_of_irreducible_of_monic hi₁ ha₁ hm₁
  have h2 := minpoly.eq_of_irreducible_of_monic hi₂ ha₂ hm₂
  exact h1.trans h2.symm

private lemma nodup_of_squarefree_prod :
    ∀ L : List F[X], Squarefree L.prod → (∀ p ∈ L, Irreducible p) → L.Nodup
  | [], _, _ => List.nodup_nil
  | p :: L, hsq, hirr => by
    rw [List.prod_cons] at hsq
    have hL_sq : Squarefree L.prod := hsq.squarefree_of_dvd (dvd_mul_left L.prod p)
    have hL_nodup : L.Nodup := nodup_of_squarefree_prod L hL_sq fun q hq ↦
      hirr q (List.mem_cons_of_mem p hq)
    refine List.nodup_cons.mpr ⟨fun hpL ↦ ?_, hL_nodup⟩
    have hdvd : p ∣ L.prod := List.dvd_prod hpL
    have hu : IsUnit p := hsq p (mul_dvd_mul_left p hdvd)
    exact (hirr p List.mem_cons_self).not_isUnit hu

/-- Flat list of all $r + 2s + t + 2k$ irreducible factors of $X^{2n} - 1$. -/
noncomputable def allFactorsList {n : ℕ} (S : ReciprocalCyclotomicSplit F n) : List F[X] :=
  (List.ofFn fun j : Fin S.r => S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ++
  (List.ofFn fun j : Fin S.s => S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ++
  (List.ofFn fun j : Fin S.s => reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) ++
  (List.ofFn fun i : Fin S.t => S.g ⟨i, Nat.lt_add_right S.k i.2⟩) ++
  (List.ofFn fun i : Fin S.k => S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ++
  (List.ofFn fun i : Fin S.k => reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩))

/-- Defining equation for `allFactorsList`. -/
theorem allFactorsList_def {n : ℕ} (S : ReciprocalCyclotomicSplit F n) :
    allFactorsList S =
      (List.ofFn fun j : Fin S.r => S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ++
      (List.ofFn fun j : Fin S.s => S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ++
      (List.ofFn fun j : Fin S.s => reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) ++
      (List.ofFn fun i : Fin S.t => S.g ⟨i, Nat.lt_add_right S.k i.2⟩) ++
      (List.ofFn fun i : Fin S.k => S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) ++
      (List.ofFn fun i : Fin S.k => reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)) :=
  rfl

/-- The product of `allFactorsList S` equals $X^{2n} - 1$. -/
theorem allFactorsList_prod {n : ℕ} (S : ReciprocalCyclotomicSplit F n) :
    (allFactorsList S).prod = Polynomial.X ^ (2 * n) - 1 := by
  rw [allFactorsList]
  simp only [List.prod_append, List.prod_ofFn]
  have hf_pair : (∏ j : Fin S.s, S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) *
      (∏ j : Fin S.s, reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) =
      ∏ j : Fin S.s, S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩ *
        reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) :=
    Finset.prod_mul_distrib.symm
  have hg_pair : (∏ i : Fin S.k, S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) *
      (∏ i : Fin S.k, reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)) =
      ∏ i : Fin S.k, S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩ *
        reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) :=
    Finset.prod_mul_distrib.symm
  calc _ = ((∏ j : Fin S.r, S.f ⟨j, Nat.lt_add_right S.s j.2⟩) *
            ((∏ j : Fin S.s, S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) *
              (∏ j : Fin S.s, reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)))) *
          ((∏ i : Fin S.t, S.g ⟨i, Nat.lt_add_right S.k i.2⟩) *
            ((∏ i : Fin S.k, S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩) *
              (∏ i : Fin S.k, reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩)))) := by
          ring
    _ = (Polynomial.X ^ n - 1) * (Polynomial.X ^ n + 1) := by
          rw [hf_pair, S.prod_f_eq, hg_pair, S.prod_g_eq]
    _ = Polynomial.X ^ (2 * n) - 1 := by rw [two_mul, pow_add]; ring

/-- Every factor in `allFactorsList S` divides $X^{2n} - 1$. -/
theorem allFactorsList_dvd_X_pow_sub_one {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    {h : F[X]} (hh : h ∈ allFactorsList S) :
    h ∣ Polynomial.X ^ (2 * n) - 1 := by
  rw [← allFactorsList_prod S]
  exact List.dvd_prod hh

/-- Every $f_j$ has nonzero constant term. -/
theorem f_coeff_zero_ne_zero {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : (S.f j).coeff 0 ≠ 0 := by
  apply coeff_zero_ne_zero_of_dvd (S.f_dvd_X_pow_sub_one j)
  rw [coeff_zero_X_pow_sub_one hn]; exact neg_ne_zero.mpr one_ne_zero

/-- Every $g_i$ has nonzero constant term. -/
theorem g_coeff_zero_ne_zero {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : (S.g i).coeff 0 ≠ 0 := by
  apply coeff_zero_ne_zero_of_dvd (S.g_dvd_X_pow_add_one i)
  rw [coeff_zero_X_pow_add_one hn]; exact one_ne_zero

/-- Every polynomial in `allFactorsList S` is monic and irreducible. -/
theorem allFactorsList_monic_and_irreducible {n : ℕ} (hn : 0 < n)
    (S : ReciprocalCyclotomicSplit F n) {h : F[X]} (hh : h ∈ allFactorsList S) :
    h.Monic ∧ Irreducible h := by
  rw [allFactorsList] at hh
  simp only [List.mem_append, List.mem_ofFn] at hh
  rcases hh with (((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact ⟨S.f_monic _, S.f_irreducible _⟩
  · exact ⟨S.f_monic _, S.f_irreducible _⟩
  · exact ⟨monic_reciprocal (f_coeff_zero_ne_zero hn S _),
      irreducible_reciprocal (S.f_irreducible _) (f_coeff_zero_ne_zero hn S _)⟩
  · exact ⟨S.g_monic _, S.g_irreducible _⟩
  · exact ⟨S.g_monic _, S.g_irreducible _⟩
  · exact ⟨monic_reciprocal (g_coeff_zero_ne_zero hn S _),
      irreducible_reciprocal (S.g_irreducible _) (g_coeff_zero_ne_zero hn S _)⟩

/-- The list `allFactorsList S` has no duplicate entries when $(2n : F) \neq 0$. -/
theorem allFactorsList_nodup {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) : (allFactorsList S).Nodup := by
  have hsq : Squarefree ((Polynomial.X : F[X]) ^ (2 * n) - 1) :=
    (Polynomial.separable_X_pow_sub_C (1 : F) h2n one_ne_zero).squarefree
  rw [← allFactorsList_prod S] at hsq
  exact nodup_of_squarefree_prod (allFactorsList S) hsq fun p hp ↦
    (allFactorsList_monic_and_irreducible hn S hp).2

theorem f_mem_allFactorsList {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : S.f j ∈ allFactorsList S := by
  rw [allFactorsList]
  simp only [List.mem_append, List.mem_ofFn]
  by_cases hj : (j : ℕ) < S.r
  · left; left; left; left; left
    exact ⟨⟨j, hj⟩, by congr 1⟩
  · left; left; left; left; right
    refine ⟨⟨(j : ℕ) - S.r, by omega⟩, ?_⟩
    congr 1; ext; dsimp; omega

theorem reciprocal_f_mem_allFactorsList {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) (hj : S.r ≤ (j : ℕ)) :
    reciprocal (S.f j) ∈ allFactorsList S := by
  rw [allFactorsList]
  simp only [List.mem_append, List.mem_ofFn]
  left; left; left; right
  refine ⟨⟨(j : ℕ) - S.r, by omega⟩, ?_⟩
  congr 2; ext; dsimp; omega

theorem g_mem_allFactorsList {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : S.g i ∈ allFactorsList S := by
  rw [allFactorsList]
  simp only [List.mem_append, List.mem_ofFn]
  by_cases hi : (i : ℕ) < S.t
  · left; left; right
    exact ⟨⟨i, hi⟩, by congr 1⟩
  · left; right
    refine ⟨⟨(i : ℕ) - S.t, by omega⟩, ?_⟩
    congr 1; ext; dsimp; omega

theorem reciprocal_g_mem_allFactorsList {n : ℕ} (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) (hi : S.t ≤ (i : ℕ)) :
    reciprocal (S.g i) ∈ allFactorsList S := by
  rw [allFactorsList]
  simp only [List.mem_append, List.mem_ofFn]
  right
  refine ⟨⟨(i : ℕ) - S.t, by omega⟩, ?_⟩
  congr 2; ext; dsimp; omega

theorem f_ne_reciprocal_f_of_r_le {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj : S.r ≤ (j : ℕ)) :
    reciprocal (S.f j) ≠ S.f j := by
  have hnd := allFactorsList_nodup hn h2n S
  rw [allFactorsList] at hnd
  have hnd1 := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1).2.2
  intro heq
  let u : Fin S.s := ⟨(j : ℕ) - S.r, by omega⟩
  have hidx : (⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩ : Fin (S.r + S.s)) = j := by
    ext; dsimp [u]; omega
  have hx1 : S.f j ∈ List.ofFn fun v : Fin S.s =>
      S.f ⟨S.r + v, Nat.add_lt_add_left v.2 S.r⟩ :=
    List.mem_ofFn.mpr ⟨u, by rw [hidx]⟩
  have hx2 : S.f j ∈ List.ofFn fun v : Fin S.s =>
      reciprocal (S.f ⟨S.r + v, Nat.add_lt_add_left v.2 S.r⟩) :=
    List.mem_ofFn.mpr ⟨u, by rw [hidx, heq]⟩
  exact hnd1 (S.f j) (List.mem_append_right _ hx1) (S.f j) hx2 rfl

theorem g_ne_reciprocal_g_of_t_le {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi : S.t ≤ (i : ℕ)) :
    reciprocal (S.g i) ≠ S.g i := by
  have hnd := allFactorsList_nodup hn h2n S
  rw [allFactorsList] at hnd
  have hnd1 := (List.nodup_append.mp hnd).2.2
  intro heq
  let u : Fin S.k := ⟨(i : ℕ) - S.t, by omega⟩
  have hidx : (⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩ : Fin (S.t + S.k)) = i := by
    ext; dsimp [u]; omega
  have hx1 : S.g i ∈ List.ofFn fun v : Fin S.k =>
      S.g ⟨S.t + v, Nat.add_lt_add_left v.2 S.t⟩ :=
    List.mem_ofFn.mpr ⟨u, by rw [hidx]⟩
  have hx2 : S.g i ∈ List.ofFn fun v : Fin S.k =>
      reciprocal (S.g ⟨S.t + v, Nat.add_lt_add_left v.2 S.t⟩) :=
    List.mem_ofFn.mpr ⟨u, by rw [hidx, heq]⟩
  exact hnd1 (S.g i) (List.mem_append_right _ hx1) (S.g i) hx2 rfl

theorem aeval_rootF_eq_zero_iff {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) {h : F[X]} (hh : h ∈ allFactorsList S) :
    Polynomial.aeval (rootF S j) h = 0 ↔ h = S.f j := by
  constructor
  · intro ha
    obtain ⟨hm, hi⟩ := allFactorsList_monic_and_irreducible hn S hh
    exact eq_of_monic_of_irreducible_of_aeval_eq_zero hm hi (S.f_monic j) (S.f_irreducible j)
      ha (aeval_rootF hn S j)
  · rintro rfl; exact aeval_rootF hn S j

theorem aeval_rootF_inv_eq_zero_iff {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) {h : F[X]} (hh : h ∈ allFactorsList S) :
    Polynomial.aeval (rootF S j)⁻¹ h = 0 ↔ h = reciprocal (S.f j) := by
  have hf0 := f_coeff_zero_ne_zero hn S j
  have hα0 : rootF S j ≠ 0 := by
    intro h0
    have ha := aeval_rootF hn S j
    rw [h0] at ha
    exact hf0 (by simpa [Polynomial.aeval_def] using ha)
  have hinv_root : Polynomial.aeval (rootF S j)⁻¹ (reciprocal (S.f j)) = 0 := by
    rw [aeval_reciprocal_eq_zero_iff hf0 (inv_ne_zero hα0), inv_inv, aeval_rootF hn S j]
  constructor
  · intro ha
    obtain ⟨hm, hi⟩ := allFactorsList_monic_and_irreducible hn S hh
    exact eq_of_monic_of_irreducible_of_aeval_eq_zero hm hi
      (monic_reciprocal hf0) (irreducible_reciprocal (S.f_irreducible j) hf0) ha hinv_root
  · rintro rfl; exact hinv_root

theorem aeval_rootG_eq_zero_iff {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) {h : F[X]} (hh : h ∈ allFactorsList S) :
    Polynomial.aeval (rootG S i) h = 0 ↔ h = S.g i := by
  constructor
  · intro ha
    obtain ⟨hm, hi⟩ := allFactorsList_monic_and_irreducible hn S hh
    exact eq_of_monic_of_irreducible_of_aeval_eq_zero hm hi (S.g_monic i) (S.g_irreducible i)
      ha (aeval_rootG hn S i)
  · rintro rfl; exact aeval_rootG hn S i

theorem aeval_rootG_inv_eq_zero_iff {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) {h : F[X]} (hh : h ∈ allFactorsList S) :
    Polynomial.aeval (rootG S i)⁻¹ h = 0 ↔ h = reciprocal (S.g i) := by
  have hg0 := g_coeff_zero_ne_zero hn S i
  have hβ0 : rootG S i ≠ 0 := by
    intro h0
    have ha := aeval_rootG hn S i
    rw [h0] at ha
    exact hg0 (by simpa [Polynomial.aeval_def] using ha)
  have hinv_root : Polynomial.aeval (rootG S i)⁻¹ (reciprocal (S.g i)) = 0 := by
    rw [aeval_reciprocal_eq_zero_iff hg0 (inv_ne_zero hβ0), inv_inv, aeval_rootG hn S i]
  constructor
  · intro ha
    obtain ⟨hm, hi⟩ := allFactorsList_monic_and_irreducible hn S hh
    exact eq_of_monic_of_irreducible_of_aeval_eq_zero hm hi
      (monic_reciprocal hg0) (irreducible_reciprocal (S.g_irreducible i) hg0) ha hinv_root
  · rintro rfl; exact hinv_root

theorem rootF_pow_n {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : (rootF S j) ^ n = 1 := by
  obtain ⟨q, hq⟩ := S.f_dvd_X_pow_sub_one j
  have h := congrArg (Polynomial.aeval (rootF S j)) hq
  rw [map_mul, aeval_rootF hn S j, zero_mul, map_sub, map_pow, Polynomial.aeval_X, map_one] at h
  exact sub_eq_zero.mp h

theorem rootG_pow_n {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : (rootG S i) ^ n = -1 := by
  obtain ⟨q, hq⟩ := S.g_dvd_X_pow_add_one i
  have h := congrArg (Polynomial.aeval (rootG S i)) hq
  rw [map_mul, aeval_rootG hn S i, zero_mul, map_add, map_pow, Polynomial.aeval_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem rootF_ne_zero {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (j : Fin (S.r + S.s)) : rootF S j ≠ 0 := by
  intro h0
  have hp := rootF_pow_n hn S j
  rw [h0, zero_pow hn.ne'] at hp
  exact zero_ne_one hp

theorem rootG_ne_zero {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    (i : Fin (S.t + S.k)) : rootG S i ≠ 0 := by
  intro h0
  have hp := rootG_pow_n hn S i
  rw [h0, zero_pow hn.ne'] at hp
  simp at hp

/-- The list of all $r + s$ representative factors $f_j$ has no duplicates. -/
theorem f_list_nodup {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    (List.ofFn fun u : Fin (S.r + S.s) => S.f u).Nodup := by
  have hnd := allFactorsList_nodup hn h2n S
  rw [allFactorsList] at hnd
  have hsplit : (List.ofFn fun u : Fin (S.r + S.s) => S.f u) =
      (List.ofFn fun u : Fin S.r => S.f ⟨u, Nat.lt_add_right S.s u.2⟩) ++
      (List.ofFn fun u : Fin S.s => S.f ⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩) := by
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
    simp only [List.length_ofFn] at hm1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hmr
    · rfl
    · congr 1; ext; dsimp; omega
  rw [hsplit]
  exact (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1).1

/-- The list of all $t + k$ representative factors $g_i$ has no duplicates. -/
theorem g_list_nodup {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    (List.ofFn fun u : Fin (S.t + S.k) => S.g u).Nodup := by
  have hnd := allFactorsList_nodup hn h2n S
  rw [allFactorsList] at hnd
  have hsplit : (List.ofFn fun u : Fin (S.t + S.k) => S.g u) =
      (List.ofFn fun u : Fin S.t => S.g ⟨u, Nat.lt_add_right S.k u.2⟩) ++
      (List.ofFn fun u : Fin S.k => S.g ⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩) := by
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
    simp only [List.length_ofFn] at hm1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hmt
    · rfl
    · congr 1; ext; dsimp; omega
  rw [hsplit]
  have h1 := (List.nodup_append.mp hnd).1
  have h2' := (List.nodup_append.mp h1).2.1
  have h3 := (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1
  refine List.nodup_append.mpr ⟨h3, h2', fun x hx1 y hy2 heq' ↦ ?_⟩
  exact (List.nodup_append.mp h1).2.2 x (List.mem_append_right _ hx1) y hy2 heq'

theorem f_ne_X_sub_one_of_not_lt_delta {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj : ¬ (j : ℕ) < delta n) :
    S.f j ≠ Polynomial.X - 1 := by
  intro heq
  have h0_lt : 0 < S.r + S.s := lt_of_lt_of_le (delta_pos n) (Nat.le_add_right_of_le S.delta_le_r)
  have hne : j ≠ ⟨0, h0_lt⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    have := delta_pos n
    omega
  exact hne (List.nodup_ofFn.mp (f_list_nodup hn h2n S) (heq.trans S.f_zero.symm))

theorem f_ne_X_add_one_of_not_lt_delta {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj : ¬ (j : ℕ) < delta n) :
    S.f j ≠ Polynomial.X + 1 := by
  have h2n_ne : (2 : F) * (n : F) ≠ 0 := by simpa [Nat.cast_mul] using h2n
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h2n_ne
  intro heq
  rcases Nat.even_or_odd n with hev | hodd
  · have h1_lt : 1 < S.r + S.s := by
      have hd := S.delta_le_r; rw [delta_of_even hev] at hd; omega
    have hne : j ≠ ⟨1, h1_lt⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      rw [delta_of_even hev] at hj
      omega
    exact hne (List.nodup_ofFn.mp (f_list_nodup hn h2n S)
      (heq.trans (S.f_one_of_even hev h1_lt).symm))
  · obtain ⟨q, hq⟩ := S.f_dvd_X_pow_sub_one j
    rw [heq] at hq
    have hev_eval := congrArg (Polynomial.eval (-1 : F)) hq
    simp [hodd.neg_one_pow] at hev_eval
    apply h2
    linear_combination -hev_eval

theorem g_ne_X_sub_one {n : ℕ} (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) :
    S.g i ≠ Polynomial.X - 1 := by
  have h2n_ne : (2 : F) * (n : F) ≠ 0 := by simpa [Nat.cast_mul] using h2n
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h2n_ne
  intro heq
  obtain ⟨q, hq⟩ := S.g_dvd_X_pow_add_one i
  rw [heq] at hq
  have hev_eval := congrArg (Polynomial.eval (1 : F)) hq
  simp at hev_eval
  apply h2
  linear_combination hev_eval

theorem g_ne_X_add_one_of_not_lt_mu {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi : ¬ (i : ℕ) < mu n) :
    S.g i ≠ Polynomial.X + 1 := by
  have h2n_ne : (2 : F) * (n : F) ≠ 0 := by simpa [Nat.cast_mul] using h2n
  have h2 : (2 : F) ≠ 0 := left_ne_zero_of_mul h2n_ne
  intro heq
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨q, hq⟩ := S.g_dvd_X_pow_add_one i
    rw [heq] at hq
    have hev_eval := congrArg (Polynomial.eval (-1 : F)) hq
    simp [hev.neg_one_pow] at hev_eval
    apply h2
    linear_combination hev_eval
  · have h0_lt : 0 < S.t + S.k := by
      have hm := S.mu_le_t; rw [mu_of_odd hodd] at hm; omega
    have hne : i ≠ ⟨0, h0_lt⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      rw [mu_of_odd hodd] at hi
      omega
    exact hne (List.nodup_ofFn.mp (g_list_nodup hn h2n S)
      (heq.trans (S.g_zero_of_odd hodd h0_lt).symm))

theorem rootF_ne_inv_of_not_lt_delta {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (hj : ¬ (j : ℕ) < delta n) :
    rootF S j ≠ (rootF S j)⁻¹ := by
  intro heq
  have hα0 := rootF_ne_zero hn S j
  have hsq : rootF S j ^ 2 = 1 := by
    rw [sq]
    conv_lhs => arg 2; rw [heq]
    exact mul_inv_cancel₀ hα0
  have hfac : (rootF S j - 1) * (rootF S j + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hα1 : rootF S j = 1 := sub_eq_zero.mp h1
    have hev : (S.f j).eval 1 = 0 := by
      have ha := aeval_rootF hn S j; rw [hα1] at ha
      simpa [Polynomial.aeval_def] using ha
    rcases (S.f_irreducible j).dvd_iff.mp (Polynomial.dvd_iff_isRoot.mpr hev) with hu | hassoc
    · exact (Polynomial.irreducible_X_sub_C (1 : F)).not_isUnit hu
    · exact f_ne_X_sub_one_of_not_lt_delta hn h2n S j hj
        (Polynomial.eq_of_monic_of_associated (S.f_monic j) (Polynomial.monic_X_sub_C 1) hassoc)
  · have hαm1 : rootF S j = -1 := eq_neg_of_add_eq_zero_left h2
    have hev : (S.f j).eval (-1) = 0 := by
      have ha := aeval_rootF hn S j; rw [hαm1] at ha
      apply (algebraMap F (SplitField F n)).injective
      rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id,
        map_neg, map_one, ← Polynomial.aeval_def]
      exact ha
    have hdvd : Polynomial.X + 1 ∣ S.f j := by
      simpa [sub_eq_add_neg] using Polynomial.dvd_iff_isRoot.mpr hev
    have hirr : Irreducible ((Polynomial.X : F[X]) + 1) := by
      simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : F)
    rcases (S.f_irreducible j).dvd_iff.mp hdvd with hu | hassoc
    · exact hirr.not_isUnit hu
    · exact f_ne_X_add_one_of_not_lt_delta hn h2n S j hj
        (Polynomial.eq_of_monic_of_associated (S.f_monic j) (Polynomial.monic_X_add_C 1) hassoc)

theorem rootG_ne_inv_of_not_lt_mu {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i : Fin (S.t + S.k)) (hi : ¬ (i : ℕ) < mu n) :
    rootG S i ≠ (rootG S i)⁻¹ := by
  intro heq
  have hβ0 := rootG_ne_zero hn S i
  have hsq : rootG S i ^ 2 = 1 := by
    rw [sq]
    conv_lhs => arg 2; rw [heq]
    exact mul_inv_cancel₀ hβ0
  have hfac : (rootG S i - 1) * (rootG S i + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hβ1 : rootG S i = 1 := sub_eq_zero.mp h1
    have hev : (S.g i).eval 1 = 0 := by
      have ha := aeval_rootG hn S i; rw [hβ1] at ha
      simpa [Polynomial.aeval_def] using ha
    rcases (S.g_irreducible i).dvd_iff.mp (Polynomial.dvd_iff_isRoot.mpr hev) with hu | hassoc
    · exact (Polynomial.irreducible_X_sub_C (1 : F)).not_isUnit hu
    · exact g_ne_X_sub_one h2n S i
        (Polynomial.eq_of_monic_of_associated (S.g_monic i) (Polynomial.monic_X_sub_C 1) hassoc)
  · have hβm1 : rootG S i = -1 := eq_neg_of_add_eq_zero_left h2
    have hev : (S.g i).eval (-1) = 0 := by
      have ha := aeval_rootG hn S i; rw [hβm1] at ha
      apply (algebraMap F (SplitField F n)).injective
      rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id,
        map_neg, map_one, ← Polynomial.aeval_def]
      exact ha
    have hdvd : Polynomial.X + 1 ∣ S.g i := by
      simpa [sub_eq_add_neg] using Polynomial.dvd_iff_isRoot.mpr hev
    have hirr : Irreducible ((Polynomial.X : F[X]) + 1) := by
      simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : F)
    rcases (S.g_irreducible i).dvd_iff.mp hdvd with hu | hassoc
    · exact hirr.not_isUnit hu
    · exact g_ne_X_add_one_of_not_lt_mu hn h2n S i hi
        (Polynomial.eq_of_monic_of_associated (S.g_monic i) (Polynomial.monic_X_add_C 1) hassoc)

theorem f_eq_iff {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j j' : Fin (S.r + S.s)) :
    S.f j = S.f j' ↔ j = j' :=
  ⟨fun h ↦ List.nodup_ofFn.mp (f_list_nodup hn h2n S) h, congrArg S.f⟩

theorem g_eq_iff {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (i i' : Fin (S.t + S.k)) :
    S.g i = S.g i' ↔ i = i' :=
  ⟨fun h ↦ List.nodup_ofFn.mp (g_list_nodup hn h2n S) h, congrArg S.g⟩

theorem reciprocal_f_inj {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    {j j' : Fin (S.r + S.s)} (heq : reciprocal (S.f j) = reciprocal (S.f j')) :
    S.f j = S.f j' := by
  have h := congrArg reciprocal heq
  rwa [reciprocal_reciprocal (S.f_monic j) (f_coeff_zero_ne_zero hn S j),
    reciprocal_reciprocal (S.f_monic j') (f_coeff_zero_ne_zero hn S j')] at h

theorem reciprocal_g_inj {n : ℕ} (hn : 0 < n) (S : ReciprocalCyclotomicSplit F n)
    {i i' : Fin (S.t + S.k)} (heq : reciprocal (S.g i) = reciprocal (S.g i')) :
    S.g i = S.g i' := by
  have h := congrArg reciprocal heq
  rwa [reciprocal_reciprocal (S.g_monic i) (g_coeff_zero_ne_zero hn S i),
    reciprocal_reciprocal (S.g_monic i') (g_coeff_zero_ne_zero hn S i')] at h

private lemma allFactorsList_nodup_split {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) :
    (∀ a ∈ (List.ofFn fun j : Fin S.r => S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ++
        (List.ofFn fun j : Fin S.s => S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩),
      ∀ b ∈ List.ofFn fun j : Fin S.s => reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩),
      a ≠ b) ∧
    (∀ a ∈ (List.ofFn fun j : Fin S.r => S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ++
        (List.ofFn fun j : Fin S.s => S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ++
        (List.ofFn fun j : Fin S.s => reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)),
      ∀ b ∈ List.ofFn fun i : Fin S.t => S.g ⟨i, Nat.lt_add_right S.k i.2⟩,
      a ≠ b) ∧
    (∀ a ∈ (List.ofFn fun j : Fin S.r => S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ++
        (List.ofFn fun j : Fin S.s => S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ++
        (List.ofFn fun j : Fin S.s => reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) ++
        (List.ofFn fun i : Fin S.t => S.g ⟨i, Nat.lt_add_right S.k i.2⟩),
      ∀ b ∈ List.ofFn fun i : Fin S.k => S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩,
      a ≠ b) ∧
    (∀ a ∈ (List.ofFn fun j : Fin S.r => S.f ⟨j, Nat.lt_add_right S.s j.2⟩) ++
        (List.ofFn fun j : Fin S.s => S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩) ++
        (List.ofFn fun j : Fin S.s => reciprocal (S.f ⟨S.r + j, Nat.add_lt_add_left j.2 S.r⟩)) ++
        (List.ofFn fun i : Fin S.t => S.g ⟨i, Nat.lt_add_right S.k i.2⟩) ++
        (List.ofFn fun i : Fin S.k => S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩),
      ∀ b ∈ List.ofFn fun i : Fin S.k => reciprocal (S.g ⟨S.t + i, Nat.add_lt_add_left i.2 S.t⟩),
      a ≠ b) := by
  have hnd := allFactorsList_nodup hn h2n S
  rw [allFactorsList] at hnd
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_append.mp h1.1
  have h3 := List.nodup_append.mp h2.1
  have h4 := List.nodup_append.mp h3.1
  exact ⟨h4.2.2, h3.2.2, h2.2.2, h1.2.2⟩

theorem f_ne_reciprocal_f_of_lt_r {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {j j' : Fin (S.r + S.s)}
    (hj : (j : ℕ) < S.r) (hj' : S.r ≤ (j' : ℕ)) :
    S.f j ≠ reciprocal (S.f j') := by
  intro heq
  let u : Fin S.r := ⟨j, hj⟩
  let v : Fin S.s := ⟨(j' : ℕ) - S.r, by omega⟩
  have hv_idx : (⟨S.r + v, Nat.add_lt_add_left v.2 S.r⟩ : Fin (S.r + S.s)) = j' := by
    ext; dsimp [v]; omega
  have hx1 : S.f j ∈ List.ofFn fun w : Fin S.r => S.f ⟨w, Nat.lt_add_right S.s w.2⟩ :=
    List.mem_ofFn.mpr ⟨u, rfl⟩
  have hx2 : S.f j ∈ List.ofFn fun w : Fin S.s =>
      reciprocal (S.f ⟨S.r + w, Nat.add_lt_add_left w.2 S.r⟩) :=
    List.mem_ofFn.mpr ⟨v, by rw [hv_idx, heq]⟩
  exact (allFactorsList_nodup_split hn h2n S).1 _ (List.mem_append_left _ hx1) _ hx2 rfl

theorem f_ne_reciprocal_f_of_r_le_ne {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {j j' : Fin (S.r + S.s)}
    (hj : S.r ≤ (j : ℕ)) (hj' : S.r ≤ (j' : ℕ)) :
    S.f j ≠ reciprocal (S.f j') := by
  intro heq
  let u : Fin S.s := ⟨(j : ℕ) - S.r, by omega⟩
  let v : Fin S.s := ⟨(j' : ℕ) - S.r, by omega⟩
  have hu : (⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩ : Fin (S.r + S.s)) = j := by
    ext; dsimp [u]; omega
  have hv : (⟨S.r + v, Nat.add_lt_add_left v.2 S.r⟩ : Fin (S.r + S.s)) = j' := by
    ext; dsimp [v]; omega
  have hx1 : S.f j ∈ List.ofFn fun w : Fin S.s => S.f ⟨S.r + w, Nat.add_lt_add_left w.2 S.r⟩ :=
    List.mem_ofFn.mpr ⟨u, congrArg S.f hu⟩
  have hx2 : S.f j ∈ List.ofFn fun w : Fin S.s =>
      reciprocal (S.f ⟨S.r + w, Nat.add_lt_add_left w.2 S.r⟩) :=
    List.mem_ofFn.mpr ⟨v, by rw [hv, heq]⟩
  exact (allFactorsList_nodup_split hn h2n S).1 _ (List.mem_append_right _ hx1) _ hx2 rfl

theorem g_ne_reciprocal_g_of_lt_t {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {i i' : Fin (S.t + S.k)}
    (hi : (i : ℕ) < S.t) (hi' : S.t ≤ (i' : ℕ)) :
    S.g i ≠ reciprocal (S.g i') := by
  intro heq
  let u : Fin S.t := ⟨i, hi⟩
  let v : Fin S.k := ⟨(i' : ℕ) - S.t, by omega⟩
  have hv_idx : (⟨S.t + v, Nat.add_lt_add_left v.2 S.t⟩ : Fin (S.t + S.k)) = i' := by
    ext; dsimp [v]; omega
  have hx1 : S.g i ∈ List.ofFn fun w : Fin S.t => S.g ⟨w, Nat.lt_add_right S.k w.2⟩ :=
    List.mem_ofFn.mpr ⟨u, rfl⟩
  have hx2 : S.g i ∈ List.ofFn fun w : Fin S.k =>
      reciprocal (S.g ⟨S.t + w, Nat.add_lt_add_left w.2 S.t⟩) :=
    List.mem_ofFn.mpr ⟨v, by rw [hv_idx, heq]⟩
  exact (allFactorsList_nodup_split hn h2n S).2.2.2 _
    (List.mem_append_left _ (List.mem_append_right _ hx1)) _ hx2 rfl

theorem g_ne_reciprocal_g_of_t_le_ne {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) {i i' : Fin (S.t + S.k)}
    (hi : S.t ≤ (i : ℕ)) (hi' : S.t ≤ (i' : ℕ)) :
    S.g i ≠ reciprocal (S.g i') := by
  intro heq
  let u : Fin S.k := ⟨(i : ℕ) - S.t, by omega⟩
  let v : Fin S.k := ⟨(i' : ℕ) - S.t, by omega⟩
  have hu : (⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩ : Fin (S.t + S.k)) = i := by
    ext; dsimp [u]; omega
  have hv : (⟨S.t + v, Nat.add_lt_add_left v.2 S.t⟩ : Fin (S.t + S.k)) = i' := by
    ext; dsimp [v]; omega
  have hx1 : S.g i ∈ List.ofFn fun w : Fin S.k => S.g ⟨S.t + w, Nat.add_lt_add_left w.2 S.t⟩ :=
    List.mem_ofFn.mpr ⟨u, congrArg S.g hu⟩
  have hx2 : S.g i ∈ List.ofFn fun w : Fin S.k =>
      reciprocal (S.g ⟨S.t + w, Nat.add_lt_add_left w.2 S.t⟩) :=
    List.mem_ofFn.mpr ⟨v, by rw [hv, heq]⟩
  exact (allFactorsList_nodup_split hn h2n S).2.2.2 _ (List.mem_append_right _ hx1) _ hx2 rfl

theorem f_ne_g_and_reciprocal_g {n : ℕ} (hn : 0 < n) (h2n : ((2 * n : ℕ) : F) ≠ 0)
    (S : ReciprocalCyclotomicSplit F n) (j : Fin (S.r + S.s)) (i : Fin (S.t + S.k)) :
    S.f j ≠ S.g i ∧ S.f j ≠ reciprocal (S.g i) := by
  obtain ⟨_, hfg1, hfg2, hfrg⟩ := allFactorsList_nodup_split hn h2n S
  have hf_mem : S.f j ∈
      (List.ofFn fun u : Fin S.r => S.f ⟨u, Nat.lt_add_right S.s u.2⟩) ++
      (List.ofFn fun u : Fin S.s => S.f ⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩) ++
      (List.ofFn fun u : Fin S.s => reciprocal (S.f ⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩)) := by
    by_cases hj : (j : ℕ) < S.r
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩))
    · let u : Fin S.s := ⟨(j : ℕ) - S.r, by omega⟩
      have hu : (⟨S.r + u, Nat.add_lt_add_left u.2 S.r⟩ : Fin (S.r + S.s)) = j := by
        ext; dsimp [u]; omega
      exact List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨u, congrArg S.f hu⟩))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hi : (i : ℕ) < S.t
    · have hg_mem : S.g i ∈ List.ofFn fun u : Fin S.t => S.g ⟨u, Nat.lt_add_right S.k u.2⟩ :=
        List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
      exact hfg1 _ hf_mem _ hg_mem h
    · let u : Fin S.k := ⟨(i : ℕ) - S.t, by omega⟩
      have hu : (⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩ : Fin (S.t + S.k)) = i := by
        ext; dsimp [u]; omega
      have hg_mem : S.g i ∈ List.ofFn fun u : Fin S.k =>
          S.g ⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩ :=
        List.mem_ofFn.mpr ⟨u, congrArg S.g hu⟩
      exact hfg2 _ (List.mem_append_left _ hf_mem) _ hg_mem h
  · by_cases hi : (i : ℕ) < S.t
    · have hself : reciprocal (S.g i) = S.g i := S.g_selfReciprocal i hi
      have hg_mem : S.g i ∈ List.ofFn fun u : Fin S.t => S.g ⟨u, Nat.lt_add_right S.k u.2⟩ :=
        List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
      exact hfg1 _ hf_mem _ hg_mem (h.trans hself)
    · let u : Fin S.k := ⟨(i : ℕ) - S.t, by omega⟩
      have hu : (⟨S.t + u, Nat.add_lt_add_left u.2 S.t⟩ : Fin (S.t + S.k)) = i := by
        ext; dsimp [u]; omega
      have hrg_mem : reciprocal (S.g i) ∈ List.ofFn fun w : Fin S.k =>
          reciprocal (S.g ⟨S.t + w, Nat.add_lt_add_left w.2 S.t⟩) :=
        List.mem_ofFn.mpr ⟨u, by rw [hu]⟩
      exact hfrg _ (List.mem_append_left _ (List.mem_append_left _ hf_mem)) _ hrg_mem h

end Factors

end Papers.arxiv_2501_01502
