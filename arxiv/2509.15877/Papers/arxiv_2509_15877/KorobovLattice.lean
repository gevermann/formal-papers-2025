module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import Papers.arxiv_2509_15877.DyadicWalsh
public import Papers.arxiv_2509_15877.PolyModSet

/-!
# Korobov Polynomial Lattice Point Sets over $\mathbb{Z}_2[x]$ and Dual-Hit Root Bounds

This module formalizes base-$2$ Korobov polynomial lattice point sets $P_p(q)$ over
$\mathbb{Z}_2[x]$ (`Polynomial (ZMod 2)`) and the algebraic dual-hit root bound built on top of
`Papers.«arxiv-2509.15877».PolyModSet`:

1. **Korobov polynomial lattice point sets $P_p(q)$ and Walsh orthogonality**: defines the
   generating vector `korobovGenVec`, points `korobovPoint`, and $2^m$-point configuration
   `korobovPointSet`, proves dyadic XOR digit linearity `realDigit_korobovPoint_xor` and exact
   Walsh character orthogonality `sum_walshMulti_korobovPointSet`, and establishes the algebraic
   root bound `card_korobov_dual_hits_le` over the residue field $\mathbb{Z}_2[x] / (p)$ showing
   that at most $s - 1$ generators $q \in G_m$ satisfy the dual-lattice divisibility condition for
   any nonzero bounded frequency vector $k \in \{0, \dots, 2^m - 1\}^s \setminus \{0\}$.
2. **Concrete degree-$2$ irreducible modulus benchmark**: proves degree and irreducibility of
   $X^2 + X + 1 \in \mathbb{Z}_2[X]$.

## Main declarations

- `Papers.«arxiv-2509.15877».korobovGenVec`, `Papers.«arxiv-2509.15877».korobovPoint`,
  `Papers.«arxiv-2509.15877».korobovPointSet`,
  `Papers.«arxiv-2509.15877».natDegree_pos_of_irreducible`,
  `Papers.«arxiv-2509.15877».korobovGenVec_mem_polyModSet`,
  `Papers.«arxiv-2509.15877».korobovPoint_eq_polyLatticePoint`,
  `Papers.«arxiv-2509.15877».korobovPoint_eq_polyLatticePoint_pow`,
  `Papers.«arxiv-2509.15877».korobovPoint_mem_unitCube`,
  `Papers.«arxiv-2509.15877».korobovPointSet_mem_unitCube`,
  `Papers.«arxiv-2509.15877».realDigit_korobovPoint`,
  `Papers.«arxiv-2509.15877».realDigit_korobovPoint_xor`,
  `Papers.«arxiv-2509.15877».sum_walshMulti_korobovPointSet`: Korobov polynomial lattice point
  sets, XOR digit linearity, and Walsh character orthogonality.
- `Papers.«arxiv-2509.15877».card_korobov_dual_hits_le`,
  `Papers.«arxiv-2509.15877».natDegree_X_sq_add_X_add_one`,
  `Papers.«arxiv-2509.15877».irreducible_X_sq_add_X_add_one`: fundamental algebraic root bound over
  $\mathbb{Z}_2[x] / (p)$ and concrete degree-$2$ irreducible modulus $X^2 + X + 1$.

## Source correspondence

Anchored to Josef Dick and Friedrich Pillichshammer, *"The star discrepancy of a union of
randomly digitally shifted Korobov polynomial lattice point sets depends polynomially on the
dimension"*, `arXiv:2509.15877v2` (`Lat_Star_Dis_acc.tex`):

- Section 1.1 (`Notation`): `korobovGenVec`, `korobovPoint`, `korobovPointSet`.
- Section 2.3 (`\label{sec:main}`, Lemma 2.4 `\label{lem_EDelta}`):
  `realDigit_korobovPoint_xor`, `sum_walshMulti_korobovPointSet`, `card_korobov_dual_hits_le`.
- Section 2.4 (`\label{sec:main2}`, Lemma 2.7 `\label{lem_Kp}`):
  `card_korobov_dual_hits_le`.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory Set Polynomial
open scoped BigOperators Polynomial

/-! ### 1. Korobov Polynomial Lattice Point Set $P_p(q)$ and Dual-Hit Root Bound -/

/-- The Korobov generating vector $\bm{q} = (1, q, q^2, \dots, q^{s - 1}) \bmod p$ in dimension
$s$. -/
noncomputable def korobovGenVec {s : ℕ} (p q : Polynomial (ZMod 2)) :
    Fin s → Polynomial (ZMod 2) :=
  fun j ↦ (q ^ (j : ℕ)) % p

/-- Definitional formula for `korobovGenVec`. -/
theorem korobovGenVec_def {s : ℕ} (p q : Polynomial (ZMod 2)) :
    korobovGenVec (s := s) p q = fun j : Fin s ↦ (q ^ (j : ℕ)) % p := by
  funext j
  rw [korobovGenVec]

@[simp, grind =]
theorem korobovGenVec_apply {s : ℕ} (p q : Polynomial (ZMod 2)) (j : Fin s) :
    korobovGenVec p q j = (q ^ (j : ℕ)) % p := by
  rw [korobovGenVec]

/-- The $n$-th point $\bm{x}_n(q) \in [0, 1)^s$ of the Korobov polynomial lattice point set
$P_p(q)$, defined coordinatewise via the formal Laurent truncation $\nu_m$ of
$n(x) (q(x)^j \bmod p(x)) / p(x)$ in $\mathbb{Z}_2((x^{-1}))$. -/
noncomputable def korobovPoint (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : ℕ) : Fin s → ℝ :=
  fun j ↦
    laurentTruncate m
      (RatFunc.toLaurentInf (ZMod 2)
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
            (QMC.natToPoly 2 m n * korobovGenVec p q j) /
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p))

/-- Definitional formula for `korobovPoint`. -/
theorem korobovPoint_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : ℕ) :
    korobovPoint m p (s := s) q n =
      fun j ↦
        laurentTruncate m
          (RatFunc.toLaurentInf (ZMod 2)
            (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
                (QMC.natToPoly 2 m n * korobovGenVec p q j) /
              algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p)) := by
  funext j
  rw [korobovPoint]

@[simp, grind =]
theorem korobovPoint_apply (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : ℕ) (j : Fin s) :
    korobovPoint m p q n j =
      laurentTruncate m
        (RatFunc.toLaurentInf (ZMod 2)
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
              (QMC.natToPoly 2 m n * korobovGenVec p q j) /
            algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p)) := by
  rw [korobovPoint]

@[simp, grind =]
theorem korobovPoint_zero (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) :
    korobovPoint m p (s := s) q 0 = 0 := by
  ext j
  simp

/-- The $2^m$-point Korobov polynomial lattice configuration $P_p(q) : \mathrm{Fin}(2^m) \to
\mathbb{R}^s$ indexed by $n \in \{0, \dots, 2^m - 1\}$. -/
noncomputable def korobovPointSet (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) : Fin (2 ^ m) → Fin s → ℝ :=
  fun n ↦ korobovPoint m p q n.1

/-- Definitional formula for `korobovPointSet`. -/
theorem korobovPointSet_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) :
    korobovPointSet m p (s := s) q = fun n : Fin (2 ^ m) ↦ korobovPoint m p (s := s) q n.1 := by
  funext n
  rw [korobovPointSet]

@[simp, grind =]
theorem korobovPointSet_apply (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : Fin (2 ^ m)) :
    korobovPointSet m p (s := s) q n = korobovPoint m p (s := s) q n.1 := by
  rw [korobovPointSet]

/-- Every irreducible polynomial over a field has positive degree (`1 ≤ p.natDegree`). -/
theorem natDegree_pos_of_irreducible {F : Type*} [Field F] {p : Polynomial F}
    (hp : Irreducible p) : 1 ≤ p.natDegree :=
  hp.natDegree_pos

/-- Each coordinate of `korobovGenVec p q` belongs to `polyModSet m` when $p \neq 0$ has degree
$m$. -/
theorem korobovGenVec_mem_polyModSet {m s : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (hp_deg : p.natDegree = m) (q : Polynomial (ZMod 2)) (j : Fin s) :
    korobovGenVec p q j ∈ polyModSet m := by
  rw [korobovGenVec_apply]
  exact mod_mem_polyModSet hp hp_deg (q ^ (j : ℕ))

/-- For any nonzero modulus $p \in \mathbb{Z}_2[x]$, `korobovPoint m p q n` coincides with the
polynomial lattice point `QMC.polyLatticePoint m p (korobovGenVec p q) n`. -/
theorem korobovPoint_eq_polyLatticePoint {m s : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (q : Polynomial (ZMod 2)) (n : ℕ) :
    korobovPoint m p (s := s) q n = QMC.polyLatticePoint m p (korobovGenVec p q) n := by
  ext j
  rw [korobovPoint_apply, QMC.polyLatticePoint_def, laurentTruncate_toLaurentInf_div m hp]

/-- Reducing the generating powers $q^j$ modulo $p$ does not alter the negative-power Laurent
truncation: for $p \neq 0$, `korobovPoint m p q n` coincides with
`QMC.polyLatticePoint m p (fun j ↦ q ^ (j : ℕ)) n`. -/
theorem korobovPoint_eq_polyLatticePoint_pow {m s : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (q : Polynomial (ZMod 2)) (n : ℕ) :
    korobovPoint m p (s := s) q n = QMC.polyLatticePoint m p (fun j ↦ q ^ (j : ℕ)) n := by
  ext j
  rw [korobovPoint_apply, QMC.polyLatticePoint_def,
    ← laurentTruncate_toLaurentInf_div m hp (QMC.natToPoly 2 m n * q ^ (j : ℕ))]
  have hp_rf : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).mpr hp
  let B := QMC.natToPoly 2 m n * ((q ^ (j : ℕ)) / p)
  have hpoly : QMC.natToPoly 2 m n * q ^ (j : ℕ) =
      QMC.natToPoly 2 m n * korobovGenVec p q j + p * B := by
    rw [korobovGenVec_apply]
    have hdiv := EuclideanDomain.div_add_mod (q ^ (j : ℕ)) p
    calc QMC.natToPoly 2 m n * q ^ (j : ℕ)
        = QMC.natToPoly 2 m n * (p * (q ^ (j : ℕ) / p) + q ^ (j : ℕ) % p) :=
          congrArg (QMC.natToPoly 2 m n * ·) hdiv.symm
      _ = QMC.natToPoly 2 m n * (q ^ (j : ℕ) % p) + p * B := by ring
  have hrf :
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (QMC.natToPoly 2 m n * q ^ (j : ℕ)) /
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p =
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
            (QMC.natToPoly 2 m n * korobovGenVec p q j) /
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p +
          algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) B := by
    simp only [hpoly, map_add, map_mul, add_div, mul_div_cancel_left₀ _ hp_rf]
  rw [hrf, map_add, laurentTruncate_add_toLaurentInf_poly]

/-- Every Korobov polynomial lattice point lies in the half-open unit cube $[0, 1)^s$
(`unitCube s`). -/
theorem korobovPoint_mem_unitCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : ℕ) :
    korobovPoint m p (s := s) q n ∈ unitCube s := by
  rw [mem_unitCube]
  intro j
  rw [korobovPoint_apply]
  exact laurentTruncate_mem_Ico m _

/-- Every point of `korobovPointSet m p q` lies in `unitCube s`. -/
theorem korobovPointSet_mem_unitCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : Fin (2 ^ m)) :
    korobovPointSet m p (s := s) q n ∈ unitCube s :=
  korobovPoint_mem_unitCube m p q n.1

/-- For $a \ge m$, the $a$-th fractional base-$2$ digit of any coordinate of `korobovPoint m p q n`
vanishes ($\bm{x}_n(q) \in \mathbb{Q}_{2^m}^s$). -/
theorem realDigit_korobovPoint_eq_zero_of_ge {m s : ℕ} (p q : Polynomial (ZMod 2)) (n : ℕ)
    (j : Fin s) {a : ℕ} (ha : m ≤ a) :
    QMC.realDigit 2 (korobovPoint m p q n j) a = 0 := by
  rw [korobovPoint_apply, realDigit_laurentTruncate, ite_eq_right_iff.mpr (by omega)]

/-- Explicit dyadic digit formula for `korobovPoint`: when $p \neq 0$, the $a$-th base-$2$ digit of
the $j$-th coordinate of $\bm{x}_n(q)$ equals
`(QMC.laurentCoeff p (QMC.natToPoly 2 m n * korobovGenVec p q j) (a + 1)).val` for $a < m$, and $0$
for $a \ge m$. -/
theorem realDigit_korobovPoint {m s : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (q : Polynomial (ZMod 2)) (n : ℕ) (j : Fin s) (a : ℕ) :
    QMC.realDigit 2 (korobovPoint m p q n j) a =
      if a < m then
        (QMC.laurentCoeff p (QMC.natToPoly 2 m n * korobovGenVec p q j) (a + 1)).val
      else 0 := by
  rw [congrFun (korobovPoint_eq_polyLatticePoint hp q n) j, QMC.polyLatticePoint_def,
    QMC.realDigit_laurentToReal]

/-- Dyadic group linearity of Korobov lattice points: for $p \neq 0$, every fractional base-$2$
digit of $\bm{x}_{n \oplus n'}(q)$ is the modulo-$2$ sum of the corresponding digits of
$\bm{x}_n(q)$ and $\bm{x}_{n'}(q)$, realizing $\bm{x}_n(q) \oplus \bm{x}_{n'}(q) =
\bm{x}_{n \oplus n'}(q)$. -/
theorem realDigit_korobovPoint_xor {m s : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (q : Polynomial (ZMod 2)) (n n' : ℕ) (j : Fin s) (a : ℕ) :
    QMC.realDigit 2 (korobovPoint m p q (Nat.xor n n') j) a =
      (QMC.realDigit 2 (korobovPoint m p q n j) a +
        QMC.realDigit 2 (korobovPoint m p q n' j) a) % 2 := by
  rw [realDigit_korobovPoint hp, realDigit_korobovPoint hp, realDigit_korobovPoint hp]
  split_ifs with ha
  · rw [natToPoly_xor, add_mul, QMC.laurentCoeff_add, ZMod.val_add]
  · simp

/-- Exact Walsh character orthogonality over the Korobov polynomial lattice point set $P_p(q)$:
for nonzero $p \in \mathbb{Z}_2[x]$ of degree $m$, the character sum
$\sum_{n = 0}^{2^m - 1} \mathrm{wal}_{\bm{k}}(\bm{x}_n(q))$ equals $2^m$ if
$p \mid \sum_{j = 0}^{s - 1} k_j(x) q(x)^j$, and $0$ otherwise. -/
theorem sum_walshMulti_korobovPointSet {m s : ℕ} {p : Polynomial (ZMod 2)} (hp : p ≠ 0)
    (hp_deg : p.natDegree = m) (q : Polynomial (ZMod 2)) (k : Fin s → ℕ)
    [Decidable (p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ))] :
    ∑ n : Fin (2 ^ m), QMC.walshMulti 2 k (korobovPointSet m p q n) =
      if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)
      then ((2 ^ m : ℕ) : ℂ) else 0 := by
  have hpt : ∀ n : Fin (2 ^ m),
      korobovPointSet m p (s := s) q n =
        QMC.polyLatticePoint m p (fun j : Fin s ↦ q ^ (j : ℕ)) n.1 := fun n ↦ by
    rw [korobovPointSet_apply, korobovPoint_eq_polyLatticePoint_pow hp]
  simp_rw [hpt]
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ QMC.walshMulti 2 k (QMC.polyLatticePoint m p (fun j ↦ q ^ (j : ℕ)) r)) (2 ^ m)]
  exact QMC.sum_walshMulti_polyLatticePoint hp hp_deg (fun j ↦ q ^ (j : ℕ)) k

/-- Fundamental algebraic root bound for Korobov dual-lattice hits: for an irreducible modulus
$p \in \mathbb{Z}_2[x]$ of degree $m$ and any nonzero frequency vector
$\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$, at most $s - 1$ polynomials $q \in G_m$
satisfy $p \mid \sum_{j = 0}^{s - 1} k_j(x) q(x)^j$. -/
theorem card_korobov_dual_hits_le {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {k : Fin s → ℕ}
    (hk_lt : ∀ j, k j < 2 ^ m) (hk_ne : k ≠ 0)
    [DecidablePred fun q : Polynomial (ZMod 2) ↦
      p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)] :
    ((polyModSet m).filter fun q ↦
      p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card ≤ s - 1 := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd (Subsingleton.elim k 0) hk_ne
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  have _ : (Ideal.span ({p} : Set (Polynomial (ZMod 2)))).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible hp_irr).isPrime
  let π : Polynomial (ZMod 2) →+* Polynomial (ZMod 2) ⧸ Ideal.span ({p} : Set _) :=
    Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial (ZMod 2))))
  have hinj : Set.InjOn π (polyModSet m : Set (Polynomial (ZMod 2))) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hdvd : p ∣ q₁ - q₂ :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
    by_contra hne
    have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : p.natDegree ≤ (q₁ - q₂).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hsub_ne
    have hdeg_lt : (q₁ - q₂).degree < (m : WithBot ℕ) :=
      (Polynomial.degree_sub_le q₁ q₂).trans_lt
        (max_lt (mem_polyModSet_iff.mp hq₁) (mem_polyModSet_iff.mp hq₂))
    rw [Polynomial.degree_eq_natDegree hsub_ne, Nat.cast_lt] at hdeg_lt
    omega
  let F : Polynomial (Polynomial (ZMod 2) ⧸ Ideal.span ({p} : Set _)) :=
    ∑ j : Fin s, Polynomial.monomial (j : ℕ) (π (QMC.natToPoly 2 m (k j)))
  have hF_ne : F ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hk_ne
    intro hF0
    have hc0 : F.coeff (j₀ : ℕ) = 0 := by rw [hF0, Polynomial.coeff_zero]
    have hcoeff : F.coeff (j₀ : ℕ) = π (QMC.natToPoly 2 m (k j₀)) := by
      simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
        Fin.val_inj]
      rw [Finset.sum_eq_single j₀
        (fun j _ hjj₀ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hjj₀)
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hcoeff] at hc0
    have hpoly0 : QMC.natToPoly 2 m (k j₀) = 0 :=
      hinj (natToPoly_mem_polyModSet m (k j₀)) (zero_mem_polyModSet m) (hc0.trans (map_zero π).symm)
    have hkj0 : k j₀ = 0 := by
      have h := polyToNat_natToPoly (hk_lt j₀)
      rwa [hpoly0, polyToNat_zero, eq_comm] at h
    exact hj₀ hkj0
  have hF_deg : F.natDegree ≤ s - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hjd ↦ by omega
  let H := (polyModSet m).filter fun q ↦
    p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)
  have hcard_img : H.card = (H.image π).card :=
    (Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
  have hsub_roots : H.image π ⊆ F.roots.toFinset := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hdvd : p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ) :=
      (Finset.mem_filter.mp hq).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_ne, Polynomial.IsRoot.def]
    simp only [F, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    have hmap_sum :
        ∑ j : Fin s, π (QMC.natToPoly 2 m (k j)) * π q ^ (j : ℕ) =
          π (∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)) := by
      simp [map_sum, map_mul, map_pow]
    rw [hmap_sum, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdvd
  calc H.card
      = (H.image π).card := hcard_img
    _ ≤ F.roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ Multiset.card F.roots := Multiset.toFinset_card_le F.roots
    _ ≤ F.natDegree := Polynomial.card_roots' F
    _ ≤ s - 1 := hF_deg

/-! ### 2. Concrete Degree-$2$ Irreducible Polynomial Benchmark -/

/-- The polynomial $X^2 + X + 1 \in \mathbb{Z}_2[X]$ has degree $2$. -/
theorem natDegree_X_sq_add_X_add_one :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
  have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, h1]
  rw [h1, Polynomial.natDegree_one]
  omega

/-- The polynomial $X^2 + X + 1 \in \mathbb{Z}_2[X]$ is irreducible over $\mathbb{Z}_2$. -/
theorem irreducible_X_sq_add_X_add_one :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  set P : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : P.natDegree = 2 := natDegree_X_sq_add_X_add_one
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hno_root : ∀ x : ZMod 2, Polynomial.eval x P ≠ 0 := by
    intro x
    have heval : Polynomial.eval x P = x ^ 2 + x + 1 := by
      dsimp only [P]
      rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
    rw [heval]
    fin_cases x <;> decide
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha : a ≠ 0 := fun h0 ↦ hP_ne (hab.trans (by rw [h0, zero_mul]))
    have hb : b ≠ 0 := fun h0 ↦ hP_ne (hab.trans (by rw [h0, mul_zero]))
    have hmul_deg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hdeg]
    rcases eq_or_ne a.natDegree 0 with ha0 | ha_pos
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at ha ⊢
      exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (Polynomial.C_ne_zero.mp ha))
    · rcases eq_or_ne b.natDegree 0 with hb0 | hb_pos
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hb ⊢
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (Polynomial.C_ne_zero.mp hb))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hc1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
        let r : ZMod 2 := -a.coeff 0 / a.coeff 1
        have har : Polynomial.eval r a = 0 := by
          rw [ha_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C, mul_div_cancel₀ _ hc1, neg_add_cancel]
        have hPr : Polynomial.eval r P = 0 := by
          rw [hab, Polynomial.eval_mul, har, zero_mul]
        exact hno_root r hPr

end Papers.arxiv_2509_15877
