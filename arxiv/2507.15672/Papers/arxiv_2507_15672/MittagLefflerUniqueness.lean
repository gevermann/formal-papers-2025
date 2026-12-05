module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15672.MittagLefflerPade

/-!
# Hermite–Jacobi Solution, Uniqueness, and Coprimality for `E_{k,γ}`

Formalization of the algebraic theory of Hermite–Padé and Hermite–Jacobi approximants for the
Mittag–Leffler system $\mathbf{E}_{k,\gamma}$ (`arXiv:2507.15672`, Section 1.3), proved under
standard Lean axioms.

## Main declarations

* `coeff_mul_systemEReal_of_le`, `coeff_aptekarevDenPolyReal_mul_systemEReal_eq_zero`: explicit
  product coefficients for $Q_m(z) E_\gamma(\lambda_j z)$ and vanishing in degrees
  $n_j < N \le n + m$ via the Euler operator $x \frac{d}{dx}$.
* `isHermiteJacobiApprox_aptekarevReal`, `isHermiteJacobiApprox_aptekarev`: the explicit Aptekarev
  polynomials solve `PowerSeries.IsHermiteJacobiApprox` for `systemEReal` and `systemE`.
* `hermitePade_eq_smul_aptekarev`: uniqueness of Problem A for $\mathbf{E}_{k,\gamma}$ up to a
  nonzero scalar multiple, with $Q(0) \neq 0$.
* `hermiteHadamardDet_systemE_ne_zero`: non-vanishing of the block Hadamard determinant
  $H_{n,\vec{m}}(\mathbf{E}_{k,\gamma}) \neq 0$.
* `aptekarevDenPoly_numPoly_no_common_root`: `aptekarevDenPoly` and all `aptekarevNumPoly j` share
  no common root in $\mathbb{C}$.
-/

public section

open Filter Polynomial PowerSeries
open scoped BigOperators

namespace Papers.arxiv_2507_15672

/-! ### Section 3: Euler Operator, Hermite–Jacobi Solution, Uniqueness, and Coprimality -/

section AlgebraicProof

private noncomputable def eulerOp {K : Type*} [CommRing K] (P : K[X]) : K[X] :=
  Polynomial.X * Polynomial.derivative P

private lemma eulerOp_C_mul_X_pow {K : Type*} [CommRing K] (c : K) (s : ℕ) :
    eulerOp (Polynomial.C c * Polynomial.X ^ s) =
      Polynomial.C (c * (s : K)) * Polynomial.X ^ s := by
  dsimp [eulerOp]
  cases s with
  | zero => simp
  | succ s => rw [Polynomial.derivative_C_mul_X_pow]; push_cast; rw [pow_succ']; ring

private lemma iterate_eulerOp_eval_eq_sum {K : Type*} [CommRing K] (P : K[X]) (d : ℕ)
    (hd : P.natDegree ≤ d) (t : ℕ) (x : K) :
    (eulerOp^[t] P).eval x =
      ∑ s ∈ Finset.range (d + 1), P.coeff s * (s : K) ^ t * x ^ s := by
  have hpoly : ∀ n : ℕ, eulerOp^[n] P =
      ∑ s ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff s * (s : K) ^ n) * Polynomial.X ^ s := by
    intro n; induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      exact Polynomial.as_sum_range_C_mul_X_pow' P (hd.trans_lt (Nat.lt_succ_self d))
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]; simp only [eulerOp, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change eulerOp (Polynomial.C (P.coeff s * (s : K) ^ n) * Polynomial.X ^ s) = _
      rw [eulerOp_C_mul_X_pow, pow_succ]; ring_nf
  rw [hpoly t, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

private lemma iterate_eulerOp_dvd_sub_pow {K : Type*} [CommRing K] (a : K) :
    ∀ (t r : ℕ), r ≤ t → ∀ H : K[X], ∃ L : K[X],
      eulerOp^[r] ((Polynomial.X - Polynomial.C a) ^ t * H) =
        (Polynomial.X - Polynomial.C a) ^ (t - r) *
          (Polynomial.C (t.descFactorial r : K) * Polynomial.X ^ r * H +
            (Polynomial.X - Polynomial.C a) * L)
  | t, 0, _, H => ⟨0, by simp⟩
  | t, r + 1, hrt, H => by
    obtain ⟨L, hL⟩ := iterate_eulerOp_dvd_sub_pow a t r (Nat.le_of_succ_le hrt) H
    rw [Function.iterate_succ_apply', hL]
    set Q := Polynomial.C (t.descFactorial r : K) * Polynomial.X ^ r * H +
      (Polynomial.X - Polynomial.C a) * L
    have htr : t - r = (t - (r + 1)) + 1 := by omega
    have hderiv : eulerOp ((Polynomial.X - Polynomial.C a) ^ (t - r) * Q) =
        (Polynomial.X - Polynomial.C a) ^ (t - (r + 1)) *
          (Polynomial.C ((t - r : ℕ) : K) * Polynomial.X * Q +
            (Polynomial.X - Polynomial.C a) * (Polynomial.X * Polynomial.derivative Q)) := by
      dsimp [eulerOp]
      rw [htr, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel,
        pow_succ, ← htr]
      ring
    rw [hderiv]
    refine ⟨Polynomial.C ((t - r : ℕ) : K) * Polynomial.X * L +
      Polynomial.X * Polynomial.derivative Q, ?_⟩
    congr 1
    dsimp [Q]
    rw [Nat.cast_mul, map_mul, pow_succ]
    ring

private lemma sum_poly_mul_pow_eq_zero_of_dvd {K : Type*} [CommRing K] {a : K} {m d : ℕ}
    {P : K[X]} (hP : P.natDegree ≤ d) (hdvd : (Polynomial.X - Polynomial.C a) ^ m ∣ P)
    (g : K[X]) (hg : g.natDegree < m) :
    ∑ s ∈ Finset.range (d + 1), P.coeff s * g.eval (s : K) * a ^ s = 0 := by
  have hsum_g := Polynomial.as_sum_range_C_mul_X_pow' g hg
  have hterm : ∀ s ∈ Finset.range (d + 1), P.coeff s * g.eval (s : K) * a ^ s =
      ∑ t ∈ Finset.range m, g.coeff t * (P.coeff s * (s : K) ^ t * a ^ s) := fun s _ ↦ by
    conv_lhs => rw [hsum_g, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [← Finset.mul_sum, ← iterate_eulerOp_eval_eq_sum P d hP t a]
  rcases hdvd with ⟨H, rfl⟩
  obtain ⟨L, hL⟩ := iterate_eulerOp_dvd_sub_pow a m t ht.le H
  rw [hL]; simp [sub_self, zero_pow (by omega : m - t ≠ 0)]

private lemma pow_sub_dvd_of_monic_family {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) {d m : ℕ} {P : K[X]} (hP : P.natDegree ≤ d)
    (g : Fin m → K[X]) (hg_monic : ∀ i : Fin m, (g i).Monic)
    (hg_deg : ∀ i : Fin m, (g i).natDegree = i.1)
    (hsum : ∀ i : Fin m,
      ∑ s ∈ Finset.range (d + 1), P.coeff s * (g i).eval (s : K) * a ^ s = 0) :
    ∀ t ≤ m, (Polynomial.X - Polynomial.C a) ^ t ∣ P := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨H, hH⟩ := ih (Nat.le_of_succ_le ht)
    let i : Fin m := ⟨t, ht⟩
    let q : K[X] := Polynomial.X ^ t - g i
    have hq_sum : ∑ s ∈ Finset.range (d + 1), P.coeff s * q.eval (s : K) * a ^ s = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · refine sum_poly_mul_pow_eq_zero_of_dvd hP ⟨H, hH⟩ q ?_
        rcases lt_or_eq_of_le ((Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le t) (hg_deg i).le)) with hlt | heq
        · exact hlt
        · exfalso
          have hgi : (g i).coeff t = 1 := by
            have hlc := (hg_monic i).leadingCoeff; rwa [Polynomial.leadingCoeff, hg_deg i] at hlc
          have hc : q.coeff t = 0 := by simp [q, Polynomial.coeff_X_pow, hgi]
          have hlead : q.leadingCoeff = 0 := by rwa [Polynomial.leadingCoeff, heq]
          exact hq0 (Polynomial.leadingCoeff_eq_zero.mp hlead)
    have hsum_t : ∑ s ∈ Finset.range (d + 1), P.coeff s * (s : K) ^ t * a ^ s = 0 := by
      have hsplit : ∀ s ∈ Finset.range (d + 1),
          P.coeff s * (s : K) ^ t * a ^ s =
            P.coeff s * (g i).eval (s : K) * a ^ s +
              P.coeff s * q.eval (s : K) * a ^ s := by
        intro s _; dsimp [q]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum i, hq_sum, add_zero]
    obtain ⟨L, hL⟩ := iterate_eulerOp_dvd_sub_pow a t t le_rfl H
    have hev : (eulerOp^[t] ((Polynomial.X - Polynomial.C a) ^ t * H)).eval a = 0 := by
      rw [← hH, iterate_eulerOp_eval_eq_sum P d hP t a]; exact hsum_t
    rw [hL] at hev
    simp only [Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, sub_self,
      zero_mul, add_zero] at hev
    have hfac : (t.descFactorial t : K) ≠ 0 := by
      rw [Nat.descFactorial_self]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hHa : H.eval a = 0 :=
      (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hfac (pow_ne_zero t ha))
    obtain ⟨H₁, hH₁⟩ := Polynomial.dvd_iff_isRoot.mpr hHa
    exact ⟨H₁, by rw [hH, hH₁, pow_succ]; ring⟩

theorem coeff_mul_systemEReal_of_le {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (j : Fin k) {N : ℕ}
    (hN : PowerSeries.multiIndexOrder mVec ≤ N) :
    ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) * systemEReal γ lam j).coeff N =
      ((lam j) ^ (N - PowerSeries.multiIndexOrder mVec) /
          (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)).eval γ) *
        ∑ s ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
          (lamPoly lam mVec).coeff s *
            ((ascPochhammer ℝ (n + s)).eval γ /
              (ascPochhammer ℝ (N - PowerSeries.multiIndexOrder mVec + s)).eval γ) *
            (lam j) ^ s := by
  rw [coeff_poly_mul_series_of_le (natDegree_aptekarevDenPolyReal_le γ n lam mVec) hN,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [coeff_aptekarevDenPolyReal_sub hγ n lam mVec (Nat.lt_succ_iff.mp hs),
    systemEReal_apply, coeff_mittagLefflerSeriesReal, pow_add]; ring

theorem coeff_aptekarevDenPolyReal_mul_systemEReal_eq_zero {γ : ℝ} (hγ : NonNegIntFree γ)
    (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (hn : ∀ i : Fin k, mVec i ≤ n + 1) (j : Fin k) {N : ℕ}
    (hN1 : PowerSeries.hermiteNumDeg n mVec j < N)
    (hN2 : N ≤ n + PowerSeries.multiIndexOrder mVec) :
    ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) * systemEReal γ lam j).coeff N = 0 := by
  set m := PowerSeries.multiIndexOrder mVec
  have hmN : m ≤ N := by have := hn j; rw [PowerSeries.hermiteNumDeg_def] at hN1; omega
  rw [coeff_mul_systemEReal_of_le hγ n lam mVec j hmN]
  let d : ℕ := n + m - N
  have hd_lt : d < mVec j := by rw [PowerSeries.hermiteNumDeg_def] at hN1; omega
  let g : ℝ[X] := (ascPochhammer ℝ d).comp
    (Polynomial.X + Polynomial.C (((N - m : ℕ) : ℝ) + γ))
  have hg_deg : g.natDegree < mVec j :=
    Polynomial.natDegree_comp_le.trans_lt (by
      rw [ascPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]; exact hd_lt)
  have hsum_eq : ∑ s ∈ Finset.range (m + 1),
      (lamPoly lam mVec).coeff s *
        ((ascPochhammer ℝ (n + s)).eval γ / (ascPochhammer ℝ (N - m + s)).eval γ) *
        (lam j) ^ s =
      ∑ s ∈ Finset.range (m + 1), (lamPoly lam mVec).coeff s * g.eval (s : ℝ) * (lam j) ^ s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul := ascPochhammer_shift_mul_eq γ (a := N - m + s) (b := d)
    rw [show (N - m + s) + d = n + s by omega] at hmul
    have hev : g.eval (s : ℝ) = (ascPochhammer ℝ d).eval (((N - m + s : ℕ) : ℝ) + γ) := by
      dsimp [g]; simp [add_comm, add_left_comm]
    rw [hev, ← hmul, mul_div_cancel_left₀ _ (ascPochhammer_eval_ne_zero_real hγ (N - m + s))]
  have hdvd : (Polynomial.X - Polynomial.C (lam j)) ^ (mVec j) ∣ lamPoly lam mVec := by
    rw [lamPoly_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  rw [hsum_eq, sum_poly_mul_pow_eq_zero_of_dvd (natDegree_lamPoly lam mVec).le hdvd g hg_deg,
    mul_zero]

/-- **Real Hermite–Jacobi approximation**: for $\gamma \notin \{0, -1, -2, \dots\}$ and
$m_i \le n + 1$ for all $i$, `(aptekarevNumPolyReal, aptekarevDenPolyReal)` solves
`IsHermiteJacobiApprox (systemEReal γ lam) n mVec`. -/
theorem isHermiteJacobiApprox_aptekarevReal {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1) :
    PowerSeries.IsHermiteJacobiApprox (systemEReal γ lam) n mVec
      (aptekarevNumPolyReal γ n lam mVec) (aptekarevDenPolyReal γ n lam mVec) := by
  rw [PowerSeries.isHermiteJacobiApprox_iff_field]
  refine ⟨natDegree_aptekarevDenPolyReal_le γ n lam mVec,
    fun j ↦ natDegree_aptekarevNumPolyReal_le γ n lam mVec j,
    by rw [eval_zero_aptekarevDenPolyReal]; exact one_ne_zero, fun j l hl ↦ ?_⟩
  rw [map_sub, Polynomial.coeff_coe, coeff_aptekarevNumPolyReal]
  split_ifs with hlj
  · exact sub_self _
  · rw [sub_zero]
    exact coeff_aptekarevDenPolyReal_mul_systemEReal_eq_zero hγ n lam mVec hn j
      (not_le.mp hlj) hl

/-- **Complex Hermite–Jacobi approximation**: for $\gamma \notin \{0, -1, -2, \dots\}$ and
$m_i \le n + 1$ for all $i$, `(aptekarevNumPoly, aptekarevDenPoly)` solves
`IsHermiteJacobiApprox (systemE γ lam) n mVec`. -/
theorem isHermiteJacobiApprox_aptekarev {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1) :
    PowerSeries.IsHermiteJacobiApprox (systemE γ lam) n mVec
      (aptekarevNumPoly γ n lam mVec) (aptekarevDenPoly γ n lam mVec) := by
  have hreal := (PowerSeries.isHermiteJacobiApprox_iff_field _ _ _ _ _).mp
    (isHermiteJacobiApprox_aptekarevReal hγ n lam mVec hn)
  rw [PowerSeries.isHermiteJacobiApprox_iff_field]
  refine ⟨natDegree_aptekarevDenPoly_le γ n lam mVec,
    fun j ↦ natDegree_aptekarevNumPoly_le γ n lam mVec j,
    by rw [eval_zero_aptekarevDenPoly]; exact one_ne_zero, fun j l hl ↦ ?_⟩
  have hmap := congrArg Complex.ofRealHom (hreal.2.2.2 j l hl)
  rw [aptekarevDenPoly_def, aptekarevNumPoly_def, coe_poly_map_ofReal, coe_poly_map_ofReal,
    ← map_systemEReal, ← map_mul, ← map_sub, PowerSeries.coeff_map]
  simpa using hmap

/-- **Uniqueness of Problem A for `E_{k,γ}`**: when $\gamma \notin \{0, -1, \dots\}$,
$\{\lambda_j\}$ are pairwise distinct and nonzero, and $m_i \le n + 1$, every solution `(P, Q)` to
`IsHermitePadeApprox (systemE γ lam) n mVec` satisfies `Q.eval 0 ≠ 0`,
`Q = Q.eval 0 • aptekarevDenPoly`, and `P j = Q.eval 0 • aptekarevNumPoly j`. -/
theorem hermitePade_eq_smul_aptekarev {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    {lam : Fin k → ℝ} (hinj : Function.Injective lam) (hlam : ∀ p, lam p ≠ 0)
    (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1)
    {P : Fin k → ℂ[X]} {Q : ℂ[X]}
    (hPQ : PowerSeries.IsHermitePadeApprox (systemE γ lam) n mVec P Q) :
    Q.eval 0 ≠ 0 ∧
      Q = Q.eval 0 • aptekarevDenPoly γ n lam mVec ∧
      ∀ j : Fin k, P j = Q.eval 0 • aptekarevNumPoly γ n lam mVec j := by
  set m := PowerSeries.multiIndexOrder mVec
  have hQdeg : Q.natDegree ≤ m := hPQ.2.1
  let R : ℂ[X] := ∑ s ∈ Finset.range (m + 1),
    Polynomial.C (Q.coeff (m - s) * (ascPochhammer ℂ (n + m)).eval (γ : ℂ) /
      (ascPochhammer ℂ (n + s)).eval (γ : ℂ)) * Polynomial.X ^ s
  have hR_deg : R.natDegree ≤ m := natDegree_sum_C_mul_X_pow_le m _
  have hR_coeff : ∀ s ≤ m, R.coeff s = Q.coeff (m - s) *
      (ascPochhammer ℂ (n + m)).eval (γ : ℂ) / (ascPochhammer ℂ (n + s)).eval (γ : ℂ) :=
    fun s hs ↦ by dsimp [R]; rw [coeff_sum_C_mul_X_pow, ite_eq_left_iff.mpr (by omega)]
  have hQ_coeff : ∀ s ≤ m, Q.coeff (m - s) = R.coeff s *
      (ascPochhammer ℂ (n + s)).eval (γ : ℂ) / (ascPochhammer ℂ (n + m)).eval (γ : ℂ) :=
    fun s hs ↦ by
      rw [hR_coeff s hs]
      field_simp [ascPochhammer_eval_ne_zero_complex hγ (n + m),
        ascPochhammer_eval_ne_zero_complex hγ (n + s)]
  have hdvd_j : ∀ j : Fin k, (Polynomial.X - Polynomial.C (lam j : ℂ)) ^ (mVec j) ∣ R := by
    intro j
    let g : Fin (mVec j) → ℂ[X] := fun d ↦ (ascPochhammer ℂ d.1).comp
      (Polynomial.X + Polynomial.C (((n + m - d.1 - m : ℕ) : ℂ) + (γ : ℂ)))
    refine pow_sub_dvd_of_monic_family (Complex.ofReal_ne_zero.mpr (hlam j)) hR_deg g
      (fun d ↦ (monic_ascPochhammer ℂ d.1).comp (Polynomial.monic_X_add_C _)
        (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero))
      (fun d ↦ by
        rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_X_add_C,
          mul_one])
      (fun d ↦ ?_) (mVec j) le_rfl
    let N : ℕ := n + m - d.1
    have hmj := PowerSeries.le_multiIndexOrder mVec j
    have hN1 : PowerSeries.hermiteNumDeg n mVec j < N := by
      rw [PowerSeries.hermiteNumDeg_def]; omega
    have hmN : m ≤ N := by have := hn j; omega
    have hvan := hPQ.2.2.2 j N (Nat.sub_le _ _)
    rw [map_sub, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hPQ.2.2.1 j).trans_lt hN1), sub_zero,
      coeff_poly_mul_series_of_le hQdeg hmN] at hvan
    have hprod_eq : ∑ s ∈ Finset.range (m + 1),
        Q.coeff (m - s) * (systemE γ lam j).coeff (N - m + s) =
        ((lam j : ℂ) ^ (N - m) / (ascPochhammer ℂ (n + m)).eval (γ : ℂ)) *
          ∑ s ∈ Finset.range (m + 1), R.coeff s * (g d).eval (s : ℂ) * (lam j : ℂ) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [hQ_coeff s (Nat.lt_succ_iff.mp hs), systemE_apply, coeff_mittagLefflerSeries]
      have hadd : (N - m + s) + d.1 = n + s := by omega
      have hmul_c := congrArg (Polynomial.eval (γ : ℂ)) (ascPochhammer_mul ℂ (N - m + s) d.1)
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast] at hmul_c
      have heq_c : (ascPochhammer ℂ (n + s)).eval (γ : ℂ) =
          (ascPochhammer ℂ (N - m + s)).eval (γ : ℂ) *
            (ascPochhammer ℂ d.1).eval (((N - m + s : ℕ) : ℂ) + (γ : ℂ)) := by
        rw [← hadd, ← hmul_c]; congr 2; push_cast; ring
      have hev_c : (g d).eval (s : ℂ) =
          (ascPochhammer ℂ d.1).eval (((N - m + s : ℕ) : ℂ) + (γ : ℂ)) := by
        dsimp [g]; simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, N]
        congr 1; push_cast; ring
      rw [pow_add, hev_c, heq_c]
      field_simp [ascPochhammer_eval_ne_zero_complex hγ (N - m + s),
        ascPochhammer_eval_ne_zero_complex hγ (n + m)]
    rw [hprod_eq] at hvan
    exact (mul_eq_zero.mp hvan).resolve_left (div_ne_zero
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hlam j)))
      (ascPochhammer_eval_ne_zero_complex hγ _))
  have hdvd_lam : (lamPoly lam mVec).map Complex.ofRealHom ∣ R := by
    rw [lamPoly_def, Polynomial.map_prod]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun j _ ↦ ?_
    · dsimp [Function.onFun]
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Complex.ofRealHom_eq_coe]
      apply IsCoprime.pow
      have hsub_ne : (lam j : ℂ) - (lam i : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hij (hinj (Complex.ofReal_injective heq.symm))
      exact ⟨Polynomial.C ((lam j : ℂ) - (lam i : ℂ))⁻¹,
        -Polynomial.C ((lam j : ℂ) - (lam i : ℂ))⁻¹, by
          rw [neg_mul, ← sub_eq_add_neg, ← mul_sub,
            show (Polynomial.X - Polynomial.C (lam i : ℂ)) -
              (Polynomial.X - Polynomial.C (lam j : ℂ)) =
              Polynomial.C ((lam j : ℂ) - (lam i : ℂ)) by rw [map_sub]; ring,
            ← map_mul, inv_mul_cancel₀ hsub_ne, map_one]⟩
    · simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Complex.ofRealHom_eq_coe] using hdvd_j j
  rcases hdvd_lam with ⟨S, hS⟩
  have hR_ne : R ≠ 0 := fun hR0 ↦ hPQ.1 (by
    ext r; by_cases hr : r ≤ m
    · have hQr := hQ_coeff (m - r) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hr, hR0, Polynomial.coeff_zero, zero_mul, zero_div] at hQr
      rw [hQr, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt (not_le.mp hr)))
  have hS_ne : S ≠ 0 := fun h0 ↦ hR_ne (by rw [hS, h0, mul_zero])
  have hlamC_monic : ((lamPoly lam mVec).map Complex.ofRealHom).Monic :=
    (lamPoly_monic lam mVec).map Complex.ofRealHom
  have hlamC_deg : ((lamPoly lam mVec).map Complex.ofRealHom).natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, natDegree_lamPoly]
  have hS_deg : S.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hlamC_monic.ne_zero hS_ne
    rw [← hS, hlamC_deg] at hmul; omega
  have hS_eq : S = Polynomial.C (Q.eval 0) := by
    have hm_coeff := congrArg (fun p : ℂ[X] ↦ p.coeff m) hS
    rw [Polynomial.eq_C_of_natDegree_eq_zero hS_deg, mul_comm, ← Polynomial.smul_eq_C_mul,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hR_coeff m le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero,
      mul_div_cancel_right₀ _ (ascPochhammer_eval_ne_zero_complex hγ _),
      Polynomial.coeff_map, Complex.ofRealHom_eq_coe, coeff_lamPoly_top, Complex.ofReal_one,
      mul_one] at hm_coeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hS_deg, hm_coeff]
  have hQ_eq : Q = Q.eval 0 • aptekarevDenPoly γ n lam mVec := by
    ext r; by_cases hr : r ≤ m
    · have hm_eq := congrArg (fun p : ℂ[X] ↦ p.coeff (m - r)) hS
      rw [hS_eq, mul_comm, ← Polynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, Polynomial.coeff_map, Complex.ofRealHom_eq_coe,
        hR_coeff (m - r) (Nat.sub_le _ _), Nat.sub_sub_self hr] at hm_eq
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← Nat.sub_sub_self hr,
        coeff_aptekarevDenPoly_sub hγ n lam mVec (Nat.sub_le m r), Nat.sub_sub_self hr]
      have h1 := ascPochhammer_eval_ne_zero_complex hγ (n + m)
      have h2 := ascPochhammer_eval_ne_zero_complex hγ (n + (m - r))
      rw [div_eq_iff h2] at hm_eq
      rw [show Q.eval 0 * (((lamPoly lam mVec).coeff (m - r) : ℂ) *
          (ascPochhammer ℂ (n + (m - r))).eval (γ : ℂ) /
          (ascPochhammer ℂ (n + m)).eval (γ : ℂ)) =
          (Q.eval 0 * ((lamPoly lam mVec).coeff (m - r) : ℂ) *
            (ascPochhammer ℂ (n + (m - r))).eval (γ : ℂ)) /
          (ascPochhammer ℂ (n + m)).eval (γ : ℂ) by ring, eq_div_iff h1]
      exact hm_eq
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt (not_le.mp hr)),
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_aptekarevDenPoly_le γ n lam mVec).trans_lt (not_le.mp hr)), mul_zero]
  have hQ0 : Q.eval 0 ≠ 0 := fun h0 ↦ hPQ.1 (by rw [hQ_eq, h0, zero_smul])
  refine ⟨hQ0, hQ_eq, fun j ↦ ?_⟩
  have hHJ := ((PowerSeries.isHermiteJacobiApprox_iff_field _ _ _ _ _).mp
    (isHermiteJacobiApprox_aptekarev hγ n lam mVec hn)).2.2.2
  ext p; by_cases hp : p ≤ PowerSeries.hermiteNumDeg n mVec j
  · have hp_le : p ≤ n + m := hp.trans (Nat.sub_le _ _)
    have h1 := hPQ.2.2.2 j p hp_le
    have h2 := hHJ j p hp_le
    rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at h1 h2
    have hQ_coe : (Q : ℂ⟦X⟧) = Q.eval 0 • (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧) := by
      conv_lhs => rw [hQ_eq]; ext t; simp
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← h1, hQ_coe, smul_mul_assoc, map_smul,
      smul_eq_mul, h2]
  · have hlt : PowerSeries.hermiteNumDeg n mVec j < p := not_le.mp hp
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hPQ.2.2.1 j).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_aptekarevNumPoly_le γ n lam mVec j).trans_lt hlt), mul_zero]

/-- **Non-vanishing of the Hadamard determinant for `E_{k,γ}`**. -/
theorem hermiteHadamardDet_systemE_ne_zero {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    {lam : Fin k → ℝ} (hinj : Function.Injective lam) (hlam : ∀ p, lam p ≠ 0)
    (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1) :
    PowerSeries.hermiteHadamardDet (systemE γ lam) n mVec ≠ 0 := by
  intro hdet
  set m := PowerSeries.multiIndexOrder mVec
  obtain ⟨v₀, hv₀_ne, hHv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : Fin (m + 1) → ℂ := Fin.lastCases 0 v₀
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hv₀_ne (funext fun c ↦ by simpa [v] using congrFun hv0 c.castSucc)
  let Q : ℂ[X] := ∑ c : Fin (m + 1), Polynomial.C (v c) * Polynomial.X ^ (m - c.1)
  let P : Fin k → ℂ[X] := fun j ↦ ∑ p ∈ Finset.range (PowerSeries.hermiteNumDeg n mVec j + 1),
    Polynomial.C (((Q : ℂ⟦X⟧) * systemE γ lam j).coeff p) * Polynomial.X ^ p
  have hQ_coeff : ∀ d : ℕ, Q.coeff d = ∑ c : Fin (m + 1), if m - c.1 = d then v c else 0 := by
    intro d; dsimp [Q]; rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : m - c.1 = d
      · simp [h]
      · simp [h, Ne.symm h]
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hv_ne (funext fun c ↦ by
    have hc : c.1 ≤ m := Nat.lt_succ_iff.mp c.2
    have hcd := congrArg (fun p : ℂ[X] ↦ p.coeff (m - c.1)) hQ0
    rw [hQ_coeff, Polynomial.coeff_zero, Finset.sum_eq_single c] at hcd
    · simpa using hcd
    · intro c' _ hne; have hc' : c'.1 ≤ m := Nat.lt_succ_iff.mp c'.2
      simp [show m - c'.1 ≠ m - c.1 from fun h ↦ hne (Fin.ext (by omega))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h)
  have hQ_deg : Q.natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    rw [hQ_coeff, Finset.sum_eq_zero]; intro c _
    have hc : c.1 ≤ m := Nat.lt_succ_iff.mp c.2; simp [show m - c.1 ≠ d by omega]
  have hP_deg : ∀ j : Fin k, (P j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j :=
    fun j ↦ natDegree_sum_C_mul_X_pow_le _ _
  have hvan : ∀ j : Fin k, ∀ p ≤ n + m,
      ((Q : ℂ⟦X⟧) * systemE γ lam j - (P j : ℂ⟦X⟧)).coeff p = 0 := by
    intro j p hp; rw [map_sub, Polynomial.coeff_coe]
    by_cases hpj : p ≤ PowerSeries.hermiteNumDeg n mVec j
    · dsimp [P]; rw [coeff_sum_C_mul_X_pow, ite_eq_left_iff.mpr (by omega), sub_self]
    · have hlt : PowerSeries.hermiteNumDeg n mVec j < p := not_le.mp hpj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hP_deg j).trans_lt hlt), sub_zero]
      have hnj := PowerSeries.hermiteNumDeg_add_mVec n mVec j
      have hm_le_p : m ≤ p := by have := hn j; omega
      let r : Fin (mVec j) := ⟨p - PowerSeries.hermiteNumDeg n mVec j - 1, by omega⟩
      have hrow : ∑ c : Fin (m + 1),
          PowerSeries.hermiteFMatrix (systemE γ lam) n mVec ⟨j, r⟩ c * v c = 0 := by
        rw [Fin.sum_univ_castSucc, show v (Fin.last m) = 0 by simp [v], mul_zero, add_zero]
        have hHv_row := congrFun hHv₀ (PowerSeries.hermiteRowEquiv mVec ⟨j, r⟩)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hHv_row
        refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_) hHv_row
        have hentry : PowerSeries.hermiteHadamardMatrix (systemE γ lam) n mVec
            (PowerSeries.hermiteRowEquiv mVec ⟨j, r⟩) c =
            PowerSeries.hermiteFMatrix (systemE γ lam) n mVec ⟨j, r⟩ c.castSucc := by
          change PowerSeries.hermiteFMatrix (systemE γ lam) n mVec
            ((PowerSeries.hermiteRowEquiv mVec).symm
              (PowerSeries.hermiteRowEquiv mVec ⟨j, r⟩)) c.castSucc = _
          rw [Equiv.symm_apply_apply]
        rw [hentry]
        have hv_cast : v c.castSucc = v₀ c := by simp [v]
        rw [hv_cast]
      rw [coeff_poly_mul_series_of_le hQ_deg hm_le_p, ← hrow]
      have hterm : ∀ c : Fin (m + 1),
          PowerSeries.hermiteFMatrix (systemE γ lam) n mVec ⟨j, r⟩ c * v c =
            Q.coeff (m - c.1) * (systemE γ lam j).coeff (p - m + c.1) := fun c ↦ by
        have hc : c.1 ≤ m := Nat.lt_succ_iff.mp c.2
        have hQmc : Q.coeff (m - c.1) = v c := by
          rw [hQ_coeff, Finset.sum_eq_single c]
          · simp
          · intro c' _ hne; have hc' : c'.1 ≤ m := Nat.lt_succ_iff.mp c'.2
            simp [show m - c'.1 ≠ m - c.1 from fun h ↦ hne (Fin.ext (by omega))]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        have hidx : (n : ℤ) - (mVec j : ℤ) + 1 + (r.1 : ℤ) + (c.1 : ℤ) =
            ((p - m + c.1 : ℕ) : ℤ) := by
          have hnjZ : (PowerSeries.hermiteNumDeg n mVec j : ℤ) + (mVec j : ℤ) =
              (n : ℤ) + (m : ℤ) := by exact_mod_cast hnj
          have hrZ : (r.1 : ℤ) = (p : ℤ) - (PowerSeries.hermiteNumDeg n mVec j : ℤ) - 1 := by
            dsimp [r]; omega
          push_cast [hm_le_p]; linarith
        rw [hQmc, PowerSeries.hermiteFMatrix_apply, hidx, PowerSeries.intCoeff_ofNat, mul_comm]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c,
        Fin.sum_univ_eq_sum_range
          (fun s ↦ Q.coeff (m - s) * (systemE γ lam j).coeff (p - m + s))]
  have hQ0 := (hermitePade_eq_smul_aptekarev hγ n hinj hlam mVec hn
    ⟨hQ_ne, hQ_deg, hP_deg, hvan⟩).1
  apply hQ0
  rw [← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff, Finset.sum_eq_single (Fin.last m)]
  · simp [v]
  · intro c _ hne
    have hlt : c.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp c.2) (fun h ↦ hne (Fin.ext h))
    simp [show m - c.1 ≠ 0 by omega]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Common-root-freeness: `aptekarevDenPoly` and all `aptekarevNumPoly j` share no common root
`ζ ∈ ℂ`. -/
theorem aptekarevDenPoly_numPoly_no_common_root {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    {lam : Fin k → ℝ} (hinj : Function.Injective lam) (hlam : ∀ p, lam p ≠ 0)
    (mVec : Fin k → ℕ) (hn : ∀ i : Fin k, mVec i ≤ n + 1) (ζ : ℂ) :
    ¬ ((aptekarevDenPoly γ n lam mVec).eval ζ = 0 ∧
        ∀ j : Fin k, (aptekarevNumPoly γ n lam mVec j).eval ζ = 0) := by
  rintro ⟨hQζ, hPζ⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQζ
  choose P' hP' using fun j : Fin k ↦ Polynomial.dvd_iff_isRoot.mpr (hPζ j)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; have h1 := eval_zero_aptekarevDenPoly γ n lam mVec; rw [hQζ] at h1; norm_num at h1
  have hunit : IsUnit ((Polynomial.X - Polynomial.C ζ : ℂ[X]) : ℂ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]; simp [neg_ne_zero.mpr hζ0]
  have hQ'_ne : Q' ≠ 0 := fun h0 ↦ zero_ne_one (by
    have h1 := eval_zero_aptekarevDenPoly γ n lam mVec
    rwa [hQ', h0, mul_zero, Polynomial.eval_zero] at h1)
  have hQ'_deg : Q'.natDegree < PowerSeries.multiIndexOrder mVec := by
    have hdeg := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C ζ).ne_zero hQ'_ne
    rw [← hQ', Polynomial.natDegree_X_sub_C, natDegree_aptekarevDenPoly hγ n hlam mVec] at hdeg
    omega
  have hP'_deg : ∀ j : Fin k, (P' j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j := fun j ↦ by
    by_cases hPj0 : P' j = 0
    · simp [hPj0]
    · have hdeg := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C ζ).ne_zero hPj0
      rw [← hP' j, Polynomial.natDegree_X_sub_C] at hdeg
      have hnp := natDegree_aptekarevNumPoly_le γ n lam mVec j; omega
  have hvan_orig := ((PowerSeries.isHermiteJacobiApprox_iff_field _ _ _ _ _).mp
    (isHermiteJacobiApprox_aptekarev hγ n lam mVec hn)).2.2.2
  have hvan' : ∀ j : Fin k, ∀ l ≤ n + PowerSeries.multiIndexOrder mVec,
      ((Q' : ℂ⟦X⟧) * systemE γ lam j - (P' j : ℂ⟦X⟧)).coeff l = 0 := fun j l hl ↦ by
    rcases hunit with ⟨u, hu⟩
    have hmul : ((Polynomial.X - Polynomial.C ζ : ℂ[X]) : ℂ⟦X⟧) *
        ((Q' : ℂ⟦X⟧) * systemE γ lam j - (P' j : ℂ⟦X⟧)) =
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧) * systemE γ lam j -
          (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) := by
      rw [hQ', hP' j, Polynomial.coe_mul, Polynomial.coe_mul]; ring
    have hinv : ((Q' : ℂ⟦X⟧) * systemE γ lam j - (P' j : ℂ⟦X⟧)) = (u⁻¹ : ℂ⟦X⟧ˣ) *
        ((aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧) * systemE γ lam j -
          (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧)) := by
      rw [← hmul, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
    rw [hinv, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hvan_orig j p.2 (by omega), mul_zero]
  have huniq := hermitePade_eq_smul_aptekarev hγ n hinj hlam mVec hn
    ⟨hQ'_ne, hQ'_deg.le, hP'_deg, hvan'⟩
  have hdeg_eq : Q'.natDegree = PowerSeries.multiIndexOrder mVec := by
    rw [huniq.2.1, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul huniq.1,
      natDegree_aptekarevDenPoly hγ n hlam mVec]
  omega

end AlgebraicProof

end Papers.arxiv_2507_15672
