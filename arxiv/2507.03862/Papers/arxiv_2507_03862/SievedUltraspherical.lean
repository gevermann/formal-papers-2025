module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Eigenvalue
   equations for sieved polynomials or proving Askey right again", arXiv:2507.03862,
   https://arxiv.org/abs/2507.03862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03862.RealLineEigenvalue

/-!
# The Sieved Ultraspherical Polynomials of the First and Second Kind

Formalizes Section 7 (Eqs. (7.1)–(7.12), Corollary 7.1, and Corollary 7.2) of Vinet and Zhedanov,
*Eigenvalue equations for sieved polynomials or proving Askey right again* (`arXiv:2507.03862`):

* **Section 7.1 (First kind, Eqs. (7.1)–(7.6), Corollary 7.1)**: proves the vanishing of all
  even-indexed sieved ultraspherical Verblunsky coefficients
  (`sievedVerblunsky_ultraspherical_two_mul`) and recurrence shifts $b_n = 0$
  (`szegoRecB_sievedUltraspherical`), the symmetric three-term recurrence
  $P_{n+1}(x) + u_n P_{n-1}(x) = x P_n(x)$ (`sievedUltrasphericalP_three_term`, Eq. (7.1)) with
  recurrence coefficients
  $u_{nN} = \frac{2n}{2\alpha+2n+1}$, $u_{nN+1} = \frac{4\alpha+2n+2}{2\alpha+2n+1}$, and $u_m = 1$
  otherwise (`szegoRecU_sievedUltraspherical_one`, `szegoRecU_sievedUltraspherical_mul`,
  `szegoRecU_sievedUltraspherical_mul_add_one`, `szegoRecU_sievedUltraspherical_other`, Eq.
  (7.2)), and **Corollary 7.1** (`sievedUltrasphericalOpH_sievedJacobiP`, Eqs. (7.3)–(7.6)).
* **Section 7.2 (Second kind, Eqs. (7.7)–(7.12), Corollary 7.2)**: proves $\tilde{b}_n = 0$
  (`szegoRecTildeB_sievedUltraspherical`), the symmetric three-term recurrence
  $Q_{n+1}(x) + \tilde{u}_n Q_{n-1}(x) = x Q_n(x)$ (`sievedUltrasphericalQ_three_term`) with
  recurrence coefficients $\tilde{u}_{nN} = \frac{2n}{2\alpha+2n+1}$,
  $\tilde{u}_{nN-1} = \frac{4\alpha+2n+2}{2\alpha+2n+1}$, and $\tilde{u}_m = 1$ otherwise
  (`szegoRecTildeU_sievedUltraspherical_mul`, `szegoRecTildeU_sievedUltraspherical_mul_sub_one`,
  `szegoRecTildeU_sievedUltraspherical_other`, Eq. (7.7)), the shifted eigenvalues
  $\Xi_n(N) = \Lambda_{n+1}(N) - \Lambda_1(N) = n(n + N(2\alpha+1) + 2)$
  (`sievedUltrasphericalSecondEigenvalue`, `sievedRealLineEigenvalue_ultraspherical_sub_one`,
  Eq. (7.8)), the conjugated operator $\hat{H}(N)$ (`sievedUltrasphericalSecondOpH`,
  Eq. (7.9)) and its explicit reflection and rotation representations
  (`sievedUltrasphericalSecondOpH_eq_refl`, Eqs. (7.11)–(7.12)),
  and **Corollary 7.2** (`sievedUltrasphericalSecondOpH_sievedJacobiQ`,
  Eq. (7.10)).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset Polynomial

/-! ### Section 7.1: Sieved Ultraspherical Recurrence Relations and Corollary 7.1 -/

@[simp, grind =]
theorem jacobiVerblunsky_ultraspherical_two_mul (α : ℂ) (m : ℕ) :
    jacobiVerblunsky α α (2 * m) = 0 := by
  rw [jacobiVerblunsky_two_mul, sub_self, zero_div]

theorem jacobiVerblunsky_ultraspherical_two_mul_add_one (α : ℂ) (m : ℕ) :
    jacobiVerblunsky α α (2 * m + 1) = -(2 * α + 1) / (2 * (m : ℂ) + 2 * α + 3) := by
  rw [jacobiVerblunsky_two_mul_add_one]; ring

/-- For $\beta = \alpha$, every even-indexed sieved Verblunsky parameter $a_{2m}(N)$ vanishes for
all $N, m \in \mathbb{N}$. -/
@[simp, grind =]
theorem sievedVerblunsky_ultraspherical_two_mul (α : ℂ) (N m : ℕ) :
    sievedVerblunsky (jacobiVerblunsky α α) N (2 * m) = 0 := by
  rw [sievedVerblunsky_def]
  split_ifs with hmod
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using jacobiVerblunsky_ultraspherical_two_mul α 0
    · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
      rcases k with _ | r
      · omega
      · have h2m : 2 * m = N * r + (N - 1) := by
          have : 2 * m + 1 = N * r + N := by simpa [Nat.mul_succ] using hk
          omega
        have hquot : (2 * m) / N = r := by
          rw [h2m, Nat.mul_add_div hN,
            Nat.div_eq_zero_iff.mpr (Or.inr (Nat.sub_lt hN zero_lt_one)), add_zero]
        rcases Nat.even_or_odd' r with ⟨j, rfl | rfl⟩
        · rw [hquot, jacobiVerblunsky_ultraspherical_two_mul]
        · exfalso
          have : 2 * m + 1 = 2 * (N * (j + 1)) := by
            calc 2 * m + 1 = N * (2 * j + 1 + 1) := hk
              _ = 2 * (N * (j + 1)) := by ring
          omega
  · rfl

/-- For $\beta = \alpha$, an odd-indexed sieved Verblunsky parameter $a_{2m+1}(N)$ vanishes whenever
$m + 1$ is not a multiple of $N$. -/
theorem sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero (α : ℂ) {N m : ℕ}
    (hmod : (m + 1) % N ≠ 0) :
    sievedVerblunsky (jacobiVerblunsky α α) N (2 * m + 1) = 0 := by
  rw [sievedVerblunsky_def]
  split_ifs with hdiv0
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp at hdiv0
    · rcases Nat.dvd_of_mod_eq_zero hdiv0 with ⟨k, hk⟩
      rcases k with _ | r
      · omega
      · have h2m1 : 2 * m + 1 = N * r + (N - 1) := by
          have : 2 * m + 1 + 1 = N * r + N := by simpa [Nat.mul_succ] using hk
          omega
        have hquot : (2 * m + 1) / N = r := by
          rw [h2m1, Nat.mul_add_div hN,
            Nat.div_eq_zero_iff.mpr (Or.inr (Nat.sub_lt hN zero_lt_one)), add_zero]
        rcases Nat.even_or_odd' r with ⟨j, rfl | rfl⟩
        · rw [hquot, jacobiVerblunsky_ultraspherical_two_mul]
        · exfalso; apply hmod
          have h2 : 2 * (m + 1) = 2 * (N * (j + 1)) := by
            calc 2 * (m + 1) = 2 * m + 1 + 1 := by ring
              _ = N * (2 * j + 1 + 1) := hk
              _ = 2 * (N * (j + 1)) := by ring
          have hmj : m + 1 = N * (j + 1) := by omega
          rw [hmj, Nat.mul_mod_right]
  · rfl

/-- At indices $2m + 1 = 2nN - 1$ ($n \ge 1$, $N \ge 1$), the sieved ultraspherical Verblunsky
parameter equals $a_{2n-1} = -\frac{2\alpha+1}{2\alpha+2n+1}$. -/
theorem sievedVerblunsky_ultraspherical_two_mul_sub_one (α : ℂ) {N n : ℕ} (hN : 0 < N)
    (hn : 0 < n) :
    sievedVerblunsky (jacobiVerblunsky α α) N (2 * (n * N) - 1) =
      -(2 * α + 1) / (2 * α + 2 * (n : ℂ) + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [show 2 * ((m + 1) * N) = N * ((2 * m + 1) + 1) by ring,
    sievedVerblunsky_mul_sub_one (jacobiVerblunsky α α) hN (2 * m + 1),
    jacobiVerblunsky_ultraspherical_two_mul_add_one]
  congr 1; push_cast; ring

/-- For $\beta = \alpha$, the first-kind recurrence shift $b_n$ vanishes identically. -/
@[simp, grind =]
theorem szegoRecB_sievedUltraspherical (α : ℂ) (N n : ℕ) :
    szegoRecB (sievedVerblunsky (jacobiVerblunsky α α) N) n = 0 := by
  rw [szegoRecB_def, sievedVerblunsky_ultraspherical_two_mul,
    show 2 * n - 2 = 2 * (n - 1) by omega, sievedVerblunsky_ultraspherical_two_mul,
    zero_mul, zero_mul, sub_self]

/-- Symmetric three-term recurrence relation $P_{n+1}(x) + u_n P_{n-1}(x) = x P_n(x)$ for the
sieved ultraspherical polynomials of the first kind (`\label{rec_gultra}`, Eq. (7.1)). -/
theorem sievedUltrasphericalP_three_term (α : ℂ) (N n : ℕ) :
    sievedJacobiP α α N (n + 2) +
        C (szegoRecU (sievedVerblunsky (jacobiVerblunsky α α) N) (n + 1)) *
          sievedJacobiP α α N n =
      X * sievedJacobiP α α N (n + 1) := by
  have h := szegoP_three_term (sievedVerblunsky (jacobiVerblunsky α α) N) n
  rw [szegoRecB_sievedUltraspherical, map_zero, zero_mul, add_zero] at h
  exact h

/-- For $N \ge 2$, the first recurrence coefficient of $P_n(x; N)$ is $u_1 = 2$, matching the
$n = 0$ case $u_1 = \frac{4\alpha+2}{2\alpha+1} = 2$ of `\label{u_1nd}`, Eq. (7.2). -/
theorem szegoRecU_sievedUltraspherical_one (α : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    szegoRecU (sievedVerblunsky (jacobiVerblunsky α α) N) 1 = 2 := by
  rw [szegoRecU_succ]
  have hmod : (0 + 1) % N ≠ 0 := by rw [zero_add, Nat.mod_eq_of_lt hN]; exact one_ne_zero
  rw [sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α hmod,
    sievedVerblunsky_ultraspherical_two_mul, mul_zero, verblunskyExt_zero]; ring

private lemma pred_mul_mod_ne_zero {N n r : ℕ} (hN : 2 ≤ N) (hr : r + 2 = n * N) :
    (r + 1) % N ≠ 0 := by
  intro hdiv0
  have hdvd : N ∣ r + 1 := Nat.dvd_of_mod_eq_zero hdiv0
  have hdvd_nN : N ∣ r + 2 := hr.symm ▸ dvd_mul_left N n
  have hdvd1 : N ∣ 1 := by
    simpa [show r + 2 - (r + 1) = 1 by omega] using Nat.dvd_sub hdvd_nN hdvd
  have : N ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
  omega

/-- First-kind recurrence coefficient $u_{nN} = \frac{2n}{2\alpha + 2n + 1}$ for $n \ge 1$ and
$N \ge 2$ (`\label{u_1nd}`, Eq. (7.2a)). -/
theorem szegoRecU_sievedUltraspherical_mul (α : ℂ) {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n)
    (hden : 2 * α + 2 * (n : ℂ) + 1 ≠ 0) :
    szegoRecU (sievedVerblunsky (jacobiVerblunsky α α) N) (n * N) =
      (2 * (n : ℂ)) / (2 * α + 2 * (n : ℂ) + 1) := by
  have hge2 : 2 ≤ n * N := by nlinarith
  rcases Nat.exists_eq_add_of_le' hge2 with ⟨r, hr⟩
  rw [show n * N = (r + 1) + 1 by omega, szegoRecU_succ, sievedVerblunsky_ultraspherical_two_mul,
    show 2 * (r + 1) + 1 = 2 * (n * N) - 1 by omega,
    sievedVerblunsky_ultraspherical_two_mul_sub_one α (by omega) hn,
    show 2 * (r + 1) = (2 * r + 1) + 1 by omega, verblunskyExt_succ,
    sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α
      (pred_mul_mod_ne_zero hN hr.symm)]
  rw [sub_zero, sq, zero_mul, sub_zero, mul_one, mul_one,
    one_add_div hden]; ring

/-- First-kind recurrence coefficient $u_{nN+1} = \frac{4\alpha + 2n + 2}{2\alpha + 2n + 1}$ for
$n \ge 1$ and $N \ge 2$ (`\label{u_1nd}`, Eq. (7.2b)). -/
theorem szegoRecU_sievedUltraspherical_mul_add_one (α : ℂ) {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n)
    (hden : 2 * α + 2 * (n : ℂ) + 1 ≠ 0) :
    szegoRecU (sievedVerblunsky (jacobiVerblunsky α α) N) (n * N + 1) =
      (4 * α + 2 * (n : ℂ) + 2) / (2 * α + 2 * (n : ℂ) + 1) := by
  rw [szegoRecU_succ, sievedVerblunsky_ultraspherical_two_mul]
  have hmod : (n * N + 1) % N ≠ 0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hN]; exact one_ne_zero
  rw [sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α hmod]
  have hpos : 0 < 2 * (n * N) := by positivity
  rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨k, hk⟩
  rw [hk, verblunskyExt_succ, show k = 2 * (n * N) - 1 by omega,
    sievedVerblunsky_ultraspherical_two_mul_sub_one α (by omega) hn]
  rw [add_zero, one_mul, sq, zero_mul, sub_zero, mul_one,
    one_sub_div hden]; ring

/-- For all other indices $m \ge 1$ with $m \not\equiv 0, 1 \pmod N$, $u_m = 1$ (`\label{u_1nd}`,
Eq. (7.2c)). -/
theorem szegoRecU_sievedUltraspherical_other (α : ℂ) {N m : ℕ} (hm : 0 < m)
    (hmod0 : m % N ≠ 0) (hmod1 : (m - 1) % N ≠ 0) :
    szegoRecU (sievedVerblunsky (jacobiVerblunsky α α) N) m = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨r, rfl⟩
  rw [szegoRecU_succ, sievedVerblunsky_ultraspherical_two_mul,
    sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α hmod0]
  rcases r with _ | s
  · simp at hmod1
  · rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, verblunskyExt_succ,
      sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α
        (by simpa using hmod1)]; ring

/-- The ultraspherical reflection/rotation coefficient
$B_k(z) = \frac{2(2\alpha+1) q^k z^2}{(q^k - z^2)^2}$ in **Corollary 7.1** (`\label{AC_ultra}`,
Eq. (7.6a)). -/
def sievedUltrasphericalCoeffB (α q : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  2 * (2 * α + 1) * q ^ k * z ^ 2 / (q ^ k - z ^ 2) ^ 2

/-- The ultraspherical first-derivative coefficient
$C(z) = z \left(1 + N(2\alpha+1) + \frac{2N(2\alpha+1)}{z^{2N}-1}\right)$ in **Corollary 7.1**
(`\label{AC_ultra}`, Eq. (7.6b)). -/
def sievedUltrasphericalCoeffC (α : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  z * (1 + (N : ℂ) * (2 * α + 1) + 2 * (N : ℂ) * (2 * α + 1) / (z ^ (2 * N) - 1))

/-- For $\beta = \alpha$, $z A_k'(z; N) = B_k(z)$ (`\label{AC_ultra}`, Eq. (7.6a)). -/
theorem z_mul_deriv_sievedDunklCoeffA_ultraspherical (α q : ℂ) (N k : ℕ) {z : ℂ}
    (hqz : q ^ k - z ^ 2 ≠ 0) :
    z * deriv (sievedDunklCoeffA α α q N k) z = sievedUltrasphericalCoeffB α q k z := by
  rw [(hasDerivAt_sievedDunklCoeffA α α q N k hqz).deriv, sievedUltrasphericalCoeffB,
    sievedDunklSigma_def]
  split_ifs <;> ring

/-- For $\beta = \alpha$, `sievedRealLineCoeffC α α N z` reduces to `sievedUltrasphericalCoeffC`
(`\label{AC_ultra}`, Eq. (7.6b)). -/
theorem sievedRealLineCoeffC_ultraspherical (α : ℂ) (N : ℕ) (z : ℂ) :
    sievedRealLineCoeffC α α N z = sievedUltrasphericalCoeffC α N z := by
  rw [sievedRealLineCoeffC_def, sievedUltrasphericalCoeffC]; ring

/-- For $\beta = \alpha$, $\Lambda_n(N) = n(n + (2\alpha+1)N)$ (`\label{EE_ultra}`, Eq. (7.3)). -/
theorem sievedRealLineEigenvalue_ultraspherical (α : ℂ) (N n : ℕ) :
    sievedRealLineEigenvalue α α N n = (n : ℂ) * ((n : ℂ) + (2 * α + 1) * (N : ℂ)) := by
  rw [sievedRealLineEigenvalue_def]; ring

/-- First explicit form of $H(N)$ in **Corollary 7.1** (`\label{eq:L_ultra}`, Eq. (7.4a)):
$z^2 \partial_z^2 + C(z)\partial_z + \sum_{k=0}^{N-1} B_k(z)(R_k - \mathcal{I})$. -/
def sievedUltrasphericalOpH_refl (α q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedUltrasphericalCoeffC α N z * deriv f z +
    ∑ k ∈ range N, sievedUltrasphericalCoeffB α q k z * (reflOp q k f z - f z)

/-- Second explicit form of $H(N)$ in **Corollary 7.1** (`\label{eq:L_ultra}`, Eq. (7.4b)):
$z^2 \partial_z^2 + C(z)\partial_z + \sum_{k=1}^{N-1} B_k(z)(T_{-k} - \mathcal{I})$. -/
def sievedUltrasphericalOpH_rot (α q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedUltrasphericalCoeffC α N z * deriv f z +
    ∑ k ∈ Ico 1 N, sievedUltrasphericalCoeffB α q k z * (rotOp q (-(k : ℤ)) f z - f z)

/-- For $\beta = \alpha$, `sievedRealLineOpH_refl α α q N` coincides with
`sievedUltrasphericalOpH_refl α q N`. -/
theorem sievedRealLineOpH_refl_ultraspherical (α : ℂ) {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    (f : ℂ → ℂ) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH_refl α α q N f z = sievedUltrasphericalOpH_refl α q N f z := by
  have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
  have hqkz (k : ℕ) : q ^ k - z ^ 2 ≠ 0 := fun h0 ↦ hz2N' (by
    rw [← sub_eq_zero.mp h0, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self])
  rw [sievedRealLineOpH_refl_def, sievedUltrasphericalOpH_refl,
    sievedRealLineCoeffC_ultraspherical, mul_sum]; congr 1
  refine sum_congr rfl fun k _ ↦ by
    rw [← mul_assoc, z_mul_deriv_sievedDunklCoeffA_ultraspherical α q N k (hqkz k)]

/-- For $\beta = \alpha$, `sievedRealLineOpH_rot α α q N` coincides with
`sievedUltrasphericalOpH_rot α q N`. -/
theorem sievedRealLineOpH_rot_ultraspherical (α : ℂ) {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    (f : ℂ → ℂ) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH_rot α α q N f z = sievedUltrasphericalOpH_rot α q N f z := by
  have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
  have hqkz (k : ℕ) : q ^ k - z ^ 2 ≠ 0 := fun h0 ↦ hz2N' (by
    rw [← sub_eq_zero.mp h0, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self])
  rw [sievedRealLineOpH_rot_def, sievedUltrasphericalOpH_rot,
    sievedRealLineCoeffC_ultraspherical, mul_sum]; congr 1
  refine sum_congr rfl fun k _ ↦ by
    rw [← mul_assoc, z_mul_deriv_sievedDunklCoeffA_ultraspherical α q N k (hqkz k)]

/-- **Corollary 7.1** (`\label{EE_ultra}`,
Eqs. (7.3)–(7.6)): the sieved ultraspherical polynomials of the first kind $P_n(x; N)$ satisfy the
eigenvalue equation $H(N) P_n(z + z^{-1}; N) = n(n + (2\alpha+1)N) P_n(z + z^{-1}; N)$ for both the
reflection and rotation forms of $H(N)$. -/
theorem sievedUltrasphericalOpH_sievedJacobiP (α : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + α + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α α q N (fun w ↦ (sievedJacobiP α α N n).eval (w + w⁻¹)) z =
        (n : ℂ) * ((n : ℂ) + (2 * α + 1) * (N : ℂ)) * (sievedJacobiP α α N n).eval (z + z⁻¹) ∧
      sievedUltrasphericalOpH_refl α q N (fun w ↦ (sievedJacobiP α α N n).eval (w + w⁻¹)) z =
        (n : ℂ) * ((n : ℂ) + (2 * α + 1) * (N : ℂ)) * (sievedJacobiP α α N n).eval (z + z⁻¹) ∧
      sievedUltrasphericalOpH_rot α q N (fun w ↦ (sievedJacobiP α α N n).eval (w + w⁻¹)) z =
        (n : ℂ) * ((n : ℂ) + (2 * α + 1) * (N : ℂ)) * (sievedJacobiP α α N n).eval (z + z⁻¹) := by
  have h1 := sievedRealLineOpH_sievedJacobiP α α hN hq n hden hz hz2N
  rw [sievedRealLineEigenvalue_ultraspherical] at h1
  rcases sievedRealLineOpH_eval_add_inv_eq_refl_and_rot α α hN hq (sievedJacobiP α α N n) hz hz2N
    with ⟨h2, h3⟩
  rw [sievedRealLineOpH_refl_ultraspherical α hq _ hz2N] at h2 h3
  rw [sievedRealLineOpH_rot_ultraspherical α hq _ hz2N] at h3
  exact ⟨h1, h2.symm.trans h1, h3.symm.trans (h2.symm.trans h1)⟩

/-! ### Section 7.2: Sieved Ultraspherical Polynomials of the Second Kind and Corollary 7.2 -/

/-- For $\beta = \alpha$, the second-kind recurrence shift $\tilde{b}_n$ vanishes identically. -/
@[simp, grind =]
theorem szegoRecTildeB_sievedUltraspherical (α : ℂ) (N n : ℕ) :
    szegoRecTildeB (sievedVerblunsky (jacobiVerblunsky α α) N) n = 0 := by
  rw [szegoRecTildeB_def, sievedVerblunsky_ultraspherical_two_mul,
    show 2 * n + 2 = 2 * (n + 1) by omega, sievedVerblunsky_ultraspherical_two_mul,
    zero_mul, zero_mul, sub_self]

/-- Symmetric three-term recurrence relation $Q_{n+1}(x) + \tilde{u}_n Q_{n-1}(x) = x Q_n(x)$ for
the sieved ultraspherical polynomials of the second kind (Section 7.2). -/
theorem sievedUltrasphericalQ_three_term (α : ℂ) (N n : ℕ) :
    sievedJacobiQ α α N (n + 2) +
        C (szegoRecTildeU (sievedVerblunsky (jacobiVerblunsky α α) N) (n + 1)) *
          sievedJacobiQ α α N n =
      X * sievedJacobiQ α α N (n + 1) := by
  have h := szegoQ_three_term (sievedVerblunsky (jacobiVerblunsky α α) N) n
  rw [szegoRecTildeB_sievedUltraspherical, map_zero, zero_mul, add_zero] at h
  exact h

/-- Second-kind recurrence coefficient
$\tilde{u}_{nN-1} = \frac{4\alpha + 2n + 2}{2\alpha + 2n + 1}$
for $n \ge 1$ and $N \ge 2$ (`\label{u_2nd}`, Eq. (7.7b)). -/
theorem szegoRecTildeU_sievedUltraspherical_mul_sub_one (α : ℂ) {N n : ℕ} (hN : 2 ≤ N)
    (hn : 0 < n) (hden : 2 * α + 2 * (n : ℂ) + 1 ≠ 0) :
    szegoRecTildeU (sievedVerblunsky (jacobiVerblunsky α α) N) (n * N - 1) =
      (4 * α + 2 * (n : ℂ) + 2) / (2 * α + 2 * (n : ℂ) + 1) := by
  have hge2 : 2 ≤ n * N := by nlinarith
  rcases Nat.exists_eq_add_of_le' hge2 with ⟨r, hr⟩
  rw [szegoRecTildeU_def, sievedVerblunsky_ultraspherical_two_mul,
    show 2 * (n * N - 1) + 1 = 2 * (n * N) - 1 by omega,
    sievedVerblunsky_ultraspherical_two_mul_sub_one α (by omega) hn,
    show n * N - 1 = r + 1 by omega, show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
    verblunskyExt_succ,
    sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α
      (pred_mul_mod_ne_zero hN hr.symm)]
  rw [add_zero, one_mul, sq, zero_mul, sub_zero, mul_one,
    one_sub_div hden]; ring

/-- Second-kind recurrence coefficient $\tilde{u}_{nN} = \frac{2n}{2\alpha + 2n + 1}$ for
$n \ge 1$ and $N \ge 2$ (`\label{u_2nd}`, Eq. (7.7a)). -/
theorem szegoRecTildeU_sievedUltraspherical_mul (α : ℂ) {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n)
    (hden : 2 * α + 2 * (n : ℂ) + 1 ≠ 0) :
    szegoRecTildeU (sievedVerblunsky (jacobiVerblunsky α α) N) (n * N) =
      (2 * (n : ℂ)) / (2 * α + 2 * (n : ℂ) + 1) := by
  rw [szegoRecTildeU_def, sievedVerblunsky_ultraspherical_two_mul]
  have hmod : (n * N + 1) % N ≠ 0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hN]; exact one_ne_zero
  rw [sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α hmod]
  have hpos : 0 < 2 * (n * N) := by positivity
  rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨k, hk⟩
  rw [hk, verblunskyExt_succ, show k = 2 * (n * N) - 1 by omega,
    sievedVerblunsky_ultraspherical_two_mul_sub_one α (by omega) hn]
  rw [sub_zero, sq, zero_mul, sub_zero, mul_one, mul_one,
    one_add_div hden]; ring

/-- For all other indices $m \ge 1$ with $m \not\equiv 0, -1 \pmod N$, $\tilde{u}_m = 1$
(`\label{u_2nd}`, Eq. (7.7c)). -/
theorem szegoRecTildeU_sievedUltraspherical_other (α : ℂ) {N m : ℕ} (hm : 0 < m)
    (hmod0 : m % N ≠ 0) (hmod1 : (m + 1) % N ≠ 0) :
    szegoRecTildeU (sievedVerblunsky (jacobiVerblunsky α α) N) m = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨r, rfl⟩
  rw [szegoRecTildeU_def, sievedVerblunsky_ultraspherical_two_mul,
    sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α hmod1,
    show 2 * (r + 1) = (2 * r + 1) + 1 by omega, verblunskyExt_succ,
    sievedVerblunsky_ultraspherical_two_mul_add_one_of_mod_ne_zero α hmod0]; ring

/-- Standardized second-kind ultraspherical eigenvalue
$\Xi_n(N) = n(n + N(2\alpha+1) + 2)$ (Eq. (7.8)). -/
def sievedUltrasphericalSecondEigenvalue (α : ℂ) (N n : ℕ) : ℂ :=
  (n : ℂ) * ((n : ℂ) + (N : ℂ) * (2 * α + 1) + 2)

@[simp, grind =]
theorem sievedUltrasphericalSecondEigenvalue_zero (α : ℂ) (N : ℕ) :
    sievedUltrasphericalSecondEigenvalue α N 0 = 0 := by
  simp [sievedUltrasphericalSecondEigenvalue]

/-- Identity $\Xi_n(N) = \Lambda_{n+1}(N) - \Lambda_1(N)$ for $\beta = \alpha$ (Eq. (7.8)). -/
theorem sievedRealLineEigenvalue_ultraspherical_sub_one (α : ℂ) (N n : ℕ) :
    sievedRealLineEigenvalue α α N (n + 1) - sievedRealLineEigenvalue α α N 1 =
      sievedUltrasphericalSecondEigenvalue α N n := by
  rw [sievedRealLineEigenvalue_def, sievedRealLineEigenvalue_def,
    sievedUltrasphericalSecondEigenvalue]
  push_cast; ring

/-- The standardized second-kind ultraspherical operator
$\hat{H}(N) = (z - z^{-1})^{-1} H(N)(z - z^{-1}) - (N(2\alpha+1) + 1)\mathcal{I}$ (`\label{tH_Q}`,
Eq. (7.9)). -/
def sievedUltrasphericalSecondOpH (α q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  sievedSecondKindOpH α α q N f z - ((N : ℂ) * (2 * α + 1) + 1) * f z

/-- The second-kind reflection/rotation coefficient
$\hat{B}_k(z) = \frac{q^{2k} - z^2}{q^k(z^2 - 1)} B_k(z)$ in **Corollary 7.2** (`\label{BC_Q}`,
Eq. (7.12a)). -/
def sievedUltrasphericalSecondCoeffB (α q : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (q ^ (2 * k) - z ^ 2) / (q ^ k * (z ^ 2 - 1)) * sievedUltrasphericalCoeffB α q k z

/-- The second-kind first-derivative coefficient
$\hat{C}(z) = C(z) + \frac{2z(z^2 + 1)}{z^2 - 1}$ in **Corollary 7.2** (`\label{BC_Q}`,
Eq. (7.12b)). -/
def sievedUltrasphericalSecondCoeffC (α : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  sievedUltrasphericalCoeffC α N z + 2 * z * (z ^ 2 + 1) / (z ^ 2 - 1)

/-- First explicit form of $\hat{H}(N)$ in **Corollary 7.2** (`\label{HQ_ultra}`, Eq. (7.11a)):
$z^2 \partial_z^2 + \hat{C}(z)\partial_z + \sum_{k=0}^{N-1} \hat{B}_k(z)(R_k - \mathcal{I})$. -/
def sievedUltrasphericalSecondOpH_refl (α q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedUltrasphericalSecondCoeffC α N z * deriv f z +
    ∑ k ∈ range N, sievedUltrasphericalSecondCoeffB α q k z * (reflOp q k f z - f z)

/-- Second explicit form of $\hat{H}(N)$ in **Corollary 7.2** (`\label{HQ_ultra}`, Eq. (7.11b)):
$z^2 \partial_z^2 + \hat{C}(z)\partial_z + \sum_{k=1}^{N-1} \hat{B}_k(z)(T_{-k} - \mathcal{I})$. -/
def sievedUltrasphericalSecondOpH_rot (α q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedUltrasphericalSecondCoeffC α N z * deriv f z +
    ∑ k ∈ Ico 1 N, sievedUltrasphericalSecondCoeffB α q k z * (rotOp q (-(k : ℤ)) f z - f z)

private lemma hasDerivAt_sievedPhi {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt sievedPhi (1 + (w ^ 2)⁻¹) w := by
  have hd : HasDerivAt (fun u : ℂ ↦ u - u⁻¹) (1 - -(w ^ 2)⁻¹) w :=
    (hasDerivAt_id w).sub (hasDerivAt_inv hw)
  rw [sub_neg_eq_add] at hd
  exact hd

private lemma hasDerivAt_deriv_sievedPhi {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv sievedPhi) (-(2 * z) / (z ^ 2) ^ 2) z := by
  have hev : deriv sievedPhi =ᶠ[nhds z] fun w ↦ 1 + (w ^ 2)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact (hasDerivAt_sievedPhi hw).deriv
  have hd_z2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have hd_inv : HasDerivAt (fun w : ℂ ↦ (w ^ 2)⁻¹) (-(2 * z) / (z ^ 2) ^ 2) z :=
    hd_z2.inv (pow_ne_zero 2 hz)
  have hd : HasDerivAt (fun w : ℂ ↦ 1 + (w ^ 2)⁻¹) (0 + -(2 * z) / (z ^ 2) ^ 2) z :=
    (hasDerivAt_const z (1 : ℂ)).add hd_inv
  rw [zero_add] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Direct action of `sievedUltrasphericalOpH_refl` on $\phi(z) = z - z^{-1}$:
$H_{\mathrm{refl}}(N)\phi(z) = (N(2\alpha+1) + 1)\phi(z)$. -/
theorem sievedUltrasphericalOpH_refl_sievedPhi (α : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedUltrasphericalOpH_refl α q N sievedPhi z =
      ((N : ℂ) * (2 * α + 1) + 1) * sievedPhi z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
  have hden : z ^ (2 * N) - 1 ≠ 0 := fun h ↦ hz2N (by linear_combination -h)
  have hqkz (k : ℕ) : q ^ k - z ^ 2 ≠ 0 := fun h0 ↦ hz2N' (by
    rw [← sub_eq_zero.mp h0, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self])
  have hterm (k : ℕ) :
      sievedUltrasphericalCoeffB α q k z * (reflOp q k sievedPhi z - sievedPhi z) =
        2 * (2 * α + 1) * (z + z⁻¹) * (q ^ (k * (0 + 1)) / (q ^ k - z ^ 2)) -
          2 * (2 * α + 1) * z⁻¹ := by
    have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
    rw [zero_add, mul_one, sievedUltrasphericalCoeffB, reflOp_apply, sievedPhi_def, sievedPhi_def,
      inv_div]
    have h1 : q ^ k / z - z / q ^ k - (z - z⁻¹) = (q ^ k - z ^ 2) * (q ^ k + 1) / (q ^ k * z) := by
      field_simp [hz, hqk0]; ring
    have h2 : 2 * (2 * α + 1) * (z + z⁻¹) * (q ^ k / (q ^ k - z ^ 2)) - 2 * (2 * α + 1) * z⁻¹ =
        2 * (2 * α + 1) * z * (q ^ k + 1) / (q ^ k - z ^ 2) := by
      have hz1 : z + z⁻¹ = (z ^ 2 + 1) / z := by field_simp [hz]
      have hz2 : 2 * (2 * α + 1) * z⁻¹ = 2 * (2 * α + 1) / z := by rw [div_eq_mul_inv]
      rw [hz1, hz2, mul_div_assoc' (2 * (2 * α + 1)) (z ^ 2 + 1) z, div_mul_div_comm,
        div_sub_div _ _ (mul_ne_zero hz (hqkz k)) hz,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hz (hqkz k)) hz) (hqkz k)]; ring
    rw [h1, h2, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (hqkz k)) (mul_ne_zero hqk0 hz)) (hqkz k)]; ring
  dsimp only [sievedUltrasphericalOpH_refl]
  rw [(hasDerivAt_sievedPhi hz).deriv, (hasDerivAt_deriv_sievedPhi hz).deriv]
  simp_rw [hterm]
  rw [sum_sub_distrib, ← mul_sum, primRoot_partial_fraction_sum hq hN hz2N', pow_zero, mul_one,
    ← pow_mul z 2 N, sum_const, card_range, nsmul_eq_mul, sievedUltrasphericalCoeffC, sievedPhi_def,
    show 1 - z ^ (2 * N) = -(z ^ (2 * N) - 1) by ring]
  field_simp [hz, hden]; ring

/-- Explicit differential-reflection form of the conjugated operator $\hat{H}(N)$ in
**Corollary 7.2** (`\label{HQ_ultra}`, Eqs. (7.11a)–(7.12)). -/
theorem sievedUltrasphericalSecondOpH_eq_refl (α : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0)
    (hf1 : ∀ᶠ w in nhds z, DifferentiableAt ℂ f w)
    (hf2 : DifferentiableAt ℂ (deriv f) z)
    (hf_refl : ∀ k ∈ range N, DifferentiableAt ℂ f (q ^ k / z)) :
    sievedUltrasphericalSecondOpH α q N f z = sievedUltrasphericalSecondOpH_refl α q N f z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hz2_1 : z ^ 2 - 1 ≠ 0 := by
    intro h0; apply hz2N
    rw [pow_mul, sub_eq_zero.mp h0, one_pow, sub_self]
  have hphi : sievedPhi z ≠ 0 := by
    rw [sievedPhi_def]; intro h0; apply hz2_1
    rw [sq]; nth_rw 2 [sub_eq_zero.mp h0]; rw [mul_inv_cancel₀ hz, sub_self]
  have hphi_eq : sievedPhi z = (z ^ 2 - 1) / z := by rw [sievedPhi_def]; field_simp [hz]
  let g : ℂ → ℂ := fun w ↦ sievedPhi w * f w
  have hf1_z : DifferentiableAt ℂ f z := hf1.self_of_nhds
  have hg1 : DifferentiableAt ℂ g z :=
    ((hasDerivAt_sievedPhi hz).mul hf1_z.hasDerivAt).differentiableAt
  have hg_refl : ∀ k ∈ range N, DifferentiableAt ℂ g (q ^ k / z) := fun k hk ↦
    ((hasDerivAt_sievedPhi (div_ne_zero (pow_ne_zero k hq0) hz)).mul
      (hf_refl k hk).hasDerivAt).differentiableAt
  have hdg_ev : deriv g =ᶠ[nhds z] fun w ↦ deriv sievedPhi w * f w + sievedPhi w * deriv f w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz, hf1] with w hw hfw
    exact (((hasDerivAt_sievedPhi hw).mul hfw.hasDerivAt).congr_deriv
      (by rw [(hasDerivAt_sievedPhi hw).deriv])).deriv
  have hdg_z : deriv g z = deriv sievedPhi z * f z + sievedPhi z * deriv f z := hdg_ev.eq_of_nhds
  have hddg : HasDerivAt (deriv g)
      ((deriv (deriv sievedPhi) z * f z + deriv sievedPhi z * deriv f z) +
        (deriv sievedPhi z * deriv f z + sievedPhi z * deriv (deriv f) z)) z := by
    have hd1 : HasDerivAt (fun w ↦ deriv sievedPhi w * f w)
        (deriv (deriv sievedPhi) z * f z + deriv sievedPhi z * deriv f z) z :=
      ((hasDerivAt_deriv_sievedPhi hz).deriv ▸ hasDerivAt_deriv_sievedPhi hz).mul hf1_z.hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ sievedPhi w * deriv f w)
        (deriv sievedPhi z * deriv f z + sievedPhi z * deriv (deriv f) z) z :=
      ((hasDerivAt_sievedPhi hz).deriv ▸ hasDerivAt_sievedPhi hz).mul hf2.hasDerivAt
    exact (hd1.add hd2).congr_of_eventuallyEq hdg_ev
  have hg2 : DifferentiableAt ℂ (deriv g) z := hddg.differentiableAt
  have hH_g : sievedRealLineOpH α α q N g z = sievedUltrasphericalOpH_refl α q N g z := by
    rw [sievedRealLineOpH_eq_refl α α hN hq hz hz2N hg1 hg2 hg_refl,
      sievedRealLineOpH_refl_ultraspherical α hq g hz2N]
  have hrefl_g (k : ℕ) :
      sievedUltrasphericalCoeffB α q k z * (reflOp q k g z - g z) =
        sievedPhi z * (sievedUltrasphericalSecondCoeffB α q k z * (reflOp q k f z - f z)) +
          sievedUltrasphericalCoeffB α q k z *
            (reflOp q k sievedPhi z - sievedPhi z) * f z := by
    have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq0
    have hphi_refl : reflOp q k sievedPhi z =
        sievedPhi z * ((q ^ (2 * k) - z ^ 2) / (q ^ k * (z ^ 2 - 1))) := by
      rw [reflOp_apply, hphi_eq, sievedPhi_def, inv_div, mul_comm 2 k, pow_mul, sq (q ^ k)]
      field_simp [hz, hqk0, hz2_1]
    dsimp only [sievedUltrasphericalSecondCoeffB]
    have hsplit : reflOp q k g z - g z =
        reflOp q k sievedPhi z * (reflOp q k f z - f z) +
          (reflOp q k sievedPhi z - sievedPhi z) * f z := by
      dsimp only [g]; simp only [reflOp_apply]; ring
    rw [hsplit]; linear_combination
      sievedUltrasphericalCoeffB α q k z * (reflOp q k f z - f z) * hphi_refl
  have hC_hat :
      2 * z ^ 2 * deriv sievedPhi z + sievedUltrasphericalCoeffC α N z * sievedPhi z =
        sievedPhi z * sievedUltrasphericalSecondCoeffC α N z := by
    rw [(hasDerivAt_sievedPhi hz).deriv, hphi_eq]
    dsimp only [sievedUltrasphericalSecondCoeffC]
    field_simp [hz, hz2_1]; ring
  have hHrefl_g :
      sievedUltrasphericalOpH_refl α q N g z =
        sievedPhi z * sievedUltrasphericalSecondOpH_refl α q N f z +
          sievedUltrasphericalOpH_refl α q N sievedPhi z * f z := by
    dsimp only [sievedUltrasphericalOpH_refl, sievedUltrasphericalSecondOpH_refl]
    rw [hddg.deriv, hdg_z]
    simp_rw [hrefl_g]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul]
    linear_combination hC_hat * deriv f z
  rw [sievedUltrasphericalSecondOpH, sievedSecondKindOpH_def, hH_g, hHrefl_g,
    sievedUltrasphericalOpH_refl_sievedPhi α hN hq hz hz2N]
  linear_combination
    (sievedUltrasphericalSecondOpH_refl α q N f z + ((N : ℂ) * (2 * α + 1) + 1) * f z) *
      inv_mul_cancel₀ hphi

/-- Equivalence of `sievedUltrasphericalSecondOpH_refl` and `sievedUltrasphericalSecondOpH_rot` on
any inversion-symmetric function $f(w^{-1}) = f(w)$ (`\label{HQ_ultra}`, Eq. (7.11)). -/
theorem sievedUltrasphericalSecondOpH_refl_eq_rot_of_inv_symm (α q : ℂ) {N : ℕ} (hN : 0 < N)
    {f : ℂ → ℂ} (hsym : ∀ w : ℂ, f w⁻¹ = f w) (z : ℂ) :
    sievedUltrasphericalSecondOpH_refl α q N f z =
      sievedUltrasphericalSecondOpH_rot α q N f z := by
  dsimp only [sievedUltrasphericalSecondOpH_refl, sievedUltrasphericalSecondOpH_rot]; congr 1
  have hterm : ∀ k ∈ range N,
      sievedUltrasphericalSecondCoeffB α q k z * (reflOp q k f z - f z) =
        sievedUltrasphericalSecondCoeffB α q k z * (rotOp q (-(k : ℤ)) f z - f z) :=
    fun k _ ↦ by rw [reflOp_eq_rotOp_of_inv_symm q k hsym z]
  rw [sum_congr rfl hterm, range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, Nat.cast_zero, neg_zero,
    rotOp_zero, sub_self, mul_zero, zero_add]

/-- **Corollary 7.2 for Symmetric Polynomials** (`\label{HQ_ultra}`,
Eqs. (7.11)–(7.12)): for any polynomial $P \in \mathbb{C}[x]$ evaluated at $x = z + z^{-1}$,
$\hat{H}(N)$ coincides with both `sievedUltrasphericalSecondOpH_refl` and
`sievedUltrasphericalSecondOpH_rot`. -/
theorem sievedUltrasphericalSecondOpH_eval_add_inv_eq_refl_and_rot (α : ℂ) {N : ℕ} (hN : 0 < N)
    {q : ℂ} (hq : IsPrimitiveRoot q N) (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0)
    (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedUltrasphericalSecondOpH α q N (fun w ↦ P.eval (w + w⁻¹)) z =
        sievedUltrasphericalSecondOpH_refl α q N (fun w ↦ P.eval (w + w⁻¹)) z ∧
      sievedUltrasphericalSecondOpH_refl α q N (fun w ↦ P.eval (w + w⁻¹)) z =
        sievedUltrasphericalSecondOpH_rot α q N (fun w ↦ P.eval (w + w⁻¹)) z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hfun (w : ℂ) (hw : w ≠ 0) : P.eval (w + w⁻¹) = laurentEval (toSymLaurent P) w :=
    (laurentEval_toSymLaurent P hw).symm
  have hdiff_at (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ (fun u ↦ P.eval (u + u⁻¹)) w := by
    have hnhds_w : (fun u ↦ P.eval (u + u⁻¹)) =ᶠ[nhds w] laurentEval (toSymLaurent P) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu using hfun u hu
    exact ((hasDerivAt_laurentEval (toSymLaurent P) hw).differentiableAt).congr_of_eventuallyEq
      hnhds_w
  have hf1 : ∀ᶠ w in nhds z, DifferentiableAt ℂ (fun u ↦ P.eval (u + u⁻¹)) w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hdiff_at w hw
  have hnhds_z : (fun u ↦ P.eval (u + u⁻¹)) =ᶠ[nhds z] laurentEval (toSymLaurent P) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with u hu using hfun u hu
  have hf2 : DifferentiableAt ℂ (deriv (fun u ↦ P.eval (u + u⁻¹))) z :=
    (differentiableAt_deriv_laurentEval (toSymLaurent P) hz).congr_of_eventuallyEq hnhds_z.deriv
  have hf_refl : ∀ k ∈ range N, DifferentiableAt ℂ (fun u ↦ P.eval (u + u⁻¹)) (q ^ k / z) :=
    fun k _ ↦ hdiff_at (q ^ k / z) (div_ne_zero (pow_ne_zero k hq0) hz)
  exact ⟨sievedUltrasphericalSecondOpH_eq_refl α hN hq hz hz2N hf1 hf2 hf_refl,
    sievedUltrasphericalSecondOpH_refl_eq_rot_of_inv_symm α q hN
      (fun w ↦ by rw [inv_inv, add_comm]) z⟩

/-- **Corollary 7.2** (`\label{EQ_ultra}`,
Eqs. (7.10)–(7.12)): the sieved ultraspherical polynomials of the second kind $Q_n(x; N)$ satisfy
$\hat{H}(N) Q_n(z + z^{-1}; N) = n(n + (2\alpha+1)N + 2) Q_n(z + z^{-1}; N)$ for both the
reflection and rotation forms of $\hat{H}(N)$. -/
theorem sievedUltrasphericalSecondOpH_sievedJacobiQ (α : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + α + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedUltrasphericalSecondOpH α q N (fun w ↦ (sievedJacobiQ α α N n).eval (w + w⁻¹)) z =
        sievedUltrasphericalSecondEigenvalue α N n * (sievedJacobiQ α α N n).eval (z + z⁻¹) ∧
      sievedUltrasphericalSecondOpH_refl α q N
          (fun w ↦ (sievedJacobiQ α α N n).eval (w + w⁻¹)) z =
        sievedUltrasphericalSecondEigenvalue α N n * (sievedJacobiQ α α N n).eval (z + z⁻¹) ∧
      sievedUltrasphericalSecondOpH_rot α q N
          (fun w ↦ (sievedJacobiQ α α N n).eval (w + w⁻¹)) z =
        sievedUltrasphericalSecondEigenvalue α N n * (sievedJacobiQ α α N n).eval (z + z⁻¹) := by
  have hQ := sievedSecondKindOpH_sievedJacobiQ α α hN hq n hden hz hz2N
  have heig := sievedRealLineEigenvalue_ultraspherical_sub_one α N n
  have h1 : sievedUltrasphericalSecondOpH α q N
      (fun w ↦ (sievedJacobiQ α α N n).eval (w + w⁻¹)) z =
      sievedUltrasphericalSecondEigenvalue α N n * (sievedJacobiQ α α N n).eval (z + z⁻¹) := by
    dsimp only [sievedUltrasphericalSecondOpH]
    rw [hQ, ← heig, sievedRealLineEigenvalue_def, sievedRealLineEigenvalue_def]
    push_cast; ring
  rcases sievedUltrasphericalSecondOpH_eval_add_inv_eq_refl_and_rot α hN hq (sievedJacobiQ α α N n)
    hz hz2N with ⟨h2, h3⟩
  exact ⟨h1, h2.symm.trans h1, h3.symm.trans (h2.symm.trans h1)⟩

end Papers.arxiv_2507_03862
