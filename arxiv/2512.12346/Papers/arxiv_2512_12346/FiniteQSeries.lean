module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

/-!
# Finite q-Series Identities for Glaisher's Product

This module formalizes the finite $q$-series decompositions of Glaisher's modulus-$m$ product from
George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

By splitting the finite $q$-Pochhammer product $(q; q)_{m n}$ according to residue classes modulo
$m$ (`qPochhammer_mul_eq_mul_prod_Icc`), the mixed residue-class denominators `glaisherModDenom`
satisfy a single-factor recurrence in $j$ (`glaisherModDenom_step`). Double telescoping over
$1 \le j \le m - 1$ and $1 \le n \le N$ yields the finite $q$-series identity over arbitrary
commutative rings with unit $(q; q)_{m N}$, over arbitrary fields, on the open unit disk in
$\mathbb{C}$, the $m = 2$ Andrews--Bachraoui specialization, and a concrete numerical evaluation.

## Main declarations

* `glaisherModDenom`: the residue-class denominator product
  $\left(\prod_{r=1}^{m-j} (q^r; q^m)_n\right)
  \left(\prod_{r=m-j+1}^{m-1} (q^r; q^m)_{n-1}\right)$.
* `qPochhammer_mul_eq_mul_prod_Icc`: residue-class product splitting
  $(q; q)_{m n} = (q^m; q^m)_n \prod_{r=1}^{m-1} (q^r; q^m)_n$ over any commutative ring.
* `glaisherModDenom_one`, `glaisherModDenom_self`, `glaisherModDenom_step`: boundary evaluations
  at $j = 1$ and $j = m$, and the multiplicative step identity $D_j = D_{j+1} (1 - q^{m n - j})$.
* `one_add_sum_glaisherMod_mul_ringInverse`, `one_add_sum_glaisherMod_eq_div_field`,
  `one_add_sum_glaisherMod_eq_div`: the finite $q$-series identity for
  $(q^m; q^m)_N / (q; q)_{m N}$ over commutative rings, arbitrary fields, and the complex open
  unit disk.
* `one_add_sum_two_glaisherMod_eq_div`, `one_add_sum_glaisherMod_three_two_one_half`: the
  $m = 2$ finite specialization and concrete complex evaluation at $(m, N, q) = (3, 2, 1/2)$.

## Source correspondence

* Theorem 1.8, eq. `(1.11)` (`Andrews-Kumar-Yee_generalization_v1.tex:157-162`):
  `glaisherModDenom`, `qPochhammer_mul_eq_mul_prod_Icc`,
  `glaisherModDenom_step`, `one_add_sum_glaisherMod_mul_ringInverse`,
  `one_add_sum_glaisherMod_eq_div_field`, `one_add_sum_glaisherMod_eq_div`,
  `one_add_sum_glaisherMod_three_two_one_half`.
* Remark 2 (`Andrews-Kumar-Yee_generalization_v1.tex:169-171`, finite specialization):
  `one_add_sum_two_glaisherMod_eq_div`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

/-! ### Residue-class splitting and denominator recurrence -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The mixed residue-class $q$-Pochhammer denominator
$\left(\prod_{r=1}^{m-j} (q^r; q^m)_n\right)
\left(\prod_{r=m-j+1}^{m-1} (q^r; q^m)_{n-1}\right)$
appearing in the $(n, j)$-summand of the Glaisher $q$-series decomposition. -/
@[expose]
def glaisherModDenom (q : R) (m n j : ℕ) : R :=
  (∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
    (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1))

/-- Explicit double-product formula for `glaisherModDenom q m n j`. -/
theorem glaisherModDenom_def (q : R) (m n j : ℕ) :
    glaisherModDenom q m n j =
      (∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
        (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1)) := by
  rw [glaisherModDenom]

/-- At $n = 0$, every factor in `glaisherModDenom q m 0 j` has length `0`, so the product is `1`. -/
@[simp, grind =]
theorem glaisherModDenom_zero_mid (q : R) (m j : ℕ) :
    glaisherModDenom q m 0 j = 1 := by
  simp [glaisherModDenom_def]

/-- At $q = 0$, every positive power $0^r$ vanishes, so `glaisherModDenom 0 m n j` evaluates to
`1`. -/
@[simp, grind =]
theorem glaisherModDenom_zero_left (m n j : ℕ) :
    glaisherModDenom (0 : R) m n j = 1 := by
  rw [glaisherModDenom_def]
  have h1 : ∏ r ∈ Finset.Icc 1 (m - j),
      TauCeti.qPochhammer ((0 : R) ^ r) ((0 : R) ^ m) n = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [zero_pow (by omega), TauCeti.qPochhammer_zero_left]
  have h2 : ∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
      TauCeti.qPochhammer ((0 : R) ^ r) ((0 : R) ^ m) (n - 1) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [zero_pow (by omega), TauCeti.qPochhammer_zero_left]
  rw [h1, h2, mul_one]

/-- Ring homomorphisms commute with `glaisherModDenom`. -/
theorem map_glaisherModDenom {S : Type*} [CommRing S] (f : R →+* S) (q : R) (m n j : ℕ) :
    f (glaisherModDenom q m n j) = glaisherModDenom (f q) m n j := by
  simp [glaisherModDenom_def, TauCeti.map_qPochhammer]

/-- At $j = 1$, the second product in `glaisherModDenom q m n 1` is empty, leaving
$\prod_{r=1}^{m-1} (q^r; q^m)_n$. -/
@[simp, grind =]
theorem glaisherModDenom_one (q : R) (m n : ℕ) :
    glaisherModDenom q m n 1 =
      ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n := by
  rw [glaisherModDenom_def]
  have hemp : Finset.Icc (m - 1 + 1) (m - 1) = ∅ :=
    Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.prod_empty, mul_one]

/-- At $j = m$, the first product in `glaisherModDenom q m n m` is empty, leaving
$\prod_{r=1}^{m-1} (q^r; q^m)_{n-1}$. -/
@[simp, grind =]
theorem glaisherModDenom_self (q : R) (m n : ℕ) :
    glaisherModDenom q m n m =
      ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1) := by
  simp [glaisherModDenom_def]

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∏ r ∈ Finset.Icc 1 K, f r = ∏ k ∈ Finset.range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

/-- Residue-class factorization of the finite $q$-Pochhammer symbol: for $m \ge 1$,
$(q; q)_{m n} = (q^m; q^m)_n \prod_{r=1}^{m-1} (q^r; q^m)_n$ over any commutative ring. -/
theorem qPochhammer_mul_eq_mul_prod_Icc (q : R) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    TauCeti.qPochhammer q q (m * n) =
      TauCeti.qPochhammer (q ^ m) (q ^ m) n *
        ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : TauCeti.qPochhammer (q * q ^ (m * n)) q m =
        (1 - q ^ m * (q ^ m) ^ n) *
          ∏ r ∈ Finset.Icc 1 (m - 1), (1 - q ^ r * (q ^ m) ^ n) := by
      have hsplit : TauCeti.qPochhammer (q * q ^ (m * n)) q m =
          (∏ k ∈ Finset.range (m - 1), (1 - q * q ^ (m * n) * q ^ k)) *
            (1 - q * q ^ (m * n) * q ^ (m - 1)) := by
        rw [TauCeti.qPochhammer_def]
        conv_lhs =>
          arg 1
          rw [show m = (m - 1) + 1 by omega]
        exact Finset.prod_range_succ _ (m - 1)
      have htop : 1 - q * q ^ (m * n) * q ^ (m - 1) = 1 - q ^ m * (q ^ m) ^ n := by
        congr 1
        calc q * q ^ (m * n) * q ^ (m - 1)
          _ = (q ^ (m - 1) * q) * (q ^ m) ^ n := by
            rw [pow_mul]
            ring
          _ = q ^ (m - 1 + 1) * (q ^ m) ^ n := by rw [← pow_succ]
          _ = q ^ m * (q ^ m) ^ n := by rw [show m - 1 + 1 = m by omega]
      have hprod : ∏ k ∈ Finset.range (m - 1), (1 - q * q ^ (m * n) * q ^ k) =
          ∏ r ∈ Finset.Icc 1 (m - 1), (1 - q ^ r * (q ^ m) ^ n) := by
        rw [prod_Icc_one_eq_prod_range]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        congr 1
        rw [pow_succ, pow_mul]
        ring
      rw [hsplit, htop, hprod, mul_comm]
    rw [Nat.mul_succ, TauCeti.qPochhammer_add, ih, hstep]
    calc (TauCeti.qPochhammer (q ^ m) (q ^ m) n *
          ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
        ((1 - q ^ m * (q ^ m) ^ n) *
          ∏ r ∈ Finset.Icc 1 (m - 1), (1 - q ^ r * (q ^ m) ^ n))
      _ = (TauCeti.qPochhammer (q ^ m) (q ^ m) n * (1 - q ^ m * (q ^ m) ^ n)) *
          ((∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
            ∏ r ∈ Finset.Icc 1 (m - 1), (1 - q ^ r * (q ^ m) ^ n)) := by ring
      _ = TauCeti.qPochhammer (q ^ m) (q ^ m) (n + 1) *
          ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) (n + 1) := by
        rw [← TauCeti.qPochhammer_succ, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← TauCeti.qPochhammer_succ]

/-- Multiplicative step relation for `glaisherModDenom`: for $n \ge 1$ and $1 \le j \le m - 1$,
`glaisherModDenom q m n j = glaisherModDenom q m n (j + 1) * (1 - q ^ (m * n - j))`. -/
theorem glaisherModDenom_step (q : R) {m n j : ℕ} (hn : 1 ≤ n) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ m - 1) :
    glaisherModDenom q m n j = glaisherModDenom q m n (j + 1) * (1 - q ^ (m * n - j)) := by
  rw [glaisherModDenom_def, glaisherModDenom_def]
  have h1 : ∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n =
      (∏ r ∈ Finset.Icc 1 (m - (j + 1)), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
        TauCeti.qPochhammer (q ^ (m - j)) (q ^ m) n := by
    have hmj : m - j = m - (j + 1) + 1 := by omega
    rw [hmj, Finset.prod_Icc_succ_top (by omega)]
  have h2 : TauCeti.qPochhammer (q ^ (m - j)) (q ^ m) n =
      TauCeti.qPochhammer (q ^ (m - j)) (q ^ m) (n - 1) * (1 - q ^ (m * n - j)) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    rw [TauCeti.qPochhammer_succ]
    congr 2
    rw [← pow_mul, ← pow_add]
    congr 1
    have hmul : m * (n - 1) + m = m * n := by
      simpa [Nat.mul_add] using (Nat.mul_add m (n - 1) 1).symm.trans
        (by rw [show n - 1 + 1 = n by omega])
    omega
  have h3 : ∏ r ∈ Finset.Icc (m - (j + 1) + 1) (m - 1),
        TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1) =
      TauCeti.qPochhammer (q ^ (m - j)) (q ^ m) (n - 1) *
        ∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1) := by
    rw [show m - (j + 1) + 1 = m - j by omega,
      ← Finset.insert_Icc_add_one_left_eq_Icc (by omega),
      Finset.prod_insert (by simp)]
  rw [h1, h2, h3]
  ring

private theorem qPochhammer_dvd_of_le (a q : R) {k L : ℕ} (h : k ≤ L) :
    TauCeti.qPochhammer a q k ∣ TauCeti.qPochhammer a q L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨TauCeti.qPochhammer (a * q ^ k) q d, TauCeti.qPochhammer_add a q k d⟩

/-- Every mixed residue-class denominator `glaisherModDenom q m n j` with $1 \le m$, $n \le N$,
and $1 \le j$ divides $(q; q)_{m N}$. -/
theorem glaisherModDenom_dvd_qPochhammer_mul (q : R) {m n N j : ℕ}
    (hm : 1 ≤ m) (hn : n ≤ N) (hj : 1 ≤ j) :
    glaisherModDenom q m n j ∣ TauCeti.qPochhammer q q (m * N) := by
  have hsplit : (∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
      (∏ r ∈ Finset.Icc (m - j + 1) (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n) =
      ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n := by
    have hdisj : Disjoint (Finset.Icc 1 (m - j)) (Finset.Icc (m - j + 1) (m - 1)) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    have hunion : Finset.Icc 1 (m - j) ∪ Finset.Icc (m - j + 1) (m - 1) =
        Finset.Icc 1 (m - 1) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← Finset.prod_union hdisj, hunion]
  have hdvd₁ : glaisherModDenom q m n j ∣
      ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n := by
    rw [glaisherModDenom_def, ← hsplit]
    exact mul_dvd_mul_left _
      (Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ qPochhammer_dvd_of_le _ _ (Nat.sub_le n 1))
  have hdvd₂ : (∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n) ∣
      TauCeti.qPochhammer q q (m * n) :=
    ⟨TauCeti.qPochhammer (q ^ m) (q ^ m) n, by
      rw [qPochhammer_mul_eq_mul_prod_Icc q hm n, mul_comm]⟩
  exact hdvd₁.trans (hdvd₂.trans (qPochhammer_dvd_of_le q q (Nat.mul_le_mul_left m hn)))

private theorem ringInverse_eq_mul_ringInverse {u v w : R} (hu : IsUnit u) (hv : IsUnit v)
    (h : u = v * w) : Ring.inverse v = w * Ring.inverse u := by
  calc Ring.inverse v
    _ = Ring.inverse v * (u * Ring.inverse u) := by
      rw [Ring.mul_inverse_cancel u hu, mul_one]
    _ = (Ring.inverse v * v) * w * Ring.inverse u := by
      rw [h]
      ring
    _ = w * Ring.inverse u := by rw [Ring.inverse_mul_cancel v hv, one_mul]

private theorem sum_Icc_sub_succ (g : ℕ → R) {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, (g j - g (j + 1)) = g 1 - g (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

private theorem sum_Icc_sub_pred (g : ℕ → R) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (g n - g (n - 1)) = g N - g 0 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, ih]
    ring

/-- Finite $q$-series decomposition over any commutative ring `R` whenever `(q; q)_{m N}` is a
unit: $1 + \sum_{n=1}^N \sum_{j=1}^{m-1} q^{mn-j} D_{m,n,j}(q)^{-1} =
(q^m; q^m)_N (q; q)_{m N}^{-1}$. -/
theorem one_add_sum_glaisherMod_mul_ringInverse {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    {q : R} (hq : IsUnit (TauCeti.qPochhammer q q (m * N))) :
    1 + ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * n - j) * Ring.inverse (glaisherModDenom q m n j) =
      TauCeti.qPochhammer (q ^ m) (q ^ m) N *
        Ring.inverse (TauCeti.qPochhammer q q (m * N)) := by
  have hm₁ : 1 ≤ m := by omega
  have hunit_q : ∀ k ≤ N, IsUnit (TauCeti.qPochhammer q q (m * k)) := fun k hk ↦
    isUnit_of_dvd_unit (qPochhammer_dvd_of_le q q (Nat.mul_le_mul_left m hk)) hq
  have hunit_d : ∀ n ≤ N, ∀ j, 1 ≤ j → IsUnit (glaisherModDenom q m n j) := fun n hn j hj ↦
    isUnit_of_dvd_unit (glaisherModDenom_dvd_qPochhammer_mul q hm₁ hn hj) hq
  let F : ℕ → R := fun k ↦
    TauCeti.qPochhammer (q ^ m) (q ^ m) k * Ring.inverse (TauCeti.qPochhammer q q (m * k))
  have hinner : ∀ n ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 (m - 1), q ^ (m * n - j) * Ring.inverse (glaisherModDenom q m n j) =
        F n - F (n - 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hstep_sum : ∑ j ∈ Finset.Icc 1 (m - 1),
          q ^ (m * n - j) * Ring.inverse (glaisherModDenom q m n j) =
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (Ring.inverse (glaisherModDenom q m n j) -
            Ring.inverse (glaisherModDenom q m n (j + 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hinv := ringInverse_eq_mul_ringInverse (hunit_d n hn.2 j hj.1)
        (hunit_d n hn.2 (j + 1) (by omega)) (glaisherModDenom_step q hn.1 hj.1 hj.2)
      rw [hinv]
      ring
    rw [hstep_sum, sum_Icc_sub_succ _ (by omega), show m - 1 + 1 = m by omega]
    have hD1 : Ring.inverse (glaisherModDenom q m n 1) = F n :=
      ringInverse_eq_mul_ringInverse (hunit_q n hn.2) (hunit_d n hn.2 1 le_rfl)
        (by rw [qPochhammer_mul_eq_mul_prod_Icc q hm₁ n, glaisherModDenom_one, mul_comm])
    have hDm : Ring.inverse (glaisherModDenom q m n m) = F (n - 1) :=
      ringInverse_eq_mul_ringInverse (hunit_q (n - 1) (by omega)) (hunit_d n hn.2 m hm₁)
        (by rw [qPochhammer_mul_eq_mul_prod_Icc q hm₁ (n - 1), glaisherModDenom_self, mul_comm])
    rw [hD1, hDm]
  have hF0 : F 0 = 1 := by simp [F]
  rw [Finset.sum_congr rfl hinner, sum_Icc_sub_pred F hN, hF0]
  ring

end CommRing

/-! ### Finite q-series identities over fields, complex disk, and m = 2 specialization -/

/-- Over any field `K`, for integers $m \ge 2$ and $N \ge 1$ and any $q \in K$ with
$(q; q)_{m N} \ne 0$, the finite double sum over $1 \le n \le N$ and $1 \le j \le m - 1$ equals
$(q^m; q^m)_N / (q; q)_{m N}$. -/
theorem one_add_sum_glaisherMod_eq_div_field {K : Type*} [Field K] {m N : ℕ}
    (hm : 2 ≤ m) (hN : 1 ≤ N) {q : K} (hq : TauCeti.qPochhammer q q (m * N) ≠ 0) :
    1 + ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * n - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1))) =
      TauCeti.qPochhammer (q ^ m) (q ^ m) N / TauCeti.qPochhammer q q (m * N) := by
  simpa only [glaisherModDenom_def, Ring.inverse_eq_inv', div_eq_mul_inv] using
    one_add_sum_glaisherMod_mul_ringInverse hm hN hq.isUnit

private theorem qPochhammer_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (L : ℕ) : TauCeti.qPochhammer q q L ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hlt : ‖q * q ^ k‖ < 1 := by
    rw [mul_comm, ← pow_succ]
    exact TauCeti.norm_pow_lt_one hq k.succ_ne_zero
  rw [hk, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- On the open unit disk $\lVert q \rVert < 1$ in $\mathbb{C}$, for integers $m \ge 2$ and
$N \ge 1$, the finite Glaisher $q$-series evaluates to $(q^m; q^m)_N / (q; q)_{m N}$. -/
theorem one_add_sum_glaisherMod_eq_div {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    {q : ℂ} (hq : ‖q‖ < 1) :
    1 + ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
        q ^ (m * n - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j), TauCeti.qPochhammer (q ^ r) (q ^ m) n) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer (q ^ r) (q ^ m) (n - 1))) =
      TauCeti.qPochhammer (q ^ m) (q ^ m) N / TauCeti.qPochhammer q q (m * N) :=
  one_add_sum_glaisherMod_eq_div_field hm hN (qPochhammer_self_ne_zero_of_norm_lt_one hq (m * N))

/-- Specialization to $m = 2$ over any field `K`: for $N \ge 1$ and $(q; q)_{2 N} \ne 0$,
$1 + \sum_{n=1}^N q^{2n - 1} / (q; q^2)_n = (q^2; q^2)_N / (q; q)_{2 N}$. -/
theorem one_add_sum_two_glaisherMod_eq_div {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    {q : K} (hq : TauCeti.qPochhammer q q (2 * N) ≠ 0) :
    1 + ∑ n ∈ Finset.Icc 1 N, q ^ (2 * n - 1) / TauCeti.qPochhammer q (q ^ 2) n =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) N / TauCeti.qPochhammer q q (2 * N) := by
  simpa using one_add_sum_glaisherMod_eq_div_field (m := 2) le_rfl hN hq

/-- Concrete numerical non-vacuity check on $\mathbb{C}$ at $m = 3$, $N = 2$, and $q = 1 / 2$:
both sides of the finite Glaisher $q$-series identity evaluate to $4096 / 1395$. -/
theorem one_add_sum_glaisherMod_three_two_one_half :
    1 + (∑ n ∈ Finset.Icc 1 2, ∑ j ∈ Finset.Icc 1 (3 - 1),
        (1 / 2 : ℂ) ^ (3 * n - j) /
          ((∏ r ∈ Finset.Icc 1 (3 - j),
              TauCeti.qPochhammer ((1 / 2 : ℂ) ^ r) ((1 / 2 : ℂ) ^ 3) n) *
            (∏ r ∈ Finset.Icc (3 - j + 1) (3 - 1),
              TauCeti.qPochhammer ((1 / 2 : ℂ) ^ r) ((1 / 2 : ℂ) ^ 3) (n - 1)))) =
      (4096 / 1395 : ℂ) ∧
      TauCeti.qPochhammer ((1 / 2 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 3) 2 /
        TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (3 * 2) = (4096 / 1395 : ℂ) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hmain := one_add_sum_glaisherMod_eq_div (m := 3) (N := 2) (by omega) (by omega) hq
  have hrhs : TauCeti.qPochhammer ((1 / 2 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 3) 2 /
      TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (3 * 2) = (4096 / 1395 : ℂ) := by
    simp only [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  exact ⟨hmain.trans hrhs, hrhs⟩

end Papers.arxiv_2512_12346
