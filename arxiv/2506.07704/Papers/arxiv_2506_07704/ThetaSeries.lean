module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia, "On the
   arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct",
   arXiv:2506.07704, https://arxiv.org/abs/2506.07704. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Papers.arxiv_2506_07704.Partitions

/-!
# Ramanujan's General Theta Series $f(a, b)$ and Quadratic Lattice Coefficient Extraction

Formalizes Ramanujan's general theta series $f(a, b)$ from Section 2 (`Preliminary results`,
lines 137–146) of Nadji and Ahmia, *On the arithmetic properties of partitions into parts
simultaneously $4$-regular and $9$-distinct* (`arXiv:2506.07704`), together with quadratic
lattice coefficient extraction lemmas for products of theta series and Ramanujan's Entry 29
identity $f(q, q^5) f(-q^3, -q^3) = f(-q^4, -q^8)^2 + q f(-q^2, -q^{10})^2$.

## Main declarations

* `Papers.arxiv_2506_07704.ramanujanF`: Ramanujan's general two-variable theta series
  $f(a, b) = \sum_{n=-\infty}^{\infty} a^{n(n+1)/2} b^{n(n-1)/2}$.
* `Papers.arxiv_2506_07704.ramanujanF_eq_tsum`,
  `Papers.arxiv_2506_07704.ramanujanF_eq_tprod`: bilateral sum and Jacobi triple product
  representations of $f(a, b)$.
* `Papers.arxiv_2506_07704.ramanujanF_X_X_cube`,
  `Papers.arxiv_2506_07704.ramanujanF_neg_X_sq_neg_X`: special cases $\psi(q) = f(q, q^3)$ and
  $f_1 = f(-q^2, -q)$.
* `Papers.arxiv_2506_07704.entry29_f_one_five_identity`:
  $f(q, q^5) f(-q^3, -q^3) = f(-q^4, -q^8)^2 + q f(-q^2, -q^{10})^2$.
* `Papers.arxiv_2506_07704.int_tri_nonneg`: nonnegativity of integer triangular numbers
  $k(k+1)/2$, used across bilateral theta series exponent bounds.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries PowerSeries.WithPiTopology QAnalogue

/-! ### Ramanujan's General Theta Series $f(a, b)$ -/

section RamanujanF

/-- Ramanujan's general theta function $f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$
for formal power series $a, b \in R\llbracket X\rrbracket$ with zero constant term. -/
noncomputable def ramanujanF {R : Type*} [CommRing R] (a b : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k)

lemma ramanujanF_def {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    ramanujanF a b =
      PowerSeries.mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) :=
  rfl

/-- Bilateral `tsum` expansion `ramanujanF a b = ∑' k : ℤ, jacobiTerm a b k`. -/
theorem ramanujanF_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ramanujanF a b = ∑' k : ℤ, jacobiTerm a b k := by
  ext n
  rw [ramanujanF_def, coeff_mk, coeff_tsum_jacobiTerm ha hb]

/-- Jacobi triple product representation
$f(a, b) = (-a; ab)_\infty (-b; ab)_\infty (ab; ab)_\infty$. -/
theorem ramanujanF_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ramanujanF a b =
      (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) *
        (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) := by
  rw [ramanujanF_eq_tsum ha hb, ← jacobi_triple_product ha hb]
  ring

@[simp]
lemma map_ramanujanF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R⟦X⟧) :
    PowerSeries.map φ (ramanujanF a b) =
      ramanujanF (PowerSeries.map φ a) (PowerSeries.map φ b) := by
  ext n
  simp only [ramanujanF_def, coeff_map, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← coeff_map, map_jacobiTerm]

/-- Special case $\psi(q) = f(q, q^3)$ (Section 2, line 141). -/
theorem ramanujanF_X_X_cube (R : Type*) [CommRing R] :
    ramanujanF (X : R⟦X⟧) (X ^ 3) = ramanujanPsi R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hX : constantCoeff (X : R⟦X⟧) = 0 := constantCoeff_X
  have hX3 : constantCoeff ((X : R⟦X⟧) ^ 3) = 0 := by simp
  rw [ramanujanF_eq_tprod hX hX3, ramanujanPsi_eq_tprod]
  have hab : (X : R⟦X⟧) * X ^ 3 = X ^ 4 := by ring
  rw [hab, expand_pentagonalSeries_eq_tprod (NeZero.ne 4)]
  congr 1
  · congr 1
    · refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, ← pow_succ']
    · refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, ← pow_add, add_comm 3]
  · refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]

/-- Special case $f(-q^2, -q) = (q; q)_\infty = f_1$ (Section 2, line 145). -/
theorem ramanujanF_neg_X_sq_neg_X (R : Type*) [CommRing R] :
    ramanujanF (-(X : R⟦X⟧) ^ 2) (-X) = eulerProd R 1 (NeZero.ne 1) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have ha : constantCoeff (-(X : R⟦X⟧) ^ 2) = 0 := by simp
  have hb : constantCoeff (-X : R⟦X⟧) = 0 := by simp
  rw [eulerProd_one, ramanujanF_eq_tprod ha hb, ← tprod_one_sub_mod_three_mul_expand_three]
  have hab : (-(X : R⟦X⟧) ^ 2) * (-X) = X ^ 3 := by ring
  rw [hab, expand_pentagonalSeries_eq_tprod (NeZero.ne 3)]
  congr 1
  · rw [mul_comm]
    congr 1
    · refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
    · refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
  · refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]

end RamanujanF

/-! ### Shared Power-Series & Quadratic Lattice Helpers -/

section LatticeHelpers

lemma expand_eulerProd_eq {R : Type*} [CommRing R] {m k n : ℕ}
    (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) (h : m * k = n) :
    expand m hm (eulerProd R k hk) = eulerProd R n hn := by
  subst h
  exact expand_eulerProd hm hk

lemma isUnit_eulerProd_pow {R : Type*} [CommRing R] (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    IsUnit (eulerProd R k hk ^ n) :=
  (isUnit_eulerProd R k hk).pow n

lemma int_two_mul_tri (k : ℤ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]

lemma int_two_mul_tri_pred (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have h := int_two_mul_tri (k - 1)
  have heq : (k - 1) * (k - 1 + 1) = k * (k - 1) := by ring
  rwa [heq] at h

lemma int_tri_nonneg (k : ℤ) : 0 ≤ k * (k + 1) / 2 :=
  Int.ediv_nonneg (by rcases le_or_gt 0 k with hk | hk <;> nlinarith) (by decide)

lemma int_tri_pred_nonneg (k : ℤ) : 0 ≤ k * (k - 1) / 2 := by
  have h := int_tri_nonneg (k - 1)
  have heq : (k - 1) * (k - 1 + 1) = k * (k - 1) := by ring
  rwa [heq] at h

lemma jacobiTerm_X_pow_neg_one (a b : ℕ) (k : ℤ) :
    jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) k =
      k.negOnePow • (X : ℤ⟦X⟧) ^ (a * (k * (k + 1) / 2) + b * (k * (k - 1) / 2)).toNat := by
  have ha : -(X : ℤ⟦X⟧) ^ a = -(X ^ a) := rfl
  have hb : -(X : ℤ⟦X⟧) ^ b = -(X ^ b) := rfl
  rw [ha, hb, jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  congr 1
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    zify
    rw [Int.toNat_of_nonneg (by
      have := int_tri_nonneg (n : ℤ); have := int_tri_pred_nonneg (n : ℤ); positivity)]
    cases n <;> simp
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    zify
    rw [Int.toNat_of_nonneg (by
      have := int_tri_nonneg (Int.negSucc n); have := int_tri_pred_nonneg (Int.negSucc n)
      positivity), Int.negSucc_eq]
    have h1 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) := by
      have : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      linarith
    have h2 : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
        (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) := by
      have : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      linarith
    have h3 := int_two_mul_tri (-(n : ℤ) - 1)
    have h4 := int_two_mul_tri_pred (-(n : ℤ) - 1)
    ring_nf at h1 h2 h3 h4 ⊢

lemma jacobiTerm_X_pow_pos (a b : ℕ) (k : ℤ) :
    jacobiTerm ((X : ℤ⟦X⟧) ^ a) ((X : ℤ⟦X⟧) ^ b) k =
      (X : ℤ⟦X⟧) ^ (a * (k * (k + 1) / 2) + b * (k * (k - 1) / 2)).toNat := by
  have h := jacobiTerm_X_pow_neg_one a b k
  have ha : -(X : ℤ⟦X⟧) ^ a = -(X ^ a) := rfl
  have hb : -(X : ℤ⟦X⟧) ^ b = -(X ^ b) := rfl
  rw [ha, hb, jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow] at h
  have hunit : IsUnit ((-1 : ℤ⟦X⟧) ^ k.natAbs) := (isUnit_one.neg).pow _
  exact hunit.mul_left_cancel h

lemma coeff_ramanujanF_pos_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {B : ℤ} {n : ℕ}
    (hn : (n : ℤ) ≤ B) :
    coeff n (ramanujanF ((X : ℤ⟦X⟧) ^ a) ((X : ℤ⟦X⟧) ^ b)) =
      (((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦
        (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) = (n : ℤ)).card : ℤ) := by
  rw [ramanujanF_def, coeff_mk, map_sum]
  have hterm : ∀ k : ℤ, coeff n (jacobiTerm ((X : ℤ⟦X⟧) ^ a) ((X : ℤ⟦X⟧) ^ b) k) =
      if (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) = (n : ℤ) then 1 else 0 := by
    intro k
    rw [jacobiTerm_X_pow_pos a b k, coeff_X_pow]
    have hnonneg : 0 ≤ (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) := by
      have := int_tri_nonneg k; have := int_tri_pred_nonneg k; positivity
    split_ifs with h1 h2 h3 <;> first | rfl | omega
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hk1, hk2⟩ ↦ ⟨⟨by omega, by omega⟩, hk2⟩, fun ⟨hk1, hk2⟩ ↦ ⟨?_, hk2⟩⟩
  have h21 := int_two_mul_tri k; have h22 := int_two_mul_tri_pred k
  have hnon1 := int_tri_nonneg k; have hnon2 := int_tri_pred_nonneg k
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hsum : k * (k + 1) / 2 + k * (k - 1) / 2 ≤ (n : ℤ) := by nlinarith
  have hsq : k ^ 2 ≤ (n : ℤ) := by nlinarith
  rcases eq_or_ne n 0 with rfl | hn0
  · have : k = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg k)); subst this; simp
  · have hn1 : (1 : ℤ) ≤ n := by omega
    constructor <;> nlinarith

lemma coeff_ramanujanF_neg_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {B : ℤ} {n : ℕ}
    (hn : (n : ℤ) ≤ B) :
    coeff n (ramanujanF (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b)) =
      ∑ k ∈ (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦
        (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) = (n : ℤ)),
        (k.negOnePow : ℤ) := by
  rw [ramanujanF_def, coeff_mk, map_sum]
  have hterm : ∀ k : ℤ, coeff n (jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) k) =
      if (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) = (n : ℤ) then
        (k.negOnePow : ℤ) else 0 := by
    intro k
    rw [jacobiTerm_X_pow_neg_one a b k, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow,
      coeff_mul_X_pow']
    have hnonneg : 0 ≤ (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) := by
      have := int_tri_nonneg k; have := int_tri_pred_nonneg k; positivity
    split_ifs with h1 h2 h3
    · have hsub : n - (↑a * (k * (k + 1) / 2) + ↑b * (k * (k - 1) / 2)).toNat = 0 := by omega
      rw [hsub, coeff_zero_eq_constantCoeff_apply, map_pow, map_neg, map_one, ← Int.coe_negOnePow]
      rfl
    · have hsub : n - (↑a * (k * (k + 1) / 2) + ↑b * (k * (k - 1) / 2)).toNat ≠ 0 := by omega
      rw [show ((-1 : ℤ⟦X⟧) ^ k.natAbs) = C ((-1 : ℤ) ^ k.natAbs) by simp, coeff_C]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hsub
    · omega
    · rfl
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hk1, hk2⟩ ↦ ⟨⟨by omega, by omega⟩, hk2⟩, fun ⟨hk1, hk2⟩ ↦ ⟨?_, hk2⟩⟩
  have h21 := int_two_mul_tri k; have h22 := int_two_mul_tri_pred k
  have hnon1 := int_tri_nonneg k; have hnon2 := int_tri_pred_nonneg k
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hsum : k * (k + 1) / 2 + k * (k - 1) / 2 ≤ (n : ℤ) := by nlinarith
  have hsq : k ^ 2 ≤ (n : ℤ) := by nlinarith
  rcases eq_or_ne n 0 with rfl | hn0
  · have : k = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg k)); subst this; simp
  · have hn1 : (1 : ℤ) ≤ n := by omega
    constructor <;> nlinarith

lemma coeff_ramanujanF_neg_mul_neg_shift_box {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    {B : ℤ} {N s : ℕ} (hB : (N : ℤ) ≤ B) (hs : s ≤ N) :
    coeff (N - s) (ramanujanF (-(X : ℤ⟦X⟧) ^ a₁) (-X ^ b₁) *
      ramanujanF (-(X : ℤ⟦X⟧) ^ a₂) (-X ^ b₂)) =
    ∑ q ∈ (Finset.Icc (-B - 1) B ×ˢ Finset.Icc (-B - 1) B).filter (fun q : ℤ × ℤ ↦
        ((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)) +
        ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)) + (s : ℤ) =
          (N : ℤ)),
      ((q.1 + q.2).negOnePow : ℤ) := by
  rw [coeff_mul]
  have h1 : ∀ m ≤ N - s, coeff m (ramanujanF (-(X : ℤ⟦X⟧) ^ a₁) (-X ^ b₁)) =
      ∑ k ∈ (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦
        (a₁ : ℤ) * (k * (k + 1) / 2) + (b₁ : ℤ) * (k * (k - 1) / 2) = (m : ℤ)),
        (k.negOnePow : ℤ) := fun m hm ↦ coeff_ramanujanF_neg_card (n := m) ha₁ hb₁ (by omega)
  have h2 : ∀ m ≤ N - s, coeff m (ramanujanF (-(X : ℤ⟦X⟧) ^ a₂) (-X ^ b₂)) =
      ∑ k ∈ (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦
        (a₂ : ℤ) * (k * (k + 1) / 2) + (b₂ : ℤ) * (k * (k - 1) / 2) = (m : ℤ)),
        (k.negOnePow : ℤ) := fun m hm ↦ coeff_ramanujanF_neg_card (n := m) ha₂ hb₂ (by omega)
  have hstep : ∀ p ∈ Finset.antidiagonal (N - s),
      coeff p.1 (ramanujanF (-(X : ℤ⟦X⟧) ^ a₁) (-X ^ b₁)) *
        coeff p.2 (ramanujanF (-(X : ℤ⟦X⟧) ^ a₂) (-X ^ b₂)) =
      ∑ q ∈ ((Finset.Icc (-B - 1) B ×ˢ Finset.Icc (-B - 1) B).filter fun q : ℤ × ℤ ↦
          ((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)) +
          ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)) + (s : ℤ) =
            (N : ℤ)).filter
          (fun q : ℤ × ℤ ↦
            (((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)).toNat,
             ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)).toNat) = p),
        ((q.1 + q.2).negOnePow : ℤ) := by
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [h1 p.1 (by omega), h2 p.2 (by omega), Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun (q : ℤ × ℤ) _ ↦ q) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_filter] at hq ⊢
      refine ⟨⟨⟨hq.1.1, hq.2.1⟩, ?_⟩,
        Prod.ext (by rw [hq.1.2]; exact Int.toNat_natCast _)
          (by rw [hq.2.2]; exact Int.toNat_natCast _)⟩
      rw [hq.1.2, hq.2.2]; omega
    · intro _ _ _ _ h; exact h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      have hn1 : 0 ≤ (a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2) := by
        have := int_tri_nonneg q.1; have := int_tri_pred_nonneg q.1; positivity
      have hn2 : 0 ≤ (a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2) := by
        have := int_tri_nonneg q.2; have := int_tri_pred_nonneg q.2; positivity
      have hp1 : (a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2) = p.1 := by
        have h := congrArg (Nat.cast : ℕ → ℤ) (congrArg Prod.fst hq.2)
        rwa [Int.toNat_of_nonneg hn1] at h
      have hp2 : (a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2) = p.2 := by
        have h := congrArg (Nat.cast : ℕ → ℤ) (congrArg Prod.snd hq.2)
        rwa [Int.toNat_of_nonneg hn2] at h
      exact ⟨q, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq.1.1.1, hp1⟩,
        Finset.mem_filter.mpr ⟨hq.1.1.2, hp2⟩⟩, rfl⟩
    · intro q _; rw [Int.negOnePow_add, Units.val_mul]
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hq⟩ ↦ hq.1, fun hq ↦ ?_⟩
    have hn1 : 0 ≤ (a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2) := by
      have := int_tri_nonneg q.1; have := int_tri_pred_nonneg q.1; positivity
    have hn2 : 0 ≤ (a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2) := by
      have := int_tri_nonneg q.2; have := int_tri_pred_nonneg q.2; positivity
    exact ⟨(((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)).toNat,
      ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)).toNat),
      by omega, hq, rfl⟩
  · intro p₁ _ p₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_filter] at hq1 hq2
    exact hne (hq1.2.symm.trans hq2.2)

lemma coeff_ramanujanF_pos_mul_neg_box {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    {B : ℤ} {N : ℕ} (hB : (N : ℤ) ≤ B) :
    coeff N (ramanujanF ((X : ℤ⟦X⟧) ^ a₁) (X ^ b₁) *
      ramanujanF (-(X : ℤ⟦X⟧) ^ a₂) (-X ^ b₂)) =
    ∑ q ∈ (Finset.Icc (-B - 1) B ×ˢ Finset.Icc (-B - 1) B).filter (fun q : ℤ × ℤ ↦
        ((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)) +
        ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)) = (N : ℤ)),
      (q.2.negOnePow : ℤ) := by
  rw [coeff_mul]
  have h1 : ∀ m ≤ N, coeff m (ramanujanF ((X : ℤ⟦X⟧) ^ a₁) (X ^ b₁)) =
      (((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦
        (a₁ : ℤ) * (k * (k + 1) / 2) + (b₁ : ℤ) * (k * (k - 1) / 2) = (m : ℤ)).card : ℤ) :=
    fun m hm ↦ coeff_ramanujanF_pos_card (n := m) ha₁ hb₁ (by omega)
  have h2 : ∀ m ≤ N, coeff m (ramanujanF (-(X : ℤ⟦X⟧) ^ a₂) (-X ^ b₂)) =
      ∑ k ∈ (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦
        (a₂ : ℤ) * (k * (k + 1) / 2) + (b₂ : ℤ) * (k * (k - 1) / 2) = (m : ℤ)),
        (k.negOnePow : ℤ) := fun m hm ↦ coeff_ramanujanF_neg_card (n := m) ha₂ hb₂ (by omega)
  have hstep : ∀ p ∈ Finset.antidiagonal N,
      coeff p.1 (ramanujanF ((X : ℤ⟦X⟧) ^ a₁) (X ^ b₁)) *
        coeff p.2 (ramanujanF (-(X : ℤ⟦X⟧) ^ a₂) (-X ^ b₂)) =
      ∑ q ∈ ((Finset.Icc (-B - 1) B ×ˢ Finset.Icc (-B - 1) B).filter fun q : ℤ × ℤ ↦
          ((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)) +
          ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)) = (N : ℤ)).filter
          (fun q : ℤ × ℤ ↦
            (((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)).toNat,
             ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)).toNat) = p),
        (q.2.negOnePow : ℤ) := by
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [h1 p.1 (by omega), h2 p.2 (by omega), Finset.card_eq_sum_ones, Nat.cast_sum,
      Nat.cast_one, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun (q : ℤ × ℤ) _ ↦ q) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_filter] at hq ⊢
      refine ⟨⟨⟨hq.1.1, hq.2.1⟩, ?_⟩,
        Prod.ext (by rw [hq.1.2]; exact Int.toNat_natCast _)
          (by rw [hq.2.2]; exact Int.toNat_natCast _)⟩
      rw [hq.1.2, hq.2.2]; omega
    · intro _ _ _ _ h; exact h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      have hn1 : 0 ≤ (a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2) := by
        have := int_tri_nonneg q.1; have := int_tri_pred_nonneg q.1; positivity
      have hn2 : 0 ≤ (a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2) := by
        have := int_tri_nonneg q.2; have := int_tri_pred_nonneg q.2; positivity
      have hp1 : (a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2) = p.1 := by
        have h := congrArg (Nat.cast : ℕ → ℤ) (congrArg Prod.fst hq.2)
        rwa [Int.toNat_of_nonneg hn1] at h
      have hp2 : (a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2) = p.2 := by
        have h := congrArg (Nat.cast : ℕ → ℤ) (congrArg Prod.snd hq.2)
        rwa [Int.toNat_of_nonneg hn2] at h
      exact ⟨q, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq.1.1.1, hp1⟩,
        Finset.mem_filter.mpr ⟨hq.1.1.2, hp2⟩⟩, rfl⟩
    · intro _ _; ring
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hq⟩ ↦ hq.1, fun hq ↦ ?_⟩
    have hn1 : 0 ≤ (a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2) := by
      have := int_tri_nonneg q.1; have := int_tri_pred_nonneg q.1; positivity
    have hn2 : 0 ≤ (a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2) := by
      have := int_tri_nonneg q.2; have := int_tri_pred_nonneg q.2; positivity
    exact ⟨(((a₁ : ℤ) * (q.1 * (q.1 + 1) / 2) + (b₁ : ℤ) * (q.1 * (q.1 - 1) / 2)).toNat,
      ((a₂ : ℤ) * (q.2 * (q.2 + 1) / 2) + (b₂ : ℤ) * (q.2 * (q.2 - 1) / 2)).toNat),
      by omega, hq, rfl⟩
  · intro p₁ _ p₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_filter] at hq1 hq2
    exact hne (hq1.2.symm.trans hq2.2)

/-- Ramanujan's Entry 29 theta identity:
$f(q, q^5) f(-q^3, -q^3) = f(-q^4, -q^8)^2 + q f(-q^2, -q^{10})^2$. -/
theorem entry29_f_one_five_identity :
    ramanujanF (X : ℤ⟦X⟧) (X ^ 5) * ramanujanF (-(X : ℤ⟦X⟧) ^ 3) (-X ^ 3) =
      ramanujanF (-(X : ℤ⟦X⟧) ^ 4) (-X ^ 8) ^ 2 +
        X * ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 10) ^ 2 := by
  ext N
  rw [map_add, sq, sq]
  set B : ℤ := 2 * N + 2
  set box := Finset.Icc (-B - 1) B ×ˢ Finset.Icc (-B - 1) B
  have hInBox : ∀ x : ℤ, x ^ 2 ≤ 2 * (N : ℤ) → x ∈ Finset.Icc (-B - 1) B := by
    intro x hx
    rw [Finset.mem_Icc]
    rcases eq_or_ne N 0 with rfl | hN
    · have : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x)); subst this; simp [B]
    · have hN1 : (1 : ℤ) ≤ N := by omega
      constructor <;> nlinarith
  have hL : coeff N (ramanujanF (X : ℤ⟦X⟧) (X ^ 5) * ramanujanF (-(X : ℤ⟦X⟧) ^ 3) (-X ^ 3)) =
      ∑ p ∈ box.filter (fun p : ℤ × ℤ ↦ 3 * p.1 ^ 2 - 2 * p.1 + 3 * p.2 ^ 2 = (N : ℤ)),
        (p.2.negOnePow : ℤ) := by
    have h := coeff_ramanujanF_pos_mul_neg_box (a₁ := 1) (b₁ := 5) (a₂ := 3) (b₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by omega : (N : ℤ) ≤ B)
    simp only [pow_one] at h
    rw [h]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, Nat.cast_one, Nat.cast_ofNat]
    refine and_congr_right fun _ ↦ ?_
    have h1 := int_two_mul_tri p.1; have h2 := int_two_mul_tri_pred p.1
    have h3 := int_two_mul_tri p.2; have h4 := int_two_mul_tri_pred p.2
    constructor <;> intro hp <;> linarith
  have hR1 : coeff N (ramanujanF (-(X : ℤ⟦X⟧) ^ 4) (-X ^ 8) *
        ramanujanF (-(X : ℤ⟦X⟧) ^ 4) (-X ^ 8)) =
      ∑ q ∈ box.filter (fun q : ℤ × ℤ ↦ 6 * q.1 ^ 2 - 2 * q.1 + 6 * q.2 ^ 2 - 2 * q.2 = (N : ℤ)),
        ((q.1 + q.2).negOnePow : ℤ) := by
    have h := coeff_ramanujanF_neg_mul_neg_shift_box (a₁ := 4) (b₁ := 8) (a₂ := 4) (b₂ := 8)
      (by decide) (by decide) (by decide) (by decide) (by omega : (N : ℤ) ≤ B) (Nat.zero_le N)
    simp only [Nat.sub_zero] at h
    rw [h]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_filter, Nat.cast_ofNat, Nat.cast_zero, add_zero]
    refine and_congr_right fun _ ↦ ?_
    have h1 := int_two_mul_tri q.1; have h2 := int_two_mul_tri_pred q.1
    have h3 := int_two_mul_tri q.2; have h4 := int_two_mul_tri_pred q.2
    constructor <;> intro hq <;> linarith
  have hR2 : coeff N (X * (ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 10) *
        ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 10))) =
      ∑ q ∈ box.filter (fun q : ℤ × ℤ ↦
          6 * q.1 ^ 2 - 4 * q.1 + 6 * q.2 ^ 2 - 4 * q.2 + 1 = (N : ℤ)),
        ((q.1 + q.2).negOnePow : ℤ) := by
    rcases N with _ | M
    · have hempty : box.filter (fun q : ℤ × ℤ ↦
          6 * q.1 ^ 2 - 4 * q.1 + 6 * q.2 ^ 2 - 4 * q.2 + 1 = ((0 : ℕ) : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _
        have hq1 : 0 ≤ 6 * q.1 ^ 2 - 4 * q.1 := by
          rcases le_or_gt q.1 0 with h | h
          · nlinarith [sq_nonneg q.1]
          · have : 1 ≤ q.1 := by omega
            nlinarith [sq_nonneg (q.1 - 1)]
        have hq2 : 0 ≤ 6 * q.2 ^ 2 - 4 * q.2 := by
          rcases le_or_gt q.2 0 with h | h
          · nlinarith [sq_nonneg q.2]
          · have : 1 ≤ q.2 := by omega
            nlinarith [sq_nonneg (q.2 - 1)]
        omega
      rw [hempty, Finset.sum_empty]; simp
    · rw [coeff_mul, Finset.sum_eq_single (1, M)]
      · simp only [coeff_X, ↓reduceIte, one_mul]
        have hB' : ((M + 1 : ℕ) : ℤ) ≤ B := by
          change ((M + 1 : ℕ) : ℤ) ≤ 2 * ((M + 1 : ℕ) : ℤ) + 2; omega
        have h := coeff_ramanujanF_neg_mul_neg_shift_box (a₁ := 2) (b₁ := 10) (a₂ := 2) (b₂ := 10)
          (N := M + 1) (s := 1) (by decide) (by decide) (by decide) (by decide) hB' (by omega)
        simp only [Nat.add_sub_cancel] at h
        rw [h]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext q; simp only [Finset.mem_filter, Nat.cast_ofNat, Nat.cast_one]
        refine and_congr_right fun _ ↦ ?_
        have h1 := int_two_mul_tri q.1; have h2 := int_two_mul_tri_pred q.1
        have h3 := int_two_mul_tri q.2; have h4 := int_two_mul_tri_pred q.2
        constructor <;> intro hq <;> linarith
      · intro p hp hp1
        have hp' := Finset.mem_antidiagonal.mp hp
        have hp1' : p.1 ≠ 1 := fun h ↦ hp1 (Prod.ext h (by omega))
        simp [coeff_X, hp1']
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  set S := box.filter fun p : ℤ × ℤ ↦ 3 * p.1 ^ 2 - 2 * p.1 + 3 * p.2 ^ 2 = (N : ℤ)
  rw [hL, hR1, hR2, ← Finset.sum_filter_add_sum_filter_not S (fun p : ℤ × ℤ ↦ Even (p.1 - p.2))]
  congr 1
  · refine Finset.sum_bij (fun (p : ℤ × ℤ) _ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, box] at hp ⊢
      obtain ⟨r, hr⟩ := hp.2
      set u := (p.1 + p.2) / 2
      set v := (p.1 - p.2) / 2
      have hsub := hp.1.2
      rw [show p.1 = u + v by omega, show p.2 = u - v by omega] at hsub
      have hsub' : 6 * u ^ 2 - 2 * u + 6 * v ^ 2 - 2 * v = (N : ℤ) := by linear_combination hsub
      have hu1 : u ^ 2 ≤ 6 * u ^ 2 - 2 * u := by
        rcases le_or_gt u 0 with h | h <;> nlinarith
      have hv1 : v ^ 2 ≤ 6 * v ^ 2 - 2 * v := by
        rcases le_or_gt v 0 with h | h <;> nlinarith
      exact ⟨Finset.mem_product.mpr ⟨hInBox u (by linarith [sq_nonneg v]),
        hInBox v (by linarith [sq_nonneg u])⟩, hsub'⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, S, Prod.mk.injEq] at hp₁ hp₂ h
      obtain ⟨r₁, hr₁⟩ := hp₁.2; obtain ⟨r₂, hr₂⟩ := hp₂.2
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      simp only [Finset.mem_filter, box] at hq
      have heq : 3 * (q.1 + q.2) ^ 2 - 2 * (q.1 + q.2) + 3 * (q.1 - q.2) ^ 2 = (N : ℤ) := by
        linear_combination hq.2
      have hq1 : q.1 ^ 2 ≤ 6 * q.1 ^ 2 - 2 * q.1 := by
        rcases le_or_gt q.1 0 with h | h <;> nlinarith
      have hq2 : q.2 ^ 2 ≤ 6 * q.2 ^ 2 - 2 * q.2 := by
        rcases le_or_gt q.2 0 with h | h <;> nlinarith
      have hsum_sq : (q.1 + q.2) ^ 2 ≤ 2 * (N : ℤ) := by nlinarith [sq_nonneg (q.1 - q.2)]
      have hdiff_sq : (q.1 - q.2) ^ 2 ≤ 2 * (N : ℤ) := by nlinarith [sq_nonneg (q.1 + q.2)]
      refine ⟨(q.1 + q.2, q.1 - q.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hInBox _ hsum_sq, hInBox _ hdiff_sq⟩, heq⟩,
        ⟨q.2, by ring⟩⟩, Prod.ext (by omega) (by omega)⟩
    · intro p hp
      simp only [Finset.mem_filter, S] at hp
      obtain ⟨r, hr⟩ := hp.2
      have hpar : p.2.negOnePow = ((p.1 + p.2) / 2 + (p.1 - p.2) / 2).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨-(p.1 - p.2) / 2, by omega⟩
      rw [hpar]
  · refine Finset.sum_bij (fun (p : ℤ × ℤ) _ ↦ (-(p.1 + p.2 - 1) / 2, (-p.1 + p.2 + 1) / 2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, S, box] at hp ⊢
      rw [Int.not_even_iff_odd] at hp
      obtain ⟨r, hr⟩ := hp.2
      set u := -(p.1 + p.2 - 1) / 2
      set v := (-p.1 + p.2 + 1) / 2
      have hsub := hp.1.2
      rw [show p.1 = -u - v + 1 by omega, show p.2 = -u + v by omega] at hsub
      have hsub' : 6 * u ^ 2 - 4 * u + 6 * v ^ 2 - 4 * v + 1 = (N : ℤ) := by
        linear_combination hsub
      have hu1 : u ^ 2 ≤ 6 * u ^ 2 - 4 * u := by
        rcases le_or_gt u 0 with h | h <;> nlinarith
      have hv1 : v ^ 2 ≤ 6 * v ^ 2 - 4 * v := by
        rcases le_or_gt v 0 with h | h <;> nlinarith
      exact ⟨Finset.mem_product.mpr ⟨hInBox u (by linarith [sq_nonneg v]),
        hInBox v (by linarith [sq_nonneg u])⟩, hsub'⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, S, Prod.mk.injEq] at hp₁ hp₂ h
      rw [Int.not_even_iff_odd] at hp₁ hp₂
      obtain ⟨r₁, hr₁⟩ := hp₁.2; obtain ⟨r₂, hr₂⟩ := hp₂.2
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      simp only [Finset.mem_filter, box] at hq
      have heq : 3 * (-q.1 - q.2 + 1) ^ 2 - 2 * (-q.1 - q.2 + 1) +
          3 * (-q.1 + q.2) ^ 2 = (N : ℤ) := by linear_combination hq.2
      have hq1 : q.1 ^ 2 ≤ 6 * q.1 ^ 2 - 4 * q.1 + 1 := by
        rcases le_or_gt q.1 0 with h | h <;> nlinarith
      have hq2 : q.2 ^ 2 ≤ 6 * q.2 ^ 2 - 4 * q.2 + 1 := by
        rcases le_or_gt q.2 0 with h | h <;> nlinarith
      have hsum_sq : (-q.1 - q.2 + 1) ^ 2 ≤ 2 * (N : ℤ) := by nlinarith [sq_nonneg (-q.1 + q.2)]
      have hdiff_sq : (-q.1 + q.2) ^ 2 ≤ 2 * (N : ℤ) := by nlinarith [sq_nonneg (-q.1 - q.2 + 1)]
      refine ⟨(-q.1 - q.2 + 1, -q.1 + q.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hInBox _ hsum_sq, hInBox _ hdiff_sq⟩, heq⟩,
        fun ⟨r, hr⟩ ↦ by omega⟩, Prod.ext (by omega) (by omega)⟩
    · intro p hp
      simp only [Finset.mem_filter, S] at hp
      rw [Int.not_even_iff_odd] at hp
      obtain ⟨r, hr⟩ := hp.2
      have hpar : p.2.negOnePow = (-(p.1 + p.2 - 1) / 2 + (-p.1 + p.2 + 1) / 2).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨-(-(p.1 + p.2 - 1) / 2), by omega⟩
      rw [hpar]

end LatticeHelpers

end Papers.arxiv_2506_07704
