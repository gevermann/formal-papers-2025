module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2509_20259.Auxiliary
public import Papers.arxiv_2509_20259.Preliminary

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Congruence-Sum Reduction

This module formalizes the exact congruence-sum uniformisation identity in Section 4 of Chapman
and Mudgal (`arXiv:2509.20259`, `Paper_1.tex`, lines 382--387), reducing the sum over coprime
residues $1 \le v < u$ of $\tilde{r}_{u,v}(m)$ to a totient ratio times a coprime integer count in
$[-N / \gcd(m, u), N / \gcd(m, u)]$.

## Main declarations

* `sum_coprime_approxLineCount_eq`:
  exact reduction of $\sum_{1 \le v < u,\, (u, v) = 1} \tilde{r}_{u,v}(m)$ to
  $(\varphi(u) / \varphi(u / k)) \cdot |\{y' \in [-N / k, N / k] : (y', u / k) = 1\}|$ where
  $k = \gcd(m, u)$.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`), Section 4:
  - Exact congruence-sum reduction (`Paper_1.tex`, lines 382--387).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Exact Congruence-Sum Reduction -/

/-- Integer-multiplication equivalence `(k : ℤ) * y' ≤ (N : ℤ) ↔ y' ≤ ((N / k : ℕ) : ℤ)`. -/
private lemma mul_le_iff_le_natDiv {k N : ℕ} (hk : 0 < k) (y' : ℤ) :
    (k : ℤ) * y' ≤ (N : ℤ) ↔ y' ≤ ((N / k : ℕ) : ℤ) := by
  rw [mul_comm, ← Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < k), Int.natCast_ediv]

/-- Divisibility and reduced coprimality for solutions to $u \mid vy + m$ when $\gcd(u, v) = 1$. -/
private lemma dvd_and_coprime_of_dvd_mul_add {u v m : ℕ} (hm : 1 ≤ m)
    (hcop : u.Coprime v) {y : ℤ} (hdvd : (u : ℤ) ∣ (v : ℤ) * y + (m : ℤ)) :
    ((m.gcd u : ℕ) : ℤ) ∣ y ∧ (y / ((m.gcd u : ℕ) : ℤ)).natAbs.Coprime (u / m.gcd u) := by
  set k := m.gcd u
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left u (by omega)
  have hk_ne : (k : ℤ) ≠ 0 := by omega
  have hkm : k ∣ m := Nat.gcd_dvd_left m u
  have hku : k ∣ u := Nat.gcd_dvd_right m u
  have hk_dvd_vy : (k : ℤ) ∣ (v : ℤ) * y := by
    have h1 : (k : ℤ) ∣ (v : ℤ) * y + (m : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr hku) hdvd
    have h2 := dvd_sub h1 (Int.ofNat_dvd.mpr hkm)
    rwa [add_sub_cancel_right] at h2
  have hkv_cop : IsCoprime (k : ℤ) (v : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hcop.coprime_dvd_left hku)
  have hky : (k : ℤ) ∣ y := hkv_cop.dvd_of_dvd_mul_left hk_dvd_vy
  refine ⟨hky, ?_⟩
  set q := u / k
  set m' := m / k
  have hm'_cop : m'.Coprime q := Nat.coprime_div_gcd_div_gcd hk_pos
  rcases hky with ⟨y', rfl⟩
  rw [Int.mul_ediv_cancel_left y' hk_ne]
  have hdvd_red : (q : ℤ) ∣ (v : ℤ) * y' + (m' : ℤ) := by
    have hmul : (k : ℤ) * (q : ℤ) ∣ (k : ℤ) * ((v : ℤ) * y' + (m' : ℤ)) := by
      have hu_eq : (k : ℤ) * (q : ℤ) = (u : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hku]
      have hm_eq : (k : ℤ) * (m' : ℤ) = (m : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hkm]
      calc (k : ℤ) * (q : ℤ) = (u : ℤ) := hu_eq
        _ ∣ (v : ℤ) * ((k : ℤ) * y') + (m : ℤ) := hdvd
        _ = (k : ℤ) * ((v : ℤ) * y' + (m' : ℤ)) := by rw [← hm_eq]; ring
    exact (mul_dvd_mul_iff_left hk_ne).mp hmul
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := y'.natAbs.gcd q
  have hg_dvd_y : (g : ℤ) ∣ y' := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left y'.natAbs q)
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right y'.natAbs q
  have hg_dvd_m' : g ∣ m' := by
    have h1 : (g : ℤ) ∣ (v : ℤ) * y' + (m' : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr hg_dvd_q) hdvd_red
    have h2 := dvd_sub h1 (dvd_mul_of_dvd_right hg_dvd_y (v : ℤ))
    rw [add_sub_cancel_left] at h2
    exact Int.ofNat_dvd.mp h2
  have hg_dvd_one : g ∣ 1 := by
    rw [← hm'_cop.gcd_eq_one]
    exact Nat.dvd_gcd hg_dvd_m' hg_dvd_q
  exact hne (Nat.dvd_one.mp hg_dvd_one)

/-- Residue-class equivalence for `(u / k) ∣ v * y' + (m / k)` when `(y'.natAbs, u / k) = 1`. -/
private lemma exists_coprime_modEq_iff_dvd_mul_add {u m : ℕ} (hu : 2 ≤ u) (hm : 1 ≤ m)
    {y' : ℤ} (hy' : y'.natAbs.Coprime (u / m.gcd u)) :
    ∃ r : ℕ, r.Coprime (u / m.gcd u) ∧
      ∀ v : ℕ, ((u / m.gcd u : ℕ) : ℤ) ∣ (v : ℤ) * y' + ((m / m.gcd u : ℕ) : ℤ) ↔
        v ≡ r [MOD (u / m.gcd u)] := by
  set k := m.gcd u
  set q := u / k
  set m' := m / k
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left u (by omega)
  have hku : k ∣ u := Nat.gcd_dvd_right m u
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hku) hk_pos
  have : NeZero q := ⟨by omega⟩
  have hm'_cop : m'.Coprime q := Nat.coprime_div_gcd_div_gcd hk_pos
  have hy'_unit : IsUnit (y' : ZMod q) := by
    have habs_unit : IsUnit ((y'.natAbs : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime y'.natAbs q).mpr hy'
    rcases Int.natAbs_eq y' with hpos | hneg
    · have hcast : (y' : ZMod q) = ((y'.natAbs : ℕ) : ZMod q) := by
        conv_lhs => rw [hpos]
        exact Int.cast_natCast y'.natAbs
      rwa [hcast]
    · have hcast : (y' : ZMod q) = -((y'.natAbs : ℕ) : ZMod q) := by
        conv_lhs => rw [hneg]
        simp
      rw [hcast]
      exact habs_unit.neg
  have hm'_unit : IsUnit (m' : ZMod q) := (ZMod.isUnit_iff_coprime m' q).mpr hm'_cop
  let z0 : ZMod q := -(m' : ZMod q) * (y' : ZMod q)⁻¹
  have hy'_inv_unit : IsUnit (y' : ZMod q)⁻¹ :=
    ⟨⟨(y' : ZMod q)⁻¹, (y' : ZMod q), ZMod.inv_mul_of_unit _ hy'_unit,
      ZMod.mul_inv_of_unit _ hy'_unit⟩, rfl⟩
  have hz0_unit : IsUnit z0 := hm'_unit.neg.mul hy'_inv_unit
  refine ⟨z0.val, (ZMod.isUnit_iff_coprime z0.val q).mp ?_, fun v ↦ ?_⟩
  · rwa [ZMod.natCast_zmod_val]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    constructor
    · intro h
      have h1 : (v : ZMod q) * (y' : ZMod q) = -(m' : ZMod q) := eq_neg_of_add_eq_zero_left h
      calc (v : ZMod q) = (v : ZMod q) * ((y' : ZMod q) * (y' : ZMod q)⁻¹) := by
            rw [ZMod.mul_inv_of_unit _ hy'_unit, mul_one]
        _ = ((v : ZMod q) * (y' : ZMod q)) * (y' : ZMod q)⁻¹ := by ring
        _ = z0 := by rw [h1]
    · intro h
      rw [h]
      dsimp [z0]
      calc -(m' : ZMod q) * (y' : ZMod q)⁻¹ * (y' : ZMod q) + (m' : ZMod q)
          = -(m' : ZMod q) * ((y' : ZMod q)⁻¹ * (y' : ZMod q)) + (m' : ZMod q) := by ring
        _ = 0 := by rw [ZMod.inv_mul_of_unit _ hy'_unit, mul_one, neg_add_cancel]

/-- Exact congruence-sum reduction (`Paper_1.tex`, lines 382--387): for `2 ≤ u` and `1 ≤ m`,
`∑_{1 ≤ v < u, (u, v) = 1} \tilde{r}_{u,v}(m) =
(φ(u) / φ(u / k)) * |{y' ∈ [-N/k, N/k] : (y', u/k) = 1}|`, where `k = gcd(m, u)`. -/
theorem sum_coprime_approxLineCount_eq {N u m : ℕ} (hu : 2 ≤ u) (hm : 1 ≤ m) :
    ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v), approxLineCount N u v (m : ℤ) =
      (u.totient / (u / m.gcd u).totient) *
        ((Finset.Icc (-(N / m.gcd u : ℕ) : ℤ) (N / m.gcd u : ℕ)).filter
          (fun y' : ℤ ↦ y'.natAbs.Coprime (u / m.gcd u))).card := by
  set k := m.gcd u
  set q := u / k
  set m' := m / k
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left u (by omega)
  have hk_ne : (k : ℤ) ≠ 0 := by omega
  have hkm : k ∣ m := Nat.gcd_dvd_left m u
  have hku : k ∣ u := Nat.gcd_dvd_right m u
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hku) hk_pos
  have hq_dvd_u : q ∣ u := Nat.div_dvd_of_dvd hku
  set V := (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v)
  set I := Finset.Icc (-N : ℤ) N
  set Y' := (Finset.Icc (-(N / k : ℕ) : ℤ) (N / k : ℕ)).filter (fun y' : ℤ ↦ y'.natAbs.Coprime q)
  set P := (V ×ˢ I).filter (fun p ↦ (u : ℤ) ∣ (p.1 : ℤ) * p.2 + (m : ℤ))
  have hsum_card : ∑ v ∈ V, approxLineCount N u v (m : ℤ) = P.card := by
    simp only [approxLineCount_def, P, I]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
  have hmaps : ∀ p ∈ P, p.2 / (k : ℤ) ∈ Y' := by
    intro p hp
    simp only [P, V, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases dvd_and_coprime_of_dvd_mul_add hm hp.1.1.2 hp.2 with ⟨hky, hcop_y'⟩
    have hmul := Int.mul_ediv_cancel' hky
    simp only [Y', Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hcop_y'⟩
    · rw [neg_le, ← mul_le_iff_le_natDiv hk_pos]
      linarith [hp.1.2.1]
    · rw [← mul_le_iff_le_natDiv hk_pos]
      linarith [hp.1.2.2]
  rw [hsum_card, Finset.card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y' hy' ↦ ?_
  simp only [Y', Finset.mem_filter, Finset.mem_Icc] at hy'
  rcases exists_coprime_modEq_iff_dvd_mul_add hu hm hy'.2 with ⟨r, hr_cop, hr_iff⟩
  rw [← sum_coprime_Ico_modEq_eq_totient_div hu hq_pos hq_dvd_u hr_cop]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, P, V, I, Finset.mem_product] at hp
    rcases dvd_and_coprime_of_dvd_mul_add hm hp.1.1.1.2 hp.1.2 with ⟨hky, _⟩
    have hy_eq : p.2 = (k : ℤ) * y' := by
      rw [← hp.2]
      exact (Int.mul_ediv_cancel' hky).symm
    have hred : (q : ℤ) ∣ (p.1 : ℤ) * y' + (m' : ℤ) := by
      have h1 : (k : ℤ) * (q : ℤ) ∣ (k : ℤ) * ((p.1 : ℤ) * y' + (m' : ℤ)) := by
        have hu_eq : (k : ℤ) * (q : ℤ) = (u : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hku]
        have hm_eq : (k : ℤ) * (m' : ℤ) = (m : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hkm]
        calc (k : ℤ) * (q : ℤ) = (u : ℤ) := hu_eq
          _ ∣ (p.1 : ℤ) * p.2 + (m : ℤ) := hp.1.2
          _ = (k : ℤ) * ((p.1 : ℤ) * y' + (m' : ℤ)) := by rw [hy_eq, ← hm_eq]; ring
      exact (mul_dvd_mul_iff_left hk_ne).mp h1
    exact Finset.mem_filter.mpr ⟨hp.1.1.1.1, hp.1.1.1.2.symm, (hr_iff p.1).mp hred⟩
  · intro p₁ hp₁ p₂ hp₂ hv
    simp only [Finset.mem_filter, P, V, I, Finset.mem_product] at hp₁ hp₂
    rcases dvd_and_coprime_of_dvd_mul_add hm hp₁.1.1.1.2 hp₁.1.2 with ⟨hky₁, _⟩
    rcases dvd_and_coprime_of_dvd_mul_add hm hp₂.1.1.1.2 hp₂.1.2 with ⟨hky₂, _⟩
    have hy₁ : p₁.2 = (k : ℤ) * y' := by rw [← hp₁.2]; exact (Int.mul_ediv_cancel' hky₁).symm
    have hy₂ : p₂.2 = (k : ℤ) * y' := by rw [← hp₂.2]; exact (Int.mul_ediv_cancel' hky₂).symm
    exact Prod.ext hv (hy₁.trans hy₂.symm)
  · intro v hv
    simp only [Finset.mem_filter] at hv
    refine ⟨(v, (k : ℤ) * y'), ?_, rfl⟩
    simp only [Finset.mem_filter, P, V, I, Finset.mem_product, Finset.mem_Icc]
    have hred := (hr_iff v).mpr hv.2.2
    have hdvd : (u : ℤ) ∣ (v : ℤ) * ((k : ℤ) * y') + (m : ℤ) := by
      have hu_eq : (u : ℤ) = (k : ℤ) * (q : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hku]
      have hm_eq : (m : ℤ) = (k : ℤ) * (m' : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hkm]
      rw [hu_eq, hm_eq]
      have hmul := mul_dvd_mul_left (k : ℤ) hred
      convert hmul using 1
      ring
    have hlo : -(N : ℤ) ≤ (k : ℤ) * y' := by
      have h1 := hy'.1.1
      rw [neg_le, ← mul_le_iff_le_natDiv hk_pos] at h1
      linarith
    have hhi : (k : ℤ) * y' ≤ (N : ℤ) := (mul_le_iff_le_natDiv hk_pos y').mpr hy'.1.2
    exact ⟨⟨⟨⟨hv.1, hv.2.1.symm⟩, ⟨hlo, hhi⟩⟩, hdvd⟩, Int.mul_ediv_cancel_left y' hk_ne⟩

end Papers.arxiv_2509_20259
