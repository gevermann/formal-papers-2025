module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.GeneralIdentity

/-!
# Concluding Dual Double-Series Identity

Formalization of Section 8 from George E. Andrews and
Mohamed El Bachraoui, *On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1, lines 891--942).

## Main declarations

* Two-variable series $F(y, z)$: `Papers.arxiv_2502_01875.seriesF`,
  `Papers.arxiv_2502_01875.seriesF_def`, `Papers.arxiv_2502_01875.seriesF_eq_cor_k_two`.
* Double series $K(x, y, z)$: `Papers.arxiv_2502_01875.seriesK`,
  `Papers.arxiv_2502_01875.seriesK_def`, `Papers.arxiv_2502_01875.seriesK_eq_cor_k_three`,
  `Papers.arxiv_2502_01875.seriesK_eq_tsum_shift`.
* Dual double series $L(x, y, z)$: `Papers.arxiv_2502_01875.seriesL`,
  `Papers.arxiv_2502_01875.seriesL_def`, `Papers.arxiv_2502_01875.summable_norm_seriesL`,
  `Papers.arxiv_2502_01875.seriesL_eq_tsum_range`.
* Diagonal single series and concluding relation `\eqref{K-L}`:
  `Papers.arxiv_2502_01875.summable_norm_diagSeries`,
  `Papers.arxiv_2502_01875.seriesK_eq_seriesF_mul_sub_seriesL_add_diag`, and concrete
  non-vacuity witness `Papers.arxiv_2502_01875.seriesK_witness`.

## Source correspondence

* `main.tex`, Section 8 (`\label{sec conclusion}`, lines 891--942):
  - Line 893 (`F(y, z)`): `Papers.arxiv_2502_01875.seriesF`,
    `Papers.arxiv_2502_01875.seriesF_def`, `Papers.arxiv_2502_01875.seriesF_eq_cor_k_two`.
  - Line 894 (`K(x, y, z)`): `Papers.arxiv_2502_01875.seriesK`,
    `Papers.arxiv_2502_01875.seriesK_def`, `Papers.arxiv_2502_01875.seriesK_eq_cor_k_three`,
    `Papers.arxiv_2502_01875.seriesK_eq_tsum_shift`.
  - Lines 895--898 (`L(x, y, z)`): `Papers.arxiv_2502_01875.seriesL`,
    `Papers.arxiv_2502_01875.seriesL_def`, `Papers.arxiv_2502_01875.summable_norm_seriesL`,
    `Papers.arxiv_2502_01875.seriesL_eq_tsum_range`.
  - Lines 901--941 (`\eqref{K-L}`): `Papers.arxiv_2502_01875.summable_norm_diagSeries`,
    `Papers.arxiv_2502_01875.seriesK_eq_seriesF_mul_sub_seriesL_add_diag`,
    `Papers.arxiv_2502_01875.seriesK_witness`.

## Formalization Notes

None (standard nondegeneracy hypotheses ensuring absolute convergence and nonvanishing
denominators are stated explicitly).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Series definitions $F(y, z)$, $K(x, y, z)$, and $L(x, y, z)$ -/

section SeriesDefinitions

/-- The two-variable $q$-series $F(y, z)$ from the $k = 2$ specialization (`\label{cor k-2,3}`(a)):
$F(y, z) = \sum_{n \ge 0} \frac{q^n (z, z^{-1}; q)_n}{(q y, q / y; q)_n}$. -/
@[expose] noncomputable def seriesF (y z q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
    (qPochhammer (q * y) q n * qPochhammer (q / y) q n)

/-- Explicit defining formula for `Papers.arxiv_2502_01875.seriesF`. -/
theorem seriesF_def (y z q : ℂ) :
    seriesF y z q =
      ∑' n : ℕ, q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
        (qPochhammer (q * y) q n * qPochhammer (q / y) q n) :=
  rfl

/-- The double $q$-series $K(x, y, z)$ from the $k = 3$ specialization (`\label{cor k-2,3}`(b)):
$K(x, y, z) = \sum_{m, n \ge 0} \frac{q^{2m + n} (y, y^{-1}; q)_m (z, z^{-1}; q)_{m+n}}
{(q x, q / x; q)_m (q y, q / y; q)_{m+n}}$. -/
@[expose] noncomputable def seriesK (x y z q : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    q ^ (2 * p.1 + p.2) *
      (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
        (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
      (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
        (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))

/-- Explicit defining formula for `Papers.arxiv_2502_01875.seriesK`. -/
theorem seriesK_def (x y z q : ℂ) :
    seriesK x y z q =
      ∑' p : ℕ × ℕ,
        q ^ (2 * p.1 + p.2) *
          (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
            (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
          (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
            (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2))) :=
  rfl

/-- The dual double $q$-series $L(x, y, z)$:
$L(x, y, z) = \sum_{n, m \ge 0} \frac{q^{2n + m} (z, z^{-1}; q)_n (y, y^{-1}; q)_{n+m}}
{(q y, q / y; q)_n (q x, q / x; q)_{n+m}}$. -/
@[expose] noncomputable def seriesL (x y z q : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    q ^ (2 * p.1 + p.2) *
      (qPochhammer z q p.1 * qPochhammer z⁻¹ q p.1 *
        (qPochhammer y q (p.1 + p.2) * qPochhammer y⁻¹ q (p.1 + p.2))) /
      (qPochhammer (q * y) q p.1 * qPochhammer (q / y) q p.1 *
        (qPochhammer (q * x) q (p.1 + p.2) * qPochhammer (q / x) q (p.1 + p.2)))

/-- Explicit defining formula for `Papers.arxiv_2502_01875.seriesL`. -/
theorem seriesL_def (x y z q : ℂ) :
    seriesL x y z q =
      ∑' p : ℕ × ℕ,
        q ^ (2 * p.1 + p.2) *
          (qPochhammer z q p.1 * qPochhammer z⁻¹ q p.1 *
            (qPochhammer y q (p.1 + p.2) * qPochhammer y⁻¹ q (p.1 + p.2))) /
          (qPochhammer (q * y) q p.1 * qPochhammer (q / y) q p.1 *
            (qPochhammer (q * x) q (p.1 + p.2) * qPochhammer (q / x) q (p.1 + p.2))) :=
  rfl

end SeriesDefinitions

/-! ### Private series-splitting helpers on `ℕ × ℕ` -/

section SplittingHelpers

private noncomputable def termF (y z q : ℂ) (n : ℕ) : ℂ :=
  q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
    (qPochhammer (q * y) q n * qPochhammer (q / y) q n)

private lemma termF_mul_termF_shiftLeft (x y z q : ℂ) (m k : ℕ) :
    termF x y q m * termF y z q (m + k) =
      q ^ (2 * m + k) *
        (qPochhammer y q m * qPochhammer y⁻¹ q m *
          (qPochhammer z q (m + k) * qPochhammer z⁻¹ q (m + k))) /
        (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
          (qPochhammer (q * y) q (m + k) * qPochhammer (q / y) q (m + k))) := by
  simp only [termF, div_mul_div_comm]
  congr 1
  rw [show 2 * m + k = m + (m + k) by omega, pow_add]; ring

private lemma termF_mul_termF_shiftRight (x y z q : ℂ) (n k : ℕ) :
    termF y z q n * termF x y q (n + k) =
      q ^ (2 * n + k) *
        (qPochhammer z q n * qPochhammer z⁻¹ q n *
          (qPochhammer y q (n + k) * qPochhammer y⁻¹ q (n + k))) /
        (qPochhammer (q * y) q n * qPochhammer (q / y) q n *
          (qPochhammer (q * x) q (n + k) * qPochhammer (q / x) q (n + k))) := by
  simp only [termF, div_mul_div_comm]
  congr 1
  rw [show 2 * n + k = n + (n + k) by omega, pow_add]; ring

private lemma termF_mul_termF_diag (x y z q : ℂ) (m : ℕ) :
    termF x y q m * termF y z q m =
      q ^ (2 * m) *
        (qPochhammer y q m * qPochhammer y⁻¹ q m *
          (qPochhammer z q m * qPochhammer z⁻¹ q m)) /
        (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
          (qPochhammer (q * y) q m * qPochhammer (q / y) q m)) := by
  simpa using termF_mul_termF_shiftLeft x y z q m 0

private lemma shiftLeft_injective : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

private lemma shiftRight_injective : Function.Injective fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2 (by omega)

private lemma diag_injective : Function.Injective fun m : ℕ ↦ (m, m) :=
  fun _ _ h ↦ (Prod.mk.injEq _ _ _ _ |>.mp h).1

private lemma summable_norm_prod {f g : ℕ → ℂ}
    (hf : Summable fun m : ℕ ↦ ‖f m‖) (hg : Summable fun n : ℕ ↦ ‖g n‖) :
    Summable fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖ :=
  (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
    fun p ↦ (norm_mul (f p.1) (g p.2)).symm

private lemma summable_ite_prod {P : ℕ × ℕ → Prop} [DecidablePred P] {f g : ℕ → ℂ}
    (hP : Summable fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖) :
    Summable fun p : ℕ × ℕ ↦ if P p then f p.1 * g p.2 else 0 :=
  Summable.of_norm_bounded hP fun p ↦ by
    split_ifs
    · exact le_rfl
    · exact norm_zero.trans_le (norm_nonneg _)

private lemma tsum_shiftRight_eq_tsum_range {f g : ℕ → ℂ}
    (hf : Summable fun m : ℕ ↦ ‖f m‖) (hg : Summable fun n : ℕ ↦ ‖g n‖) :
    (∑' p : ℕ × ℕ, g p.1 * f (p.1 + p.2)) =
      ∑' m : ℕ, f m * ∑ n ∈ Finset.range (m + 1), g n := by
  have hP := summable_norm_prod hf hg
  let PL : ℕ × ℕ → ℂ := fun p ↦ if p.2 ≤ p.1 then f p.1 * g p.2 else 0
  have hPL : Summable PL := summable_ite_prod (P := fun p : ℕ × ℕ ↦ p.2 ≤ p.1) hP
  have hsupp : ∀ q : ℕ × ℕ, q ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1)) → PL q = 0 := by
    rintro ⟨m, n⟩ hq
    dsimp only [PL]; split_ifs with h
    · exfalso; exact hq ⟨(n, m - n), Prod.ext (Nat.add_sub_of_le h) rfl⟩
    · rfl
  have hbij : (∑' p : ℕ × ℕ, g p.1 * f (p.1 + p.2)) = ∑' q : ℕ × ℕ, PL q := by
    rw [← shiftRight_injective.tsum_eq (fun q hq ↦ by_contra fun h ↦ hq (hsupp q h))]
    refine tsum_congr fun p ↦ ?_
    dsimp only [PL]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right p.1 p.2)).elim, mul_comm]
  rw [hbij, hPL.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp only [PL]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).elim]
  · intro n hn
    dsimp only [PL]
    rw [ite_eq_right_iff.mpr fun h ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim]

private lemma tsum_shiftLeft_eq_mul_sub_shiftRight_add_diag {f g : ℕ → ℂ}
    (hf : Summable fun m : ℕ ↦ ‖f m‖) (hg : Summable fun n : ℕ ↦ ‖g n‖) :
    (∑' p : ℕ × ℕ, f p.1 * g (p.1 + p.2)) =
      (∑' m : ℕ, f m) * (∑' n : ℕ, g n) -
        (∑' p : ℕ × ℕ, g p.1 * f (p.1 + p.2)) + ∑' m : ℕ, f m * g m := by
  have hP_norm := summable_norm_prod hf hg
  have hP : Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 := hP_norm.of_norm
  let PK : ℕ × ℕ → ℂ := fun p ↦ if p.1 ≤ p.2 then f p.1 * g p.2 else 0
  let PL : ℕ × ℕ → ℂ := fun p ↦ if p.2 ≤ p.1 then f p.1 * g p.2 else 0
  let PD : ℕ × ℕ → ℂ := fun p ↦ if p.1 = p.2 then f p.1 * g p.2 else 0
  have hPK : Summable PK := summable_ite_prod (P := fun p : ℕ × ℕ ↦ p.1 ≤ p.2) hP_norm
  have hPL : Summable PL := summable_ite_prod (P := fun p : ℕ × ℕ ↦ p.2 ≤ p.1) hP_norm
  have hPD : Summable PD := summable_ite_prod (P := fun p : ℕ × ℕ ↦ p.1 = p.2) hP_norm
  have hK : (∑' p : ℕ × ℕ, f p.1 * g (p.1 + p.2)) = ∑' q : ℕ × ℕ, PK q := by
    have hsupp : ∀ q : ℕ × ℕ, q ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2)) → PK q = 0 := by
      rintro ⟨m, n⟩ hq; dsimp only [PK]; split_ifs with h
      · exfalso; exact hq ⟨(m, n - m), Prod.ext rfl (Nat.add_sub_of_le h)⟩
      · rfl
    rw [← shiftLeft_injective.tsum_eq (fun q hq ↦ by_contra fun h ↦ hq (hsupp q h))]
    refine tsum_congr fun p ↦ ?_
    dsimp only [PK]; rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right p.1 p.2)).elim]
  have hL : (∑' p : ℕ × ℕ, g p.1 * f (p.1 + p.2)) = ∑' q : ℕ × ℕ, PL q := by
    have hsupp : ∀ q : ℕ × ℕ, q ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1)) → PL q = 0 := by
      rintro ⟨m, n⟩ hq; dsimp only [PL]; split_ifs with h
      · exfalso; exact hq ⟨(n, m - n), Prod.ext (Nat.add_sub_of_le h) rfl⟩
      · rfl
    rw [← shiftRight_injective.tsum_eq (fun q hq ↦ by_contra fun h ↦ hq (hsupp q h))]
    refine tsum_congr fun p ↦ ?_
    dsimp only [PL]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_right p.1 p.2)).elim, mul_comm]
  have hD : (∑' m : ℕ, f m * g m) = ∑' q : ℕ × ℕ, PD q := by
    have hsupp : ∀ q : ℕ × ℕ, q ∉ Set.range (fun m : ℕ ↦ (m, m)) → PD q = 0 := by
      rintro ⟨m, n⟩ hq; dsimp only [PD]; split_ifs with h
      · exfalso; exact hq ⟨m, Prod.ext rfl h⟩
      · rfl
    rw [← diag_injective.tsum_eq (fun q hq ↦ by_contra fun h ↦ hq (hsupp q h))]
    refine tsum_congr fun m ↦ ?_
    dsimp only [PD]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hsplit : (fun p : ℕ × ℕ ↦ f p.1 * g p.2) = fun p ↦ PK p + PL p - PD p := by
    ext ⟨m, n⟩; dsimp only [PK, PL, PD]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp only [hlt.le, hlt.not_ge, hlt.ne, ite_true, ite_false]; ring
    · simp only [le_refl, ite_true]; ring
    · simp only [hgt.le, hgt.not_ge, hgt.ne', ite_true, ite_false]; ring
  have hprod : (∑' p : ℕ × ℕ, f p.1 * g p.2) = (∑' m : ℕ, f m) * (∑' n : ℕ, g n) := by
    rw [hP.tsum_prod]
    simp_rw [tsum_mul_left]
    exact tsum_mul_right
  have hsum : (∑' p : ℕ × ℕ, f p.1 * g p.2) =
      (∑' p : ℕ × ℕ, PK p) + (∑' p : ℕ × ℕ, PL p) - ∑' p : ℕ × ℕ, PD p := by
    rw [hsplit, (hPK.add hPL).tsum_sub hPD, hPK.tsum_add hPL]
  rw [hK, hL, hD]
  linear_combination hprod - hsum

end SplittingHelpers

/-! ### Absolute summability, series connections, and `\eqref{K-L}` -/

section ConcludingIdentities

/-- Connection between `Papers.arxiv_2502_01875.seriesF` and the $k = 2$ specialization
(`Papers.arxiv_2502_01875.tsum_cor_k_two`), allowing $y = \pm 1$ and $z = \pm 1$. -/
theorem seriesF_eq_cor_k_two {y z q : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) (hy1 : qPochhammerInf (q * y) q ≠ 0)
    (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    seriesF y z q =
      qC z y *
        ((1 - y) * (1 - y⁻¹) -
          qPochhammerInf z q * qPochhammerInf z⁻¹ q /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) := by
  rw [seriesF_def]
  exact tsum_cor_k_two hq hy hz hyz hy1 hy2

/-- Connection between `Papers.arxiv_2502_01875.seriesK` and the $k = 3$ specialization
(`Papers.arxiv_2502_01875.tsum_cor_k_three`), allowing $x, y, z = \pm 1$. -/
theorem seriesK_eq_cor_k_three {x y z q : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxy : x + x⁻¹ ≠ y + y⁻¹) (hxz : x + x⁻¹ ≠ z + z⁻¹)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) (hx1 : qPochhammerInf (q * x) q ≠ 0)
    (hx2 : qPochhammerInf (q / x) q ≠ 0) (hy1 : qPochhammerInf (q * y) q ≠ 0)
    (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    seriesK x y z q =
      qD x y * qC z y * qC z x -
        qD x z * qC z y * qC y x *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
        qD y z * qC z y * (qC y x - qC z x) *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * x) q * qPochhammerInf (q / x) q)) := by
  rw [seriesK_def]
  exact tsum_cor_k_three hq hx hy hz hxy hxz hyz hx1 hx2 hy1 hy2

/-- Absolute summability of the dual double series `Papers.arxiv_2502_01875.seriesL` on
`ℕ × ℕ` for $\lVert q \rVert < 1$, $(q x, q / x; q)_\infty \ne 0$, and
$(q y, q / y; q)_\infty \ne 0$. -/
theorem summable_norm_seriesL {x y z q : ℂ} (hq : ‖q‖ < 1)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (2 * p.1 + p.2) *
        (qPochhammer z q p.1 * qPochhammer z⁻¹ q p.1 *
          (qPochhammer y q (p.1 + p.2) * qPochhammer y⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * y) q p.1 * qPochhammer (q / y) q p.1 *
          (qPochhammer (q * x) q (p.1 + p.2) * qPochhammer (q / x) q (p.1 + p.2)))‖ := by
  have hf : Summable fun m : ℕ ↦ ‖termF x y q m‖ := summable_norm_cor_k_two hq hx1 hx2
  have hg : Summable fun n : ℕ ↦ ‖termF y z q n‖ := summable_norm_cor_k_two hq hy1 hy2
  refine ((summable_norm_prod hf hg).comp_injective shiftRight_injective).congr fun p ↦ ?_
  rw [Function.comp_apply, mul_comm (termF x y q (p.1 + p.2)), termF_mul_termF_shiftRight]

/-- Absolute summability of the diagonal single series in `\eqref{K-L}` for $\lVert q \rVert < 1$,
$(q x, q / x; q)_\infty \ne 0$, and $(q y, q / y; q)_\infty \ne 0$. -/
theorem summable_norm_diagSeries {x y z q : ℂ} (hq : ‖q‖ < 1)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    Summable fun m : ℕ ↦
      ‖q ^ (2 * m) *
        (qPochhammer y q m * qPochhammer y⁻¹ q m *
          (qPochhammer z q m * qPochhammer z⁻¹ q m)) /
        (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
          (qPochhammer (q * y) q m * qPochhammer (q / y) q m))‖ := by
  have hf : Summable fun m : ℕ ↦ ‖termF x y q m‖ := summable_norm_cor_k_two hq hx1 hx2
  have hg : Summable fun n : ℕ ↦ ‖termF y z q n‖ := summable_norm_cor_k_two hq hy1 hy2
  refine ((summable_norm_prod hf hg).comp_injective diag_injective).congr fun m ↦ ?_
  rw [Function.comp_apply, termF_mul_termF_diag]

/-- Shifted iterated-sum form of `Papers.arxiv_2502_01875.seriesK`:
$K(x, y, z) = \sum_{m \ge 0} \frac{q^m (y, y^{-1}; q)_m}{(q x, q / x; q)_m}
\sum_{k \ge 0} \frac{q^{m + k} (z, z^{-1}; q)_{m + k}}{(q y, q / y; q)_{m + k}}$. -/
theorem seriesK_eq_tsum_shift {x y z q : ℂ} (hq : ‖q‖ < 1)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    seriesK x y z q =
      ∑' m : ℕ,
        (q ^ m * (qPochhammer y q m * qPochhammer y⁻¹ q m) /
          (qPochhammer (q * x) q m * qPochhammer (q / x) q m)) *
          ∑' k : ℕ,
            q ^ (m + k) * (qPochhammer z q (m + k) * qPochhammer z⁻¹ q (m + k)) /
              (qPochhammer (q * y) q (m + k) * qPochhammer (q / y) q (m + k)) := by
  have hs : Summable fun p : ℕ × ℕ ↦ termF x y q p.1 * termF y z q (p.1 + p.2) :=
    (summable_norm_cor_k_three hq hx1 hx2 hy1 hy2).of_norm.congr fun p ↦
      (termF_mul_termF_shiftLeft x y z q p.1 p.2).symm
  rw [seriesK_def, show (fun p : ℕ × ℕ ↦
      q ^ (2 * p.1 + p.2) *
        (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
          (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
          (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))) =
      fun p : ℕ × ℕ ↦ termF x y q p.1 * termF y z q (p.1 + p.2) by
    ext p; exact (termF_mul_termF_shiftLeft x y z q p.1 p.2).symm, hs.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  rw [← tsum_mul_left]; rfl

/-- Triangular partial-sum representation of `Papers.arxiv_2502_01875.seriesL`:
$L(x, y, z) = \sum_{m \ge 0} \frac{q^m (y, y^{-1}; q)_m}{(q x, q / x; q)_m}
\sum_{n = 0}^m \frac{q^n (z, z^{-1}; q)_n}{(q y, q / y; q)_n}$. -/
theorem seriesL_eq_tsum_range {x y z q : ℂ} (hq : ‖q‖ < 1)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    seriesL x y z q =
      ∑' m : ℕ,
        (q ^ m * (qPochhammer y q m * qPochhammer y⁻¹ q m) /
          (qPochhammer (q * x) q m * qPochhammer (q / x) q m)) *
          ∑ n ∈ Finset.range (m + 1),
            q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
              (qPochhammer (q * y) q n * qPochhammer (q / y) q n) := by
  have hf : Summable fun m : ℕ ↦ ‖termF x y q m‖ := summable_norm_cor_k_two hq hx1 hx2
  have hg : Summable fun n : ℕ ↦ ‖termF y z q n‖ := summable_norm_cor_k_two hq hy1 hy2
  rw [seriesL_def]
  trans ∑' p : ℕ × ℕ, termF y z q p.1 * termF x y q (p.1 + p.2)
  · exact tsum_congr fun p ↦ (termF_mul_termF_shiftRight x y z q p.1 p.2).symm
  rw [tsum_shiftRight_eq_tsum_range hf hg]
  exact tsum_congr fun m ↦ by simp only [termF]

/-- Concluding identity (`\eqref{K-L}`) relating $K(x, y, z)$, $F(x, y) F(y, z)$, the dual double
series $L(x, y, z)$, and the diagonal single series for $\lVert q \rVert < 1$,
$(q x, q / x; q)_\infty \ne 0$, and $(q y, q / y; q)_\infty \ne 0$. -/
theorem seriesK_eq_seriesF_mul_sub_seriesL_add_diag {x y z q : ℂ} (hq : ‖q‖ < 1)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    seriesK x y z q =
      seriesF x y q * seriesF y z q - seriesL x y z q +
        ∑' m : ℕ,
          q ^ (2 * m) *
            (qPochhammer y q m * qPochhammer y⁻¹ q m *
              (qPochhammer z q m * qPochhammer z⁻¹ q m)) /
            (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
              (qPochhammer (q * y) q m * qPochhammer (q / y) q m)) := by
  have hf : Summable fun m : ℕ ↦ ‖termF x y q m‖ := summable_norm_cor_k_two hq hx1 hx2
  have hg : Summable fun n : ℕ ↦ ‖termF y z q n‖ := summable_norm_cor_k_two hq hy1 hy2
  have hmain := tsum_shiftLeft_eq_mul_sub_shiftRight_add_diag hf hg
  rw [seriesK_def, seriesF_def, seriesF_def, seriesL_def]
  have hK : (∑' p : ℕ × ℕ,
      q ^ (2 * p.1 + p.2) *
        (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
          (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
          (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))) =
      ∑' p : ℕ × ℕ, termF x y q p.1 * termF y z q (p.1 + p.2) :=
    tsum_congr fun p ↦ (termF_mul_termF_shiftLeft x y z q p.1 p.2).symm
  have hL : (∑' p : ℕ × ℕ,
      q ^ (2 * p.1 + p.2) *
        (qPochhammer z q p.1 * qPochhammer z⁻¹ q p.1 *
          (qPochhammer y q (p.1 + p.2) * qPochhammer y⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * y) q p.1 * qPochhammer (q / y) q p.1 *
          (qPochhammer (q * x) q (p.1 + p.2) * qPochhammer (q / x) q (p.1 + p.2)))) =
      ∑' p : ℕ × ℕ, termF y z q p.1 * termF x y q (p.1 + p.2) :=
    tsum_congr fun p ↦ (termF_mul_termF_shiftRight x y z q p.1 p.2).symm
  have hD : (∑' m : ℕ,
      q ^ (2 * m) *
        (qPochhammer y q m * qPochhammer y⁻¹ q m *
          (qPochhammer z q m * qPochhammer z⁻¹ q m)) /
        (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
          (qPochhammer (q * y) q m * qPochhammer (q / y) q m))) =
      ∑' m : ℕ, termF x y q m * termF y z q m :=
    tsum_congr fun m ↦ (termF_mul_termF_diag x y z q m).symm
  rw [hK, hL, hD]
  exact hmain

/-- Concrete joint non-vacuity witness for `Papers.arxiv_2502_01875.seriesK_eq_cor_k_three`
and `Papers.arxiv_2502_01875.seriesK_eq_seriesF_mul_sub_seriesL_add_diag` at
$(x, y, z, q) = (2 / 3, 3 / 4, 4 / 5, 1 / 2)$. -/
theorem seriesK_witness :
    let x : ℂ := 2 / 3
    let y : ℂ := 3 / 4
    let z : ℂ := 4 / 5
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      x + x⁻¹ ≠ y + y⁻¹ ∧ x + x⁻¹ ≠ z + z⁻¹ ∧ y + y⁻¹ ≠ z + z⁻¹ ∧
      qPochhammerInf (q * x) q ≠ 0 ∧ qPochhammerInf (q / x) q ≠ 0 ∧
      qPochhammerInf (q * y) q ≠ 0 ∧ qPochhammerInf (q / y) q ≠ 0) ∧
    seriesK x y z q =
      seriesF x y q * seriesF y z q - seriesL x y z q +
        ∑' m : ℕ,
          q ^ (2 * m) *
            (qPochhammer y q m * qPochhammer y⁻¹ q m *
              (qPochhammer z q m * qPochhammer z⁻¹ q m)) /
            (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
              (qPochhammer (q * y) q m * qPochhammer (q / y) q m)) ∧
    seriesK x y z q =
      qD x y * qC z y * qC z x -
        qD x z * qC z y * qC y x *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
        qD y z * qC z y * (qC y x - qC z x) *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * x) q * qPochhammerInf (q / x) q)) := by
  intro x y z q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hx : x ≠ 0 := by norm_num [x]
  have hy : y ≠ 0 := by norm_num [y]
  have hz : z ≠ 0 := by norm_num [z]
  have hxy : x + x⁻¹ ≠ y + y⁻¹ := by norm_num [x, y]
  have hxz : x + x⁻¹ ≠ z + z⁻¹ := by norm_num [x, z]
  have hyz : y + y⁻¹ ≠ z + z⁻¹ := by norm_num [y, z]
  have hx1 : qPochhammerInf (q * x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q, x])
  have hx2 : qPochhammerInf (q / x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q, x])
  have hy1 : qPochhammerInf (q * y) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q, y])
  have hy2 : qPochhammerInf (q / y) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q, y])
  exact ⟨⟨hq, hx, hy, hz, hxy, hxz, hyz, hx1, hx2, hy1, hy2⟩,
    seriesK_eq_seriesF_mul_sub_seriesL_add_diag hq hx1 hx2 hy1 hy2,
    seriesK_eq_cor_k_three hq hx hy hz hxy hxz hyz hx1 hx2 hy1 hy2⟩

end ConcludingIdentities

end Papers.arxiv_2502_01875
