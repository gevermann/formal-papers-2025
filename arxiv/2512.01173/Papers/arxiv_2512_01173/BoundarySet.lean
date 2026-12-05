module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, Kaito Sato, "Spectrally additive
   maps on the positive cones of the Wiener algebra", arXiv:2512.01173,
   https://arxiv.org/abs/2512.01173, DOI: https://doi.org/10.1007/s00013-026-02224-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Scaled Circles and Boundary Sum Sets on the Unit Circle

This module formalizes scaled circles $r\mathbb{T} \subseteq \mathbb{C}$ and the boundary sum set
$M_{m,n} = \{z^m + z^n \mid z \in \mathbb{T}\} \cap 2\mathbb{T}$ on Mathlib's unit circle `Circle`,
together with its root-of-unity characterization, explicit enumeration, and exact cardinality
formula under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_01173.scaledCircle`, `Papers.arxiv_2512_01173.scaledCircle_def`,
  `Papers.arxiv_2512_01173.mem_scaledCircle_iff`,
  `Papers.arxiv_2512_01173.mem_scaledCircle_iff_norm_eq`,
  `Papers.arxiv_2512_01173.infinite_scaledCircle`: the scaled circle $r\mathbb{T} \subseteq
  \mathbb{C}$, its norm characterization for $r \ge 0$, and its infinitude for $r \ne 0$.
- `Papers.arxiv_2512_01173.boundarySumSet`, `Papers.arxiv_2512_01173.boundarySumSet_def`,
  `Papers.arxiv_2512_01173.mem_boundarySumSet_iff`,
  `Papers.arxiv_2512_01173.boundarySumSet_comm`,
  `Papers.arxiv_2512_01173.boundarySumSet_self_zero`,
  `Papers.arxiv_2512_01173.boundarySumSet_self_of_ne_zero`: the boundary sum set $M_{m,n}$ and
  its diagonal specializations.
- `Papers.arxiv_2512_01173.zpow_add_zpow_mem_scaledCircle_two_iff`,
  `Papers.arxiv_2512_01173.zpow_add_zpow_mem_boundarySumSet_iff`,
  `Papers.arxiv_2512_01173.boundarySumSet_eq_exp_image`,
  `Papers.arxiv_2512_01173.finite_boundarySumSet`,
  `Papers.arxiv_2512_01173.ncard_boundarySumSet`,
  `Papers.arxiv_2512_01173.ncard_boundarySumSet_cast_real`: root-of-unity characterization,
  explicit root enumeration, finiteness, and exact cardinality
  $\#(M_{m,n}) = |m - n| / \mathrm{gcd}(m, n)$ for $m \ne n$.
- `Papers.arxiv_2512_01173.eq_of_boundarySumSet_eq_scaledCircle_two`,
  `Papers.arxiv_2512_01173.eq_zero_of_zpow_add_zpow_range_eq_singleton_two`: exponent equality
  from $M_{m,n} = 2\mathbb{T}$ and vanishing exponents from
  $\mathrm{range}(z^m + z^n) = \{2\}$.

## Source correspondence

- `arXiv:2512.01173` (`1201.tex`), line 93 (definition of
  $r\mathbb{T}$ and $M_{m,n}$): `scaledCircle`, `boundarySumSet`.
- `arXiv:2512.01173` (`1201.tex`), lines 94–113:
  `zpow_add_zpow_mem_scaledCircle_two_iff`, `zpow_add_zpow_mem_boundarySumSet_iff`,
  `boundarySumSet_eq_exp_image`, `finite_boundarySumSet`, `ncard_boundarySumSet`,
  `ncard_boundarySumSet_cast_real`.
- `arXiv:2512.01173` (`1201.tex`), line 141 (`\label{B1}`
  injectivity reduction): `eq_of_boundarySumSet_eq_scaledCircle_two`,
  `eq_zero_of_zpow_add_zpow_range_eq_singleton_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01173

open Circle Filter Set
open scoped ComplexConjugate Topology

/-! ### Scaled circles and boundary sum sets -/

/-- For a real scalar `r`, the scaled circle `r 𝕋 ⊆ ℂ` consisting of all products `(r : ℂ) * z`
with `z : Circle`. -/
def scaledCircle (r : ℝ) : Set ℂ :=
  {w : ℂ | ∃ z : Circle, w = (r : ℂ) * (z : ℂ)}

/-- Definitional expansion of `scaledCircle`. -/
theorem scaledCircle_def (r : ℝ) :
    scaledCircle r = {w : ℂ | ∃ z : Circle, w = (r : ℂ) * (z : ℂ)} := by
  rfl

@[simp, grind =]
theorem mem_scaledCircle_iff {r : ℝ} {w : ℂ} :
    w ∈ scaledCircle r ↔ ∃ z : Circle, w = (r : ℂ) * (z : ℂ) := by
  rfl

/-- At `r = 0`, the scaled circle reduces to `{0}`. -/
@[simp]
theorem scaledCircle_zero : scaledCircle 0 = {0} := by
  ext w
  simp

/-- For `0 ≤ r`, a complex number belongs to `scaledCircle r` if and only if its norm equals `r`. -/
theorem mem_scaledCircle_iff_norm_eq {r : ℝ} (hr : 0 ≤ r) {w : ℂ} :
    w ∈ scaledCircle r ↔ ‖w‖ = r := by
  rw [mem_scaledCircle_iff]
  constructor
  · rintro ⟨z, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_coe, mul_one]
  · intro hw
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine ⟨1, ?_⟩
      rw [norm_eq_zero.mp hw, Complex.ofReal_zero, zero_mul]
    · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hu : w / (r : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, hw, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
      exact ⟨⟨w / (r : ℂ), hu⟩, (mul_div_cancel₀ w hr_ne).symm⟩

/-- For `r ≠ 0`, the scaled circle `scaledCircle r` is infinite. -/
theorem infinite_scaledCircle {r : ℝ} (hr : r ≠ 0) : (scaledCircle r).Infinite := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hinj : InjOn (fun t : ℝ ↦ (r : ℂ) * (Circle.exp t : ℂ)) (Ico 0 (2 * Real.pi)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    exact exp_injOn_Ico (by linarith) ht₁ ht₂ (coe_injective (mul_left_cancel₀ hr_ne heq))
  refine ((Ico_infinite (by positivity : (0 : ℝ) < 2 * Real.pi)).image hinj).mono ?_
  rintro _ ⟨t, -, rfl⟩
  exact ⟨Circle.exp t, rfl⟩

/-- For integers `m` and `n`, the boundary sum set
`M_{m,n} = {z^m + z^n | z ∈ 𝕋} ∩ 2𝕋 ⊆ ℂ`. -/
def boundarySumSet (m n : ℤ) : Set ℂ :=
  {w : ℂ | ∃ z : Circle, w = (z : ℂ) ^ m + (z : ℂ) ^ n} ∩ scaledCircle 2

/-- Definitional expansion of `boundarySumSet`. -/
theorem boundarySumSet_def (m n : ℤ) :
    boundarySumSet m n =
      {w : ℂ | ∃ z : Circle, w = (z : ℂ) ^ m + (z : ℂ) ^ n} ∩ scaledCircle 2 := by
  rfl

@[simp, grind =]
theorem mem_boundarySumSet_iff {m n : ℤ} {w : ℂ} :
    w ∈ boundarySumSet m n ↔
      (∃ z : Circle, w = (z : ℂ) ^ m + (z : ℂ) ^ n) ∧ ∃ u : Circle, w = 2 * (u : ℂ) := by
  simp [boundarySumSet]

/-- Symmetry of `boundarySumSet` in its two integer exponents. -/
theorem boundarySumSet_comm (m n : ℤ) : boundarySumSet m n = boundarySumSet n m := by
  ext w
  simp only [boundarySumSet_def, mem_inter_iff, mem_ofPred_eq]
  refine and_congr_left' (exists_congr fun z ↦ ?_)
  rw [add_comm]

private lemma zpow_eq_zpow_of_zpow_sub_eq_one {m n : ℤ} {z : Circle} (hz : z ^ (m - n) = 1) :
    (z : ℂ) ^ m = (z : ℂ) ^ n := by
  rw [← coe_zpow, ← coe_zpow]
  congr 1
  calc
    z ^ m = z ^ (m - n) * z ^ n := by rw [← zpow_add, sub_add_cancel]
    _ = 1 * z ^ n := by rw [hz]
    _ = z ^ n := one_mul _

private lemma zpow_add_zpow_eq_two_mul_of_zpow_sub_eq_one {m n : ℤ} {z : Circle}
    (hz : z ^ (m - n) = 1) :
    (z : ℂ) ^ m + (z : ℂ) ^ n = 2 * (z : ℂ) ^ m := by
  rw [← zpow_eq_zpow_of_zpow_sub_eq_one hz, two_mul]

/-- For `z : Circle` and `m, n : ℤ`, the sum `(z : ℂ) ^ m + (z : ℂ) ^ n` lies on `scaledCircle 2`
if and only if `z ^ (m - n) = 1`. -/
theorem zpow_add_zpow_mem_scaledCircle_two_iff {m n : ℤ} {z : Circle} :
    (z : ℂ) ^ m + (z : ℂ) ^ n ∈ scaledCircle 2 ↔ z ^ (m - n) = 1 := by
  rw [mem_scaledCircle_iff_norm_eq (by positivity)]
  constructor
  · intro hnorm
    let u : Circle := z ^ (m - n)
    have hfac : (z : ℂ) ^ m + (z : ℂ) ^ n = ((u : ℂ) + 1) * (z : ℂ) ^ n := by
      have hu : (u : ℂ) * (z : ℂ) ^ n = (z : ℂ) ^ m := by
        rw [← coe_zpow, ← coe_zpow, ← coe_mul, ← zpow_add, sub_add_cancel]
      rw [add_mul, one_mul, hu]
    have hu_norm : ‖(u : ℂ) + 1‖ = 2 := by
      rw [hfac, norm_mul, ← coe_zpow, norm_coe, mul_one] at hnorm
      exact hnorm
    have hsq_u : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
      simpa [Complex.normSq_apply] using normSq_coe u
    have hsq_add : ((u : ℂ).re + 1) * ((u : ℂ).re + 1) + (u : ℂ).im * (u : ℂ).im = 4 := by
      have hnsq : Complex.normSq ((u : ℂ) + 1) = 4 := by
        rw [Complex.normSq_eq_norm_sq, hu_norm]
        norm_num
      simpa [Complex.normSq_apply] using hnsq
    have hre : (u : ℂ).re = 1 := by linarith
    have him : (u : ℂ).im = 0 := by nlinarith
    exact Subtype.ext (Complex.ext hre him)
  · intro hz
    rw [zpow_add_zpow_eq_two_mul_of_zpow_sub_eq_one hz, norm_mul, ← coe_zpow, norm_coe, mul_one]
    norm_num

/-- For `z : Circle` and `m, n : ℤ`, the sum `(z : ℂ) ^ m + (z : ℂ) ^ n` belongs to
`boundarySumSet m n` if and only if `z ^ (m - n) = 1`. -/
theorem zpow_add_zpow_mem_boundarySumSet_iff {m n : ℤ} {z : Circle} :
    (z : ℂ) ^ m + (z : ℂ) ^ n ∈ boundarySumSet m n ↔ z ^ (m - n) = 1 := by
  rw [boundarySumSet_def, mem_inter_iff, zpow_add_zpow_mem_scaledCircle_two_iff]
  exact and_iff_right ⟨z, rfl⟩

/-- At `(0, 0)`, the boundary sum set reduces to `{2}`. -/
@[simp]
theorem boundarySumSet_self_zero : boundarySumSet 0 0 = {2} := by
  ext w
  rw [mem_boundarySumSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, -⟩
    norm_num
  · rintro rfl
    exact ⟨⟨1, by norm_num⟩, ⟨1, by simp⟩⟩

/-- For a nonzero integer `m`, the diagonal boundary sum set `boundarySumSet m m` coincides with
`scaledCircle 2`. -/
theorem boundarySumSet_self_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    boundarySumSet m m = scaledCircle 2 := by
  refine Subset.antisymm inter_subset_right ?_
  intro w hw
  rcases mem_scaledCircle_iff.mp hw with ⟨u, rfl⟩
  let z : Circle := Circle.exp (Complex.arg u / (m : ℝ))
  have hz : z ^ m = u := by
    rw [← exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hm), exp_arg]
  refine ⟨⟨z, ?_⟩, hw⟩
  rw [← coe_zpow, hz, Complex.ofReal_ofNat, two_mul]

/-! ### Explicit enumeration and cardinality of `boundarySumSet` -/

/-- For distinct integers `m ≠ n`, the boundary sum set `boundarySumSet m n` equals
`{2 * (exp (I * (2 * m * π / (m - n)))) ^ k | k ≤ |m - n| - 1}`. -/
theorem boundarySumSet_eq_exp_image {m n : ℤ} (hmn : m ≠ n) :
    boundarySumSet m n =
      {w : ℂ | ∃ k : ℕ, k ≤ (m - n).natAbs - 1 ∧
        w = 2 * (Complex.exp (Complex.I * (2 * (m : ℂ) * Real.pi / ((m : ℂ) - (n : ℂ))))) ^ k} := by
  let D : ℕ := (m - n).natAbs
  have hsub_ne : m - n ≠ 0 := sub_ne_zero.mpr hmn
  have hD_pos : 0 < (m - n).natAbs := Int.natAbs_pos.mpr hsub_ne
  have hsub_real : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hmn)
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (m : ℂ) * Real.pi / ((m : ℂ) - (n : ℂ))))
  let zOf : ℕ → Circle := fun k ↦ Circle.exp (2 * Real.pi * (k : ℝ) / ((m : ℝ) - (n : ℝ)))
  have hzOf_sub : ∀ k : ℕ, (zOf k) ^ (m - n) = 1 := fun k ↦ by
    dsimp only [zOf]
    rw [← exp_intCast_mul, Int.cast_sub, mul_div_cancel₀ _ hsub_real, mul_comm (2 * Real.pi)]
    exact exp_int_mul_two_pi k
  have hzOf_pow : ∀ k : ℕ, ((zOf k : ℂ) ^ m) = ζ ^ k := fun k ↦ by
    rw [← coe_zpow, ← exp_intCast_mul, coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  ext w
  simp only [mem_ofPred_eq, Nat.le_sub_one_iff_lt hD_pos]
  constructor
  · intro hw
    rcases hw with ⟨⟨z, rfl⟩, hw2⟩
    have hz1 : z ^ (m - n) = 1 := zpow_add_zpow_mem_scaledCircle_two_iff.mp hw2
    have harg : Circle.exp (((m - n : ℤ) : ℝ) * Complex.arg z) = 1 := by
      rw [exp_intCast_mul, exp_arg, hz1]
    obtain ⟨t, ht⟩ := exp_eq_one.mp harg
    rw [Int.cast_sub] at ht
    have harg_eq : Complex.arg z = 2 * Real.pi * (t : ℝ) / ((m : ℝ) - (n : ℝ)) := by
      rw [eq_div_iff hsub_real]
      linarith
    have hD_int_pos : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD_pos
    let r : ℤ := t % (D : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg t hD_int_pos.ne'
    have hr_lt : r < (D : ℤ) := Int.emod_lt_of_pos t hD_int_pos
    let k : ℕ := r.toNat
    have hk_cast : (k : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hk_lt : k < (m - n).natAbs := by lia
    have hq_exists : ∃ q : ℤ, t = (k : ℤ) + (m - n) * q := by
      have hdiv : t = r + (D : ℤ) * (t / (D : ℤ)) := (Int.emod_add_mul_ediv t (D : ℤ)).symm
      rcases Int.natAbs_eq (m - n) with hpos | hneg
      · exact ⟨t / (D : ℤ), by rw [hk_cast, hpos]; exact hdiv⟩
      · exact ⟨-(t / (D : ℤ)), by rw [hk_cast, hneg, neg_mul_neg]; exact hdiv⟩
    obtain ⟨q, hq⟩ := hq_exists
    have hz_eq : z = zOf k := by
      rw [← exp_arg z, harg_eq, hq]
      push_cast
      have hsplit :
          2 * Real.pi * ((k : ℝ) + ((m : ℝ) - (n : ℝ)) * (q : ℝ)) / ((m : ℝ) - (n : ℝ)) =
            2 * Real.pi * (k : ℝ) / ((m : ℝ) - (n : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
        field_simp
      rw [hsplit, exp_add, exp_int_mul_two_pi, mul_one]
    refine ⟨k, hk_lt, ?_⟩
    rw [zpow_add_zpow_eq_two_mul_of_zpow_sub_eq_one hz1, hz_eq, hzOf_pow]
  · rintro ⟨k, hk, rfl⟩
    rw [← hzOf_pow k, ← zpow_add_zpow_eq_two_mul_of_zpow_sub_eq_one (hzOf_sub k)]
    exact zpow_add_zpow_mem_boundarySumSet_iff.mpr (hzOf_sub k)

private lemma gcd_pos_of_ne {m n : ℤ} (hmn : m ≠ n) : 0 < Int.gcd m n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hmn ?_
  obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp h0
  rfl

private lemma gcd_dvd_sub_natAbs (m n : ℤ) : Int.gcd m n ∣ (m - n).natAbs := by
  rw [← Int.natCast_dvd]
  exact dvd_sub (Int.gcd_dvd_left m n) (Int.gcd_dvd_right m n)

/-- For distinct integers `m ≠ n`, the boundary sum set `boundarySumSet m n` is finite. -/
theorem finite_boundarySumSet {m n : ℤ} (hmn : m ≠ n) : (boundarySumSet m n).Finite := by
  rw [boundarySumSet_eq_exp_image hmn]
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (m : ℂ) * Real.pi / ((m : ℂ) - (n : ℂ))))
  refine ((Finset.range (m - n).natAbs).finite_toSet.image (fun k : ℕ ↦ 2 * ζ ^ k)).subset ?_
  rintro w ⟨k, hk, rfl⟩
  have hpos : 0 < (m - n).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hmn)
  exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ((Nat.le_sub_one_iff_lt hpos).mp hk)), rfl⟩

/-- For distinct integers `m ≠ n`, the cardinality of `boundarySumSet m n` is
`(m - n).natAbs / Int.gcd m n`. -/
theorem ncard_boundarySumSet {m n : ℤ} (hmn : m ≠ n) :
    (boundarySumSet m n).ncard = (m - n).natAbs / Int.gcd m n := by
  let d : ℕ := Int.gcd m n
  let D : ℕ := (m - n).natAbs
  let q : ℕ := D / d
  have hd_pos : 0 < d := gcd_pos_of_ne hmn
  have hD_pos : 0 < (m - n).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hmn)
  have hd_dvd : d ∣ D := gcd_dvd_sub_natAbs m n
  have hD_eq : d * q = D := Nat.mul_div_cancel' hd_dvd
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero fun hq0 ↦ ?_
    rw [hq0, mul_zero] at hD_eq
    exact hD_pos.ne hD_eq
  have hq_le_D : q ≤ (m - n).natAbs := (Nat.le_mul_of_pos_left q hd_pos).trans_eq hD_eq
  let m' : ℤ := m / (d : ℤ)
  let s : ℤ := (m - n) / (d : ℤ)
  have hm_eq : m = (d : ℤ) * m' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left m n)).symm
  have hs_eq : m - n = (d : ℤ) * s :=
    (Int.mul_ediv_cancel' (dvd_sub (Int.gcd_dvd_left m n) (Int.gcd_dvd_right m n))).symm
  have hs_abs : s.natAbs = q := by
    have h1 : d * s.natAbs = d * q := by
      calc
        d * s.natAbs = ((d : ℤ) * s).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = D := by rw [← hs_eq]
        _ = d * q := hD_eq.symm
    exact Nat.eq_of_mul_eq_mul_left hd_pos h1
  have hgcd_sub : Int.gcd m (m - n) = d := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [← Int.natCast_dvd_natCast]
      exact Int.dvd_coe_gcd (Int.gcd_dvd_left m (m - n))
        (by simpa using dvd_sub (Int.gcd_dvd_left m (m - n)) (Int.gcd_dvd_right m (m - n)))
    · rw [← Int.natCast_dvd_natCast]
      exact Int.dvd_coe_gcd (Int.gcd_dvd_left m n)
        (dvd_sub (Int.gcd_dvd_left m n) (Int.gcd_dvd_right m n))
  have hgcd_one : Int.gcd m' s = 1 := by
    have hmul : d * Int.gcd m' s = d * 1 := by
      calc
        d * Int.gcd m' s = (d : ℤ).natAbs * Int.gcd m' s := by rw [Int.natAbs_natCast]
        _ = Int.gcd ((d : ℤ) * m') ((d : ℤ) * s) := (Int.gcd_mul_left (d : ℤ) m' s).symm
        _ = d * 1 := by rw [← hm_eq, ← hs_eq, hgcd_sub, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  have hcop : IsCoprime m' (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    rcases Int.natAbs_eq s with hs_pos | hs_neg
    · rwa [← hs_abs, ← hs_pos]
    · rw [← hs_abs, ← Int.gcd_neg, ← hs_neg]
      exact hgcd_one
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (m : ℂ) * Real.pi / ((m : ℂ) - (n : ℂ))))
  have hprim : IsPrimitiveRoot ζ q := by
    rcases Int.natAbs_eq s with hs_pos | hs_neg
    · have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * ((m' : ℂ) / (q : ℂ))) := by
        dsimp only [ζ]
        congr 1
        have hm_c : (m : ℂ) = (d : ℂ) * (m' : ℂ) := by exact_mod_cast hm_eq
        have hs_c : (m : ℂ) - (n : ℂ) = (d : ℂ) * (q : ℂ) := by
          have h := hs_eq
          rw [hs_pos, hs_abs] at h
          exact_mod_cast h
        have hd_c_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [hs_c, hm_c]
        field_simp
      rw [hζ_eq]
      exact Complex.isPrimitiveRoot_exp_of_isCoprime m' q hq_pos.ne' hcop
    · have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * (((-m' : ℤ) : ℂ) / (q : ℂ))) := by
        dsimp only [ζ]
        congr 1
        have hm_c : (m : ℂ) = (d : ℂ) * (m' : ℂ) := by exact_mod_cast hm_eq
        have hs_c : (m : ℂ) - (n : ℂ) = -((d : ℂ) * (q : ℂ)) := by
          have h := hs_eq
          rw [hs_neg, hs_abs, mul_neg] at h
          exact_mod_cast h
        have hd_c_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [hs_c, hm_c, Int.cast_neg]
        field_simp
      rw [hζ_eq]
      exact Complex.isPrimitiveRoot_exp_of_isCoprime (-m') q hq_pos.ne' hcop.neg_left
  have hset_eq : boundarySumSet m n = (fun k : ℕ ↦ 2 * ζ ^ k) '' (Finset.range q : Set ℕ) := by
    rw [boundarySumSet_eq_exp_image hmn]
    ext w
    simp only [mem_ofPred_eq, Finset.coe_range, mem_image, mem_Iio, Nat.le_sub_one_iff_lt hD_pos]
    constructor
    · rintro ⟨k, -, rfl⟩
      refine ⟨k % q, Nat.mod_lt k hq_pos, ?_⟩
      have hpow : ζ ^ k = ζ ^ (k % q) := by
        conv_lhs => rw [← Nat.div_add_mod k q]
        rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
      rw [hpow]
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk.trans_le hq_le_D, rfl⟩
  have hinj : InjOn (fun k : ℕ ↦ 2 * ζ ^ k) (Finset.range q : Set ℕ) := by
    intro i hi j hj hij
    exact hprim.pow_inj (Finset.mem_coe.mp hi |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hj |> Finset.mem_range.mp) (mul_left_cancel₀ two_ne_zero hij)
  rw [hset_eq, hinj.ncard_image, ncard_coe_finset, Finset.card_range]

/-- Real-valued quotient form of `ncard_boundarySumSet` for distinct integers `m ≠ n`. -/
theorem ncard_boundarySumSet_cast_real {m n : ℤ} (hmn : m ≠ n) :
    ((boundarySumSet m n).ncard : ℝ) = |(m : ℝ) - (n : ℝ)| / (Int.gcd m n : ℝ) := by
  rw [ncard_boundarySumSet hmn,
    Nat.cast_div (gcd_dvd_sub_natAbs m n) (Nat.cast_ne_zero.mpr (gcd_pos_of_ne hmn).ne')]
  congr 1
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]

/-- If `boundarySumSet m n = scaledCircle 2`, then `m = n`. -/
theorem eq_of_boundarySumSet_eq_scaledCircle_two {m n : ℤ}
    (h : boundarySumSet m n = scaledCircle 2) : m = n := by
  by_contra hmn
  exact infinite_scaledCircle two_ne_zero (h ▸ finite_boundarySumSet hmn)

private lemma eq_zero_left_of_forall_zpow_add_zpow_eq_two {m n : ℤ}
    (h : ∀ z : Circle, (z : ℂ) ^ m + (z : ℂ) ^ n = 2) : m = 0 := by
  by_contra hm
  let z : Circle := Circle.exp (Real.pi / (m : ℝ))
  have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hzm : (z : ℂ) ^ m = -1 := by
    rw [← coe_zpow, ← exp_intCast_mul, mul_div_cancel₀ _ hm_real, coe_exp,
      Complex.exp_pi_mul_I]
  have hzn : (z : ℂ) ^ n = 3 := by
    have hz := h z
    rw [hzm] at hz
    linear_combination hz
  have hnorm : ‖(z : ℂ) ^ n‖ = 3 := by
    rw [hzn]
    norm_num
  rw [← coe_zpow, norm_coe] at hnorm
  norm_num at hnorm

/-- If `z ↦ z ^ m + z ^ n` has constant range `{2}` on `Circle`, then `m = 0` and `n = 0`. -/
theorem eq_zero_of_zpow_add_zpow_range_eq_singleton_two {m n : ℤ}
    (h : Set.range (fun z : Circle ↦ (z : ℂ) ^ m + (z : ℂ) ^ n) = {(2 : ℂ)}) :
    m = 0 ∧ n = 0 := by
  have hpt : ∀ z : Circle, (z : ℂ) ^ m + (z : ℂ) ^ n = 2 := fun z ↦
    mem_singleton_iff.mp (h ▸ mem_range_self z)
  exact ⟨eq_zero_left_of_forall_zpow_add_zpow_eq_two hpt,
    eq_zero_left_of_forall_zpow_add_zpow_eq_two fun z ↦ by rw [add_comm, hpt z]⟩

end Papers.arxiv_2512_01173
