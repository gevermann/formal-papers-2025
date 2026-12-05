module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frances Herr, "Curve Stitching and Dancing
   Planets", arXiv:2511.14828 (v1), https://arxiv.org/abs/2511.14828v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Order.Interval.Set.Nat
public import Papers.arxiv_2511_14828.Defs
public import Papers.arxiv_2511_14828.Envelopes
public import Papers.arxiv_2511_14828.TorusAliasing

/-!
# Overlaying Planet Dances, Divisible Families, and Floor/Ceiling Decompositions

This module formalizes Section 4 (*Overlaying Designs*), Section 5 (*Wrapping up and moving
forward*), and the divisible-family question from Section 1 of Frances Herr, *Curve Stitching and
Dancing Planets* (`arXiv:2511.14828v1`):

1. **Divisible families**: decompositions of $\mathcal{M}(bq, q)$ and $\mathcal{M}(bq, q \pm 1)$
   into $b$ residue-class families, plus $b = 2$ cases $\mathcal{M}(2a, a)$ and
   $\mathcal{M}(2a \mp 2, a)$.
2. **Reduced ceiling tables and aliased envelopes**: $\mathcal{M}(m, \lceil m / b \rceil) =
   \mathcal{S}_m(b, b - r)$ for $m \equiv r \pmod b$, $0 < r < b$, and $\gcd(r, b) = 1$, including
   $\mathcal{M}(100, 34) = \mathcal{S}_{100}(3, 2)$ and the two-cusp epicycloid envelope of
   $\mathcal{M}(3a - 2, a)$.
3. **Overlaying planet dances**: coset-line $y$-intercepts and Triangle Proportionality ratios,
   diagonal intersection with $\mathcal{P}(1, 1)$, explicit cosets `overlayCoset`, and the $d$-fold
   overlay partition of $\mathcal{S}_{dm}(1, a)$ on rotated copies of $\mathcal{P}(\alpha, \beta)$
   (with sharpness at $\alpha = \beta$).
4. **Non-reduced ceiling and floor tables**: ceiling overlay with rotation $k / r$, repaired floor
   overlay with rotation $k / (b + r)$, and disproofs of rotation $k / r$ at $m = 15$ and $m = 207$.
5. **Connect-the-dots synthesis**: identification of the $\alpha$-generated sample subgroup with
   $\mathcal{S}_{m/d}(1, a) \subseteq \mathcal{P}(\alpha/g, \beta/g)$ and overlay partition of
   $\mathcal{M}(m, a)$.

## Main declarations

- `Papers.arxiv_2511_14828.modularStitchGraph_mul_right`,
  `Papers.arxiv_2511_14828.modularStitchGraph_mul_succ`,
  `Papers.arxiv_2511_14828.modularStitchGraph_mul_pred`: divisible-family decompositions.
- `Papers.arxiv_2511_14828.modularStitchGraph_ceil_eq_planetDanceSampling`,
  `Papers.arxiv_2511_14828.modularStitchGraph_three_mul_sub_two_envelope`: reduced ceiling-table
  identity $\mathcal{M}(m, \lceil m / b \rceil) = \mathcal{S}_m(b, b - r)$ and epicycloid envelope
  of $\mathcal{M}(3a - 2, a)$.
- `Papers.arxiv_2511_14828.overlayShiftedLine_intercept_and_proportionality`,
  `Papers.arxiv_2511_14828.overlayDiagonalIntersection`: coset-line geometric lemmas.
- `Papers.arxiv_2511_14828.overlayCoset`, `Papers.arxiv_2511_14828.overlaying_planetDances`:
  coset partition of $\mathcal{S}_{dm}(1, a)$ into rotated copies of $\mathcal{P}(\alpha, \beta)$.
- `Papers.arxiv_2511_14828.modularStitchGraph_ceil_overlay`,
  `Papers.arxiv_2511_14828.modularStitchGraph_floor_overlay`: non-reduced ceiling and repaired
  floor overlay decompositions.
- `Papers.arxiv_2511_14828.not_modularStitchGraph_floor_overlay_div_r_15`,
  `Papers.arxiv_2511_14828.not_modularStitchGraph_floor_overlay_div_r_207`: counterexamples to
  the unamended $k / r$ floor rotation.
- `Papers.arxiv_2511_14828.connectTheDots_sampleSubgroup_and_overlay`: Section 5 synthesis.

## Source correspondence

- Divisible families (`ques:families-of-tables`, Section 4 intro): `resubmission.tex:256-258`,
  `471-473` -> `modularStitchGraph_mul_right`, `modularStitchGraph_mul_succ`,
  `modularStitchGraph_mul_pred`, `modularStitchGraph_two_mul`,
  `modularStitchGraph_two_mul_sub_two`, `modularStitchGraph_two_mul_add_two`
- Aliased epicycloid envelope of $\mathcal{M}(3a - 2, a)$ and reduced ceiling tables
  (`cor:upper-odd-table-reduced`): `resubmission.tex:380`, `654-658` ->
  `modularStitchGraph_trochoidCurve_isEnvelope_of_isReducedForm`,
  `modularStitchGraph_three_mul_sub_two_envelope`,
  `modularStitchGraph_ceil_eq_planetDanceSampling`,
  `modularStitchGraph_100_34_eq_planetDanceSampling`
- Overlaying planet dances (`thm:overlays`, `fig:triangle-thm`): `resubmission.tex:666-759` ->
  `overlayShiftedLine_intercept_and_proportionality`, `overlayDiagonalIntersection`, `overlayCoset`,
  `overlaying_planetDances`, `not_exists_rotate_planetDance_one_one_cover`
- Non-reduced overlays (`prop:odd-tables-non-reduced`): `resubmission.tex:763-779` ->
  `modularStitchGraph_ceil_overlay`, `modularStitchGraph_floor_overlay`,
  `not_modularStitchGraph_floor_overlay_div_r_15`, `not_modularStitchGraph_floor_overlay_div_r_207`
- Connect-the-dots synthesis: `resubmission.tex:781-793` ->
  `connectTheDots_sampleSubgroup_and_overlay`

## Formalization Notes

In `arXiv:2511.14828v1`, the second bullet of `prop:odd-tables-non-reduced` (`resubmission.tex:767`)
states that for $\mathcal{M}(m, \lfloor m / b \rfloor)$, each coset $\mathcal{S}_k$ lies on a copy
of $\mathcal{P}(b/d, -r/d)$ rotated by $k / r$. With $\alpha_0 = b / d$ and $\beta_0 = -r / d$, one
has $d(\alpha_0 - \beta_0) = b + r$, so the sharp rotation angle is $k / (b + r)$
(`modularStitchGraph_floor_overlay`). At $b = 6, r = 3$ ($d = 3$) for $m = 15$ and $m = 207$,
$\mathcal{P}(2, -1)$ is invariant under $k / 3$ rotations and the chord at $p = 1$ of
$\mathcal{M}(m, \lfloor m / 6 \rfloor)$ lies outside all $k / 3$-rotated copies
(`not_modularStitchGraph_floor_overlay_div_r_15`, `not_modularStitchGraph_floor_overlay_div_r_207`).
-/

public section

namespace Papers.arxiv_2511_14828

/-! ### Divisible modular stitch families $\mathcal{M}(bq, q)$ and $\mathcal{M}(bq, q \pm 1)$ -/

private lemma nat_lt_mul_iff_div_mod {b q p : ℕ} (hb : 0 < b) :
    p < b * q ↔ ∃ j < q, ∃ r < b, p = j * b + r := by
  refine ⟨fun hp ↦ ⟨p / b, (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm]), p % b,
    Nat.mod_lt p hb, by rw [mul_comm (p / b) b, Nat.div_add_mod]⟩, ?_⟩
  rintro ⟨j, hj, r, hr, rfl⟩
  calc j * b + r < (j + 1) * b := by linarith
    _ ≤ q * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj)
    _ = b * q := mul_comm q b

private lemma modularStitchGraph_mul_decomp {b q : ℕ} (hb : 0 < b) (hq : 0 < q) (a : ℤ)
    (g : ℕ → ℕ → ℝ)
    (hg : ∀ j r, (a : ℝ) * (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)) - g j r = (j : ℝ)) :
    modularStitchGraph (b * q) a =
      {c | ∃ r < b, ∃ j < q,
        c = (circleTurn (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)), circleTurn (g j r))} := by
  rw [modularStitchGraph_eq_geometric (Nat.mul_pos hb hq) a]
  ext c; simp only [Set.mem_ofPred_eq]
  have hturn : ∀ j r, circleTurn ((a : ℝ) * (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ))) =
      circleTurn (g j r) := fun j r ↦
    circleTurn_eq_iff_exists_int.mpr ⟨(j : ℤ), by exact_mod_cast hg j r⟩
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (nat_lt_mul_iff_div_mod hb).mp hp with ⟨j, hj, r, hr, rfl⟩
    exact ⟨r, hr, j, hj, Prod.ext rfl (hturn j r)⟩
  · rintro ⟨r, hr, j, hj, rfl⟩
    exact ⟨j * b + r, (nat_lt_mul_iff_div_mod hb).mpr ⟨j, hj, r, hr, rfl⟩,
      Prod.ext rfl (hturn j r).symm⟩

/-- In $\mathcal{M}(bq, q)$ ($b, q > 0$), every chord from $p = jb + r$ ($0 \le j < q$,
$0 \le r < b$) terminates at $e^{2\pi i r / b}$, partitioning $\mathcal{M}(bq, q)$ into $b$ pencils
of $q$ chords sharing each $b$-th root of unity. -/
theorem modularStitchGraph_mul_right {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    modularStitchGraph (b * q) (q : ℤ) =
      {c | ∃ r < b, ∃ j < q,
        c = (circleTurn (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)),
          circleTurn ((r : ℝ) / (b : ℝ)))} := by
  refine modularStitchGraph_mul_decomp hb hq (q : ℤ) (fun _ r ↦ (r : ℝ) / (b : ℝ)) fun j r ↦ ?_
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp [hbR, hqR]; ring

/-- In $\mathcal{M}(bq, q + 1)$ ($b, q > 0$), the chord from $p = jb + r$ ($0 \le j < q$,
$0 \le r < b$) has terminal endpoint $e^{2\pi i (p / (bq) + r / b)}$, rotating by $r / b$ on each
residue class modulo $b$. -/
theorem modularStitchGraph_mul_succ {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    modularStitchGraph (b * q) ((q : ℤ) + 1) =
      {c | ∃ r < b, ∃ j < q,
        c = (circleTurn (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)),
          circleTurn (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ) + (r : ℝ) / (b : ℝ)))} := by
  refine modularStitchGraph_mul_decomp hb hq ((q : ℤ) + 1)
    (fun j r ↦ ((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ) + (r : ℝ) / (b : ℝ)) fun j r ↦ ?_
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp [hbR, hqR]; ring

/-- In $\mathcal{M}(bq, q - 1)$ ($b, q > 0$), the chord from $p = jb + r$ ($0 \le j < q$,
$0 \le r < b$) has terminal endpoint $e^{2\pi i (r / b - p / (bq))}$, forming $b$ families of
parallel chords symmetric across angles $r / (2b)$. -/
theorem modularStitchGraph_mul_pred {b q : ℕ} (hb : 0 < b) (hq : 0 < q) :
    modularStitchGraph (b * q) ((q : ℤ) - 1) =
      {c | ∃ r < b, ∃ j < q,
        c = (circleTurn (((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)),
          circleTurn ((r : ℝ) / (b : ℝ) - ((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)))} := by
  refine modularStitchGraph_mul_decomp hb hq ((q : ℤ) - 1)
    (fun j r ↦ (r : ℝ) / (b : ℝ) - ((j * b + r : ℕ) : ℝ) / ((b * q : ℕ) : ℝ)) fun j r ↦ ?_
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp [hbR, hqR]; ring

private lemma two_split_set {α : Type*} (P : ℕ → α → Prop) :
    {c | ∃ r < 2, P r c} = {c | P 0 c} ∪ {c | P 1 c} := by
  ext c; simp only [Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨fun ⟨r, hr, hc⟩ ↦ ?_, fun h ↦ h.elim (⟨0, by decide, ·⟩) (⟨1, by decide, ·⟩)⟩
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> [exact Or.inl hc; exact Or.inr hc]

/-- Even-modulus specialization ($b = 2$): $\mathcal{M}(2a, a)$ ($a > 0$) consists of two pencils of
$a$ chords terminating at $1 = e^0$ (even vertices) and $e^{\pi i} = -1$ (odd vertices). -/
theorem modularStitchGraph_two_mul {a : ℕ} (ha : 0 < a) :
    modularStitchGraph (2 * a) (a : ℤ) =
      ({c | ∃ j < a, c = (circleTurn (((2 * j : ℕ) : ℝ) / ((2 * a : ℕ) : ℝ)), 1)} ∪
        {c | ∃ j < a,
          c = (circleTurn (((2 * j + 1 : ℕ) : ℝ) / ((2 * a : ℕ) : ℝ)), circleTurn (1 / 2))}) := by
  rw [modularStitchGraph_mul_right (by decide) ha, two_split_set]
  congr 1 <;> ext c <;> simp [mul_comm]

/-- Even-modulus specialization ($b = 2$): for $a \ge 2$, $\mathcal{M}(2a - 2, a)$ consists of
zero-span chords at even vertices and antipodal diameters at odd vertices. -/
theorem modularStitchGraph_two_mul_sub_two {a : ℕ} (ha : 2 ≤ a) :
    modularStitchGraph (2 * a - 2) (a : ℤ) =
      ({c | ∃ j < a - 1,
          c = (circleTurn (((2 * j : ℕ) : ℝ) / ((2 * a - 2 : ℕ) : ℝ)),
            circleTurn (((2 * j : ℕ) : ℝ) / ((2 * a - 2 : ℕ) : ℝ)))} ∪
        {c | ∃ j < a - 1,
          c = (circleTurn (((2 * j + 1 : ℕ) : ℝ) / ((2 * a - 2 : ℕ) : ℝ)),
            circleTurn (((2 * j + 1 : ℕ) : ℝ) / ((2 * a - 2 : ℕ) : ℝ) + 1 / 2))}) := by
  have hm : 2 * a - 2 = 2 * (a - 1) := by omega
  have ha' : (a : ℤ) = ((a - 1 : ℕ) : ℤ) + 1 := by omega
  rw [hm, ha', modularStitchGraph_mul_succ (by decide) (by omega), two_split_set]
  congr 1 <;> ext c <;> simp [mul_comm]

/-- Even-modulus specialization ($b = 2$): $\mathcal{M}(2a + 2, a)$ consists of vertical chords
$(e^{2\pi i \theta}, e^{-2\pi i \theta})$ at even vertices and horizontal chords
$(e^{2\pi i \theta}, e^{2\pi i (1/2 - \theta)})$ at odd vertices. -/
theorem modularStitchGraph_two_mul_add_two {a : ℕ} :
    modularStitchGraph (2 * a + 2) (a : ℤ) =
      ({c | ∃ j < a + 1,
          c = (circleTurn (((2 * j : ℕ) : ℝ) / ((2 * a + 2 : ℕ) : ℝ)),
            circleTurn (-(((2 * j : ℕ) : ℝ) / ((2 * a + 2 : ℕ) : ℝ))))} ∪
        {c | ∃ j < a + 1,
          c = (circleTurn (((2 * j + 1 : ℕ) : ℝ) / ((2 * a + 2 : ℕ) : ℝ)),
            circleTurn (1 / 2 - ((2 * j + 1 : ℕ) : ℝ) / ((2 * a + 2 : ℕ) : ℝ)))}) := by
  have hm : 2 * a + 2 = 2 * (a + 1) := by ring
  have ha' : (a : ℤ) = ((a + 1 : ℕ) : ℤ) - 1 := by omega
  rw [hm, ha', modularStitchGraph_mul_pred (by decide) (Nat.succ_pos a), two_split_set]
  congr 1 <;> ext c <;> simp [mul_comm]

/-! ### Ceiling and floor identities and reduced ceiling tables -/

/-- If $m \equiv r \pmod b$ with $b > 0$ and $0 < r < b$, then
$b \lceil m / b \rceil - (b - r) = m$. -/
theorem mul_ceil_div_sub_eq {m b : ℕ} {r : ℤ} (hb : 0 < b) (hr0 : 0 < r) (hrb : r < b)
    (hmod : (m : ℤ) ≡ r [ZMOD b]) :
    (b : ℤ) * ⌈(m : ℝ) / (b : ℝ)⌉ - ((b : ℤ) - r) = (m : ℤ) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
  have hm_eq : (m : ℤ) = (b : ℤ) * q + r := by linarith
  have hceil : ⌈(m : ℝ) / (b : ℝ)⌉ = q + 1 := by
    rw [Int.ceil_eq_iff]
    have hmR : (m : ℝ) = (b : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
    have hpos : 0 < (r : ℝ) / (b : ℝ) := div_pos (by exact_mod_cast hr0) hbR
    have hlt : (r : ℝ) / (b : ℝ) < 1 := (div_lt_one hbR).mpr (by exact_mod_cast hrb)
    have hdiv : (m : ℝ) / (b : ℝ) = (q : ℝ) + (r : ℝ) / (b : ℝ) := by
      rw [hmR]; field_simp [hbR.ne']
    push_cast; rw [hdiv]; constructor <;> linarith
  rw [hceil]; linarith

/-- If $m \equiv r \pmod b$ with $b > 0$ and $0 \le r < b$, then
$b \lfloor m / b \rfloor + r = m$. -/
theorem mul_floor_div_add_eq {m b : ℕ} {r : ℤ} (hb : 0 < b) (hr0 : 0 ≤ r) (hrb : r < b)
    (hmod : (m : ℤ) ≡ r [ZMOD b]) :
    (b : ℤ) * ⌊(m : ℝ) / (b : ℝ)⌋ + r = (m : ℤ) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
  have hm_eq : (m : ℤ) = (b : ℤ) * q + r := by linarith
  have hfloor : ⌊(m : ℝ) / (b : ℝ)⌋ = q := by
    rw [Int.floor_eq_iff]
    have hmR : (m : ℝ) = (b : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
    have hnn : 0 ≤ (r : ℝ) / (b : ℝ) := div_nonneg (by exact_mod_cast hr0) hbR.le
    have hlt : (r : ℝ) / (b : ℝ) < 1 := (div_lt_one hbR).mpr (by exact_mod_cast hrb)
    have hdiv : (m : ℝ) / (b : ℝ) = (q : ℝ) + (r : ℝ) / (b : ℝ) := by
      rw [hmR]; field_simp [hbR.ne']
    rw [hdiv]; constructor <;> linarith
  rw [hfloor]; exact hm_eq.symm

private lemma int_gcd_sub_self_left (b r : ℤ) : Int.gcd b (b - r) = Int.gcd b r := by
  have heq : b - r = -r + 1 * b := by ring
  rw [heq, Int.gcd_comm, Int.gcd_add_mul_right_left, Int.gcd_def, Int.natAbs_neg, Int.gcd_comm]
  rfl

/-- **Reduced ceiling-table correspondence**: for $0 < b < m$ with $m \equiv r \pmod b$,
$0 < r < b$, and $\gcd(r, b) = 1$, the modular stitch graph $\mathcal{M}(m, \lceil m / b \rceil)$
equals the $m$-sampling $\mathcal{S}_m(b, b - r)$. -/
theorem modularStitchGraph_ceil_eq_planetDanceSampling {m b : ℕ} {r : ℤ} (hb : 0 < b)
    (hbm : b < m) (hr0 : 0 < r) (hrb : r < b) (hmod : (m : ℤ) ≡ r [ZMOD b])
    (hcop : Int.gcd r b = 1) :
    modularStitchGraph m ⌈(m : ℝ) / (b : ℝ)⌉ = planetDanceSampling m b (b - r) := by
  have hm_pos : 0 < m := hb.trans hbm
  have hrel : (b : ℤ) * ⌈(m : ℝ) / (b : ℝ)⌉ - ((b : ℤ) - r) = (m : ℤ) :=
    mul_ceil_div_sub_eq hb hr0 hrb hmod
  have hred : IsReducedForm (b : ℤ) ((b : ℤ) - r) := isReducedForm_iff.mpr
    (Or.inr ((int_gcd_sub_self_left b r).trans (Int.gcd_comm (b : ℤ) r ▸ hcop)))
  have hm_ne : (b : ℤ) * ⌈(m : ℝ) / (b : ℝ)⌉ - ((b : ℤ) - r) ≠ 0 := by
    rw [hrel]; exact Nat.cast_ne_zero.mpr hm_pos.ne'
  have habs : ((b : ℤ) * ⌈(m : ℝ) / (b : ℝ)⌉ - ((b : ℤ) - r)).natAbs = m := by
    rw [hrel, Int.natAbs_natCast]
  simpa [habs] using
    modularStitchGraph_eq_planetDanceSampling_of_isReducedForm hred ⌈(m : ℝ) / (b : ℝ)⌉ hm_ne

/-- Concrete instance ($m = 100, b = 3, r = 1, \lceil 100 / 3 \rceil = 34$):
$\mathcal{M}(100, 34) = \mathcal{S}_{100}(3, 2)$. -/
theorem modularStitchGraph_100_34_eq_planetDanceSampling :
    modularStitchGraph 100 34 = planetDanceSampling 100 3 2 := by
  have hceil : ⌈(100 : ℝ) / (3 : ℝ)⌉ = 34 := by rw [Int.ceil_eq_iff]; norm_num
  simpa [hceil] using
    modularStitchGraph_ceil_eq_planetDanceSampling (m := 100) (b := 3) (r := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For any reduced planet dance $\mathcal{P}(\alpha, \beta)$ with $\alpha, \beta \neq 0$,
$\alpha + \beta \neq 0$, and $m = |\alpha a - \beta| > 0$, the trochoid curve
$\gamma_{\alpha, \beta}$ is an envelope for the chord lines of $\mathcal{M}(m, a)$. -/
theorem modularStitchGraph_trochoidCurve_isEnvelope_of_isReducedForm {α β : ℤ}
    (hred : IsReducedForm α β) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) (a : ℤ)
    (hm : α * a - β ≠ 0) :
    IsEnvelope (trochoidCurve (α : ℝ) (β : ℝ))
      (chordLines (modularStitchGraph (α * a - β).natAbs a)) := by
  rw [modularStitchGraph_eq_planetDanceSampling_of_isReducedForm hred a hm]
  exact planetDanceSampling_trochoidCurve_isEnvelope (Int.natAbs_pos.mpr hm) hα hβ hαβ

/-- For every positive integer $a \ge 1$, the modular stitch graph $\mathcal{M}(3a - 2, a)$
aliases the sampling $\mathcal{S}_{3a - 2}(3, 2)$ and has the epicycloid $\gamma_{3, 2}$ as an
envelope of its chord lines. -/
theorem modularStitchGraph_three_mul_sub_two_envelope {a : ℕ} (ha : 1 ≤ a) :
    modularStitchGraph (3 * a - 2) (a : ℤ) = planetDanceSampling (3 * a - 2) 3 2 ∧
      IsEnvelope (trochoidCurve 3 2) (chordLines (modularStitchGraph (3 * a - 2) (a : ℤ))) := by
  have hred : IsReducedForm 3 2 := isReducedForm_iff.mpr (Or.inr (by decide))
  have hpos : (0 : ℤ) < 3 * (a : ℤ) - 2 := by omega
  have habs : (3 * (a : ℤ) - 2).natAbs = 3 * a - 2 := by omega
  exact ⟨habs ▸ modularStitchGraph_eq_planetDanceSampling_of_isReducedForm hred (a : ℤ) hpos.ne',
    by simpa [habs] using (modularStitchGraph_trochoidCurve_isEnvelope_of_isReducedForm hred
      (by decide) (by decide) (by decide) (a : ℤ) hpos.ne')⟩

/-! ### Geometric coset-line lemmas and overlaying planet dances -/

/-- Shifted-line $y$-intercepts and Triangle Proportionality ratios for coset sample vectors: if
$m = \alpha a - \beta > 0$, $\alpha \neq 0$, $d > 0$, and $k > 0$, the parallel lines of slope
$\beta / \alpha$ through $q_0 = (1/m, a/m)$ and $q_k = (k/(dm), ak/(dm))$ have $y$-intercepts
$U_y = 1/\alpha$ and $V_y = k/(d\alpha)$, and satisfy
$\|U - V\| / \|V\| = \|q_0 - q_k\| / \|q_k\|$ for $U = (0, U_y)$ and $V = (0, V_y)$. -/
theorem overlayShiftedLine_intercept_and_proportionality {α β a m d k : ℝ} (hα : α ≠ 0)
    (hd : 0 < d) (hm : 0 < m) (hk : 0 < k) (hm_eq : m = α * a - β) :
    let q₀ : ℝ × ℝ := (1 / m, a / m)
    let qk : ℝ × ℝ := (k / (d * m), (a * k) / (d * m))
    let Uy : ℝ := 1 / α
    let Vy : ℝ := k / (d * α)
    q₀.2 - (β / α) * q₀.1 = Uy ∧
      qk.2 - (β / α) * qk.1 = Vy ∧
      (Uy - Vy) / Vy = (d - k) / k ∧
      ‖((0 : ℝ), Uy) - ((0 : ℝ), Vy)‖ / ‖((0 : ℝ), Vy)‖ = ‖q₀ - qk‖ / ‖qk‖ := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  refine ⟨by field_simp [hα, hm_ne]; linarith,
    by field_simp [hα, hd_ne, hm_ne]; linarith,
    by field_simp [hα, hd_ne, hk_ne], ?_⟩
  set qk : ℝ × ℝ := (k / (d * m), (a * k) / (d * m))
  set V : ℝ × ℝ := (0, k / (d * α))
  have hq_scale : ((1 / m, a / m) : ℝ × ℝ) - qk = ((d - k) / k) • qk := by
    ext <;> dsimp [qk] <;> field_simp [hd_ne, hm_ne, hk_ne]
  have hV_scale : ((0 : ℝ), 1 / α) - V = ((d - k) / k) • V := by
    ext <;> dsimp [V] <;> field_simp [hα, hd_ne, hk_ne]; ring
  have hqk_ne : qk ≠ 0 := fun h0 ↦
    (by positivity : 0 < k / (d * m)).ne' (congrArg Prod.fst h0)
  have hV_ne : V ≠ 0 := fun h0 ↦
    div_ne_zero hk_ne (mul_ne_zero hd_ne hα) (congrArg Prod.snd h0)
  rw [hq_scale, hV_scale, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hV_ne),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hqk_ne)]

/-- Diagonal intersection of the shifted coset line $x = \alpha t$, $y = \beta t + k / (d\alpha)$
with the diagonal $x = y$ ($\alpha \neq 0$, $\alpha \neq \beta$, $d > 0$): equality holds uniquely
at $t = k / (d \alpha (\alpha - \beta))$, where $x = y = k / (d (\alpha - \beta))$. -/
theorem overlayDiagonalIntersection {α β : ℤ} (hα : α ≠ 0) (hαβ : α ≠ β) {d k : ℕ}
    (hd : 0 < d) (t : ℝ) :
    ((α : ℝ) * t = (β : ℝ) * t + (k : ℝ) / ((d : ℝ) * (α : ℝ)) ↔
      t = (k : ℝ) / ((d : ℝ) * (α : ℝ) * ((α : ℝ) - (β : ℝ)))) ∧
      (α : ℝ) * ((k : ℝ) / ((d : ℝ) * (α : ℝ) * ((α : ℝ) - (β : ℝ)))) =
        (k : ℝ) / ((d : ℝ) * ((α : ℝ) - (β : ℝ))) := by
  have hαR : (α : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hα
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsubR : (α : ℝ) - (β : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hαβ)
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hdR, hαR, hsubR]; ring⟩,
    by field_simp [hdR, hαR, hsubR]⟩
  have h' : ((α : ℝ) - (β : ℝ)) * t = (k : ℝ) / ((d : ℝ) * (α : ℝ)) := by linarith
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hdR hαR) hsubR)]
  have hmul := congrArg (fun z : ℝ ↦ (d : ℝ) * (α : ℝ) * z) h'
  rw [mul_div_cancel₀ _ (mul_ne_zero hdR hαR)] at hmul
  linarith

/-- The $k$-th coset of $m$ chords in $\mathcal{S}_{dm}(1, a)$, using residue offset $k$ when
`posSign = true` ($\alpha a - \beta > 0$) and $(d - k) \bmod d$ when `posSign = false`
($\alpha a - \beta < 0$). -/
noncomputable def overlayCoset (m d : ℕ) (a : ℤ) (posSign : Bool) (k : Fin d) :
    Set (Circle × Circle) :=
  let offset : ℕ := if posSign then k.val else (d - k.val) % d
  {c | ∃ j < m,
    c = (circleTurn (((j * d + offset : ℕ) : ℝ) / ((d * m : ℕ) : ℝ)),
      circleTurn ((a : ℝ) * (((j * d + offset : ℕ) : ℝ) / ((d * m : ℕ) : ℝ))))}

/-- Unfolding equation for `overlayCoset`. -/
theorem overlayCoset_def (m d : ℕ) (a : ℤ) (posSign : Bool) (k : Fin d) :
    overlayCoset m d a posSign k =
      let offset : ℕ := if posSign then k.val else (d - k.val) % d
      {c | ∃ j < m,
        c = (circleTurn (((j * d + offset : ℕ) : ℝ) / ((d * m : ℕ) : ℝ)),
          circleTurn ((a : ℝ) * (((j * d + offset : ℕ) : ℝ) / ((d * m : ℕ) : ℝ))))} := by rfl

private lemma offset_lt_d {d : ℕ} (posSign : Bool) (k : Fin d) :
    (if posSign then k.val else (d - k.val) % d) < d := by
  cases posSign <;> simp [k.isLt, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)]

private lemma offset_injective {d : ℕ} (posSign : Bool) :
    Function.Injective (fun k : Fin d ↦ if posSign then k.val else (d - k.val) % d) := by
  intro k₁ k₂ h
  cases posSign
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    ext
    rcases Nat.eq_zero_or_pos k₁.val with hk₁ | hk₁ <;>
      rcases Nat.eq_zero_or_pos k₂.val with hk₂ | hk₂
    · omega
    · rw [hk₁, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [hk₂, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · simpa using Fin.ext h

private lemma sampleChord_injOn {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Set.InjOn
      (fun p : ℕ ↦ (circleTurn ((p : ℝ) / n), circleTurn ((a : ℝ) * ((p : ℝ) / n))))
      (Set.Iio n) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro p₁ hp₁ p₂ hp₂ h
  rcases circleTurn_eq_iff_exists_int.mp (Prod.mk.inj h).1 with ⟨k, hk⟩
  have hlt₁ : (p₁ : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hp₁)
  have hlt₂ : (p₂ : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hp₂)
  have hnn₁ : 0 ≤ (p₁ : ℝ) / n := by positivity
  have hnn₂ : 0 ≤ (p₂ : ℝ) / n := by positivity
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hk_lt : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hk
  have hsub : (p₁ : ℝ) / n = (p₂ : ℝ) / n := by linarith
  field_simp [hnR] at hsub
  exact Nat.cast_injective hsub

private lemma pairwise_disjoint_overlayCoset {m d : ℕ} (hm : 0 < m) (a : ℤ) (posSign : Bool) :
    Pairwise (fun i j : Fin d ↦ Disjoint (overlayCoset m d a posSign i)
      (overlayCoset m d a posSign j)) := by
  intro i j hij
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [Set.disjoint_left]
  rintro c ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, hc⟩
  let r₁ := if posSign then i.val else (d - i.val) % d
  let r₂ := if posSign then j.val else (d - j.val) % d
  have hr₁ : r₁ < d := offset_lt_d posSign i
  have hr₂ : r₂ < d := offset_lt_d posSign j
  have hp₁ : j₁ * d + r₁ < d * m := (nat_lt_mul_iff_div_mod hd).mpr ⟨j₁, hj₁, r₁, hr₁, rfl⟩
  have hp₂ : j₂ * d + r₂ < d * m := (nat_lt_mul_iff_div_mod hd).mpr ⟨j₂, hj₂, r₂, hr₂, rfl⟩
  have hp_eq : j₁ * d + r₁ = j₂ * d + r₂ := sampleChord_injOn (Nat.mul_pos hd hm) a hp₁ hp₂ hc
  have hmod := congrArg (· % d) hp_eq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  exact hij (offset_injective posSign hmod)

private lemma iUnion_overlayCoset_eq {m d : ℕ} (hd : 0 < d) (a : ℤ) (posSign : Bool) :
    (⋃ k : Fin d, overlayCoset m d a posSign k) = planetDanceSampling (d * m) 1 a := by
  ext c
  simp only [Set.mem_iUnion, overlayCoset_def, Set.mem_ofPred_eq, mem_planetDanceSampling_iff,
    Int.cast_one, one_mul]
  constructor
  · rintro ⟨k, j, hj, rfl⟩
    exact ⟨j * d + (if posSign then k.val else (d - k.val) % d),
      (nat_lt_mul_iff_div_mod hd).mpr ⟨j, hj, _, offset_lt_d posSign k, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases (nat_lt_mul_iff_div_mod hd).mp hp with ⟨j, hj, r, hr, rfl⟩
    cases posSign
    · refine ⟨⟨(d - r) % d, Nat.mod_lt _ hd⟩, j, hj, ?_⟩
      have hinv : (d - (d - r) % d) % d = r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : d - r < d), show d - (d - r) = r by omega,
            Nat.mod_eq_of_lt hr]
      simp [hinv]
    · exact ⟨⟨r, hr⟩, j, hj, by simp⟩

private lemma finite_and_ncard_overlayCoset {m d : ℕ} (hm : 0 < m) (a : ℤ) (posSign : Bool)
    (k : Fin d) :
    (overlayCoset m d a posSign k).Finite ∧ Set.ncard (overlayCoset m d a posSign k) = m := by
  have hd : 0 < d := Nat.zero_lt_of_lt k.isLt
  let r : ℕ := if posSign then k.val else (d - k.val) % d
  have hr : r < d := offset_lt_d posSign k
  let g : ℕ → Circle × Circle := fun j ↦
    (circleTurn (((j * d + r : ℕ) : ℝ) / ((d * m : ℕ) : ℝ)),
      circleTurn ((a : ℝ) * (((j * d + r : ℕ) : ℝ) / ((d * m : ℕ) : ℝ))))
  have heq : overlayCoset m d a posSign k = g '' Set.Iio m := by
    ext c; simp [overlayCoset_def, r, g, eq_comm]
  have hinj : Set.InjOn g (Set.Iio m) := by
    intro j₁ hj₁ j₂ hj₂ hgj
    have hp₁ : j₁ * d + r < d * m := (nat_lt_mul_iff_div_mod hd).mpr ⟨j₁, hj₁, r, hr, rfl⟩
    have hp₂ : j₂ * d + r < d * m := (nat_lt_mul_iff_div_mod hd).mpr ⟨j₂, hj₂, r, hr, rfl⟩
    have hp_eq : j₁ * d + r = j₂ * d + r := sampleChord_injOn (Nat.mul_pos hd hm) a hp₁ hp₂ hgj
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel hp_eq)
  rw [heq]
  exact ⟨(Set.finite_lt_nat m).image g, by rw [hinj.ncard_image, Set.ncard_Iio_nat]⟩

/-- **Overlaying planet dances**: let $\mathcal{P}(\alpha, \beta)$ be a reduced planet dance with
$\alpha \neq 0$ and $\alpha \neq \beta$, let $a \in \mathbb{Z}$ satisfy
$m = |\alpha a - \beta| > 0$, and let $d > 0$. Then $\mathcal{S}_m(\alpha, \beta) =
\mathcal{S}_m(1, a)$, and $\mathcal{S}_{dm}(1, a)$ partitions into $d$ pairwise disjoint sets
`S : Fin d → Set (Circle × Circle)`, each of cardinality $m$ and contained in
`rotateChordSet (k / (d * (α - β))) (planetDance α β)`. -/
theorem overlaying_planetDances {α β : ℤ} (hred : IsReducedForm α β) (hα : α ≠ 0)
    (hαβ : α ≠ β) (a : ℤ) (hm : α * a - β ≠ 0) {d : ℕ} (hd : 0 < d) :
    let m : ℕ := (α * a - β).natAbs
    planetDanceSampling m α β = planetDanceSampling m 1 a ∧
      ∃ S : Fin d → Set (Circle × Circle),
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (⋃ k : Fin d, S k) = planetDanceSampling (d * m) 1 a ∧
        (∀ k : Fin d, (S k).Finite ∧ Set.ncard (S k) = m) ∧
        (∀ k : Fin d,
          S k ⊆ rotateChordSet ((k.val : ℝ) / ((d : ℝ) * ((α : ℝ) - (β : ℝ))))
            (planetDance α β)) := by
  set m : ℕ := (α * a - β).natAbs with hm_def
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hm
  have hgcd : Int.gcd α β = 1 := hred.gcd_eq_one_of_ne_zero (fun h ↦ hα h.1)
  have halias : planetDanceSampling m α β = planetDanceSampling m 1 a := by
    rw [← modularStitchGraph_eq_planetDanceSampling hm_pos a,
      modularStitchGraph_eq_planetDanceSampling_of_isReducedForm hred a hm]
  refine ⟨halias, overlayCoset m d a (decide (0 < α * a - β)),
    pairwise_disjoint_overlayCoset hm_pos a _, iUnion_overlayCoset_eq hd a _,
    finite_and_ncard_overlayCoset hm_pos a _, fun k c hc ↦ ?_⟩
  rw [overlayCoset_def] at hc
  rcases hc with ⟨j, _, rfl⟩
  rw [mem_rotateChordSet_planetDance_iff_zsmul hgcd]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsubR : (α : ℝ) - (β : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hαβ)
  by_cases hpos : 0 < α * a - β
  · have hposB : decide (0 < α * a - β) = true := decide_eq_true hpos
    have hmZ_R : (α : ℝ) * (a : ℝ) - (β : ℝ) = (m : ℝ) := by
      exact_mod_cast (show α * a - β = (m : ℤ) by rw [hm_def, Int.natAbs_of_nonneg hpos.le])
    refine ⟨-(j : ℤ), ?_⟩
    simp only [hposB, ↓reduceIte]; push_cast; field_simp [hdR, hmR, hsubR]
    linear_combination -((j : ℝ) * (d : ℝ) + (k.val : ℝ)) * ((α : ℝ) - (β : ℝ)) * hmZ_R
  · have hposB : decide (0 < α * a - β) = false := decide_eq_false hpos
    have hneg : α * a - β < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm
    have hmZ_R : (α : ℝ) * (a : ℝ) - (β : ℝ) = -(m : ℝ) := by
      have h1 := Int.ofNat_natAbs_of_nonpos hneg.le
      exact_mod_cast (show α * a - β = -(m : ℤ) by rw [← hm_def] at h1; linarith)
    simp only [hposB, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · refine ⟨(j : ℤ), ?_⟩
      simp only [hk0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.cast_zero]
      push_cast; field_simp [hdR, hmR, hsubR]
      linear_combination -((j : ℝ) * (d : ℝ)) * ((α : ℝ) - (β : ℝ)) * hmZ_R
    · refine ⟨(j : ℤ) + 1, ?_⟩
      have hlt : d - k.val < d := by omega
      have hsum : ((d - k.val : ℕ) : ℝ) + (k.val : ℝ) = (d : ℝ) := by
        exact_mod_cast (show (d - k.val) + k.val = d by omega)
      rw [Nat.mod_eq_of_lt hlt]; push_cast; field_simp [hdR, hmR, hsubR]
      linear_combination
        -((j : ℝ) * (d : ℝ) + ((d - k.val : ℕ) : ℝ)) * ((α : ℝ) - (β : ℝ)) * hmZ_R +
        (m : ℝ) * ((α : ℝ) - (β : ℝ)) * hsum

/-- Sharpness of $\alpha \neq \beta$ in `overlaying_planetDances`: for the diagonal reduced dance
$\mathcal{P}(1, 1)$ ($\alpha = \beta = 1$) with $a = 3$, $m = |1 \cdot 3 - 1| = 2$, and $d = 2$,
every rotated copy of $\mathcal{P}(1, 1)$ consists solely of zero-length chords $(z, z)$, so no
family of rotated copies of $\mathcal{P}(1, 1)$ can cover $\mathcal{S}_4(1, 3)$. -/
theorem not_exists_rotate_planetDance_one_one_cover :
    IsReducedForm 1 1 ∧ (1 : ℤ) ≠ 0 ∧ ((1 : ℤ) * 3 - 1).natAbs = 2 ∧
      ¬ ∃ (S : Fin 2 → Set (Circle × Circle)) (ρ : Fin 2 → ℝ),
        (⋃ k : Fin 2, S k) = planetDanceSampling 4 1 3 ∧
        ∀ k : Fin 2, S k ⊆ rotateChordSet (ρ k) (planetDance 1 1) := by
  refine ⟨isReducedForm_iff.mpr (Or.inr (by decide)), one_ne_zero, by decide, ?_⟩
  rintro ⟨S, ρ, hunion, hsub⟩
  have hmem : (circleTurn ((1 : ℝ) / 4), circleTurn ((3 : ℝ) / 4)) ∈
      planetDanceSampling 4 1 3 := mem_planetDanceSampling_iff.mpr ⟨1, by decide, by norm_num⟩
  rcases Set.mem_iUnion.mp (hunion.symm ▸ hmem) with ⟨k, hk⟩
  rcases mem_rotateChordSet_iff.mp (hsub k hk) with ⟨⟨p, q⟩, hpq, hrot⟩
  rcases mem_planetDance_iff.mp hpq with ⟨t, _, hpq_eq⟩
  have hp_eq_q : p = q := (Prod.mk.inj hpq_eq).1.trans (Prod.mk.inj hpq_eq).2.symm
  subst hp_eq_q
  rw [rotateChord_apply] at hrot
  have hturn_eq : circleTurn ((1 : ℝ) / 4) = circleTurn ((3 : ℝ) / 4) :=
    (Prod.mk.inj hrot).1.symm.trans (Prod.mk.inj hrot).2
  rcases circleTurn_eq_iff_exists_int.mp hturn_eq with ⟨n, hn⟩
  have htwo : 2 * n = -1 := by
    exact_mod_cast (show (2 : ℝ) * (n : ℝ) = -1 by linarith)
  omega

/-! ### Non-reduced ceiling and floor tables and floor-rotation counterexamples -/

private lemma modularStitchGraph_div_overlay_aux {m b d : ℕ} {num a denom : ℤ}
    (hb : 0 < b) (hm_pos : 0 < m) (hd_pos : 0 < d) (hd_dvd_m : d ∣ m)
    (hgcd : Int.gcd (b : ℤ) num = d) (hrel_m : (b : ℤ) * a - num = (m : ℤ))
    (hdenom : (b : ℤ) - num = denom) (hdenom_ne : denom ≠ 0) :
    ∃ S : Fin d → Set (Circle × Circle),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ k : Fin d, S k) = modularStitchGraph m a ∧
      (∀ k : Fin d, (S k).Finite ∧ Set.ncard (S k) = m / d) ∧
      (∀ k : Fin d,
        S k ⊆ rotateChordSet ((k.val : ℝ) / (denom : ℝ))
          (planetDance ((b : ℤ) / (d : ℤ)) (num / (d : ℤ)))) := by
  have hd_b : (d : ℤ) * ((b : ℤ) / (d : ℤ)) = (b : ℤ) :=
    Int.mul_ediv_cancel' (hgcd ▸ Int.gcd_dvd_left (b : ℤ) num)
  have hd_num : (d : ℤ) * (num / (d : ℤ)) = num :=
    Int.mul_ediv_cancel' (hgcd ▸ Int.gcd_dvd_right (b : ℤ) num)
  have hred : IsReducedForm ((b : ℤ) / (d : ℤ)) (num / (d : ℤ)) := by
    refine isReducedForm_iff.mpr (Or.inr ?_)
    have hcop := Int.gcd_ediv_gcd_ediv_gcd (i := (b : ℤ)) (j := num) (by rw [hgcd]; exact hd_pos)
    rwa [hgcd] at hcop
  have hα₀ : (b : ℤ) / (d : ℤ) ≠ 0 := fun h0 ↦
    (Nat.cast_ne_zero.mpr hb.ne') (by rw [← hd_b, h0, mul_zero])
  have hd_diff : (d : ℤ) * ((b : ℤ) / (d : ℤ) - num / (d : ℤ)) = denom := by
    linear_combination hd_b - hd_num + hdenom
  have hαβ₀ : (b : ℤ) / (d : ℤ) ≠ num / (d : ℤ) := fun heq ↦
    hdenom_ne (by rw [← hd_diff, heq, sub_self, mul_zero])
  have hm_div : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
  have hm'_pos : 0 < m / d := by
    rcases Nat.eq_zero_or_pos (m / d) with h0 | hp
    · rw [h0, mul_zero] at hm_div; omega
    · exact hp
  have hrel : ((b : ℤ) / (d : ℤ)) * a - num / (d : ℤ) = ((m / d : ℕ) : ℤ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℤ) ≠ 0)
    have hmZ : (d : ℤ) * ((m / d : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hm_div
    linear_combination a * hd_b - hd_num + hrel_m - hmZ
  have hm'_ne : ((b : ℤ) / (d : ℤ)) * a - num / (d : ℤ) ≠ 0 := by
    rw [hrel]; exact Nat.cast_ne_zero.mpr hm'_pos.ne'
  have habs : (((b : ℤ) / (d : ℤ)) * a - num / (d : ℤ)).natAbs = m / d := by
    rw [hrel, Int.natAbs_natCast]
  rcases (overlaying_planetDances hred hα₀ hαβ₀ a hm'_ne hd_pos).2 with
    ⟨S, hdisj, hunion, hcard, hsub⟩
  refine ⟨S, hdisj, ?_, by simpa [habs] using hcard, fun k ↦ ?_⟩
  · rw [habs, hm_div, ← modularStitchGraph_eq_planetDanceSampling hm_pos a] at hunion
    exact hunion
  · have hrot : (d : ℝ) * ((((b : ℤ) / (d : ℤ) : ℤ) : ℝ) - (((num / (d : ℤ) : ℤ) : ℝ))) =
        (denom : ℝ) := by exact_mod_cast hd_diff
    simpa [hrot] using hsub k

private lemma gcd_dvd_mod_of_modEq {m b : ℕ} {r : ℤ} (hb : 0 < b) (hmod : (m : ℤ) ≡ r [ZMOD b]) :
    0 < Int.gcd (b : ℤ) r ∧ Int.gcd (b : ℤ) r ∣ m := by
  rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
  have hm_eq : (m : ℤ) = (b : ℤ) * q + r := by linarith
  have hd_dvd : (Int.gcd (b : ℤ) r : ℤ) ∣ (m : ℤ) := by
    rw [hm_eq]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) q) (Int.gcd_dvd_right _ _)
  exact ⟨Int.gcd_pos_of_ne_zero_left r (Nat.cast_ne_zero.mpr hb.ne'),
    Int.natCast_dvd_natCast.mp hd_dvd⟩

/-- **Non-reduced ceiling-table overlay decomposition**: for $0 < b < m$ with
$m \equiv r \pmod b$ and $0 < r < b$, let $d = \gcd(b, r)$. Then
$\mathcal{M}(m, \lceil m / b \rceil)$ partitions into $d$ pairwise disjoint sets of cardinality
$m / d$, where the $k$-th set lies on `rotateChordSet (k / r) (planetDance (b / d) ((b - r) / d))`.
-/
theorem modularStitchGraph_ceil_overlay {m b : ℕ} {r : ℤ} (hb : 0 < b) (hbm : b < m)
    (hr0 : 0 < r) (hrb : r < b) (hmod : (m : ℤ) ≡ r [ZMOD b]) :
    let d : ℕ := Int.gcd (b : ℤ) r
    ∃ S : Fin d → Set (Circle × Circle),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ k : Fin d, S k) = modularStitchGraph m ⌈(m : ℝ) / (b : ℝ)⌉ ∧
      (∀ k : Fin d, (S k).Finite ∧ Set.ncard (S k) = m / d) ∧
      (∀ k : Fin d,
        S k ⊆ rotateChordSet ((k.val : ℝ) / (r : ℝ))
          (planetDance ((b : ℤ) / (d : ℤ)) (((b : ℤ) - r) / (d : ℤ)))) := by
  rcases gcd_dvd_mod_of_modEq hb hmod with ⟨hd_pos, hd_dvd_m⟩
  exact modularStitchGraph_div_overlay_aux hb (hb.trans hbm) hd_pos hd_dvd_m
    (int_gcd_sub_self_left b r) (mul_ceil_div_sub_eq hb hr0 hrb hmod) (by ring) hr0.ne'

/-- **Non-reduced floor-table overlay decomposition (repaired rotation $k / (b + r)$)**: for
$0 < b < m$ with $m \equiv r \pmod b$ and $0 < r < b$, let $d = \gcd(b, r)$. Then
$\mathcal{M}(m, \lfloor m / b \rfloor)$ partitions into $d$ pairwise disjoint sets of cardinality
$m / d$, where the $k$-th set lies on
`rotateChordSet (k / (b + r)) (planetDance (b / d) ((-r) / d))`. -/
theorem modularStitchGraph_floor_overlay {m b : ℕ} {r : ℤ} (hb : 0 < b) (hbm : b < m)
    (hr0 : 0 < r) (hrb : r < b) (hmod : (m : ℤ) ≡ r [ZMOD b]) :
    let d : ℕ := Int.gcd (b : ℤ) r
    ∃ S : Fin d → Set (Circle × Circle),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (⋃ k : Fin d, S k) = modularStitchGraph m ⌊(m : ℝ) / (b : ℝ)⌋ ∧
      (∀ k : Fin d, (S k).Finite ∧ Set.ncard (S k) = m / d) ∧
      (∀ k : Fin d,
        S k ⊆ rotateChordSet ((k.val : ℝ) / ((b : ℝ) + (r : ℝ)))
          (planetDance ((b : ℤ) / (d : ℤ)) ((-r) / (d : ℤ)))) := by
  rcases gcd_dvd_mod_of_modEq hb hmod with ⟨hd_pos, hd_dvd_m⟩
  have hgcd_nr : Int.gcd (b : ℤ) (-r) = Int.gcd (b : ℤ) r := by
    rw [Int.gcd_def, Int.natAbs_neg]; rfl
  have hrel : (b : ℤ) * ⌊(m : ℝ) / (b : ℝ)⌋ - (-r) = (m : ℤ) := by
    linear_combination mul_floor_div_add_eq hb hr0.le hrb hmod
  have hbp : (b : ℤ) + r ≠ 0 := by have : (0 : ℤ) < b := Nat.cast_pos.mpr hb; linarith
  simpa [Int.cast_add, Int.cast_natCast] using
    modularStitchGraph_div_overlay_aux hb (hb.trans hbm) hd_pos hd_dvd_m
      hgcd_nr hrel (by ring) hbp

/-- Rotating a chord set by $0$ turns is the identity. -/
@[simp]
theorem rotateChordSet_zero (S : Set (Circle × Circle)) : rotateChordSet 0 S = S := by
  ext c; simp [rotateChordSet_def]

private lemma circleTurn_surjective : Function.Surjective circleTurn := fun p ↦ by
  obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective p
  induction x using QuotientAddGroup.induction_on with | H s =>
  exact ⟨s, by simp [circleTurn_def, AddCircle.homeomorphCircle_apply]⟩

/-- Three-fold rotational symmetry of the deltoid planet dance $\mathcal{P}(2, -1)$: rotating by
$k / 3$ turns ($k \in \mathbb{Z}$) leaves $\mathcal{P}(2, -1)$ invariant. -/
theorem rotateChordSet_div_three_planetDance_two_neg_one (k : ℤ) :
    rotateChordSet ((k : ℝ) / 3) (planetDance 2 (-1)) = planetDance 2 (-1) := by
  have hgcd : Int.gcd (2 : ℤ) (-1) = 1 := by decide
  ext ⟨p, q⟩
  obtain ⟨s₁, rfl⟩ := circleTurn_surjective p
  obtain ⟨s₂, rfl⟩ := circleTurn_surjective q
  conv_rhs => rw [← rotateChordSet_zero (planetDance 2 (-1))]
  rw [mem_rotateChordSet_planetDance_iff_zsmul hgcd,
    mem_rotateChordSet_planetDance_iff_zsmul hgcd]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N - k, by push_cast at hN ⊢; linarith⟩,
    fun ⟨N, hN⟩ ↦ ⟨N + k, by push_cast at hN ⊢; linarith⟩⟩

private lemma floor_six_mul_add_three_disproof {q : ℕ} (hq : 1 ≤ q) :
    let m : ℕ := 6 * q + 3
    (0 < (6 : ℕ) ∧ 6 < m ∧ ¬ (6 ∣ m) ∧ (0 : ℤ) < 3 ∧ (3 : ℤ) < 6 ∧
      (m : ℤ) ≡ 3 [ZMOD 6] ∧ Int.gcd (6 : ℤ) 3 = 3) ∧
    (∀ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3)
      (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) = planetDance 2 (-1)) ∧
    (circleTurn (1 / (m : ℝ)), circleTurn ((⌊(m : ℝ) / 6⌋ : ℝ) / (m : ℝ))) ∈
      modularStitchGraph m ⌊(m : ℝ) / 6⌋ \
        (⋃ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3)
          (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3))) ∧
    ¬ ∃ S : Fin 3 → Set (Circle × Circle),
      (⋃ k : Fin 3, S k) = modularStitchGraph m ⌊(m : ℝ) / 6⌋ ∧
      ∀ k : Fin 3, S k ⊆ rotateChordSet ((k.val : ℝ) / 3)
        (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) := by
  set m : ℕ := 6 * q + 3 with hm_def
  have hmod : (m : ℤ) ≡ 3 [ZMOD 6] :=
    Int.modEq_iff_dvd.mpr ⟨-(q : ℤ), by push_cast [hm_def]; ring⟩
  have hrot : ∀ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3)
      (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) = planetDance 2 (-1) := fun k ↦ by
    simpa [show ((6 : ℤ) / 3) = 2 by decide, show ((-3 : ℤ) / 3) = -1 by decide] using
      rotateChordSet_div_three_planetDance_two_neg_one (k.val : ℤ)
  have hfloor : ⌊(m : ℝ) / 6⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    have hmR : (m : ℝ) = 6 * (q : ℝ) + 3 := by exact_mod_cast hm_def
    rw [hmR]; push_cast; constructor <;> linarith
  have hc_mem : (circleTurn (1 / (m : ℝ)), circleTurn ((⌊(m : ℝ) / 6⌋ : ℝ) / (m : ℝ))) ∈
      modularStitchGraph m ⌊(m : ℝ) / 6⌋ := by
    rw [modularStitchGraph_eq_geometric (by omega) ⌊(m : ℝ) / 6⌋]
    exact ⟨1, by omega, by ring_nf⟩
  have hc_not : (circleTurn (1 / (m : ℝ)), circleTurn ((⌊(m : ℝ) / 6⌋ : ℝ) / (m : ℝ))) ∉
      ⋃ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3)
        (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) := by
    simp only [Set.mem_iUnion, hrot]
    rintro ⟨_, hmem⟩
    rw [← rotateChordSet_zero (planetDance 2 (-1)),
      mem_rotateChordSet_planetDance_iff_zsmul (by decide), hfloor] at hmem
    rcases hmem with ⟨N, hN⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmR_eq : (m : ℝ) = 6 * (q : ℝ) + 3 := by exact_mod_cast hm_def
    push_cast at hN; field_simp [hmR] at hN; rw [hmR_eq] at hN
    have h3N_R : (3 : ℝ) * (N : ℝ) = -1 :=
      mul_left_cancel₀ (by positivity : (2 : ℝ) * (q : ℝ) + 1 ≠ 0) (by linarith)
    have h3N : 3 * N = -1 := by exact_mod_cast h3N_R
    omega
  exact ⟨⟨by decide, by omega, by omega, by decide, by decide, hmod, by decide⟩,
    hrot, ⟨hc_mem, hc_not⟩, fun ⟨S, hunion, hsub⟩ ↦
      hc_not (Set.iUnion_mono hsub (hunion.symm ▸ hc_mem))⟩

/-- Counterexample to the unamended $k / r$ floor rotation at $m = 15, b = 6, r = 3$ ($d = 3$):
all hypotheses of the non-reduced overlay proposition hold, yet the chord at $p = 1$ of
$\mathcal{M}(15, \lfloor 15 / 6 \rfloor)$ lies outside all three copies of $\mathcal{P}(2, -1)$
rotated by $k / 3$, so no covering decomposition with rotation $k / 3$ exists. -/
theorem not_modularStitchGraph_floor_overlay_div_r_15 :
    (0 < (6 : ℕ) ∧ 6 < 15 ∧ ¬ (6 ∣ 15) ∧ (0 : ℤ) < 3 ∧ (3 : ℤ) < 6 ∧
      (15 : ℤ) ≡ 3 [ZMOD 6] ∧ Int.gcd (6 : ℤ) 3 = 3) ∧
    (∀ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3)
      (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) = planetDance 2 (-1)) ∧
    (circleTurn (1 / (15 : ℝ)), circleTurn ((⌊(15 : ℝ) / 6⌋ : ℝ) / (15 : ℝ))) ∈
      modularStitchGraph 15 ⌊(15 : ℝ) / 6⌋ \
        (⋃ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3) (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3))) ∧
    ¬ ∃ S : Fin 3 → Set (Circle × Circle),
      (⋃ k : Fin 3, S k) = modularStitchGraph 15 ⌊(15 : ℝ) / 6⌋ ∧
      ∀ k : Fin 3, S k ⊆ rotateChordSet ((k.val : ℝ) / 3)
        (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) := by
  simpa using floor_six_mul_add_three_disproof (q := 2) (by decide)

/-- Counterexample to the unamended $k / r$ floor rotation in the large-modulus regime
$m = 207, b = 6, r = 3$ ($d = 3$): all hypotheses hold, yet the chord at $p = 1$ of
$\mathcal{M}(207, \lfloor 207 / 6 \rfloor)$ lies outside all three copies of $\mathcal{P}(2, -1)$
rotated by $k / 3$, so no covering decomposition with rotation $k / 3$ exists. -/
theorem not_modularStitchGraph_floor_overlay_div_r_207 :
    (0 < (6 : ℕ) ∧ 6 < 207 ∧ ¬ (6 ∣ 207) ∧ (0 : ℤ) < 3 ∧ (3 : ℤ) < 6 ∧
      (207 : ℤ) ≡ 3 [ZMOD 6] ∧ Int.gcd (6 : ℤ) 3 = 3) ∧
    (∀ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3)
      (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) = planetDance 2 (-1)) ∧
    (circleTurn (1 / (207 : ℝ)), circleTurn ((⌊(207 : ℝ) / 6⌋ : ℝ) / (207 : ℝ))) ∈
      modularStitchGraph 207 ⌊(207 : ℝ) / 6⌋ \
        (⋃ k : Fin 3, rotateChordSet ((k.val : ℝ) / 3) (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3))) ∧
    ¬ ∃ S : Fin 3 → Set (Circle × Circle),
      (⋃ k : Fin 3, S k) = modularStitchGraph 207 ⌊(207 : ℝ) / 6⌋ ∧
      ∀ k : Fin 3, S k ⊆ rotateChordSet ((k.val : ℝ) / 3)
        (planetDance ((6 : ℤ) / 3) ((-3 : ℤ) / 3)) := by
  simpa using floor_six_mul_add_three_disproof (q := 34) (by decide)

/-! ### Connect-the-dots synthesis -/

/-- **Connect-the-dots decomposition**: for any $m > 0$, multiplier $a \in \mathbb{Z}$, and nonzero
$\alpha \in \mathbb{Z}$ with $\beta \equiv \alpha a \pmod m$, let $g = \gcd(\alpha, \beta)$,
$\alpha_0 = \alpha / g$, $\beta_0 = \beta / g$, $d = \gcd(|\alpha|, m)$, and $m' = m / d$. Then:
1. The $\alpha$-generated sample subgroup $\{ (e^{2\pi i \alpha k / m}, e^{2\pi i a \alpha k / m})
   \mid k < m \}$ equals $\mathcal{S}_{m'}(1, a)$, has cardinality $m'$, and is contained in
   $\mathcal{P}(\alpha_0, \beta_0)$.
2. Whenever $\alpha_0 \neq \beta_0$, $\mathcal{M}(m, a)$ decomposes into $d$ pairwise disjoint
   cosets of cardinality $m'$, each contained in a rotated copy of $\mathcal{P}(\alpha_0, \beta_0)$.
-/
theorem connectTheDots_sampleSubgroup_and_overlay {m : ℕ} (hm : 0 < m) (a : ℤ) {α β : ℤ}
    (hα : α ≠ 0) (hβ : β ≡ α * a [ZMOD m]) :
    let g : ℕ := Int.gcd α β
    let α₀ : ℤ := α / (g : ℤ)
    let β₀ : ℤ := β / (g : ℤ)
    let d : ℕ := Nat.gcd α.natAbs m
    let m' : ℕ := m / d
    let H : Set (Circle × Circle) :=
      {c | ∃ k < m, c = (circleTurn ((α : ℝ) * (k : ℝ) / (m : ℝ)),
        circleTurn ((a : ℝ) * (α : ℝ) * (k : ℝ) / (m : ℝ)))}
    (H = planetDanceSampling m' 1 a ∧ Set.ncard H = m' ∧ H ⊆ planetDance α₀ β₀) ∧
      (α₀ ≠ β₀ →
        ∃ (S : Fin d → Set (Circle × Circle)) (ρ : Fin d → ℝ),
          Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
          (⋃ k : Fin d, S k) = modularStitchGraph m a ∧
          (∀ k : Fin d, (S k).Finite ∧ Set.ncard (S k) = m') ∧
          (∀ k : Fin d, S k ⊆ rotateChordSet (ρ k) (planetDance α₀ β₀))) := by
  set g : ℕ := Int.gcd α β
  set α₀ : ℤ := α / (g : ℤ)
  set β₀ : ℤ := β / (g : ℤ)
  set d : ℕ := Nat.gcd α.natAbs m with hd_def
  set m' : ℕ := m / d
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left β hα
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right α.natAbs hm
  have hm_div : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right α.natAbs m)
  have hm'_pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | hp
    · rw [h0, mul_zero] at hm_div; omega
    · exact hp
  set α' : ℤ := α / (d : ℤ)
  have hd_α : (d : ℤ) * α' = α :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left α.natAbs m))
  have hd_gcd : Int.gcd α (m : ℤ) = d := by rw [Int.gcd_def, Int.natAbs_natCast, ← hd_def]
  have hgcd_α'm' : Int.gcd α' m' = 1 := by
    have hm'_Z : (m : ℤ) / (d : ℤ) = (m' : ℤ) := by exact_mod_cast (rfl : m / d = m')
    have hcop := Int.gcd_ediv_gcd_ediv_gcd (i := α) (j := (m : ℤ)) (by rw [hd_gcd]; exact hd_pos)
    rwa [hd_gcd, hm'_Z] at hcop
  have hgcd_α₀β₀ : Int.gcd α₀ β₀ = 1 := Int.gcd_ediv_gcd_ediv_gcd (i := α) (j := β) hg_pos
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hm'R : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
  have hmR_eq : (m : ℝ) = (d : ℝ) * (m' : ℝ) := by exact_mod_cast hm_div.symm
  have hαR_eq : (α : ℝ) = (d : ℝ) * (α' : ℝ) := by exact_mod_cast hd_α.symm
  have hH_eq : {c | ∃ k < m, c = (circleTurn ((α : ℝ) * (k : ℝ) / (m : ℝ)),
      circleTurn ((a : ℝ) * (α : ℝ) * (k : ℝ) / (m : ℝ)))} = planetDanceSampling m' 1 a := by
    have hH_samp : {c | ∃ k < m, c = (circleTurn ((α : ℝ) * (k : ℝ) / (m : ℝ)),
        circleTurn ((a : ℝ) * (α : ℝ) * (k : ℝ) / (m : ℝ)))} =
        planetDanceSampling m α (α * a) := by
      ext c; simp only [Set.mem_ofPred_eq, mem_planetDanceSampling_iff]
      exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by push_cast; ring_nf
    have hgen : torusLine α (α * a) (1 / (m : ℝ)) = torusLine α' (α' * a) (1 / (m' : ℝ)) := by
      rw [torusLine_def, torusLine_def]
      congr 1 <;> congr 1 <;> { push_cast; rw [hmR_eq, hαR_eq]; field_simp [hdR, hm'R] }
    have hsubg : torusSamplingSubgroup m α (α * a) = torusSamplingSubgroup m' 1 a := by
      rw [torusSamplingSubgroup_def, hgen, ← torusSamplingSubgroup_def,
        (torusSamplingSubgroup_one_eq_mul_of_gcd_eq_one hm'_pos hgcd_α'm' a).symm]
    rw [hH_samp, ← image_torusSamplingSubgroup_eq_planetDanceSampling hm α (α * a), hsubg,
      image_torusSamplingSubgroup_eq_planetDanceSampling hm'_pos 1 a]
  have hm'_dvd_diff : (m' : ℤ) ∣ (α₀ * a - β₀) := by
    let h : ℕ := Nat.gcd g m
    have hh_pos : 0 < h := Nat.gcd_pos_of_pos_right g hm
    have hg_dvd_abs : g ∣ α.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_left α β)
    rcases (Nat.dvd_gcd ((Nat.gcd_dvd_left g m).trans hg_dvd_abs)
      (Nat.gcd_dvd_right g m) : h ∣ d) with ⟨u, hu⟩
    have hm_hu : h * (u * m') = m := by rw [← mul_assoc, ← hu, hm_div]
    have hg_α : (g : ℤ) * α₀ = α := Int.mul_ediv_cancel' (Int.gcd_dvd_left α β)
    have hg_β : (g : ℤ) * β₀ = β := Int.mul_ediv_cancel' (Int.gcd_dvd_right α β)
    rcases Int.modEq_iff_dvd.mp hβ with ⟨w, hw⟩
    have hrel : (g : ℤ) * (α₀ * a - β₀) = (m : ℤ) * w := by
      linear_combination a * hg_α - hg_β + hw
    have hcop_gh : Int.gcd ((g / h : ℕ) : ℤ) ((u * m' : ℕ) : ℤ) = 1 := by
      have hh_gcd : Int.gcd (g : ℤ) (m : ℤ) = h := by rw [Int.gcd_def]; rfl
      have hg_Z : (g : ℤ) / (h : ℤ) = ((g / h : ℕ) : ℤ) := by exact_mod_cast (rfl : g / h = g / h)
      have hm_div_h : m / h = u * m' :=
        Nat.eq_of_mul_eq_mul_left hh_pos
          (hm_hu.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_right g m)).symm).symm
      have hm_Z : (m : ℤ) / (h : ℤ) = ((u * m' : ℕ) : ℤ) := by exact_mod_cast hm_div_h
      have hcop :=
        Int.gcd_ediv_gcd_ediv_gcd (i := (g : ℤ)) (j := (m : ℤ)) (by rw [hh_gcd]; exact hh_pos)
      rwa [hh_gcd, hg_Z, hm_Z] at hcop
    have hcancel : ((u * m' : ℕ) : ℤ) ∣ ((g / h : ℕ) : ℤ) * (α₀ * a - β₀) := by
      apply Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.mpr hh_pos.ne')
      refine ⟨w, ?_⟩
      have hgZ : (h : ℤ) * ((g / h : ℕ) : ℤ) = (g : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left g m)
      have hmZ : (h : ℤ) * ((u * m' : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hm_hu
      linear_combination (α₀ * a - β₀) * hgZ + hrel - w * hmZ
    have hdvd_um' : ((u * m' : ℕ) : ℤ) ∣ (α₀ * a - β₀) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one hcancel (by rwa [Int.gcd_comm])
    exact dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd_um'
  rcases hm'_dvd_diff with ⟨q, hq⟩
  have hqR : (α₀ : ℝ) * (a : ℝ) - (β₀ : ℝ) = (m' : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hH_sub : planetDanceSampling m' 1 a ⊆ planetDance α₀ β₀ := by
    intro c hc
    rcases mem_planetDanceSampling_iff.mp hc with ⟨j, _, rfl⟩
    rw [← rotateChordSet_zero (planetDance α₀ β₀),
      mem_rotateChordSet_planetDance_iff_zsmul hgcd_α₀β₀]
    refine ⟨-q * (j : ℤ), ?_⟩
    push_cast; field_simp [hm'R]; linear_combination -(j : ℝ) * hqR
  refine ⟨⟨hH_eq,
    by rw [hH_eq, ncard_planetDanceSampling_of_gcd_eq_one hm'_pos (Int.gcd_one_left a)],
    hH_eq ▸ hH_sub⟩, fun hne ↦ ?_⟩
  have hsubR : (α₀ : ℝ) - (β₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hne)
  refine ⟨overlayCoset m' d a true,
    fun k ↦ ((q : ℝ) * (k.val : ℝ)) / ((d : ℝ) * ((α₀ : ℝ) - (β₀ : ℝ))),
    pairwise_disjoint_overlayCoset hm'_pos a true,
    by rw [iUnion_overlayCoset_eq hd_pos a true, hm_div,
      modularStitchGraph_eq_planetDanceSampling hm a],
    finite_and_ncard_overlayCoset hm'_pos a true, fun k c hc ↦ ?_⟩
  rw [overlayCoset_def] at hc
  rcases hc with ⟨j, _, rfl⟩
  simp only [↓reduceIte]
  rw [mem_rotateChordSet_planetDance_iff_zsmul hgcd_α₀β₀]
  refine ⟨-q * (j : ℤ), ?_⟩
  push_cast; field_simp [hdR, hm'R, hsubR]
  linear_combination -((j : ℝ) * (d : ℝ) + (k.val : ℝ)) * ((α₀ : ℝ) - (β₀ : ℝ)) * hqR

end Papers.arxiv_2511_14828
