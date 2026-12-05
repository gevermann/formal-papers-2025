module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunseok Kang, Doowon Koh, and Dung The Tran,
   "Raimi's theorem for the n-dimensional torus", arXiv:2512.00935 (main_revised.tex),
   https://arxiv.org/abs/2512.00935 (DOI: https://doi.org/10.1007/s40687-026-00658-3).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2512_00935.RotationMeasure

import Papers.arxiv_2512_00935.CircleRaimi

/-!
# Raimi's Theorem on Finite Cyclic Groups, Finite Abelian Groups, and Finite-Field Vector Spaces

Formalization under standard Lean axioms of the finite-group Raimi partition theorem of
Hegyvári, Pach, and Pham and its finite-field vector space specialization from Section 1 and
Section 4 of Hunseok Kang, Doowon Koh, and Dung The Tran, *Raimi's theorem for the $n$-dimensional
torus* (`arXiv:2512.00935`, `main_revised.tex`):

1. **Quantitative density and exponent thresholds** (`Papers.«arxiv-2512.00935».raimiFiniteAlpha`,
   `Papers.«arxiv-2512.00935».raimiFiniteThreshold`): explicit uniform density constant
   $\alpha(r, t) > 0$ and group-order / exponent threshold $N_0(r, t) \ge 1$ derived from the circle
   geometric partition parameters.
2. **Circle-to-$\mathbb{Z}/N\mathbb{Z}$ discretization and cyclic Raimi theorem**
   (`Papers.«arxiv-2512.00935».zmodGeomPart`,
   `Papers.«arxiv-2512.00935».exists_partition_cyclic_raimi`): lifting a finite partition of
   `ZMod N` to half-open circle arcs of length $1 / N$, rounding the continuous circle rotation
   angle upward to the grid `(1 / N) · ℤ` via the shift-retention inequality on `UnitAddCircle`,
   and transporting the resulting partition across `zmodAddCyclicAddEquiv` to any finite additive
   cyclic group of order `N ≥ raimiFiniteThreshold r t`.
3. **Coset slicing for general finite abelian groups**
   (`Papers.«arxiv-2512.00935».exists_partition_finite_abelian_raimi`,
   `Papers.«arxiv-2512.00935».exists_constants_finite_abelian_raimi`): extracting a cyclic subgroup
   `H ≤ G` of order `AddMonoid.exponent G ≥ N₀`, decomposing `G` into cosets of `H`, pigeonholing
   dense coset fibers, and establishing the `(α / t) · |G|` intersection lower bound simultaneously
   with the cyclic bound for the same `(α, N₀)`.
4. **Finite-field vector spaces and non-cyclic group witness**
   (`Papers.«arxiv-2512.00935».exists_partition_finite_field_vec_raimi`,
   `Papers.«arxiv-2512.00935».exists_alpha_finite_field_vec_raimi`,
   `Papers.«arxiv-2512.00935».exists_partition_zmod_prod_raimi`): specialization to `K^d`
   (`Fin d → K`) over any finite field `K` of characteristic at least `N₀`, together with an
   unconditional non-vacuity witness on the non-cyclic group `ZMod N × ZMod N` at
   `N = raimiFiniteThreshold 2 2`.

## Main declarations

* `Papers.«arxiv-2512.00935».raimiFiniteAlpha`,
  `Papers.«arxiv-2512.00935».raimiFiniteAlpha_def`,
  `Papers.«arxiv-2512.00935».raimiFiniteAlpha_pos`
* `Papers.«arxiv-2512.00935».raimiFiniteThreshold`,
  `Papers.«arxiv-2512.00935».raimiFiniteThreshold_def`,
  `Papers.«arxiv-2512.00935».one_le_raimiFiniteThreshold`,
  `Papers.«arxiv-2512.00935».instNeZeroRaimiFiniteThreshold`
* `Papers.«arxiv-2512.00935».zmodGeomPart`, `Papers.«arxiv-2512.00935».zmodGeomPart_def`,
  `Papers.«arxiv-2512.00935».mem_zmodGeomPart_iff`,
  `Papers.«arxiv-2512.00935».pairwise_disjoint_zmodGeomPart`,
  `Papers.«arxiv-2512.00935».iUnion_zmodGeomPart`
* `Papers.«arxiv-2512.00935».exists_partition_cyclic_raimi`
* `Papers.«arxiv-2512.00935».exists_partition_finite_abelian_raimi`
* `Papers.«arxiv-2512.00935».exists_constants_finite_abelian_raimi`
* `Papers.«arxiv-2512.00935».exists_partition_finite_field_vec_raimi`,
  `Papers.«arxiv-2512.00935».exists_alpha_finite_field_vec_raimi`
* `Papers.«arxiv-2512.00935».exists_partition_zmod_prod_raimi`

## Source correspondence

* Theorem 1.2 (`\label{thm3.1}`, Hegyvári–Pach–Pham finite cyclic and finite abelian Raimi theorem,
  `main_revised.tex`, lines 113–130): `Papers.«arxiv-2512.00935».raimiFiniteAlpha`,
  `Papers.«arxiv-2512.00935».raimiFiniteThreshold`,
  `Papers.«arxiv-2512.00935».exists_partition_cyclic_raimi`,
  `Papers.«arxiv-2512.00935».exists_partition_finite_abelian_raimi`,
  `Papers.«arxiv-2512.00935».exists_constants_finite_abelian_raimi`,
  `Papers.«arxiv-2512.00935».exists_partition_zmod_prod_raimi`.
* Section 4 (`\label{section4}`, finite-field vector space $\mathbb{F}_q^d$ specialization,
  `main_revised.tex`, lines 700–707):
  `Papers.«arxiv-2512.00935».exists_partition_finite_field_vec_raimi`,
  `Papers.«arxiv-2512.00935».exists_alpha_finite_field_vec_raimi`.
-/

public section

namespace Papers.arxiv_2512_00935

open Function MeasureTheory Set

/-! ### 1. Quantitative density and order-threshold constants -/

/-- Explicit intersection-density constant $\alpha(r, t)$ for the finite Raimi theorem: equal to
`0` when `r = 0` or `t = 0`, `1 / t` when `r = 1` and `1 ≤ t`, and
`((1 / t) / 2 ^ (r + 6)) * geomLength r (1 + 2 ^ (r + 4) * t) (r - 1)` for `2 ≤ r` and `1 ≤ t`. -/
noncomputable def raimiFiniteAlpha (r t : ℕ) : ℝ :=
  if r = 0 ∨ t = 0 then 0
  else if r = 1 then (1 : ℝ) / (t : ℝ)
  else
    (((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6)) *
      geomLength r (1 + 2 ^ (r + 4) * t) (r - 1)

/-- Definitional expansion of `Papers.«arxiv-2512.00935».raimiFiniteAlpha`. -/
theorem raimiFiniteAlpha_def (r t : ℕ) :
    raimiFiniteAlpha r t =
      if r = 0 ∨ t = 0 then 0
      else if r = 1 then (1 : ℝ) / (t : ℝ)
      else
        (((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6)) *
          geomLength r (1 + 2 ^ (r + 4) * t) (r - 1) := by
  rfl

@[simp, grind =]
theorem raimiFiniteAlpha_zero_left (t : ℕ) : raimiFiniteAlpha 0 t = 0 := by
  simp [raimiFiniteAlpha_def]

@[simp, grind =]
theorem raimiFiniteAlpha_zero_right (r : ℕ) : raimiFiniteAlpha r 0 = 0 := by
  simp [raimiFiniteAlpha_def]

/-- Evaluation of `raimiFiniteAlpha 1 t` for `1 ≤ t`. -/
theorem raimiFiniteAlpha_one_left {t : ℕ} (ht : 1 ≤ t) :
    raimiFiniteAlpha 1 t = (1 : ℝ) / (t : ℝ) := by
  have ht0 : t ≠ 0 := by omega
  simp [raimiFiniteAlpha_def, ht0]

/-- Evaluation of `raimiFiniteAlpha r t` for `2 ≤ r` and `1 ≤ t`. -/
theorem raimiFiniteAlpha_of_two_le {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    raimiFiniteAlpha r t =
      (((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6)) *
        geomLength r (1 + 2 ^ (r + 4) * t) (r - 1) := by
  have hr0 : r ≠ 0 := by omega
  have ht0 : t ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  simp [raimiFiniteAlpha_def, hr0, ht0, hr1]

/-- `raimiFiniteAlpha r t` is always nonnegative. -/
theorem raimiFiniteAlpha_nonneg (r t : ℕ) : 0 ≤ raimiFiniteAlpha r t := by
  rw [raimiFiniteAlpha_def]
  split_ifs with h0 h1
  · exact le_rfl
  · positivity
  · exact mul_nonneg (by positivity)
      (geomLength_nonneg r (1 + 2 ^ (r + 4) * t) (r - 1))

/-- For `1 ≤ r` and `1 ≤ t`, the density constant `raimiFiniteAlpha r t` is strictly positive. -/
theorem raimiFiniteAlpha_pos {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    0 < raimiFiniteAlpha r t := by
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [raimiFiniteAlpha_one_left ht]
    positivity
  · rw [raimiFiniteAlpha_of_two_le hr2 ht]
    have hk : 1 ≤ 1 + 2 ^ (r + 4) * t := Nat.le_add_right 1 _
    have hlen : 0 < geomLength r (1 + 2 ^ (r + 4) * t) (r - 1) :=
      geomLength_pos hr hk (r - 1)
    positivity

/-- Explicit order / exponent threshold $N_0(r, t)$ for the finite Raimi theorem: equal to `1` when
`r ≤ 1` or `t = 0`, and `max 1 ⌈2 / raimiFiniteAlpha r t⌉₊` otherwise. -/
noncomputable def raimiFiniteThreshold (r t : ℕ) : ℕ :=
  if r ≤ 1 ∨ t = 0 then 1
  else max 1 ⌈(2 : ℝ) / raimiFiniteAlpha r t⌉₊

/-- Definitional expansion of `Papers.«arxiv-2512.00935».raimiFiniteThreshold`. -/
theorem raimiFiniteThreshold_def (r t : ℕ) :
    raimiFiniteThreshold r t =
      if r ≤ 1 ∨ t = 0 then 1
      else max 1 ⌈(2 : ℝ) / raimiFiniteAlpha r t⌉₊ := by
  rfl

/-- `raimiFiniteThreshold r t` is always at least `1`. -/
theorem one_le_raimiFiniteThreshold (r t : ℕ) : 1 ≤ raimiFiniteThreshold r t := by
  rw [raimiFiniteThreshold_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 1 _

/-- Every threshold `raimiFiniteThreshold r t` is nonzero. -/
scoped instance instNeZeroRaimiFiniteThreshold (r t : ℕ) : NeZero (raimiFiniteThreshold r t) :=
  ⟨Nat.ne_of_gt (one_le_raimiFiniteThreshold r t)⟩

open scoped Papers.arxiv_2512_00935

private lemma raimiFiniteAlpha_le_one_of_two_le {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    raimiFiniteAlpha r t ≤ 1 := by
  rw [raimiFiniteAlpha_of_two_le hr ht]
  let k : ℕ := 1 + 2 ^ (r + 4) * t
  have hr1 : 1 ≤ r := by omega
  have hk1 : 1 ≤ k := Nat.le_add_right 1 _
  have hS : 1 ≤ geomSum r k := one_le_geomSum hr1 k
  have hk_pow : 1 ≤ (k : ℝ) ^ (r - 1) := one_le_pow₀ (Nat.one_le_cast.mpr hk1)
  have hlen_le : geomLength r k (r - 1) ≤ 1 := by
    rw [geomLength_def]
    calc (1 / geomSum r k) / (k : ℝ) ^ (r - 1)
        ≤ (1 / 1) / 1 := by gcongr
      _ = 1 := by norm_num
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 6) := one_le_pow₀ (by norm_num)
  have hcoef_le : ((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6) ≤ 1 := by
    calc ((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6)
        ≤ (1 / 1) / 1 := by gcongr
      _ = 1 := by norm_num
  have hcoef_nn : 0 ≤ ((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6) := by positivity
  nlinarith [geomLength_nonneg r k (r - 1)]

/-- For `2 ≤ r` and `1 ≤ t`, the threshold `raimiFiniteThreshold r t` is at least `2`. -/
theorem two_le_raimiFiniteThreshold {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    2 ≤ raimiFiniteThreshold r t := by
  have hcond : ¬ (r ≤ 1 ∨ t = 0) := by omega
  simp only [raimiFiniteThreshold_def, hcond, ↓reduceIte]
  have hα_pos : 0 < raimiFiniteAlpha r t := raimiFiniteAlpha_pos (by omega) ht
  have hα_le : raimiFiniteAlpha r t ≤ 1 := raimiFiniteAlpha_le_one_of_two_le hr ht
  have hdiv : (2 : ℝ) ≤ (2 : ℝ) / raimiFiniteAlpha r t := by
    rw [le_div_iff₀ hα_pos]
    linarith
  have hceil : (2 : ℝ) ≤ (⌈(2 : ℝ) / raimiFiniteAlpha r t⌉₊ : ℝ) :=
    hdiv.trans (Nat.le_ceil _)
  have hceil_nat : 2 ≤ ⌈(2 : ℝ) / raimiFiniteAlpha r t⌉₊ := by exact_mod_cast hceil
  exact hceil_nat.trans (le_max_right 1 _)

private lemma two_le_alpha_mul_of_threshold_le {r t N : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hN : raimiFiniteThreshold r t ≤ N) :
    (2 : ℝ) ≤ raimiFiniteAlpha r t * (N : ℝ) := by
  have hcond : ¬ (r ≤ 1 ∨ t = 0) := by omega
  simp only [raimiFiniteThreshold_def, hcond, ↓reduceIte] at hN
  have hceil_le : ⌈(2 : ℝ) / raimiFiniteAlpha r t⌉₊ ≤ N := (le_max_right 1 _).trans hN
  have hα_pos : 0 < raimiFiniteAlpha r t := raimiFiniteAlpha_pos (by omega) ht
  have hreal : (2 : ℝ) / raimiFiniteAlpha r t ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  rw [div_le_iff₀ hα_pos, mul_comm] at hreal
  exact hreal

/-! ### 2. Discretized geometric partition of `ZMod N` and cyclic Raimi theorem -/

/-- Discretized geometric partition piece on `ZMod N` consisting of residues `x` whose normalized
representative `(x.val : ℝ) / N` lies in `[geomEndpoint r k i, geomEndpoint r k (i + 1))`. -/
def zmodGeomPart (N r k : ℕ) (i : Fin r) : Set (ZMod N) :=
  {x : ZMod N |
    ((x.val : ℝ) / (N : ℝ)) ∈
      Set.Ico (geomEndpoint r k i) (geomEndpoint r k (i + 1))}

/-- Definitional expansion of `Papers.«arxiv-2512.00935».zmodGeomPart`. -/
theorem zmodGeomPart_def (N r k : ℕ) (i : Fin r) :
    zmodGeomPart N r k i =
      {x : ZMod N |
        ((x.val : ℝ) / (N : ℝ)) ∈
          Set.Ico (geomEndpoint r k i) (geomEndpoint r k (i + 1))} := by
  rfl

@[simp, grind =]
theorem mem_zmodGeomPart_iff {N r k : ℕ} {i : Fin r} {x : ZMod N} :
    x ∈ zmodGeomPart N r k i ↔
      geomEndpoint r k i ≤ (x.val : ℝ) / (N : ℝ) ∧
        (x.val : ℝ) / (N : ℝ) < geomEndpoint r k (i + 1) := by
  rfl

/-- Distinct pieces of `zmodGeomPart N r k` are pairwise disjoint. -/
theorem pairwise_disjoint_zmodGeomPart (N r k : ℕ) :
    Pairwise (Disjoint on zmodGeomPart N r k) := by
  intro i j hij
  change Disjoint (zmodGeomPart N r k i) (zmodGeomPart N r k j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_zmodGeomPart_iff] at hxi hxj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle : geomEndpoint r k ((i : ℕ) + 1) ≤ geomEndpoint r k j :=
      geomEndpoint_mono r k (Nat.succ_le_of_lt hlt)
    linarith
  · exact hij rfl
  · have hle : geomEndpoint r k ((j : ℕ) + 1) ≤ geomEndpoint r k i :=
      geomEndpoint_mono r k (Nat.succ_le_of_lt hgt)
    linarith

private lemma iUnion_Ico_eq_Ico (n : ℕ) {u : ℕ → ℝ} (hu : Monotone u) :
    (⋃ i : Fin n, Set.Ico (u i) (u (i + 1))) = Set.Ico (u 0) (u n) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : (⋃ i : Fin (m + 1), Set.Ico (u i) (u (i + 1))) =
        (⋃ i : Fin m, Set.Ico (u i) (u (i + 1))) ∪ Set.Ico (u m) (u (m + 1)) := by
      rw [iUnion_fin_add_one_eq_iUnion_castSucc]
      rfl
    rw [hsplit, ih, Set.Ico_union_Ico_eq_Ico (hu (Nat.zero_le m)) (hu (Nat.le_succ m))]

/-- For `1 ≤ r` and nonzero `N`, the pieces `zmodGeomPart N r k i` (`i : Fin r`) cover `ZMod N`. -/
theorem iUnion_zmodGeomPart (N : ℕ) [NeZero N] {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (⋃ i : Fin r, zmodGeomPart N r k i) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx_lt : (x.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt x)
  have hx_mem : ((x.val : ℝ) / (N : ℝ)) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_lt_one hN_pos).mpr hx_lt⟩
  rw [← geomEndpoint_zero r k, ← geomEndpoint_eq_one hr k,
    ← iUnion_Ico_eq_Ico r (geomEndpoint_mono r k)] at hx_mem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx_mem
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

private noncomputable def zmodArc (N : ℕ) (x : ZMod N) : Set UnitAddCircle :=
  arcIco ((x.val : ℝ) / (N : ℝ)) (((x.val : ℝ) + 1) / (N : ℝ))

private lemma measurableSet_zmodArc (N : ℕ) (x : ZMod N) : MeasurableSet (zmodArc N x) :=
  measurableSet_arcIco

private lemma volume_real_zmodArc (N : ℕ) [NeZero N] (x : ZMod N) :
    volume.real (zmodArc N x) = 1 / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx1 : (x.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt x)
  rw [zmodArc, volume_real_arcIco (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hN_pos.le) ((div_le_one hN_pos).mpr hx1)]
  ring

private lemma iUnion_zmodArc_eq_univ (N : ℕ) [NeZero N] :
    (⋃ x : ZMod N, zmodArc N x) = Set.univ := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) / (N : ℝ)
  have hu : Monotone u := fun a b hab ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hN_pos.le
  have hfin : (⋃ i : Fin N, arcIco (u i) (u (i + 1))) = Set.univ := by
    rw [iUnion_arcIco_eq N hu]
    dsimp only [u]
    rw [Nat.cast_zero, zero_div, div_self hN_pos.ne', arcIco_zero_one]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← hfin]
  refine Set.iUnion_subset fun i ↦ ?_
  let x : ZMod N := (i : ℕ)
  have hx_val : x.val = (i : ℕ) := ZMod.val_natCast_of_lt i.isLt
  refine Set.subset_iUnion_of_subset x ?_
  dsimp only [zmodArc, u]
  rw [hx_val, Nat.cast_add, Nat.cast_one]

private lemma arcIco_add_nat (a b : ℝ) (m : ℕ) :
    arcIco (a + (m : ℝ)) (b + (m : ℝ)) = arcIco a b := by
  have hm0 : (((m : ℕ) : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(m : ℤ), by simp⟩
  rw [← rotation_arcIco, hm0, rotation_zero, Set.image_id]

private lemma rotation_zmodArc_nat (N : ℕ) [NeZero N] (p : ℕ) (x : ZMod N) :
    rotation (((p : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) '' zmodArc N x =
      zmodArc N (x + (p : ZMod N)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let y : ZMod N := x + (p : ZMod N)
  have hy_eq : y = ((x.val + p : ℕ) : ZMod N) := by
    dsimp only [y]
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  have hy_val : y.val = (x.val + p) % N := by
    rw [hy_eq, ZMod.val_natCast]
  let q : ℕ := (x.val + p) / N
  have hdiv : x.val + p = y.val + N * q := by
    rw [hy_val, add_comm ((x.val + p) % N)]
    exact (Nat.div_add_mod (x.val + p) N).symm
  have hdiv_real : (x.val : ℝ) + (p : ℝ) = (y.val : ℝ) + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  have ha : (x.val : ℝ) / (N : ℝ) + (p : ℝ) / (N : ℝ) = (y.val : ℝ) / (N : ℝ) + (q : ℝ) := by
    field_simp [hN_ne]
    linarith
  have hb : ((x.val : ℝ) + 1) / (N : ℝ) + (p : ℝ) / (N : ℝ) =
      ((y.val : ℝ) + 1) / (N : ℝ) + (q : ℝ) := by
    field_simp [hN_ne]
    linarith
  rw [zmodArc, zmodArc, rotation_arcIco, ha, hb, arcIco_add_nat]

private lemma subsingleton_boundary_inter (N r k : ℕ) [NeZero N] (i : Fin r) :
    {y : ZMod N |
      y ∉ zmodGeomPart N r k i ∧
        (zmodArc N y ∩ geomPart r k i).Nonempty}.Subsingleton := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let u₀ : ℝ := geomEndpoint r k i
  let u₁ : ℝ := geomEndpoint r k (i + 1)
  have hu₀_nn : 0 ≤ u₀ := geomEndpoint_nonneg r k i
  have hu₁_le : u₁ ≤ 1 := geomEndpoint_le_one r k (Nat.succ_le_of_lt i.isLt)
  have h_straddle : ∀ y : ZMod N,
      y ∉ zmodGeomPart N r k i →
      (zmodArc N y ∩ geomPart r k i).Nonempty →
      (y.val : ℝ) < u₀ * (N : ℝ) ∧ u₀ * (N : ℝ) < (y.val : ℝ) + 1 := by
    intro y hy_not hne
    have hy1_le : ((y.val : ℝ) + 1) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt y))
    have hnot_disj : ¬ Disjoint (zmodArc N y) (geomPart r k i) :=
      Set.not_disjoint_iff_nonempty_inter.mpr hne
    have hy_lt_u₁ : (y.val : ℝ) / (N : ℝ) < u₁ := by
      by_contra hge
      push Not at hge
      refine hnot_disj ?_
      rw [zmodArc, geomPart_def]
      exact (disjoint_arcIco_of_le hu₀_nn hge hy1_le).symm
    have hy_lt_u₀ : (y.val : ℝ) / (N : ℝ) < u₀ := by
      by_contra hge
      push Not at hge
      exact hy_not (mem_zmodGeomPart_iff.mpr ⟨hge, hy_lt_u₁⟩)
    have hu₀_lt_y1 : u₀ < ((y.val : ℝ) + 1) / (N : ℝ) := by
      by_contra hle
      push Not at hle
      refine hnot_disj ?_
      rw [zmodArc, geomPart_def]
      exact disjoint_arcIco_of_le (by positivity) hle hu₁_le
    exact ⟨(div_lt_iff₀ hN_pos).mp hy_lt_u₀, (lt_div_iff₀ hN_pos).mp hu₀_lt_y1⟩
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨hy₁_lo, hy₁_hi⟩ := h_straddle y₁ hy₁.1 hy₁.2
  obtain ⟨hy₂_lo, hy₂_hi⟩ := h_straddle y₂ hy₂.1 hy₂.2
  have h12 : y₁.val < y₂.val + 1 := by
    have hreal : (y₁.val : ℝ) < (y₂.val : ℝ) + 1 := hy₁_lo.trans hy₂_hi
    exact_mod_cast hreal
  have h21 : y₂.val < y₁.val + 1 := by
    have hreal : (y₂.val : ℝ) < (y₁.val : ℝ) + 1 := hy₂_lo.trans hy₁_hi
    exact_mod_cast hreal
  exact ZMod.val_injective N (by omega)

private lemma two_mul_alpha_le_circle_bound {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (i : Fin r) :
    let k := 1 + 2 ^ (r + 4) * t
    2 * raimiFiniteAlpha r t ≤
      ((1 : ℝ) / (t : ℝ)) / 2 ^ ((i : ℕ) + 6) * geomLength r k i := by
  intro k
  rw [raimiFiniteAlpha_of_two_le hr ht]
  have htwo_alpha :
      2 * ((((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 6)) * geomLength r k (r - 1)) =
        (((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 5)) * geomLength r k (r - 1) := by
    ring
  rw [htwo_alpha]
  have hi_exp : (i : ℕ) + 6 ≤ r + 5 := by
    have := i.isLt
    omega
  have hpow_le : ((1 : ℝ) / (t : ℝ)) / 2 ^ (r + 5) ≤ ((1 : ℝ) / (t : ℝ)) / 2 ^ ((i : ℕ) + 6) := by
    gcongr
    norm_num
  have hlen_le : geomLength r k (r - 1) ≤ geomLength r k i := by
    have hsplit : r - 1 = (i : ℕ) + (r - 1 - (i : ℕ)) := by
      have := i.isLt
      omega
    rw [hsplit, geomLength_add]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.le_add_right 1 _)
    have hpow_le_one : (1 / (k : ℝ)) ^ (r - 1 - (i : ℕ)) ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one (zero_lt_one.trans_le hk1) |>.mpr hk1)
    calc geomLength r k i * (1 / (k : ℝ)) ^ (r - 1 - (i : ℕ))
        ≤ geomLength r k i * 1 :=
          mul_le_mul_of_nonneg_left hpow_le_one (geomLength_nonneg r k i)
      _ = geomLength r k i := mul_one _
  exact mul_le_mul hpow_le hlen_le (geomLength_nonneg r k (r - 1)) (by positivity)

private lemma exists_partition_zmod_raimi_two_le {N r t : ℕ} [NeZero N]
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hN : raimiFiniteThreshold r t ≤ N) :
    ∃ E : Fin r → Set (ZMod N),
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set (ZMod N),
        (⋃ j, F j) = Set.univ →
        ∃ (m : Fin t) (h : ZMod N),
          ∀ i : Fin r,
            raimiFiniteAlpha r t * (N : ℝ) ≤ (((· + h) '' F m ∩ E i).ncard : ℝ) := by
  classical
  let k : ℕ := 1 + 2 ^ (r + 4) * t
  have hr1 : 1 ≤ r := by omega
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨zmodGeomPart N r k, pairwise_disjoint_zmodGeomPart N r k,
    iUnion_zmodGeomPart N hr1 k, fun F hF_univ ↦ ?_⟩
  let F_lift : Fin t → Set UnitAddCircle := fun j ↦ ⋃ x ∈ F j, zmodArc N x
  have hF_meas : ∀ j : Fin t, MeasurableSet (F_lift j) := fun j ↦
    (Set.toFinite (F j)).measurableSet_biUnion fun x _ ↦ measurableSet_zmodArc N x
  have hF_cov : (Set.univ : Set UnitAddCircle) ⊆ ⋃ j : Fin t, F_lift j := by
    intro z _
    have hz : z ∈ ⋃ x : ZMod N, zmodArc N x := by
      rw [iUnion_zmodArc_eq_univ N]
      exact Set.mem_univ z
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    have hx_univ : x ∈ ⋃ j : Fin t, F j := hF_univ ▸ Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx_univ
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion hj hx⟩
  obtain ⟨m, θ, hmθ⟩ :=
    exists_rotation_geomPart_lower_bound hr ht le_rfl F_lift hF_meas hF_cov
  have hθ_mem : θ ∈ arcIco 0 1 := by
    rw [arcIco_zero_one]
    exact Set.mem_univ θ
  rw [arcIco_def] at hθ_mem
  obtain ⟨ϑ, ⟨hϑ0, _⟩, hϑ_eq⟩ := hθ_mem
  let q : ℕ := ⌊ϑ * (N : ℝ)⌋₊
  let δ_up : ℝ := ((q + 1 : ℕ) : ℝ) / (N : ℝ) - ϑ
  have hq_le : (q : ℝ) ≤ ϑ * (N : ℝ) := Nat.floor_le (by positivity)
  have hq_gt : ϑ * (N : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (ϑ * (N : ℝ))
  have hδ_nonneg : 0 ≤ δ_up := by
    dsimp only [δ_up]
    rw [Nat.cast_add, Nat.cast_one, sub_nonneg, le_div_iff₀ hN_pos]
    exact hq_gt.le
  have hδ_le : δ_up ≤ 1 / (N : ℝ) := by
    dsimp only [δ_up]
    rw [Nat.cast_add, Nat.cast_one, sub_le_iff_le_add, div_le_iff₀ hN_pos]
    have hmul : (1 / (N : ℝ) + ϑ) * (N : ℝ) = 1 + ϑ * (N : ℝ) := by
      field_simp [hN_pos.ne']
    linarith
  let θ_up : UnitAddCircle := ((((q + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)
  have hθ_add : θ + (δ_up : UnitAddCircle) = θ_up := by
    have hcoe : (ϑ : UnitAddCircle) = θ := hϑ_eq
    rw [← hcoe, ← AddCircle.coe_add]
    dsimp only [δ_up, θ_up]
    congr 1
    ring
  let h : ZMod N := ((q + 1 : ℕ) : ZMod N)
  refine ⟨m, h, fun i ↦ ?_⟩
  have hlb_circle :
      2 * raimiFiniteAlpha r t ≤
        volume.real (rotation θ '' F_lift m ∩ geomPart r k i) :=
    (two_mul_alpha_le_circle_bound hr ht i).trans (hmθ i)
  have hret :=
    volume_real_inter_geomPart_sub_le_rotation (k := k) i
      (rotation θ '' F_lift m) hδ_nonneg
  rw [← rotation_add_image, hθ_add] at hret
  have hlb_up :
      2 * raimiFiniteAlpha r t - 1 / (N : ℝ) ≤
        volume.real (rotation θ_up '' F_lift m ∩ geomPart r k i) :=
    by linarith
  let S : Set (ZMod N) := (· + h) '' F m
  have hrot_lift : rotation θ_up '' F_lift m = ⋃ y ∈ S, zmodArc N y := by
    dsimp only [F_lift, S, θ_up, h]
    rw [Set.image_iUnion₂, Set.biUnion_image]
    refine Set.iUnion₂_congr fun x _ ↦ rotation_zmodArc_nat N (q + 1) x
  let G_in : Set (ZMod N) := S ∩ zmodGeomPart N r k i
  let B : Set (ZMod N) :=
    {y : ZMod N | y ∈ S ∧ y ∉ zmodGeomPart N r k i ∧
      (zmodArc N y ∩ geomPart r k i).Nonempty}
  have hsub_cov :
      rotation θ_up '' F_lift m ∩ geomPart r k i ⊆
        (⋃ y ∈ G_in.toFinset, zmodArc N y) ∪ (⋃ y ∈ B.toFinset, zmodArc N y) := by
    rw [hrot_lift, Set.iUnion₂_inter]
    refine Set.iUnion₂_subset fun y hyS z hz ↦ ?_
    by_cases hyE : y ∈ zmodGeomPart N r k i
    · exact Or.inl (Set.mem_biUnion (Set.mem_toFinset.mpr ⟨hyS, hyE⟩) hz.1)
    · have hB : y ∈ B := ⟨hyS, hyE, ⟨z, hz⟩⟩
      exact Or.inr (Set.mem_biUnion (Set.mem_toFinset.mpr hB) hz.1)
  have hmeas_Gin :
      volume.real (⋃ y ∈ G_in.toFinset, zmodArc N y) ≤ (G_in.ncard : ℝ) * (1 / (N : ℝ)) := by
    calc volume.real (⋃ y ∈ G_in.toFinset, zmodArc N y)
        ≤ ∑ y ∈ G_in.toFinset, volume.real (zmodArc N y) :=
          measureReal_biUnion_finset_le G_in.toFinset (zmodArc N)
      _ = ∑ _y ∈ G_in.toFinset, (1 / (N : ℝ)) :=
          Finset.sum_congr rfl fun y _ ↦ volume_real_zmodArc N y
      _ = (G_in.ncard : ℝ) * (1 / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
  have hB_le_one : B.ncard ≤ 1 := by
    have hB_sub : B.Subsingleton :=
      (subsingleton_boundary_inter N r k i).anti fun _ hy ↦ ⟨hy.2.1, hy.2.2⟩
    exact (Set.ncard_le_one_iff (Set.toFinite B)).mpr fun ha hb ↦ hB_sub ha hb
  have hmeas_B : volume.real (⋃ y ∈ B.toFinset, zmodArc N y) ≤ 1 / (N : ℝ) := by
    calc volume.real (⋃ y ∈ B.toFinset, zmodArc N y)
        ≤ ∑ y ∈ B.toFinset, volume.real (zmodArc N y) :=
          measureReal_biUnion_finset_le B.toFinset (zmodArc N)
      _ = ∑ _y ∈ B.toFinset, (1 / (N : ℝ)) :=
          Finset.sum_congr rfl fun y _ ↦ volume_real_zmodArc N y
      _ = (B.ncard : ℝ) * (1 / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ 1 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB_le_one) (by positivity)
      _ = 1 / (N : ℝ) := one_mul _
  have hub_up :
      volume.real (rotation θ_up '' F_lift m ∩ geomPart r k i) ≤
        (G_in.ncard : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) :=
    (measureReal_mono hsub_cov).trans
      ((measureReal_union_le _ _).trans (add_le_add hmeas_Gin hmeas_B))
  have hcomb : 2 * raimiFiniteAlpha r t - 1 / (N : ℝ) ≤
      (G_in.ncard : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) :=
    hlb_up.trans hub_up
  have hmul_N : 2 * raimiFiniteAlpha r t * (N : ℝ) - 1 ≤ (G_in.ncard : ℝ) + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hN_pos.le
    have hL : (2 * raimiFiniteAlpha r t - 1 / (N : ℝ)) * (N : ℝ) =
        2 * raimiFiniteAlpha r t * (N : ℝ) - 1 := by
      field_simp [hN_pos.ne']
    have hR : ((G_in.ncard : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ)) * (N : ℝ) =
        (G_in.ncard : ℝ) + 1 := by
      field_simp [hN_pos.ne']
    linarith
  have hN_thresh : (2 : ℝ) ≤ raimiFiniteAlpha r t * (N : ℝ) :=
    two_le_alpha_mul_of_threshold_le hr ht hN
  linarith

private lemma exists_dense_cover_piece {X : Type*} [Finite X] {t : ℕ} (ht : 1 ≤ t)
    (F : Fin t → Set X) (hF_univ : (⋃ j, F j) = Set.univ) :
    ∃ m : Fin t, (Nat.card X : ℝ) / (t : ℝ) ≤ ((F m).ncard : ℝ) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hcard_le : Nat.card X ≤ ∑ j : Fin t, (F j).ncard := by
    have huniv :
        (Finset.univ : Finset X) = Finset.univ.biUnion (fun j : Fin t ↦ (F j).toFinset) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
      exact Set.mem_iUnion.mp (hF_univ ▸ Set.mem_univ x)
    calc Nat.card X = (Finset.univ : Finset X).card := by
          rw [Nat.card_eq_fintype_card, Finset.card_univ]
      _ = (Finset.univ.biUnion (fun j : Fin t ↦ (F j).toFinset)).card :=
          congrArg Finset.card huniv
      _ ≤ ∑ j : Fin t, ((F j).toFinset).card := Finset.card_biUnion_le
      _ = ∑ j : Fin t, (F j).ncard :=
          Finset.sum_congr rfl fun j _ ↦ (Set.ncard_eq_toFinset_card' (F j)).symm
  have hsum_real :
      ∑ _j ∈ (Finset.univ : Finset (Fin t)), ((Nat.card X : ℝ) / (t : ℝ)) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin t)), ((F j).ncard : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ ht_pos.ne']
    exact_mod_cast hcard_le
  obtain ⟨m, -, hm⟩ := Finset.exists_le_of_sum_le ⟨⟨0, ht⟩, Finset.mem_univ _⟩ hsum_real
  exact ⟨m, hm⟩

/-- **Finite cyclic Raimi partition theorem** (cyclic case of Hegyvári–Pach–Pham): for `1 ≤ r`,
`1 ≤ t`, and any finite additive cyclic group `G` with `raimiFiniteThreshold r t ≤ Nat.card G`,
there exists an `r`-element partition `E` of `G` such that for every `t`-element partition `F` of
`G`, some translate `(· + h) '' F m` intersects every piece `E i` in at least
`raimiFiniteAlpha r t * Nat.card G` elements. -/
theorem exists_partition_cyclic_raimi {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G]
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hG : raimiFiniteThreshold r t ≤ Nat.card G) :
    ∃ E : Fin r → Set G,
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set G,
        Pairwise (Disjoint on F) →
        (⋃ j, F j) = Set.univ →
        ∃ (m : Fin t) (h : G),
          ∀ i : Fin r,
            raimiFiniteAlpha r t * (Nat.card G : ℝ) ≤ (((· + h) '' F m ∩ E i).ncard : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨fun _ ↦ Set.univ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, ?_⟩
    · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩
    · rintro F - hF_univ
      obtain ⟨m, hm⟩ := exists_dense_cover_piece ht F hF_univ
      refine ⟨m, 0, fun _ ↦ ?_⟩
      rw [raimiFiniteAlpha_one_left ht]
      have himg : (· + (0 : G)) '' F m ∩ Set.univ = F m := by simp
      rw [himg]
      linarith [hm, show ((1 : ℝ) / (t : ℝ)) * (Nat.card G : ℝ) = (Nat.card G : ℝ) / (t : ℝ) by
        ring]
  · let N : ℕ := Nat.card G
    have hN_pos : 1 ≤ N := (one_le_raimiFiniteThreshold r t).trans hG
    let _ : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
    obtain ⟨E₀, hE₀_disj, hE₀_univ, hE₀_raimi⟩ :=
      exists_partition_zmod_raimi_two_le (N := N) hr2 ht hG
    let e : ZMod N ≃+ G := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)
    let E : Fin r → Set G := fun i ↦ e '' E₀ i
    refine ⟨E, ?_, ?_, ?_⟩
    · intro i j hij
      exact Set.disjoint_image_of_injective e.injective (hE₀_disj hij)
    · refine Set.eq_univ_of_forall fun x ↦ ?_
      have hx : e.symm x ∈ ⋃ i, E₀ i := hE₀_univ ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, e.symm x, hi, e.apply_symm_apply x⟩
    · rintro F - hF_univ
      let F₀ : Fin t → Set (ZMod N) := fun j ↦ e ⁻¹' F j
      have hF₀_univ : (⋃ j, F₀ j) = Set.univ := by
        refine Set.eq_univ_of_forall fun z ↦ ?_
        have hz : e z ∈ ⋃ j, F j := hF_univ ▸ Set.mem_univ (e z)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
      obtain ⟨m, h₀, hm₀⟩ := hE₀_raimi F₀ hF₀_univ
      refine ⟨m, e h₀, fun i ↦ ?_⟩
      have himg_eq :
          e '' ((· + h₀) '' F₀ m ∩ E₀ i) = (· + e h₀) '' F m ∩ E i := by
        ext y
        constructor
        · rintro ⟨z, ⟨⟨w, hw, hwz⟩, hzE⟩, rfl⟩
          exact ⟨⟨e w, hw, by rw [← hwz, map_add]⟩, z, hzE, rfl⟩
        · rintro ⟨⟨x, hxF, rfl⟩, ⟨z, hzE, hzeq⟩⟩
          have hwh : e.symm x + h₀ = z := by
            apply e.injective
            rw [map_add, e.apply_symm_apply, hzeq]
          refine ⟨z, ⟨⟨e.symm x, ?_, hwh⟩, hzE⟩, hzeq⟩
          change e (e.symm x) ∈ F m
          rwa [e.apply_symm_apply]
      rw [← himg_eq, Set.ncard_image_of_injective _ e.injective]
      exact hm₀ i

/-! ### 3. Coset slicing for finite abelian groups and combined Hegyvári–Pach–Pham theorem -/

/-- **Finite abelian Raimi partition theorem** (abelian case of Hegyvári–Pach–Pham): for `1 ≤ r`,
`1 ≤ t`, and any finite additive abelian group `G` with
`raimiFiniteThreshold r t ≤ AddMonoid.exponent G`, there exists an `r`-element partition `E` of `G`
such that for every `t`-element partition `F` of `G`, some translate `(· + h) '' F m` intersects
every piece `E i` in at least `(raimiFiniteAlpha r t / t) * Nat.card G` elements. -/
theorem exists_partition_finite_abelian_raimi {G : Type*} [AddCommGroup G] [Finite G]
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hexp : raimiFiniteThreshold r t ≤ AddMonoid.exponent G) :
    ∃ E : Fin r → Set G,
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set G,
        Pairwise (Disjoint on F) →
        (⋃ j, F j) = Set.univ →
        ∃ (m : Fin t) (h : G),
          ∀ i : Fin r,
            (raimiFiniteAlpha r t / (t : ℝ)) * (Nat.card G : ℝ) ≤
              (((· + h) '' F m ∩ E i).ncard : ℝ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨g₀, -, hg₀⟩ :=
    Finset.mem_image.mp
      (Finset.max'_mem ((Finset.univ : Finset G).image addOrderOf) ⟨1, by simp⟩)
  have hg₀_ord : addOrderOf g₀ = AddMonoid.exponent G :=
    hg₀.trans AddMonoid.exponent_eq_max'_addOrderOf.symm
  let H : AddSubgroup G := AddSubgroup.zmultiples g₀
  have hH_card_eq : Nat.card H = AddMonoid.exponent G := by
    rw [← hg₀_ord]
    exact Nat.card_zmultiples g₀
  have hH_thresh : raimiFiniteThreshold r t ≤ Nat.card H := hH_card_eq.symm ▸ hexp
  obtain ⟨E_H, hE_H_disj, hE_H_univ, hE_H_raimi⟩ :=
    exists_partition_cyclic_raimi (G := H) hr ht hH_thresh
  let sec : (G ⧸ H) → G := Quotient.out
  have hsec_mk : ∀ q : G ⧸ H, QuotientAddGroup.mk (sec q) = q := Quotient.out_eq
  let e : H × (G ⧸ H) ≃ G :=
    { toFun := fun p ↦ (p.1 : G) + sec p.2
      invFun := fun x ↦
        (⟨x - sec (QuotientAddGroup.mk x), by
            rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hsec_mk, sub_self]⟩,
          QuotientAddGroup.mk x)
      left_inv := fun ⟨y, q⟩ ↦ by
        have hmk : QuotientAddGroup.mk ((y : G) + sec q) = q := by
          have hy0 : QuotientAddGroup.mk (y : G) = (0 : G ⧸ H) := by
            rw [QuotientAddGroup.eq_zero_iff]
            exact y.2
          rw [QuotientAddGroup.mk_add, hy0, zero_add, hsec_mk]
        ext
        · dsimp only
          rw [hmk, add_sub_cancel_right]
        · exact hmk
      right_inv := fun x ↦ sub_add_cancel x _ }
  have he_shift : ∀ (y h_H : H) (q : G ⧸ H), e (y + h_H, q) = e (y, q) + (h_H : G) := by
    intro y h_H q
    change ((y + h_H : H) : G) + sec q = ((y : G) + sec q) + (h_H : G)
    rw [AddSubgroup.coe_add, add_right_comm]
  let E : Fin r → Set G := fun i ↦ e '' (E_H i ×ˢ Set.univ)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_image_of_injective e.injective ?_
    rw [Set.disjoint_left]
    intro p hpi hpj
    exact Set.disjoint_left.mp (hE_H_disj hij) hpi.1 hpj.1
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have hy : (e.symm x).1 ∈ ⋃ i, E_H i := hE_H_univ ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨i, e.symm x, ⟨hi, Set.mem_univ _⟩, e.apply_symm_apply x⟩
  · rintro F - hF_univ
    let A (j : Fin t) (y : H) : Set (G ⧸ H) := {q : G ⧸ H | e (y, q) ∈ F j}
    have hA_univ : ∀ y : H, (⋃ j : Fin t, A j y) = Set.univ := fun y ↦ by
      refine Set.eq_univ_of_forall fun q ↦ ?_
      have hx : e (y, q) ∈ ⋃ j : Fin t, F j := hF_univ ▸ Set.mem_univ _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    let denseJ (y : H) : Finset (Fin t) :=
      Finset.univ.filter fun j : Fin t ↦ (Nat.card (G ⧸ H) : ℝ) / (t : ℝ) ≤ ((A j y).ncard : ℝ)
    have hdenseJ_ne : ∀ y : H, (denseJ y).Nonempty := fun y ↦ by
      obtain ⟨j, hj⟩ := exists_dense_cover_piece ht (fun j ↦ A j y) (hA_univ y)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let bestJ (y : H) : Fin t := (denseJ y).min' (hdenseJ_ne y)
    let C_set : Fin t → Set H := fun j ↦ {y : H | bestJ y = j}
    have hC_disj : Pairwise (Disjoint on C_set) := by
      intro j₁ j₂ hj
      change Disjoint (C_set j₁) (C_set j₂)
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      exact hj (hy₁.symm.trans hy₂)
    have hC_univ : (⋃ j : Fin t, C_set j) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ⟨bestJ y, rfl⟩
    obtain ⟨m, h_H, hm_H⟩ := hE_H_raimi C_set hC_disj hC_univ
    refine ⟨m, (h_H : G), fun i ↦ ?_⟩
    let Y_i : Set H := {y : H | y ∈ C_set m ∧ y + h_H ∈ E_H i}
    have hY_img : (· + h_H) '' Y_i = (· + h_H) '' C_set m ∩ E_H i := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyC, hyE⟩, rfl⟩
        exact ⟨⟨y, hyC, rfl⟩, hyE⟩
      · rintro ⟨⟨y, hyC, rfl⟩, hzE⟩
        exact ⟨y, ⟨hyC, hzE⟩, rfl⟩
    have hY_lb : raimiFiniteAlpha r t * (Nat.card H : ℝ) ≤ (Y_i.ncard : ℝ) := by
      have hcard_eq : Y_i.ncard = ((· + h_H) '' C_set m ∩ E_H i).ncard := by
        rw [← hY_img, Set.ncard_image_of_injective Y_i (add_left_injective h_H)]
      rw [hcard_eq]
      exact hm_H i
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    let fiber (y : H) : Finset (H × (G ⧸ H)) :=
      (A m y).toFinset.map ⟨fun q ↦ (y, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let W_fin : Finset (H × (G ⧸ H)) := Y_i.toFinset.biUnion fiber
    have hfiber_disj : (Y_i.toFinset : Set H).PairwiseDisjoint fiber := by
      intro y₁ _ y₂ _ hy
      change Disjoint (fiber y₁) (fiber y₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨q₁, -, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨q₂, -, hq⟩
      exact hy (Prod.mk.inj hq).1.symm
    have hW_card : (W_fin.card : ℝ) = ∑ y ∈ Y_i.toFinset, ((A m y).ncard : ℝ) := by
      rw [Finset.card_biUnion hfiber_disj, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [fiber]
      rw [Finset.card_map, ← Set.ncard_eq_toFinset_card']
    have hW_lb :
        (Y_i.ncard : ℝ) * ((Nat.card (G ⧸ H) : ℝ) / (t : ℝ)) ≤ (W_fin.card : ℝ) := by
      rw [hW_card]
      calc (Y_i.ncard : ℝ) * ((Nat.card (G ⧸ H) : ℝ) / (t : ℝ))
          = ∑ _y ∈ Y_i.toFinset, ((Nat.card (G ⧸ H) : ℝ) / (t : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
        _ ≤ ∑ y ∈ Y_i.toFinset, ((A m y).ncard : ℝ) := by
              refine Finset.sum_le_sum fun y hy ↦ ?_
              have hyC : bestJ y = m := (Set.mem_toFinset.mp hy).1
              have hmem : m ∈ denseJ y := hyC ▸ Finset.min'_mem (denseJ y) (hdenseJ_ne y)
              exact (Finset.mem_filter.mp hmem).2
    let φ : H × (G ⧸ H) → G := fun p ↦ e (p.1 + h_H, p.2)
    have hφ_inj : Function.Injective φ := by
      intro p₁ p₂ hp
      have heq := e.injective hp
      exact Prod.ext (add_left_injective h_H (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
    have hφ_sub : φ '' (W_fin : Set (H × (G ⧸ H))) ⊆ (· + (h_H : G)) '' F m ∩ E i := by
      rintro _ ⟨p, hp, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp) with ⟨y, hy, hpf⟩
      rcases Finset.mem_map.mp hpf with ⟨q, hqA, rfl⟩
      have hyY : y ∈ Y_i := Set.mem_toFinset.mp hy
      have hqF : e (y, q) ∈ F m := (Set.mem_toFinset (s := A m y)).mp hqA
      refine ⟨⟨e (y, q), hqF, (he_shift y h_H q).symm⟩, ?_⟩
      exact ⟨(y + h_H, q), ⟨hyY.2, Set.mem_univ q⟩, rfl⟩
    have hW_le_target : W_fin.card ≤ ((· + (h_H : G)) '' F m ∩ E i).ncard := by
      calc W_fin.card = (W_fin : Set (H × (G ⧸ H))).ncard := (Set.ncard_coe_finset W_fin).symm
        _ = (φ '' (W_fin : Set (H × (G ⧸ H)))).ncard :=
            (Set.ncard_image_of_injective _ hφ_inj).symm
        _ ≤ ((· + (h_H : G)) '' F m ∩ E i).ncard := Set.ncard_le_ncard hφ_sub
    have hG_card : (Nat.card G : ℝ) = (Nat.card (G ⧸ H) : ℝ) * (Nat.card H : ℝ) := by
      exact_mod_cast AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    calc (raimiFiniteAlpha r t / (t : ℝ)) * (Nat.card G : ℝ)
        = (raimiFiniteAlpha r t * (Nat.card H : ℝ)) * ((Nat.card (G ⧸ H) : ℝ) / (t : ℝ)) := by
            rw [hG_card]
            ring
      _ ≤ (Y_i.ncard : ℝ) * ((Nat.card (G ⧸ H) : ℝ) / (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hY_lb (by positivity)
      _ ≤ (W_fin.card : ℝ) := hW_lb
      _ ≤ (((· + (h_H : G)) '' F m ∩ E i).ncard : ℝ) := by exact_mod_cast hW_le_target

/-- **Hegyvári–Pach–Pham finite Raimi theorem**: for `1 ≤ r` and `1 ≤ t`, there exist uniform
constants `α > 0` and `N₀ : ℕ` such that every finite additive cyclic group `G` of order at least
`N₀` admits an `r`-partition intersected in density at least `α` by a translate of every
`t`-partition, and every finite additive abelian group `G` of exponent at least `N₀` admits an
`r`-partition intersected in density at least `α / t` by a translate of every `t`-partition. -/
theorem exists_constants_finite_abelian_raimi.{u} {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ (α : ℝ) (N₀ : ℕ), 0 < α ∧
      (∀ (G : Type u) [AddCommGroup G] [Finite G] [IsAddCyclic G],
        N₀ ≤ Nat.card G →
        ∃ E : Fin r → Set G,
          Pairwise (Disjoint on E) ∧
          (⋃ i, E i) = Set.univ ∧
          ∀ F : Fin t → Set G,
            Pairwise (Disjoint on F) →
            (⋃ j, F j) = Set.univ →
            ∃ (m : Fin t) (h : G),
              ∀ i : Fin r, α * (Nat.card G : ℝ) ≤ (((· + h) '' F m ∩ E i).ncard : ℝ)) ∧
      (∀ (G : Type u) [AddCommGroup G] [Finite G],
        N₀ ≤ AddMonoid.exponent G →
        ∃ E : Fin r → Set G,
          Pairwise (Disjoint on E) ∧
          (⋃ i, E i) = Set.univ ∧
          ∀ F : Fin t → Set G,
            Pairwise (Disjoint on F) →
            (⋃ j, F j) = Set.univ →
            ∃ (m : Fin t) (h : G),
              ∀ i : Fin r,
                (α / (t : ℝ)) * (Nat.card G : ℝ) ≤ (((· + h) '' F m ∩ E i).ncard : ℝ)) :=
  ⟨raimiFiniteAlpha r t, raimiFiniteThreshold r t, raimiFiniteAlpha_pos hr ht,
    fun G _ _ _ hN ↦ exists_partition_cyclic_raimi (G := G) hr ht hN,
    fun G _ _ hexp ↦ exists_partition_finite_abelian_raimi (G := G) hr ht hexp⟩

/-! ### 4. Finite-field vector space specialization and non-cyclic product witness -/

/-- **Finite-field vector space Raimi theorem**: for any finite field `K`, dimension `1 ≤ d`,
partition parameters `1 ≤ r` and `1 ≤ t`, and characteristic
`raimiFiniteThreshold r t ≤ ringChar K`, the vector space `Fin d → K` admits an `r`-element
partition `E` such that for every `t`-element partition `F` of `Fin d → K`, some translate
`(· + h) '' F m` intersects every piece `E i` in at least
`(raimiFiniteAlpha r t / t) * (Nat.card K) ^ d` vectors. -/
theorem exists_partition_finite_field_vec_raimi {K : Type*} [Field K] [Finite K]
    {d r t : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hchar : raimiFiniteThreshold r t ≤ ringChar K) :
    ∃ E : Fin r → Set (Fin d → K),
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set (Fin d → K),
        Pairwise (Disjoint on F) →
        (⋃ j, F j) = Set.univ →
        ∃ (m : Fin t) (h : Fin d → K),
          ∀ i : Fin r,
            (raimiFiniteAlpha r t / (t : ℝ)) * (Nat.card K : ℝ) ^ d ≤
              (((· + h) '' F m ∩ E i).ncard : ℝ) := by
  have hexp_eq : AddMonoid.exponent (Fin d → K) = ringChar K := by
    rw [ringChar_eq_addMonoidExponent K, AddMonoid.exponent_pi]
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun _ _ ↦ dvd_rfl) ?_
    exact Finset.dvd_lcm (Finset.mem_univ ⟨0, hd⟩)
  have hexp_ge : raimiFiniteThreshold r t ≤ AddMonoid.exponent (Fin d → K) :=
    hexp_eq.symm ▸ hchar
  obtain ⟨E, hE_disj, hE_univ, hE_raimi⟩ :=
    exists_partition_finite_abelian_raimi (G := Fin d → K) hr ht hexp_ge
  have hcard : (Nat.card (Fin d → K) : ℝ) = (Nat.card K : ℝ) ^ d := by
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow]
  refine ⟨E, hE_disj, hE_univ, fun F hF_disj hF_univ ↦ ?_⟩
  obtain ⟨m, h, hmh⟩ := hE_raimi F hF_disj hF_univ
  refine ⟨m, h, fun i ↦ ?_⟩
  rw [← hcard]
  exact hmh i

/-- **Existential-constant finite-field vector space Raimi theorem** (Section 4 of Kang–Koh–Tran,
`main_revised.tex`, lines 700–707): for any finite field `K`, dimension `1 ≤ d`, partition
parameters `1 ≤ r` and `1 ≤ t`, and characteristic `raimiFiniteThreshold r t ≤ ringChar K`, there
exists `α > 0` and an `r`-element partition `E` of `Fin d → K` such that for every `t`-element
partition `F` of `Fin d → K`, some translate `(· + h) '' F m` intersects every piece `E i` in at
least `α * (Nat.card K) ^ d` vectors. -/
theorem exists_alpha_finite_field_vec_raimi {K : Type*} [Field K] [Finite K]
    {d r t : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hchar : raimiFiniteThreshold r t ≤ ringChar K) :
    ∃ α : ℝ, 0 < α ∧
      ∃ E : Fin r → Set (Fin d → K),
        Pairwise (Disjoint on E) ∧
        (⋃ i, E i) = Set.univ ∧
        ∀ F : Fin t → Set (Fin d → K),
          Pairwise (Disjoint on F) →
          (⋃ j, F j) = Set.univ →
          ∃ (m : Fin t) (h : Fin d → K),
            ∀ i : Fin r,
              α * (Nat.card K : ℝ) ^ d ≤ (((· + h) '' F m ∩ E i).ncard : ℝ) :=
  ⟨raimiFiniteAlpha r t / (t : ℝ),
    div_pos (raimiFiniteAlpha_pos hr ht) (Nat.cast_pos.mpr ht),
    exists_partition_finite_field_vec_raimi hd hr ht hchar⟩

/-- Concrete non-vacuity instantiation of `exists_partition_finite_abelian_raimi` on the finite,
genuinely non-cyclic product group `ZMod N × ZMod N` at `N = raimiFiniteThreshold 2 2`, verifying
non-cyclicity, the exponent condition `N ≤ AddMonoid.exponent (ZMod N × ZMod N)`, and the
quantitative `2`-partition Raimi lower bound. -/
theorem exists_partition_zmod_prod_raimi :
    let N := raimiFiniteThreshold 2 2
    ¬ IsAddCyclic (ZMod N × ZMod N) ∧
      N ≤ AddMonoid.exponent (ZMod N × ZMod N) ∧
      ∃ E : Fin 2 → Set (ZMod N × ZMod N),
        Pairwise (Disjoint on E) ∧
        (⋃ i, E i) = Set.univ ∧
        ∀ F : Fin 2 → Set (ZMod N × ZMod N),
          Pairwise (Disjoint on F) →
          (⋃ j, F j) = Set.univ →
          ∃ (m : Fin 2) (h : ZMod N × ZMod N),
            ∀ i : Fin 2,
              (raimiFiniteAlpha 2 2 / 2) * (Nat.card (ZMod N × ZMod N) : ℝ) ≤
                (((· + h) '' F m ∩ E i).ncard : ℝ) := by
  let N : ℕ := raimiFiniteThreshold 2 2
  have hN2 : 2 ≤ N := two_le_raimiFiniteThreshold le_rfl (by decide)
  have hexp : AddMonoid.exponent (ZMod N × ZMod N) = N := by
    rw [AddMonoid.exponent_prod, ZMod.exponent]
    exact Nat.dvd_antisymm (lcm_dvd dvd_rfl dvd_rfl) (dvd_lcm_left N N)
  have hnot_cyc : ¬ IsAddCyclic (ZMod N × ZMod N) := by
    intro hcyc
    have hcard_eq : AddMonoid.exponent (ZMod N × ZMod N) = Nat.card (ZMod N × ZMod N) :=
      IsAddCyclic.exponent_eq_card
    rw [hexp, Nat.card_prod, Nat.card_zmod] at hcard_eq
    nlinarith
  have hexp_ge : N ≤ AddMonoid.exponent (ZMod N × ZMod N) := hexp.ge
  obtain ⟨E, hE_disj, hE_univ, hE_raimi⟩ :=
    exists_partition_finite_abelian_raimi (G := ZMod N × ZMod N)
      (r := 2) (t := 2) (by decide) (by decide) hexp_ge
  refine ⟨hnot_cyc, hexp_ge, E, hE_disj, hE_univ, fun F hF_disj hF_univ ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using hE_raimi F hF_disj hF_univ

end Papers.arxiv_2512_00935

end
