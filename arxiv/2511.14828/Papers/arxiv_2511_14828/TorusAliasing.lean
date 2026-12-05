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

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Set.Nat
public import Papers.arxiv_2511_14828.Defs

/-!
# Flat Torus Subgroups, Planet Dance Intersections, and Aliasing

This module formalizes Section 3 (*Introducing Topology*) of Frances Herr, *Curve Stitching and
Dancing Planets* (`arXiv:2511.14828v1`):

1. **Flat-torus paths and subgroups**: `torusLine α β` ($t \mapsto (\alpha t, \beta t)$ on
   `FlatTorus`), the continuous subgroup `torusPlanetSubgroup α β`, and the cyclic discrete
   subgroup `torusSamplingSubgroup m α β`, linked to `planetDance` and `planetDanceSampling` via
   `torusToChordHomeo`.
2. **Bézout injectivity and level-set characterization**: injectivity of `torusLine α β` on $[0, 1)$
   when $\gcd(\alpha, \beta) = 1$, exact cardinality $m$ of `planetDanceSampling m α β`, and exact
   level-set characterizations of `Set.range (torusLine α β)` and `rotateChordSet ρ
   (planetDance α β)`.
3. **Planet dance intersections and aliasing**: exact intersection set, regular-interval parameters
   $k / |\alpha\delta - \beta\gamma|$, and intersection count $|\alpha\delta - \beta\gamma|$ of two
   coprime linear loops on `FlatTorus`, implying $\mathcal{S}_m(\alpha, \beta) =
   \mathcal{S}_m(\gamma, \delta)$ and $\mathcal{M}(|\alpha a - \beta|, a) =
   \mathcal{S}_{|\alpha a - \beta|}(\alpha, \beta)$.
4. **Algebraic aliasing and the converse sampling question**: characterization of
   $\mathcal{S}_m(1, a) = \mathcal{S}_m(\alpha, \alpha a)$ via units in $\mathbb{Z}/m\mathbb{Z}$
   (counted by $\varphi(m)$), exact criterion $\gcd(\alpha, m) = 1$ for realizability of
   $\mathcal{S}_m(\alpha, \beta)$ as $\mathcal{M}(m, a)$, negative answer in general, and
   congruence condition for $m = |\alpha a - \beta|$.

## Main declarations

- `Papers.arxiv_2511_14828.torusLine`, `Papers.arxiv_2511_14828.torusPlanetSubgroup`,
  `Papers.arxiv_2511_14828.torusSamplingSubgroup`: linear torus path and continuous/discrete
  subgroups of `FlatTorus`.
- `Papers.arxiv_2511_14828.mem_range_torusLine_iff_zsmul_eq`,
  `Papers.arxiv_2511_14828.mem_rotateChordSet_planetDance_iff_zsmul`: Bézout level-set
  characterizations on `FlatTorus` and `Circle × Circle`.
- `Papers.arxiv_2511_14828.torusLine_range_inter_eq_sampling_left`,
  `Papers.arxiv_2511_14828.torusLine_inter_finite_and_ncard`: planet dance intersection at
  regular intervals with cardinality $|\alpha\delta - \beta\gamma|$.
- `Papers.arxiv_2511_14828.planetDanceSampling_eq_of_isReducedForm`,
  `Papers.arxiv_2511_14828.modularStitchGraph_eq_planetDanceSampling_of_isReducedForm`:
  planet dance and modular stitch graph aliasing.
- `Papers.arxiv_2511_14828.planetDanceSampling_one_eq_mul_iff_isUnit`,
  `Papers.arxiv_2511_14828.ncard_zmod_planetDanceSampling_alias`: unit characterization and
  $\varphi(m)$ count of algebraic aliases.
- `Papers.arxiv_2511_14828.exists_modularStitchGraph_eq_planetDanceSampling_iff`,
  `Papers.arxiv_2511_14828.not_forall_exists_modularStitchGraph_eq_sampling`: exact
  coprimality criterion $\gcd(\alpha, m) = 1$ and negative answer to the converse question.

## Source correspondence

- Linear torus path and subgroups: `resubmission.tex:406-420` -> `torusLine`,
  `image_torusLine_eq_planetDance`, `torusPlanetSubgroup`, `torusSamplingSubgroup`,
  `coe_torusSamplingSubgroup_eq_sampling`, `image_torusSamplingSubgroup_eq_planetDanceSampling`
- Planet dance intersection (`lem:torus-knot-intersection`): `resubmission.tex:438-442` ->
  `torusLine_Ico_mem_range_eq_sampling_params`, `torusLine_range_inter_eq_sampling_left`,
  `torusLine_range_inter_eq_sampling_right`, `torusLine_inter_finite_and_ncard`,
  `infinite_range_torusLine`
- Aliasing of reduced planet dances (`cor:aliasing-planet-dances`): `resubmission.tex:446-448` ->
  `planetDanceSampling_eq_of_isReducedForm`
- Modular stitch graph aliasing (`prop:aliasing-planet-dances`): `resubmission.tex:450-452` ->
  `modularStitchGraph_eq_planetDanceSampling_of_isReducedForm`
- Algebraic aliasing via $(\mathbb{Z}/m\mathbb{Z})^\times$: `resubmission.tex:454-458` ->
  `planetDanceSampling_add_int_mul_mod`, `planetDanceSampling_one_eq_mul_iff_isUnit`,
  `card_subtype_isUnit_zmod`, `ncard_zmod_planetDanceSampling_alias`
- Converse realization and negative answer (`ques: correspondence`): `resubmission.tex:362-364`,
  `462-467` -> `exists_modularStitchGraph_eq_planetDanceSampling_iff`,
  `planetDanceSampling_four_two_one_ne_modularStitchGraph`,
  `not_forall_exists_modularStitchGraph_eq_sampling`, `exists_int_natCast_eq_abs_mul_sub_iff`

## Formalization Notes

In `arXiv:2511.14828v1` (`resubmission.tex:462-463`), the prose discussion following the aliasing
proposition remarks that $\mathcal{S}_m(\alpha, \beta)$ can be realized as a modular stitch graph
"exactly when $m = |\alpha a - \beta|$ for some positive integer $a$", which is solvable iff
$m \equiv \pm \beta \pmod{\alpha}$. Because $\mathcal{S}_m(\alpha, \beta + q m) =
\mathcal{S}_m(\alpha, \beta)$ holds for arbitrary integer multiples $q m$ (not only $q = \pm 1$),
realizability as $\mathcal{M}(m, a)$ holds more broadly iff $\gcd(\alpha, m) = 1$
(`exists_modularStitchGraph_eq_planetDanceSampling_iff`). For instance, at $m = 7$, $\alpha = 5$,
$\beta = 1$, and $a = 3 > 0$, one has $\mathcal{S}_7(5, 1) = \mathcal{M}(7, 3)$ even though
$7 \neq |5 a - 1|$ for every $a \in \mathbb{Z}$
(`planetDanceSampling_seven_five_one_counterexample`).
-/

public section

namespace Papers.arxiv_2511_14828

/-! ### Planet dances and discrete samplings as subgroups of `FlatTorus` -/

/-- The linear path $t \mapsto (\alpha t, \beta t)$ on `FlatTorus` representing the planet dance
$\mathcal{P}(\alpha, \beta)$ in $(\mathbb{R}/\mathbb{Z}) \times (\mathbb{R}/\mathbb{Z})$. -/
noncomputable def torusLine (α β : ℤ) (t : ℝ) : FlatTorus :=
  ((((α : ℝ) * t : ℝ) : UnitAddCircle), (((β : ℝ) * t : ℝ) : UnitAddCircle))

/-- Unfolding equation for `torusLine`. -/
theorem torusLine_def (α β : ℤ) (t : ℝ) :
    torusLine α β t =
      ((((α : ℝ) * t : ℝ) : UnitAddCircle), (((β : ℝ) * t : ℝ) : UnitAddCircle)) := by rfl

/-- At $t = 0$, `torusLine α β` passes through the origin of `FlatTorus`. -/
@[simp]
theorem torusLine_zero (α β : ℤ) : torusLine α β 0 = 0 := by
  rw [torusLine_def, mul_zero, mul_zero, QuotientAddGroup.mk_zero]; rfl

/-- `torusLine α β` is an additive homomorphism from $\mathbb{R}$ to `FlatTorus`. -/
theorem torusLine_add (α β : ℤ) (s t : ℝ) :
    torusLine α β (s + t) = torusLine α β s + torusLine α β t := by
  simp only [torusLine_def, mul_add, QuotientAddGroup.mk_add]; rfl

/-- `torusLine α β` commutes with negation. -/
@[simp]
theorem torusLine_neg (α β : ℤ) (t : ℝ) : torusLine α β (-t) = -torusLine α β t := by
  simp only [torusLine_def, mul_neg, QuotientAddGroup.mk_neg]; rfl

/-- `torusLine α β` commutes with subtraction. -/
theorem torusLine_sub (α β : ℤ) (s t : ℝ) :
    torusLine α β (s - t) = torusLine α β s - torusLine α β t := by
  rw [sub_eq_add_neg, torusLine_add, torusLine_neg, sub_eq_add_neg]

/-- Integer parameters map to $0$ on `FlatTorus` along `torusLine α β`. -/
theorem torusLine_intCast (α β k : ℤ) : torusLine α β (k : ℝ) = 0 := by
  rw [torusLine_def]
  exact Prod.ext ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨α * k, by simp⟩)
    ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨β * k, by simp⟩)

/-- Integer scalar multiplication on `torusLine α β t` scales the real parameter by $k$. -/
theorem torusLine_zsmul (α β k : ℤ) (t : ℝ) :
    k • torusLine α β t = torusLine α β ((k : ℝ) * t) := by
  rw [torusLine_def, torusLine_def, Prod.smul_mk, ← QuotientAddGroup.mk_zsmul,
    ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  congr 1 <;> congr 1 <;> ring

/-- Applying `torusToChordHomeo` to `torusLine α β t` yields the directed chord
$(e^{2\pi i \alpha t}, e^{2\pi i \beta t})$. -/
theorem torusToChordHomeo_torusLine (α β : ℤ) (t : ℝ) :
    torusToChordHomeo (torusLine α β t) =
      (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t)) := by
  rw [torusLine_def, torusToChordHomeo_coe]

/-- Under `torusToChordHomeo`, the range of `torusLine α β` maps onto `planetDance α β`. -/
theorem image_torusLine_eq_planetDance (α β : ℤ) :
    torusToChordHomeo '' Set.range (torusLine α β) = planetDance α β := by
  rw [← Set.range_comp, planetDance_eq_range]
  ext c; simp only [Set.mem_range, Function.comp_apply, torusToChordHomeo_torusLine]

/-- Under `torusToChordHomeo.symm`, `planetDance α β` corresponds to the range of
`torusLine α β` on `FlatTorus`. -/
theorem symm_image_planetDance_eq_range_torusLine (α β : ℤ) :
    torusToChordHomeo.symm '' planetDance α β = Set.range (torusLine α β) := by
  rw [← image_torusLine_eq_planetDance]
  exact torusToChordHomeo.toEquiv.symm_image_image _

/-- The continuous rank-one additive subgroup $\{(\alpha t, \beta t) \mid t \in \mathbb{R}\}$ of
`FlatTorus` representing the planet dance $\mathcal{P}(\alpha, \beta)$. -/
noncomputable def torusPlanetSubgroup (α β : ℤ) : AddSubgroup FlatTorus where
  carrier := Set.range (torusLine α β)
  add_mem' := by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, torusLine_add α β s t⟩
  zero_mem' := ⟨0, torusLine_zero α β⟩
  neg_mem' := by rintro _ ⟨t, rfl⟩; exact ⟨-t, torusLine_neg α β t⟩

/-- Membership in `torusPlanetSubgroup α β` is membership in `Set.range (torusLine α β)`. -/
@[simp]
theorem mem_torusPlanetSubgroup_iff {α β : ℤ} {p : FlatTorus} :
    p ∈ torusPlanetSubgroup α β ↔ p ∈ Set.range (torusLine α β) := by rfl

/-- The underlying set of `torusPlanetSubgroup α β` is `Set.range (torusLine α β)`. -/
theorem coe_torusPlanetSubgroup (α β : ℤ) :
    (torusPlanetSubgroup α β : Set FlatTorus) = Set.range (torusLine α β) := by rfl

/-- `torusToChordHomeo` maps `torusPlanetSubgroup α β` onto `planetDance α β`. -/
theorem image_torusPlanetSubgroup_eq_planetDance (α β : ℤ) :
    torusToChordHomeo '' (torusPlanetSubgroup α β : Set FlatTorus) = planetDance α β :=
  image_torusLine_eq_planetDance α β

/-- The discrete cyclic subgroup of `FlatTorus` generated by $(\alpha / m, \beta / m)$,
representing the $m$-sampling $\mathcal{S}_m(\alpha, \beta)$. -/
noncomputable def torusSamplingSubgroup (m : ℕ) (α β : ℤ) : AddSubgroup FlatTorus :=
  AddSubgroup.zmultiples (torusLine α β (1 / (m : ℝ)))

/-- Unfolding equation for `torusSamplingSubgroup`. -/
theorem torusSamplingSubgroup_def (m : ℕ) (α β : ℤ) :
    torusSamplingSubgroup m α β = AddSubgroup.zmultiples (torusLine α β (1 / (m : ℝ))) := by rfl

/-- Membership in `torusSamplingSubgroup m α β` is given by integer multiples of $1 / m$ along
`torusLine α β`. -/
@[simp]
theorem mem_torusSamplingSubgroup_iff {m : ℕ} {α β : ℤ} {p : FlatTorus} :
    p ∈ torusSamplingSubgroup m α β ↔ ∃ k : ℤ, torusLine α β ((k : ℝ) / m) = p := by
  rw [torusSamplingSubgroup_def, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k ↦ ?_
  rw [torusLine_zsmul, mul_one_div]

/-- Every discrete sampling subgroup `torusSamplingSubgroup m α β` is a subgroup of the continuous
planet-dance subgroup `torusPlanetSubgroup α β`. -/
theorem torusSamplingSubgroup_le_torusPlanetSubgroup (m : ℕ) (α β : ℤ) :
    torusSamplingSubgroup m α β ≤ torusPlanetSubgroup α β :=
  AddSubgroup.zmultiples_le.mpr ⟨1 / (m : ℝ), rfl⟩

/-- For $m > 0$, the cyclic subgroup `torusSamplingSubgroup m α β` consists precisely of the $m$
sample points `torusLine α β (k / m)` for $0 \le k < m$. -/
theorem coe_torusSamplingSubgroup_eq_sampling {m : ℕ} (hm : 0 < m) (α β : ℤ) :
    (torusSamplingSubgroup m α β : Set FlatTorus) =
      {torusLine α β ((k : ℝ) / m) | k < m} := by
  have hmZ : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext p
  simp only [SetLike.mem_coe, mem_torusSamplingSubgroup_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    let k : ℕ := (z % (m : ℤ)).toNat
    have hk_eq : (k : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hmZ.ne')
    have hk_lt : k < m := Nat.cast_lt.mp (hk_eq ▸ Int.emod_lt_of_pos z hmZ)
    refine ⟨k, hk_lt, ?_⟩
    have hdiv : (k : ℤ) + (m : ℤ) * (z / (m : ℤ)) = z := hk_eq ▸ Int.emod_add_mul_ediv z (m : ℤ)
    have hsplit : (z : ℝ) / m = (k : ℝ) / m + ((z / (m : ℤ) : ℤ) : ℝ) := by
      have hdivR : (k : ℝ) + (m : ℝ) * ((z / (m : ℤ) : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast hdiv
      field_simp [hmR]
      linarith
    rw [hsplit, torusLine_add, torusLine_intCast, add_zero]
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

/-- For $m > 0$, `torusToChordHomeo` maps `torusSamplingSubgroup m α β` onto
`planetDanceSampling m α β`. -/
theorem image_torusSamplingSubgroup_eq_planetDanceSampling {m : ℕ} (hm : 0 < m) (α β : ℤ) :
    torusToChordHomeo '' (torusSamplingSubgroup m α β : Set FlatTorus) =
      planetDanceSampling m α β := by
  rw [coe_torusSamplingSubgroup_eq_sampling hm]
  ext c
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_planetDanceSampling_iff]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, torusToChordHomeo_torusLine α β ((k : ℝ) / m)⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨torusLine α β ((k : ℝ) / m), ⟨k, hk, rfl⟩, torusToChordHomeo_torusLine α β _⟩

/-! ### Bézout injectivity and level-set characterization on `FlatTorus` -/

/-- When $\gcd(\alpha, \beta) = 1$, two parameters $s, t \in \mathbb{R}$ map to the same point
along `torusLine α β` if and only if $s - t \in \mathbb{Z}$. -/
theorem torusLine_eq_iff_exists_int {α β : ℤ} (hgcd : Int.gcd α β = 1) {s t : ℝ} :
    torusLine α β s = torusLine α β t ↔ ∃ k : ℤ, s - t = k := by
  constructor
  · intro h
    have hc : torusToChordHomeo (torusLine α β (s - t)) = (1, 1) := by
      rw [torusLine_sub, h, sub_self, torusToChordHomeo_zero]
    rw [torusToChordHomeo_torusLine] at hc
    rcases circleTurn_eq_one_iff.mp (Prod.mk.inj hc).1 with ⟨n₁, hn₁⟩
    rcases circleTurn_eq_one_iff.mp (Prod.mk.inj hc).2 with ⟨n₂, hn₂⟩
    have hbez : (1 : ℝ) = (α : ℝ) * (α.gcdA β : ℝ) + (β : ℝ) * (α.gcdB β : ℝ) := by
      exact_mod_cast (by simpa [hgcd] using Int.gcd_eq_gcd_ab α β :
        (1 : ℤ) = α * α.gcdA β + β * α.gcdB β)
    refine ⟨α.gcdA β * n₁ + α.gcdB β * n₂, ?_⟩
    push_cast
    linear_combination (s - t) * hbez + (α.gcdA β : ℝ) * hn₁ + (α.gcdB β : ℝ) * hn₂
  · rintro ⟨k, hk⟩
    have hs : s = t + (k : ℝ) := by linarith
    rw [hs, torusLine_add, torusLine_intCast, add_zero]

/-- When $\gcd(\alpha, \beta) = 1$, `torusLine α β` is injective on $[0, 1)$. -/
theorem injOn_Ico_torusLine {α β : ℤ} (hgcd : Int.gcd α β = 1) :
    Set.InjOn (torusLine α β) (Set.Ico (0 : ℝ) 1) := by
  rintro s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ hst
  rcases (torusLine_eq_iff_exists_int hgcd).mp hst with ⟨k, hk⟩
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hk_lt : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hk
  linarith

private lemma finite_and_ncard_sampling_torusLine {m : ℕ} (hm : 0 < m) {α β : ℤ}
    (hgcd : Int.gcd α β = 1) :
    {torusLine α β ((k : ℝ) / m) | k < m}.Finite ∧
      Set.ncard {torusLine α β ((k : ℝ) / m) | k < m} = m := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let f : ℕ → FlatTorus := fun k ↦ torusLine α β ((k : ℝ) / m)
  have heq : {torusLine α β ((k : ℝ) / m) | k < m} = f '' Set.Iio m := by ext p; simp [f]
  have hinj : Set.InjOn f (Set.Iio m) := by
    intro k₁ hk₁ k₂ hk₂ hfk
    have hmem₁ : (k₁ : ℝ) / m ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_lt.mpr hk₁)⟩
    have hmem₂ : (k₂ : ℝ) / m ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_lt.mpr hk₂)⟩
    have hdiv := injOn_Ico_torusLine hgcd hmem₁ hmem₂ hfk
    field_simp [hmR] at hdiv
    exact Nat.cast_injective hdiv
  rw [heq]
  exact ⟨(Set.finite_lt_nat m).image f, by rw [hinj.ncard_image, Set.ncard_Iio_nat]⟩

/-- For $m > 0$ and $\gcd(\alpha, \beta) = 1$, the $m$-sampling $\mathcal{S}_m(\alpha, \beta)$
contains exactly $m$ distinct directed chords. -/
theorem ncard_planetDanceSampling_of_gcd_eq_one {m : ℕ} (hm : 0 < m) {α β : ℤ}
    (hgcd : Int.gcd α β = 1) :
    Set.ncard (planetDanceSampling m α β) = m := by
  rw [← image_torusSamplingSubgroup_eq_planetDanceSampling hm α β,
    coe_torusSamplingSubgroup_eq_sampling hm α β,
    torusToChordHomeo.injective.injOn.ncard_image,
    (finite_and_ncard_sampling_torusLine hm hgcd).2]

private lemma coe_torusLine_mem_range_iff_exists_int {α β : ℤ} (hgcd : Int.gcd α β = 1)
    (s₁ s₂ : ℝ) :
    ((s₁ : UnitAddCircle), (s₂ : UnitAddCircle)) ∈ Set.range (torusLine α β) ↔
      ∃ k : ℤ, (β : ℝ) * s₁ - (α : ℝ) * s₂ = k := by
  constructor
  · rintro ⟨t, ht⟩
    have hc := congrArg torusToChordHomeo ht
    rw [torusToChordHomeo_torusLine, torusToChordHomeo_coe] at hc
    rcases circleTurn_eq_iff_exists_int.mp (Prod.mk.inj hc).1 with ⟨n₁, hn₁⟩
    rcases circleTurn_eq_iff_exists_int.mp (Prod.mk.inj hc).2 with ⟨n₂, hn₂⟩
    refine ⟨α * n₂ - β * n₁, ?_⟩
    push_cast
    linear_combination (α : ℝ) * hn₂ - (β : ℝ) * hn₁
  · rintro ⟨N, hN⟩
    have hbezR : (1 : ℝ) = (α : ℝ) * (α.gcdA β : ℝ) + (β : ℝ) * (α.gcdB β : ℝ) := by
      exact_mod_cast (by simpa [hgcd] using Int.gcd_eq_gcd_ab α β :
        (1 : ℤ) = α * α.gcdA β + β * α.gcdB β)
    let t : ℝ := (α.gcdA β : ℝ) * s₁ + (α.gcdB β : ℝ) * s₂
    refine ⟨t, ?_⟩
    apply torusToChordHomeo.injective
    rw [torusToChordHomeo_torusLine, torusToChordHomeo_coe]
    have h1 : circleTurn ((α : ℝ) * t) = circleTurn s₁ := by
      rw [circleTurn_eq_iff_exists_int]
      refine ⟨-(α.gcdB β * N), ?_⟩
      push_cast; dsimp only [t]
      linear_combination -s₁ * hbezR - (α.gcdB β : ℝ) * hN
    have h2 : circleTurn ((β : ℝ) * t) = circleTurn s₂ := by
      rw [circleTurn_eq_iff_exists_int]
      refine ⟨α.gcdA β * N, ?_⟩
      push_cast; dsimp only [t]
      linear_combination -s₂ * hbezR + (α.gcdA β : ℝ) * hN
    exact Prod.ext h1 h2

/-- Exact level-set characterization on `FlatTorus`: for $\gcd(\alpha, \beta) = 1$, a torus point
$(x, y)$ lies on `Set.range (torusLine α β)` if and only if $\beta \cdot x - \alpha \cdot y = 0$. -/
theorem mem_range_torusLine_iff_zsmul_eq {α β : ℤ} (hgcd : Int.gcd α β = 1)
    {x y : UnitAddCircle} :
    (x, y) ∈ Set.range (torusLine α β) ↔ β • x - α • y = 0 := by
  induction x using QuotientAddGroup.induction_on with | H s₁ =>
  induction y using QuotientAddGroup.induction_on with | H s₂ =>
  rw [coe_torusLine_mem_range_iff_exists_int hgcd s₁ s₂, ← QuotientAddGroup.mk_zsmul,
    ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub, zsmul_eq_mul, zsmul_eq_mul,
    AddCircle.coe_eq_zero_iff (p := (1 : ℝ))]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa using hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, by simpa using hk.symm⟩⟩

/-- Exact Bézout level-set characterization of a rotated planet dance: for $\gcd(\alpha, \beta) = 1$
and any rotation $\rho \in \mathbb{R}$, a directed chord $(e^{2\pi i s_1}, e^{2\pi i s_2})$ belongs
to `rotateChordSet ρ (planetDance α β)` if and only if
$\beta s_1 - \alpha s_2 - (\beta - \alpha) \rho \in \mathbb{Z}$. -/
theorem mem_rotateChordSet_planetDance_iff_zsmul {α β : ℤ} (hgcd : Int.gcd α β = 1)
    (ρ s₁ s₂ : ℝ) :
    (circleTurn s₁, circleTurn s₂) ∈ rotateChordSet ρ (planetDance α β) ↔
      ∃ k : ℤ, (β : ℝ) * s₁ - (α : ℝ) * s₂ - ((β : ℝ) - (α : ℝ)) * ρ = k := by
  have heq : (circleTurn s₁, circleTurn s₂) ∈ rotateChordSet ρ (planetDance α β) ↔
      (((s₁ - ρ : ℝ) : UnitAddCircle), ((s₂ - ρ : ℝ) : UnitAddCircle)) ∈
        Set.range (torusLine α β) := by
    rw [rotateChordSet_planetDance_iff, Set.mem_range]
    refine exists_congr fun t ↦ ?_
    rw [Prod.mk.injEq, circleTurn_eq_iff, circleTurn_eq_iff, torusLine_def, Prod.mk.injEq]
    simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_iff_eq_add, eq_comm]
  rw [heq, coe_torusLine_mem_range_iff_exists_int hgcd (s₁ - ρ) (s₂ - ρ)]
  exact exists_congr fun _ ↦ ⟨fun hk ↦ by linarith, fun hk ↦ by linarith⟩

/-! ### Planet dance intersections on `FlatTorus` and `Circle × Circle` -/

/-- Along `torusLine α β`, a parameter $t \in \mathbb{R}$ lands on `Set.range (torusLine γ δ)`
(for $\gcd(\gamma, \delta) = 1$ and $\alpha \delta - \beta \gamma \neq 0$) if and only if $t$ is an
integer multiple of $1 / |\alpha \delta - \beta \gamma|$. -/
theorem torusLine_mem_range_iff_exists_int_div {α β γ δ : ℤ} (hγδ : Int.gcd γ δ = 1)
    (hdet : α * δ - β * γ ≠ 0) (t : ℝ) :
    torusLine α β t ∈ Set.range (torusLine γ δ) ↔
      ∃ k : ℤ, t = (k : ℝ) / ((α * δ - β * γ).natAbs : ℝ) := by
  set m : ℕ := (α * δ - β * γ).natAbs with hm_def
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr hdet).ne'
  rw [torusLine_def, mem_range_torusLine_iff_zsmul_eq hγδ, ← QuotientAddGroup.mk_zsmul,
    ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub, zsmul_eq_mul, zsmul_eq_mul,
    AddCircle.coe_eq_zero_iff (p := (1 : ℝ))]
  constructor
  · rintro ⟨n, hn⟩
    have hn' : ((α * δ - β * γ : ℤ) : ℝ) * t = (n : ℝ) := by
      have hn'' : (n : ℝ) = (δ : ℝ) * ((α : ℝ) * t) - (γ : ℝ) * ((β : ℝ) * t) := by
        simpa using hn
      push_cast
      linarith
    rcases Int.natAbs_eq (α * δ - β * γ) with hpos | hneg
    · refine ⟨n, ?_⟩
      have hposR : ((α * δ - β * γ : ℤ) : ℝ) = (m : ℝ) := by
        simpa [← hm_def] using congrArg (Int.cast (R := ℝ)) hpos
      rw [hposR] at hn'
      field_simp [hmR]
      linarith
    · refine ⟨-n, ?_⟩
      have hnegR : ((α * δ - β * γ : ℤ) : ℝ) = -(m : ℝ) := by
        simpa [← hm_def] using congrArg (Int.cast (R := ℝ)) hneg
      rw [hnegR] at hn'
      push_cast
      field_simp [hmR]
      linarith
  · rintro ⟨k, rfl⟩
    have hcalc : (δ : ℝ) * ((α : ℝ) * ((k : ℝ) / m)) - (γ : ℝ) * ((β : ℝ) * ((k : ℝ) / m)) =
        ((α * δ - β * γ : ℤ) : ℝ) * ((k : ℝ) / m) := by
      push_cast
      ring
    rcases Int.natAbs_eq (α * δ - β * γ) with hpos | hneg
    · refine ⟨k, ?_⟩
      have hposR : ((α * δ - β * γ : ℤ) : ℝ) = (m : ℝ) := by
        simpa [← hm_def] using congrArg (Int.cast (R := ℝ)) hpos
      simp only [zsmul_eq_mul, mul_one]
      rw [hcalc, hposR, mul_div_cancel₀ _ hmR]
    · refine ⟨-k, ?_⟩
      have hnegR : ((α * δ - β * γ : ℤ) : ℝ) = -(m : ℝ) := by
        simpa [← hm_def] using congrArg (Int.cast (R := ℝ)) hneg
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      rw [hcalc, hnegR]
      field_simp [hmR]

/-- Regular-interval characterization of planet-dance intersections on $[0, 1)$: the parameters
$t \in [0, 1)$ at which `torusLine α β t` meets `Set.range (torusLine γ δ)` are precisely
$k / |\alpha \delta - \beta \gamma|$ for $0 \le k < |\alpha \delta - \beta \gamma|$. -/
theorem torusLine_Ico_mem_range_eq_sampling_params {α β γ δ : ℤ} (hγδ : Int.gcd γ δ = 1)
    (hdet : α * δ - β * γ ≠ 0) :
    {t ∈ Set.Ico (0 : ℝ) 1 | torusLine α β t ∈ Set.range (torusLine γ δ)} =
      {(k : ℝ) / ((α * δ - β * γ).natAbs : ℝ) | k < (α * δ - β * γ).natAbs} := by
  let m : ℕ := (α * δ - β * γ).natAbs
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdet)
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, torusLine_mem_range_iff_exists_int_div hγδ hdet]
  change (0 ≤ t ∧ t < 1) ∧ (∃ z : ℤ, t = (z : ℝ) / (m : ℝ)) ↔ ∃ k < m, (k : ℝ) / (m : ℝ) = t
  constructor
  · rintro ⟨⟨ht0, ht1⟩, ⟨z, rfl⟩⟩
    have hz0 : 0 ≤ z := by
      have hmul := mul_nonneg ht0 hmR.le
      rw [div_mul_cancel₀ _ hmR.ne'] at hmul
      exact_mod_cast hmul
    have hzlt : z < (m : ℤ) := by exact_mod_cast ((div_lt_one hmR).mp ht1)
    have hto : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    exact ⟨z.toNat, Nat.cast_lt.mp (hto.symm ▸ hzlt),
      by rw [show (z.toNat : ℝ) = z by exact_mod_cast hto]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨by positivity, (div_lt_one hmR).mpr (Nat.cast_lt.mpr hk)⟩, (k : ℤ), by simp⟩

/-- **Planet dance intersection (left parameterization)**: two coprime linear loops on `FlatTorus`
with $\alpha \delta - \beta \gamma \neq 0$ intersect in the exact $|\alpha \delta - \beta \gamma|$
equally spaced sample points along `torusLine α β`. -/
theorem torusLine_range_inter_eq_sampling_left {α β γ δ : ℤ} (hγδ : Int.gcd γ δ = 1)
    (hdet : α * δ - β * γ ≠ 0) :
    Set.range (torusLine α β) ∩ Set.range (torusLine γ δ) =
      {torusLine α β ((k : ℝ) / ((α * δ - β * γ).natAbs : ℝ)) | k < (α * δ - β * γ).natAbs} := by
  let m : ℕ := (α * δ - β * γ).natAbs
  rw [← coe_torusSamplingSubgroup_eq_sampling (Int.natAbs_pos.mpr hdet) α β]
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_torusSamplingSubgroup_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, hmem⟩
    rcases (torusLine_mem_range_iff_exists_int_div hγδ hdet t).mp hmem with ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨(k : ℝ) / m, rfl⟩,
      (torusLine_mem_range_iff_exists_int_div hγδ hdet _).mpr ⟨k, rfl⟩⟩

/-- **Planet dance intersection (right parameterization)**: two coprime linear loops on `FlatTorus`
with $\alpha \delta - \beta \gamma \neq 0$ intersect in the exact $|\alpha \delta - \beta \gamma|$
equally spaced sample points along `torusLine γ δ`. -/
theorem torusLine_range_inter_eq_sampling_right {α β γ δ : ℤ} (hαβ : Int.gcd α β = 1)
    (hdet : α * δ - β * γ ≠ 0) :
    Set.range (torusLine α β) ∩ Set.range (torusLine γ δ) =
      {torusLine γ δ ((k : ℝ) / ((α * δ - β * γ).natAbs : ℝ)) | k < (α * δ - β * γ).natAbs} := by
  have hneg : γ * β - δ * α = -(α * δ - β * γ) := by ring
  have hdet' : γ * β - δ * α ≠ 0 := hneg ▸ neg_ne_zero.mpr hdet
  have habs : (γ * β - δ * α).natAbs = (α * δ - β * γ).natAbs := by rw [hneg, Int.natAbs_neg]
  rw [Set.inter_comm, torusLine_range_inter_eq_sampling_left hαβ hdet', habs]

/-- **Planet dance intersection count**: two coprime linear loops `torusLine α β` and
`torusLine γ δ` on `FlatTorus` with $\alpha \delta - \beta \gamma \neq 0$ intersect in a finite set
of cardinality $|\alpha \delta - \beta \gamma|$. -/
theorem torusLine_inter_finite_and_ncard {α β γ δ : ℤ} (hαβ : Int.gcd α β = 1)
    (hγδ : Int.gcd γ δ = 1) (hdet : α * δ - β * γ ≠ 0) :
    (Set.range (torusLine α β) ∩ Set.range (torusLine γ δ)).Finite ∧
      Set.ncard (Set.range (torusLine α β) ∩ Set.range (torusLine γ δ)) =
        (α * δ - β * γ).natAbs := by
  rw [torusLine_range_inter_eq_sampling_left hγδ hdet]
  exact finite_and_ncard_sampling_torusLine (Int.natAbs_pos.mpr hdet) hαβ

/-- Sharpness of $\alpha \delta - \beta \gamma \neq 0$ in planet-dance intersection: any coprime
linear torus loop `Set.range (torusLine α β)` ($\gcd(\alpha, \beta) = 1$) is infinite, so two
coinciding coprime loops ($\alpha \delta - \beta \gamma = 0$) have infinite intersection. -/
theorem infinite_range_torusLine {α β : ℤ} (hgcd : Int.gcd α β = 1) :
    (Set.range (torusLine α β)).Infinite := by
  intro hfin
  let m : ℕ := Set.ncard (Set.range (torusLine α β)) + 1
  have hsub : {torusLine α β ((k : ℝ) / m) | k < m} ⊆ Set.range (torusLine α β) := by
    rintro _ ⟨k, _, rfl⟩
    exact ⟨(k : ℝ) / m, rfl⟩
  have hle := Set.ncard_le_ncard hsub hfin
  rw [(finite_and_ncard_sampling_torusLine (Nat.succ_pos _) hgcd).2] at hle
  omega

/-- On `Circle × Circle`, two coprime planet dances $\mathcal{P}(\alpha, \beta)$ and
$\mathcal{P}(\gamma, \delta)$ with $\alpha \delta - \beta \gamma \neq 0$ intersect in
$\mathcal{S}_{|\alpha \delta - \beta \gamma|}(\alpha, \beta)$ and have
$|\alpha \delta - \beta \gamma|$ common directed chords. -/
theorem planetDance_inter_eq_and_ncard {α β γ δ : ℤ} (hαβ : Int.gcd α β = 1)
    (hγδ : Int.gcd γ δ = 1) (hdet : α * δ - β * γ ≠ 0) :
    planetDance α β ∩ planetDance γ δ =
        planetDanceSampling (α * δ - β * γ).natAbs α β ∧
      Set.ncard (planetDance α β ∩ planetDance γ δ) = (α * δ - β * γ).natAbs := by
  let m : ℕ := (α * δ - β * γ).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hdet
  have hinter : planetDance α β ∩ planetDance γ δ = planetDanceSampling m α β := by
    rw [← image_torusLine_eq_planetDance α β, ← image_torusLine_eq_planetDance γ δ,
      ← Set.image_inter torusToChordHomeo.injective,
      torusLine_range_inter_eq_sampling_left hγδ hdet,
      ← coe_torusSamplingSubgroup_eq_sampling hm α β,
      image_torusSamplingSubgroup_eq_planetDanceSampling hm α β]
  exact ⟨hinter, hinter ▸ ncard_planetDanceSampling_of_gcd_eq_one hm hαβ⟩

/-! ### Aliasing of planet dances and modular stitch graphs -/

/-- **Aliasing of planet dances**: if $\mathcal{P}(\alpha, \beta)$ and $\mathcal{P}(\gamma, \delta)$
are in reduced form and $m = |\alpha \delta - \beta \gamma| > 0$, then their $m$-samplings coincide:
$\mathcal{S}_m(\alpha, \beta) = \mathcal{S}_m(\gamma, \delta)$. -/
theorem planetDanceSampling_eq_of_isReducedForm {α β γ δ : ℤ} (h₁ : IsReducedForm α β)
    (h₂ : IsReducedForm γ δ) (hdet : α * δ - β * γ ≠ 0) :
    planetDanceSampling (α * δ - β * γ).natAbs α β =
      planetDanceSampling (α * δ - β * γ).natAbs γ δ := by
  have hαβ : Int.gcd α β = 1 :=
    h₁.gcd_eq_one_of_ne_zero (by rintro ⟨rfl, rfl⟩; exact hdet (by simp))
  have hγδ : Int.gcd γ δ = 1 :=
    h₂.gcd_eq_one_of_ne_zero (by rintro ⟨rfl, rfl⟩; exact hdet (by simp))
  let m : ℕ := (α * δ - β * γ).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hdet
  have htorus : (torusSamplingSubgroup m α β : Set FlatTorus) =
      (torusSamplingSubgroup m γ δ : Set FlatTorus) := by
    rw [coe_torusSamplingSubgroup_eq_sampling hm α β,
      ← torusLine_range_inter_eq_sampling_left hγδ hdet,
      torusLine_range_inter_eq_sampling_right hαβ hdet,
      ← coe_torusSamplingSubgroup_eq_sampling hm γ δ]
  rw [← image_torusSamplingSubgroup_eq_planetDanceSampling hm α β,
    ← image_torusSamplingSubgroup_eq_planetDanceSampling hm γ δ, htorus]

/-- **Modular stitch graph aliasing**: for any reduced planet dance $\mathcal{P}(\alpha, \beta)$ and
integer $a$ with $m = |\alpha a - \beta| > 0$, the modular stitch graph $\mathcal{M}(m, a)$ equals
the $m$-sampling $\mathcal{S}_m(\alpha, \beta)$. -/
theorem modularStitchGraph_eq_planetDanceSampling_of_isReducedForm {α β : ℤ}
    (hred : IsReducedForm α β) (a : ℤ) (hm : α * a - β ≠ 0) :
    modularStitchGraph (α * a - β).natAbs a = planetDanceSampling (α * a - β).natAbs α β := by
  have hm_pos : 0 < (α * a - β).natAbs := Int.natAbs_pos.mpr hm
  have hred1 : IsReducedForm 1 a := isReducedForm_iff.mpr (Or.inr (Int.gcd_one_left a))
  have hdet : α * a - β * 1 ≠ 0 := by simpa using hm
  rw [modularStitchGraph_eq_planetDanceSampling hm_pos a]
  simpa using (planetDanceSampling_eq_of_isReducedForm hred hred1 hdet).symm

/-! ### Algebraic aliasing via $(\mathbb{Z}/m\mathbb{Z})^\times$ and the converse question -/

/-- Frequencies congruent modulo $m$ determine the exact same $m$-sampling
$\mathcal{S}_m(\alpha, \beta)$. -/
theorem planetDanceSampling_congr_mod {m : ℕ} {α₁ α₂ β₁ β₂ : ℤ} (hα : α₁ ≡ α₂ [ZMOD m])
    (hβ : β₁ ≡ β₂ [ZMOD m]) :
    planetDanceSampling m α₁ β₁ = planetDanceSampling m α₂ β₂ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [planetDanceSampling_def]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hturn : ∀ {x y : ℤ}, x ≡ y [ZMOD m] → ∀ k : ℕ,
      circleTurn ((x : ℝ) * ((k : ℝ) / m)) = circleTurn ((y : ℝ) * ((k : ℝ) / m)) := by
    intro x y hxy k
    rcases Int.modEq_iff_dvd.mp hxy.symm with ⟨q, hq⟩
    rw [circleTurn_eq_iff_exists_int]
    refine ⟨q * k, ?_⟩
    have hqR : (x : ℝ) - (y : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
    push_cast
    field_simp [hmR]
    linear_combination (k : ℝ) * hqR
  ext c
  simp only [mem_planetDanceSampling_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [hturn hα k, hturn hβ k]

/-- Shifting the second speed $\beta$ by any integer multiple $q m$ of the sampling rate leaves
$\mathcal{S}_m(\alpha, \beta)$ unchanged. -/
theorem planetDanceSampling_add_int_mul_mod (m : ℕ) (α β q : ℤ) :
    planetDanceSampling m α (β + q * m) = planetDanceSampling m α β := by
  refine planetDanceSampling_congr_mod Int.ModEq.rfl ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-q, by ring⟩

/-- Subtracting an integer multiple $q m$ from $\beta$ leaves $\mathcal{S}_m(\alpha, \beta)$
unchanged. -/
theorem planetDanceSampling_sub_int_mul_mod (m : ℕ) (α β q : ℤ) :
    planetDanceSampling m α (β - q * m) = planetDanceSampling m α β := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact planetDanceSampling_add_int_mul_mod m α β (-q)

/-- An integer $\alpha$ casts to a unit in `ZMod m` if and only if $\gcd(\alpha, m) = 1$. -/
theorem isUnit_zmod_iff_gcd_eq_one {m : ℕ} (α : ℤ) :
    IsUnit (α : ZMod m) ↔ Int.gcd α m = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · change IsUnit α ↔ Int.gcd α 0 = 1
    rw [Int.isUnit_iff_natAbs_eq, Int.gcd_zero_right]
  have hmZ : (0 : ℤ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let r : ℕ := (α % (m : ℤ)).toNat
  have hr_eq : (r : ℤ) = α % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg α hmZ.ne')
  have hcast : (α : ZMod m) = (r : ZMod m) := by
    rw [← ZMod.intCast_mod α m, ← hr_eq, Int.cast_natCast]
  have hgcd : Int.gcd α m = Nat.gcd r m := by
    have hdiv : α = (r : ℤ) + (m : ℤ) * (α / (m : ℤ)) :=
      hr_eq ▸ (Int.emod_add_mul_ediv α m).symm
    conv_lhs => rw [hdiv]
    rw [mul_comm (m : ℤ), Int.gcd_add_mul_right_left]
    rfl
  rw [hcast, ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one, hgcd]

private lemma gcd_eq_one_of_subset_sampling {m : ℕ} (hm : 0 < m) {α β a : ℤ}
    (hsub : planetDanceSampling m 1 a ⊆ planetDanceSampling m α β) :
    Int.gcd α m = 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · exact Int.gcd_one_right α
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmem : (circleTurn ((1 : ℝ) / m), circleTurn ((a : ℝ) * ((1 : ℝ) / m))) ∈
      planetDanceSampling m α β :=
    hsub (mem_planetDanceSampling_iff.mpr ⟨1, hm1, by norm_num⟩)
  rcases mem_planetDanceSampling_iff.mp hmem with ⟨k, _, hk_eq⟩
  rcases circleTurn_eq_iff_exists_int.mp (Prod.mk.inj hk_eq).1 with ⟨q, hq⟩
  have hlinR : (1 : ℝ) - (α : ℝ) * (k : ℝ) = (m : ℝ) * (q : ℝ) := by
    field_simp [hmR] at hq
    linarith
  have hlinZ : α * (k : ℤ) + (m : ℤ) * q = 1 := by
    have hsubZ : (1 : ℤ) - α * (k : ℤ) = (m : ℤ) * q := by exact_mod_cast hlinR
    linarith
  have hdvd : (Int.gcd α m : ℤ) ∣ 1 := by
    rw [← hlinZ]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left α m) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right α m) _)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd)

/-- For $m > 0$ and $\gcd(\alpha, m) = 1$, multiplication by $\alpha$ induces equality of the
discrete sampling subgroups `torusSamplingSubgroup m 1 a` and
`torusSamplingSubgroup m α (α * a)`. -/
theorem torusSamplingSubgroup_one_eq_mul_of_gcd_eq_one {m : ℕ} (hm : 0 < m) {α : ℤ}
    (hgcd : Int.gcd α m = 1) (a : ℤ) :
    torusSamplingSubgroup m 1 a = torusSamplingSubgroup m α (α * a) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set g : FlatTorus := torusLine 1 a (1 / (m : ℝ)) with hg_def
  have hαg : α • g = torusLine α (α * a) (1 / (m : ℝ)) := by
    rw [hg_def, torusLine_def, torusLine_def, Prod.smul_mk, ← QuotientAddGroup.mk_zsmul,
      ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hmg : (m : ℤ) • g = 0 := by
    rw [hg_def, torusLine_zsmul, Int.cast_natCast, mul_one_div_cancel hmR]
    exact_mod_cast torusLine_intCast 1 a 1
  rw [torusSamplingSubgroup_def, torusSamplingSubgroup_def, ← hg_def, ← hαg]
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]
    have hbez : (1 : ℤ) = α.gcdA m * α + α.gcdB m * (m : ℤ) := by
      have hb := Int.gcd_eq_gcd_ab α m
      rw [hgcd, Nat.cast_one] at hb
      linarith
    have hg_eq : g = α.gcdA m • (α • g) := by
      calc
        g = (1 : ℤ) • g := (one_zsmul g).symm
        _ = (α.gcdA m * α + α.gcdB m * (m : ℤ)) • g := by rw [← hbez]
        _ = α.gcdA m • (α • g) + α.gcdB m • ((m : ℤ) • g) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = α.gcdA m • (α • g) := by rw [hmg, zsmul_zero, add_zero]
    have hmem := AddSubgroup.zsmul_mem_zmultiples (α • g) (α.gcdA m)
    rwa [← hg_eq] at hmem
  · exact AddSubgroup.zmultiples_le.mpr (AddSubgroup.zsmul_mem_zmultiples g α)

/-- For $m > 0$, the integral sampling $\mathcal{S}_m(1, a)$ equals
$\mathcal{S}_m(\alpha, \alpha a)$ if and only if $\gcd(\alpha, m) = 1$. -/
theorem planetDanceSampling_one_eq_mul_iff_gcd_eq_one {m : ℕ} (hm : 0 < m) (α a : ℤ) :
    planetDanceSampling m 1 a = planetDanceSampling m α (α * a) ↔ Int.gcd α m = 1 := by
  refine ⟨fun h ↦ gcd_eq_one_of_subset_sampling hm h.le, fun hgcd ↦ ?_⟩
  rw [← image_torusSamplingSubgroup_eq_planetDanceSampling hm 1 a,
    ← image_torusSamplingSubgroup_eq_planetDanceSampling hm α (α * a),
    torusSamplingSubgroup_one_eq_mul_of_gcd_eq_one hm hgcd a]

/-- For $m > 0$, $\mathcal{S}_m(1, a) = \mathcal{S}_m(\alpha, \alpha a)$ holds if and only if
$\alpha$ is invertible in $\mathbb{Z}/m\mathbb{Z}$. -/
theorem planetDanceSampling_one_eq_mul_iff_isUnit {m : ℕ} (hm : 0 < m) (α a : ℤ) :
    planetDanceSampling m 1 a = planetDanceSampling m α (α * a) ↔ IsUnit (α : ZMod m) := by
  rw [planetDanceSampling_one_eq_mul_iff_gcd_eq_one hm, isUnit_zmod_iff_gcd_eq_one]

/-- The number of invertible residue classes in `ZMod m` ($m \neq 0$) equals Euler's totient
$\varphi(m)$. -/
theorem card_subtype_isUnit_zmod (m : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // IsUnit x} = Nat.totient m := by
  have hequiv : {x : ZMod m // IsUnit x} ≃ (ZMod m)ˣ :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]).trans
      ZMod.unitsEquivCoprime.symm
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- For $m > 0$ and any multiplier $a \in \mathbb{Z}$, the number of residue classes
$u \in \mathbb{Z}/m\mathbb{Z}$ satisfying $\mathcal{S}_m(1, a) = \mathcal{S}_m(u, u a)$ equals
$\varphi(m)$. -/
theorem ncard_zmod_planetDanceSampling_alias {m : ℕ} (hm : 0 < m) (a : ℤ) :
    Set.ncard {u : ZMod m |
      planetDanceSampling m 1 a = planetDanceSampling m (u.val : ℤ) ((u.val : ℤ) * a)} =
      Nat.totient m := by
  have hnz : NeZero m := ⟨hm.ne'⟩
  have hset : {u : ZMod m |
      planetDanceSampling m 1 a = planetDanceSampling m (u.val : ℤ) ((u.val : ℤ) * a)} =
      {u : ZMod m | IsUnit u} := by
    ext u
    simp only [Set.mem_ofPred_eq, planetDanceSampling_one_eq_mul_iff_isUnit hm]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hset, Set.ncard_eq_toFinset_card']
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using card_subtype_isUnit_zmod m

/-- Complete characterization of the second sampling-correspondence question: for $m > 0$, a
discrete planet-dance sampling $\mathcal{S}_m(\alpha, \beta)$ is realizable as a modular stitch
graph $\mathcal{M}(m, a)$ for some $a \in \mathbb{Z}$ if and only if $\gcd(\alpha, m) = 1$. -/
theorem exists_modularStitchGraph_eq_planetDanceSampling_iff {m : ℕ} (hm : 0 < m) (α β : ℤ) :
    (∃ a : ℤ, planetDanceSampling m α β = modularStitchGraph m a) ↔ Int.gcd α m = 1 := by
  constructor
  · rintro ⟨a, ha⟩
    refine gcd_eq_one_of_subset_sampling hm (β := β) (a := a) ?_
    rw [ha, modularStitchGraph_eq_planetDanceSampling hm a]
  · intro hgcd
    have hbez : (1 : ℤ) = α * α.gcdA m + (m : ℤ) * α.gcdB m := by
      simpa [hgcd] using Int.gcd_eq_gcd_ab α m
    let a : ℤ := β * α.gcdA m
    refine ⟨a, ?_⟩
    have hβ : β = α * a + (β * α.gcdB m) * (m : ℤ) := by
      dsimp only [a]
      linear_combination β * hbez
    conv_lhs => rw [hβ]
    rw [planetDanceSampling_add_int_mul_mod,
      ← (planetDanceSampling_one_eq_mul_iff_gcd_eq_one hm α a).mpr hgcd,
      modularStitchGraph_eq_planetDanceSampling hm a]

/-- Concrete non-realizability witness: for $m = 4$ and the reduced planet dance
$\mathcal{P}(2, 1)$, no integer multiplier $a$ satisfies
$\mathcal{S}_4(2, 1) = \mathcal{M}(4, a)$. -/
theorem planetDanceSampling_four_two_one_ne_modularStitchGraph (a : ℤ) :
    planetDanceSampling 4 2 1 ≠ modularStitchGraph 4 a := by
  intro h
  have hgcd :=
    (exists_modularStitchGraph_eq_planetDanceSampling_iff (by decide) 2 1).mp ⟨a, h⟩
  exact absurd hgcd (by decide)

/-- Negative answer to the second half of the sampling-correspondence question: not every positive
$m$-sampling of a reduced planet dance can be represented as a modular stitch graph
$\mathcal{M}(m, a)$. -/
theorem not_forall_exists_modularStitchGraph_eq_sampling :
    ¬ ∀ m : ℕ, 0 < m → ∀ α β : ℤ, IsReducedForm α β →
      ∃ a : ℤ, planetDanceSampling m α β = modularStitchGraph m a := by
  intro h
  have hred : IsReducedForm 2 1 := isReducedForm_iff.mpr (Or.inr (by decide))
  rcases h 4 (by decide) 2 1 hred with ⟨a, ha⟩
  exact planetDanceSampling_four_two_one_ne_modularStitchGraph a ha

/-- Congruence characterization of $m = |\alpha a - \beta|$: for $m \in \mathbb{N}$ and
$\alpha, \beta \in \mathbb{Z}$, there exists $a \in \mathbb{Z}$ with $m = |\alpha a - \beta|$ if and
only if $m \equiv \beta \pmod{\alpha}$ or $m \equiv -\beta \pmod{\alpha}$. -/
theorem exists_int_natCast_eq_abs_mul_sub_iff (m : ℕ) (α β : ℤ) :
    (∃ a : ℤ, (m : ℤ) = |α * a - β|) ↔
      ((m : ℤ) ≡ β [ZMOD α] ∨ (m : ℤ) ≡ -β [ZMOD α]) := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨a, ha⟩
    rcases abs_cases (α * a - β) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact Or.inr ⟨-a, by linarith⟩
    · exact Or.inl ⟨a, by linarith⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · refine ⟨a, ?_⟩
      have hsub : α * a - β = -(m : ℤ) := by linarith
      rw [hsub, abs_neg, abs_of_nonneg (Int.natCast_nonneg m)]
    · refine ⟨-a, ?_⟩
      have hsub : α * (-a) - β = (m : ℤ) := by linarith
      rw [hsub, abs_of_nonneg (Int.natCast_nonneg m)]

/-- Counterexample to the strict converse remark on $m = |\alpha a - \beta|$: the positive reduced
planet dance $\mathcal{P}(5, 1)$ satisfies $\mathcal{S}_7(5, 1) = \mathcal{M}(7, 3)$ with positive
multiplier $a = 3$, even though $7 \neq |5 a - 1|$ for every $a \in \mathbb{Z}$. -/
theorem planetDanceSampling_seven_five_one_counterexample :
    IsReducedForm 5 1 ∧ IsPositivePlanetDance 5 1 ∧
      planetDanceSampling 7 5 1 = modularStitchGraph 7 3 ∧
      ¬ ∃ a : ℤ, (7 : ℤ) = |5 * a - 1| := by
  refine ⟨isReducedForm_iff.mpr (Or.inr (by decide)),
    isPositivePlanetDance_iff.mpr (by decide), ?_, ?_⟩
  · have heq : (1 : ℤ) = 5 * 3 + (-2) * ((7 : ℕ) : ℤ) := by norm_num
    conv_lhs => rw [heq]
    rw [planetDanceSampling_add_int_mul_mod 7 5 (5 * 3) (-2),
      ← (planetDanceSampling_one_eq_mul_iff_gcd_eq_one (by decide) 5 3).mpr (by decide),
      modularStitchGraph_eq_planetDanceSampling (by decide) 3]
  · change ¬ ∃ a : ℤ, ((7 : ℕ) : ℤ) = |5 * a - 1|
    rw [exists_int_natCast_eq_abs_mul_sub_iff 7 5 1]
    decide

end Papers.arxiv_2511_14828
