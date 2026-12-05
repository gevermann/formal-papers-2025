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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Modular Stitch Graphs, Planet Dances, and Torus Chord Parameterizations

This module formalizes the foundational objects of Frances Herr, *Curve Stitching and Dancing
Planets* (`arXiv:2511.14828v1`):

1. **Unit-circle parameterization and chord torus**: `circleTurn` ($t \mapsto e^{2\pi i t}$ on
   `Circle`), the flat two-torus `FlatTorus := UnitAddCircle × UnitAddCircle`, its additive
   quotient identification `flatTorusQuotientAddEquiv` with $\mathbb{R}^2 / \mathbb{Z}^2$, and the
   homeomorphism `torusToChordHomeo : FlatTorus ≃ₜ (Circle × Circle)`.
2. **Modular stitch graphs**: the combinatorial definition `modularStitchGraph m a`
   ($p \mapsto ap \bmod m$ for $0 \le p < m$), its geometric characterization via $e^{2\pi i a t_k}$
   with $t_k = k / m$, congruence invariance modulo $m$, and exact cardinality $m$.
3. **Planet dances and discrete samplings**: `planetDance α β` ($\mathcal{P}(\alpha, \beta)$),
   `IsReducedForm`, `IsPositivePlanetDance`, `IsNegativePlanetDance`, `IsIntegralPlanetDance`,
   `planetDanceSampling m α β` ($\mathcal{S}_m(\alpha, \beta)$), the Fundamental Correspondence
   ($\mathcal{M}(m, a) = \mathcal{S}_m(1, a)$), chord reversal under swapping $\alpha$ and $\beta$,
   and rigid rotation `rotateChordSet` of chord families around the circle.

## Main declarations

- `Papers.arxiv_2511_14828.circleTurn`: unit-speed parameterization $t \mapsto e^{2\pi i t}$ of
  `Circle`.
- `Papers.arxiv_2511_14828.FlatTorus`: the flat torus `UnitAddCircle × UnitAddCircle`.
- `Papers.arxiv_2511_14828.flatTorusQuotientAddEquiv`: additive isomorphism
  $(\mathbb{R} \times \mathbb{R}) / \mathbb{Z}^2 \simeq_+ \mathbb{T}^2$.
- `Papers.arxiv_2511_14828.torusToChordHomeo`: homeomorphism between `FlatTorus` and the space
  `Circle × Circle` of directed chords.
- `Papers.arxiv_2511_14828.modularStitchGraph`: the modular stitch graph $\mathcal{M}(m, a)$.
- `Papers.arxiv_2511_14828.planetDance`: the continuous planet dance $\mathcal{P}(\alpha, \beta)$.
- `Papers.arxiv_2511_14828.IsReducedForm`: reduced-form predicate on $(\alpha, \beta) \in
  \mathbb{Z}^2$.
- `Papers.arxiv_2511_14828.IsPositivePlanetDance`,
  `Papers.arxiv_2511_14828.IsNegativePlanetDance`,
  `Papers.arxiv_2511_14828.IsIntegralPlanetDance`: sign and integrality predicates on planet
  dances.
- `Papers.arxiv_2511_14828.planetDanceSampling`: the $m$-sampling $\mathcal{S}_m(\alpha, \beta)$.
- `Papers.arxiv_2511_14828.modularStitchGraph_eq_planetDanceSampling`: Fundamental Correspondence
  $\mathcal{M}(m, a) = \mathcal{S}_m(1, a)$.
- `Papers.arxiv_2511_14828.rotateChord`, `Papers.arxiv_2511_14828.rotateChordSet`: rigid
  rotation of directed chords around the unit circle.

## Source correspondence

- Modular stitch graph $\mathcal{M}(m, a)$ and congruence mod $m$: `resubmission.tex:123` ->
  `modularStitchGraph`, `modularStitchGraph_congr_mod`, `ncard_modularStitchGraph`
- Geometric parameterization of $\mathcal{M}(m, a)$ (Remark 1.3): `resubmission.tex:260-262` ->
  `modularStitchGraph_eq_geometric`
- Definition of planet dance $\mathcal{P}(\alpha, \beta)$ and reduced form:
  `resubmission.tex:303-308` -> `planetDance`, `IsReducedForm`
- Positive and negative planet dances (`def:postive-negative-dances`): `resubmission.tex:309-311`
  -> `IsPositivePlanetDance`, `IsNegativePlanetDance`
- Definition of $m$-sampling $\mathcal{S}_m(\alpha, \beta)$: `resubmission.tex:356-358` ->
  `planetDanceSampling`
- Question 2 (first half) and integral planet dances: `resubmission.tex:362-366` ->
  `IsIntegralPlanetDance`, `exists_planetDance_sampling_eq_modularStitchGraph`
- Fundamental Correspondence (`lem:fundamental-correspondence`): `resubmission.tex:368-370` ->
  `modularStitchGraph_eq_planetDanceSampling`
- Space of directed chords $\mathbb{S}^1 \times \mathbb{S}^1 \cong \mathbb{R}^2 / \mathbb{Z}^2$:
  `resubmission.tex:386-396` -> `FlatTorus`, `flatTorusQuotientAddEquiv`, `torusToChordHomeo`
- Remark on chord direction: `resubmission.tex:410-412` -> `swap_image_planetDance`,
  `swap_image_planetDanceSampling`, `modularStitchGraph_five_two_ne_sampling_two_one`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_14828

/-! ### Unit-circle parameterization and the flat chord torus -/

/-- The flat two-torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z}) \times (\mathbb{R}/\mathbb{Z})$,
parameterizing ordered pairs of circle angles modulo $1$. -/
abbrev FlatTorus : Type := UnitAddCircle × UnitAddCircle

/-- Parameterization of the unit circle `Circle` by turns $t \mapsto e^{2\pi i t}$. -/
noncomputable def circleTurn (t : ℝ) : Circle :=
  AddCircle.toCircle (t : UnitAddCircle)

/-- Unfolding equation for `circleTurn`. -/
theorem circleTurn_def (t : ℝ) : circleTurn t = AddCircle.toCircle (t : UnitAddCircle) := by
  rfl

/-- Expressing `circleTurn t` as `Circle.exp (2 * π * t)`. -/
theorem circleTurn_eq_exp (t : ℝ) : circleTurn t = Circle.exp (2 * Real.pi * t) := by
  rw [circleTurn, AddCircle.toCircle_apply_mk]
  simp [div_one]

@[simp]
theorem coe_circleTurn (t : ℝ) :
    ((circleTurn t : Circle) : ℂ) = Complex.exp (2 * Real.pi * t * Complex.I) := by
  rw [circleTurn_eq_exp, Circle.coe_exp]
  push_cast
  ring_nf

@[simp]
theorem circleTurn_zero : circleTurn 0 = 1 := by
  simp [circleTurn]

/-- Addition of real turn angles corresponds to multiplication on `Circle`. -/
theorem circleTurn_add (s t : ℝ) : circleTurn (s + t) = circleTurn s * circleTurn t := by
  simp only [circleTurn, QuotientAddGroup.mk_add, AddCircle.toCircle_add]

@[simp]
theorem circleTurn_neg (t : ℝ) : circleTurn (-t) = (circleTurn t)⁻¹ := by
  simp only [circleTurn, QuotientAddGroup.mk_neg, AddCircle.toCircle_neg]

/-- Subtraction of real turn angles corresponds to division on `Circle`. -/
theorem circleTurn_sub (s t : ℝ) : circleTurn (s - t) = circleTurn s * (circleTurn t)⁻¹ := by
  rw [sub_eq_add_neg, circleTurn_add, circleTurn_neg]

/-- Two real parameters determine the same point on `Circle` iff they coincide in
`UnitAddCircle`. -/
theorem circleTurn_eq_iff {s t : ℝ} :
    circleTurn s = circleTurn t ↔ (s : UnitAddCircle) = (t : UnitAddCircle) :=
  (AddCircle.injective_toCircle one_ne_zero).eq_iff

/-- `circleTurn t = 1` holds if and only if $t \in \mathbb{Z}$. -/
theorem circleTurn_eq_one_iff {t : ℝ} : circleTurn t = 1 ↔ ∃ k : ℤ, t = k := by
  rw [← circleTurn_zero, circleTurn_eq_iff, QuotientAddGroup.mk_zero,
    AddCircle.coe_eq_zero_iff (p := (1 : ℝ))]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩

/-- `circleTurn s = circleTurn t` holds if and only if $s - t \in \mathbb{Z}$. -/
theorem circleTurn_eq_iff_exists_int {s t : ℝ} :
    circleTurn s = circleTurn t ↔ ∃ k : ℤ, s - t = k := by
  rw [circleTurn_eq_iff, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
    AddCircle.coe_eq_zero_iff (p := (1 : ℝ))]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk.symm⟩

@[simp]
theorem circleTurn_intCast (k : ℤ) : circleTurn (k : ℝ) = 1 :=
  circleTurn_eq_one_iff.mpr ⟨k, rfl⟩

@[simp]
theorem circleTurn_natCast (k : ℕ) : circleTurn (k : ℝ) = 1 := by
  exact_mod_cast circleTurn_intCast k

@[simp]
theorem circleTurn_one : circleTurn 1 = 1 := by
  exact_mod_cast circleTurn_intCast 1

/-- Periodicity of `circleTurn` under integer shifts. -/
theorem circleTurn_add_intCast (t : ℝ) (k : ℤ) : circleTurn (t + k) = circleTurn t := by
  rw [circleTurn_add, circleTurn_intCast, mul_one]

/-- The integer lattice $\mathbb{Z}^2 \le \mathbb{R} \times \mathbb{R}$. -/
def intLatticeR2 : AddSubgroup (ℝ × ℝ) where
  carrier := {p | (∃ m : ℤ, p.1 = m) ∧ (∃ n : ℤ, p.2 = n)}
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨⟨m₁, rfl⟩, ⟨n₁, rfl⟩⟩ ⟨⟨m₂, rfl⟩, ⟨n₂, rfl⟩⟩
    exact ⟨⟨m₁ + m₂, by simp⟩, ⟨n₁ + n₂, by simp⟩⟩
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro ⟨x, y⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    exact ⟨⟨-m, by simp⟩, ⟨-n, by simp⟩⟩

@[simp]
theorem mem_intLatticeR2_iff {p : ℝ × ℝ} :
    p ∈ intLatticeR2 ↔ (∃ m : ℤ, p.1 = m) ∧ (∃ n : ℤ, p.2 = n) := by
  rfl

private def toFlatTorusHom : (ℝ × ℝ) →+ FlatTorus where
  toFun p := ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))
  map_zero' := by rfl
  map_add' p q := by ext <;> simp

/-- Canonical additive isomorphism $(\mathbb{R} \times \mathbb{R}) / \mathbb{Z}^2 \simeq_+
\mathbb{T}^2$ identifying the quotient of the plane by $\mathbb{Z}^2$ with `FlatTorus`. -/
noncomputable def flatTorusQuotientAddEquiv : ((ℝ × ℝ) ⧸ intLatticeR2) ≃+ FlatTorus := by
  refine AddEquiv.ofBijective
    (QuotientAddGroup.lift intLatticeR2 toFlatTorusHom ?_) ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    change (((m : ℝ) : UnitAddCircle), ((n : ℝ) : UnitAddCircle)) = 0
    have hm : ((m : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m, by simp⟩
    have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp⟩
    exact Prod.ext hm hn
  · rintro p₁ p₂ h
    induction p₁ using QuotientAddGroup.induction_on with | H a =>
    induction p₂ using QuotientAddGroup.induction_on with | H b =>
    rw [QuotientAddGroup.eq]
    have h1 : ((-a.1 + b.1 : ℝ) : UnitAddCircle) = 0 := by
      have hx := congrArg Prod.fst h
      change (a.1 : UnitAddCircle) = (b.1 : UnitAddCircle) at hx
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, hx, neg_add_cancel]
    have h2 : ((-a.2 + b.2 : ℝ) : UnitAddCircle) = 0 := by
      have hy := congrArg Prod.snd h
      change (a.2 : UnitAddCircle) = (b.2 : UnitAddCircle) at hy
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, hy, neg_add_cancel]
    rcases (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h1 with ⟨m, hm⟩
    rcases (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h2 with ⟨n, hn⟩
    exact ⟨⟨m, by simpa using hm.symm⟩, ⟨n, by simpa using hn.symm⟩⟩
  · rintro ⟨u, v⟩
    induction u using QuotientAddGroup.induction_on with | H x =>
    induction v using QuotientAddGroup.induction_on with | H y =>
    exact ⟨QuotientAddGroup.mk (x, y), rfl⟩

@[simp]
theorem flatTorusQuotientAddEquiv_mk (x y : ℝ) :
    flatTorusQuotientAddEquiv (QuotientAddGroup.mk (x, y)) =
      ((x : UnitAddCircle), (y : UnitAddCircle)) := by
  rfl

/-- Homeomorphism identifying the flat torus `FlatTorus` with the space `Circle × Circle` of
directed chords on the unit circle. -/
noncomputable def torusToChordHomeo : FlatTorus ≃ₜ (Circle × Circle) :=
  (AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero)

@[simp]
theorem torusToChordHomeo_apply (x y : UnitAddCircle) :
    torusToChordHomeo (x, y) = (AddCircle.toCircle x, AddCircle.toCircle y) := by
  simp [torusToChordHomeo, AddCircle.homeomorphCircle_apply]

/-- Evaluating `torusToChordHomeo` on real turn representatives `(s, t)` yields
`(circleTurn s, circleTurn t)`. -/
theorem torusToChordHomeo_coe (s t : ℝ) :
    torusToChordHomeo ((s : UnitAddCircle), (t : UnitAddCircle)) =
      (circleTurn s, circleTurn t) := by
  simp [circleTurn]

@[simp]
theorem torusToChordHomeo_zero : torusToChordHomeo 0 = (1, 1) := by
  change torusToChordHomeo (0, 0) = (1, 1)
  simp

/-- `torusToChordHomeo` intertwines addition on `FlatTorus` with componentwise multiplication on
`Circle × Circle`. -/
theorem torusToChordHomeo_add (p q : FlatTorus) :
    torusToChordHomeo (p + q) = torusToChordHomeo p * torusToChordHomeo q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp [Prod.add_def, AddCircle.toCircle_add]

@[simp]
theorem torusToChordHomeo_symm_circleTurn (s t : ℝ) :
    torusToChordHomeo.symm (circleTurn s, circleTurn t) =
      ((s : UnitAddCircle), (t : UnitAddCircle)) := by
  apply torusToChordHomeo.injective
  simp [circleTurn]

/-! ### Modular stitch graphs -/

/-- The modular stitch graph $\mathcal{M}(m, a)$: for $m$ evenly spaced points around the unit
circle labeled $0$ through $m - 1$, connect point $p$ to $(a p \bmod m)$ by a directed chord. -/
noncomputable def modularStitchGraph (m : ℕ) (a : ℤ) : Set (Circle × Circle) :=
  {c | ∃ p < m, c = (circleTurn ((p : ℝ) / m), circleTurn ((((a * (p : ℤ)) % m : ℤ) : ℝ) / m))}

/-- Unfolding equation for `modularStitchGraph`. -/
theorem modularStitchGraph_def (m : ℕ) (a : ℤ) :
    modularStitchGraph m a =
      {c | ∃ p < m,
        c = (circleTurn ((p : ℝ) / m), circleTurn ((((a * (p : ℤ)) % m : ℤ) : ℝ) / m))} := by
  rfl

@[simp]
theorem mem_modularStitchGraph_iff {m : ℕ} {a : ℤ} {c : Circle × Circle} :
    c ∈ modularStitchGraph m a ↔
      ∃ p < m,
        c = (circleTurn ((p : ℝ) / m), circleTurn ((((a * (p : ℤ)) % m : ℤ) : ℝ) / m)) := by
  rfl

/-- Geometric characterization of the modular stitch graph $\mathcal{M}(m, a)$ via endpoints
$(e^{2\pi i t_k}, e^{2\pi i a t_k})$ with $t_k = k / m$ for $0 \le k < m$. -/
theorem modularStitchGraph_eq_geometric {m : ℕ} (hm : 0 < m) (a : ℤ) :
    modularStitchGraph m a =
      {c | ∃ k < m, c = (circleTurn ((k : ℝ) / m), circleTurn ((a : ℝ) * ((k : ℝ) / m)))} := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext c
  simp only [mem_modularStitchGraph_iff, Set.mem_ofPred_eq]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  have hmod : circleTurn ((((a * (k : ℤ)) % m : ℤ) : ℝ) / m) =
      circleTurn ((a : ℝ) * ((k : ℝ) / m)) := by
    rw [circleTurn_eq_iff_exists_int]
    refine ⟨-((a * (k : ℤ)) / m), ?_⟩
    have hdiv : (a * (k : ℤ)) % m + (m : ℤ) * ((a * (k : ℤ)) / m) = a * (k : ℤ) :=
      Int.emod_add_mul_ediv (a * (k : ℤ)) m
    have hdivR : (((a * (k : ℤ)) % m : ℤ) : ℝ) +
        (m : ℝ) * (((a * (k : ℤ)) / m : ℤ) : ℝ) = (a : ℝ) * (k : ℝ) := by
      exact_mod_cast hdiv
    field_simp [hmR]
    push_cast
    linarith
  rw [hmod]

/-- Multipliers congruent modulo $m$ determine the exact same modular stitch graph
$\mathcal{M}(m, a)$. -/
theorem modularStitchGraph_congr_mod {m : ℕ} {a₁ a₂ : ℤ} (h : a₁ ≡ a₂ [ZMOD m]) :
    modularStitchGraph m a₁ = modularStitchGraph m a₂ := by
  ext c
  simp only [mem_modularStitchGraph_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  have hmul : a₁ * (p : ℤ) ≡ a₂ * (p : ℤ) [ZMOD m] := h.mul_right (p : ℤ)
  rw [Int.ModEq] at hmul
  rw [hmul]

/-- Every modular stitch graph $\mathcal{M}(m, a)$ is a finite set of directed chords. -/
theorem finite_modularStitchGraph (m : ℕ) (a : ℤ) : (modularStitchGraph m a).Finite := by
  refine ((Set.finite_lt_nat m).image
    (fun p : ℕ ↦
      (circleTurn ((p : ℝ) / m), circleTurn ((((a * (p : ℤ)) % m : ℤ) : ℝ) / m)))).subset ?_
  rintro c ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

/-- For any positive modulus $m > 0$, the modular stitch graph $\mathcal{M}(m, a)$ consists of
exactly $m$ distinct directed chords. -/
theorem ncard_modularStitchGraph {m : ℕ} (hm : 0 < m) (a : ℤ) :
    Set.ncard (modularStitchGraph m a) = m := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let f : ℕ → Circle × Circle :=
    fun p ↦ (circleTurn ((p : ℝ) / m), circleTurn ((((a * (p : ℤ)) % m : ℤ) : ℝ) / m))
  have heq : modularStitchGraph m a = f '' Set.Iio m := by
    ext c
    simp [modularStitchGraph, f, eq_comm]
  have hinj : Set.InjOn f (Set.Iio m) := by
    intro p₁ hp₁ p₂ hp₂ hfp
    have h1 : circleTurn ((p₁ : ℝ) / m) = circleTurn ((p₂ : ℝ) / m) := congrArg Prod.fst hfp
    rcases circleTurn_eq_iff_exists_int.mp h1 with ⟨k, hk⟩
    have hlt₁ : (p₁ : ℝ) / m < 1 := (div_lt_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_lt.mpr hp₁)
    have hlt₂ : (p₂ : ℝ) / m < 1 := (div_lt_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_lt.mpr hp₂)
    have hnn₁ : 0 ≤ (p₁ : ℝ) / m := by positivity
    have hnn₂ : 0 ≤ (p₂ : ℝ) / m := by positivity
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hk0 : k = 0 := by
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    subst hk0
    have hsub : (p₁ : ℝ) / m = (p₂ : ℝ) / m := by linarith
    have hpR : (p₁ : ℝ) = (p₂ : ℝ) := by
      field_simp [hmR] at hsub
      exact hsub
    exact Nat.cast_injective hpR
  rw [heq, hinj.ncard_image, Set.ncard_Iio_nat]

/-! ### Planet dances, reduced form, signs, and discrete samplings -/

/-- A planet dance $\mathcal{P}(\alpha, \beta)$ for $\alpha, \beta \in \mathbb{Z}$: the continuous
family of directed chords with initial endpoint $e^{2\pi i \alpha t}$ and terminal endpoint
$e^{2\pi i \beta t}$ for $t \in [0, 1]$. -/
noncomputable def planetDance (α β : ℤ) : Set (Circle × Circle) :=
  {c | ∃ t ∈ Set.Icc (0 : ℝ) 1, c = (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t))}

/-- Unfolding equation for `planetDance`. -/
theorem planetDance_def (α β : ℤ) :
    planetDance α β =
      {c | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        c = (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t))} := by
  rfl

@[simp]
theorem mem_planetDance_iff {α β : ℤ} {c : Circle × Circle} :
    c ∈ planetDance α β ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, c = (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t)) := by
  rfl

/-- By integer periodicity of `circleTurn`, parameterizing $\mathcal{P}(\alpha, \beta)$ over
$[0, 1]$ yields the same set of chords as parameterizing over all $t \in \mathbb{R}$. -/
theorem planetDance_eq_range (α β : ℤ) :
    planetDance α β =
      Set.range (fun t : ℝ ↦ (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t))) := by
  ext c
  simp only [mem_planetDance_iff, Set.mem_range]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have hα : circleTurn ((α : ℝ) * t) = circleTurn ((α : ℝ) * Int.fract t) := by
      have hsplit : (α : ℝ) * t = (α : ℝ) * Int.fract t + ((α * ⌊t⌋ : ℤ) : ℝ) := by
        rw [Int.fract]
        push_cast
        ring
      rw [hsplit, circleTurn_add_intCast]
    have hβ : circleTurn ((β : ℝ) * t) = circleTurn ((β : ℝ) * Int.fract t) := by
      have hsplit : (β : ℝ) * t = (β : ℝ) * Int.fract t + ((β * ⌊t⌋ : ℤ) : ℝ) := by
        rw [Int.fract]
        push_cast
        ring
      rw [hsplit, circleTurn_add_intCast]
    rw [hα, hβ]

/-- Membership in `planetDance α β` characterized over all real parameters $t \in \mathbb{R}$. -/
theorem mem_planetDance_iff_exists_real {α β : ℤ} {c : Circle × Circle} :
    c ∈ planetDance α β ↔
      ∃ t : ℝ, c = (circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t)) := by
  rw [planetDance_eq_range, Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩

/-- A planet dance $\mathcal{P}(\alpha, \beta)$ is in reduced form if it is $\mathcal{P}(0, 0)$,
$\mathcal{P}(0, 1)$, $\mathcal{P}(1, 0)$, or satisfies $\gcd(\alpha, \beta) = 1$. -/
def IsReducedForm (α β : ℤ) : Prop :=
  (α = 0 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ Int.gcd α β = 1

/-- Unfolding equation for `IsReducedForm`. -/
theorem isReducedForm_def (α β : ℤ) :
    IsReducedForm α β =
      ((α = 0 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ Int.gcd α β = 1) := by
  rfl

@[simp]
theorem isReducedForm_iff {α β : ℤ} :
    IsReducedForm α β ↔ (α = 0 ∧ β = 0) ∨ Int.gcd α β = 1 := by
  unfold IsReducedForm
  constructor
  · rintro (h00 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hgcd)
    · exact Or.inl h00
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr hgcd
  · rintro (h00 | hgcd)
    · exact Or.inl h00
    · exact Or.inr (Or.inr (Or.inr hgcd))

/-- Every non-trivial reduced planet dance $(\alpha, \beta) \neq (0, 0)$ satisfies
$\gcd(\alpha, \beta) = 1$. -/
theorem IsReducedForm.gcd_eq_one_of_ne_zero {α β : ℤ} (h : IsReducedForm α β)
    (hne : ¬ (α = 0 ∧ β = 0)) : Int.gcd α β = 1 := by
  rcases isReducedForm_iff.mp h with h00 | hgcd
  · exact False.elim (hne h00)
  · exact hgcd

/-- A planet dance $\mathcal{P}(\alpha, \beta)$ is positive if $\alpha$ and $\beta$ have the same
nonzero sign. -/
def IsPositivePlanetDance (α β : ℤ) : Prop :=
  (0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0)

/-- Unfolding equation for `IsPositivePlanetDance`. -/
theorem isPositivePlanetDance_def (α β : ℤ) :
    IsPositivePlanetDance α β = ((0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0)) := by
  rfl

@[simp]
theorem isPositivePlanetDance_iff {α β : ℤ} :
    IsPositivePlanetDance α β ↔ 0 < α * β :=
  mul_pos_iff.symm

/-- A planet dance $\mathcal{P}(\alpha, \beta)$ is negative if $\alpha$ and $\beta$ have opposite
nonzero signs. -/
def IsNegativePlanetDance (α β : ℤ) : Prop :=
  (0 < α ∧ β < 0) ∨ (α < 0 ∧ 0 < β)

/-- Unfolding equation for `IsNegativePlanetDance`. -/
theorem isNegativePlanetDance_def (α β : ℤ) :
    IsNegativePlanetDance α β = ((0 < α ∧ β < 0) ∨ (α < 0 ∧ 0 < β)) := by
  rfl

@[simp]
theorem isNegativePlanetDance_iff {α β : ℤ} :
    IsNegativePlanetDance α β ↔ α * β < 0 :=
  mul_neg_iff.symm

/-- A planet dance $\mathcal{P}(\alpha, \beta)$ is integral if $\alpha = 1$. -/
def IsIntegralPlanetDance (α _β : ℤ) : Prop :=
  α = 1

/-- Unfolding equation for `IsIntegralPlanetDance`. -/
theorem isIntegralPlanetDance_def (α β : ℤ) : IsIntegralPlanetDance α β = (α = 1) := by
  rfl

@[simp]
theorem isIntegralPlanetDance_iff {α β : ℤ} : IsIntegralPlanetDance α β ↔ α = 1 := by
  rfl

/-- The $m$-sampling $\mathcal{S}_m(\alpha, \beta)$ of a planet dance $\mathcal{P}(\alpha, \beta)$:
the finite set of chords at $t = 0, \frac{1}{m}, \dots, \frac{m - 1}{m}$. -/
noncomputable def planetDanceSampling (m : ℕ) (α β : ℤ) : Set (Circle × Circle) :=
  {c | ∃ k < m,
    c = (circleTurn ((α : ℝ) * ((k : ℝ) / m)), circleTurn ((β : ℝ) * ((k : ℝ) / m)))}

/-- Unfolding equation for `planetDanceSampling`. -/
theorem planetDanceSampling_def (m : ℕ) (α β : ℤ) :
    planetDanceSampling m α β =
      {c | ∃ k < m,
        c = (circleTurn ((α : ℝ) * ((k : ℝ) / m)), circleTurn ((β : ℝ) * ((k : ℝ) / m)))} := by
  rfl

@[simp]
theorem mem_planetDanceSampling_iff {m : ℕ} {α β : ℤ} {c : Circle × Circle} :
    c ∈ planetDanceSampling m α β ↔
      ∃ k < m,
        c = (circleTurn ((α : ℝ) * ((k : ℝ) / m)), circleTurn ((β : ℝ) * ((k : ℝ) / m))) := by
  rfl

/-- For any positive modulus $m > 0$, every chord in the $m$-sampling $\mathcal{S}_m(\alpha, \beta)$
belongs to the continuous planet dance $\mathcal{P}(\alpha, \beta)$. -/
theorem planetDanceSampling_subset_planetDance {m : ℕ} (hm : 0 < m) (α β : ℤ) :
    planetDanceSampling m α β ⊆ planetDance α β := by
  rintro c ⟨k, hk, rfl⟩
  refine ⟨(k : ℝ) / m, ⟨by positivity, ?_⟩, rfl⟩
  exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hk.le)

/-- Every $m$-sampling $\mathcal{S}_m(\alpha, \beta)$ is a finite set of directed chords. -/
theorem finite_planetDanceSampling (m : ℕ) (α β : ℤ) :
    (planetDanceSampling m α β).Finite := by
  refine ((Set.finite_lt_nat m).image (fun k : ℕ ↦
    (circleTurn ((α : ℝ) * ((k : ℝ) / m)), circleTurn ((β : ℝ) * ((k : ℝ) / m))))).subset ?_
  rintro c ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl⟩

/-- **Fundamental Correspondence**: for every positive modulus $m > 0$ and integer multiplier $a$,
the modular stitch graph $\mathcal{M}(m, a)$ equals the $m$-sampling $\mathcal{S}_m(1, a)$ of the
integral planet dance $\mathcal{P}(1, a)$. -/
theorem modularStitchGraph_eq_planetDanceSampling {m : ℕ} (hm : 0 < m) (a : ℤ) :
    modularStitchGraph m a = planetDanceSampling m 1 a := by
  rw [modularStitchGraph_eq_geometric hm a]
  ext c
  simp [planetDanceSampling]

/-- Affirmative answer to the first half of the sampling-correspondence question: every modular
stitch graph $\mathcal{M}(m, a)$ ($m > 0$) arises as an $m$-sampling $\mathcal{S}_m(\alpha, \beta)$
of some planet dance. -/
theorem exists_planetDance_sampling_eq_modularStitchGraph {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ∃ α β : ℤ, modularStitchGraph m a = planetDanceSampling m α β :=
  ⟨1, a, modularStitchGraph_eq_planetDanceSampling hm a⟩

/-! ### Chord direction and circle rotations -/

/-- Swapping $\alpha$ and $\beta$ reverses the orientation of every chord in
$\mathcal{P}(\alpha, \beta)$. -/
theorem swap_image_planetDance (α β : ℤ) :
    Prod.swap '' planetDance α β = planetDance β α := by
  ext ⟨p, q⟩
  simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, mem_planetDance_iff]
  constructor
  · rintro ⟨a, b, ⟨t, ht, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨t, ht, rfl, rfl⟩
  · rintro ⟨t, ht, hp, hq⟩
    exact ⟨q, p, ⟨t, ht, hq, hp⟩, rfl, rfl⟩

/-- Swapping $\alpha$ and $\beta$ reverses the orientation of every chord in the discrete sampling
$\mathcal{S}_m(\alpha, \beta)$. -/
theorem swap_image_planetDanceSampling (m : ℕ) (α β : ℤ) :
    Prod.swap '' planetDanceSampling m α β = planetDanceSampling m β α := by
  ext ⟨p, q⟩
  simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
    mem_planetDanceSampling_iff]
  constructor
  · rintro ⟨a, b, ⟨k, hk, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨k, hk, rfl, rfl⟩
  · rintro ⟨k, hk, hp, hq⟩
    exact ⟨q, p, ⟨k, hk, hq, hp⟩, rfl, rfl⟩

/-- Chord direction distinguishes $\mathcal{M}(m, a) = \mathcal{S}_m(1, a)$ from
$\mathcal{S}_m(a, 1)$: for $m = 5$ and $a = 2$, the two sets of directed chords are distinct. -/
theorem modularStitchGraph_five_two_ne_sampling_two_one :
    modularStitchGraph 5 2 ≠ planetDanceSampling 5 2 1 := by
  intro h
  have hmem : (circleTurn ((1 : ℝ) / 5), circleTurn ((2 : ℝ) / 5)) ∈ modularStitchGraph 5 2 := by
    rw [modularStitchGraph_eq_geometric (by decide) 2]
    exact ⟨1, by decide, by norm_num⟩
  rw [h, mem_planetDanceSampling_iff] at hmem
  rcases hmem with ⟨k, hk, hk_eq⟩
  have h1 := circleTurn_eq_iff_exists_int.mp (congrArg Prod.fst hk_eq)
  have h2 := circleTurn_eq_iff_exists_int.mp (congrArg Prod.snd hk_eq)
  rcases h1 with ⟨m₁, hm₁⟩
  rcases h2 with ⟨m₂, hm₂⟩
  have h1' : (1 : ℤ) - 2 * (k : ℤ) = 5 * m₁ := by
    have hr : (1 : ℝ) - 2 * (k : ℝ) = 5 * (m₁ : ℝ) := by linarith
    exact_mod_cast hr
  have h2' : (2 : ℤ) - (k : ℤ) = 5 * m₂ := by
    have hr : (2 : ℝ) - (k : ℝ) = 5 * (m₂ : ℝ) := by linarith
    exact_mod_cast hr
  omega

/-- Rigid rotation of a directed chord around the unit circle by $\rho \in \mathbb{R}$ turns
(multiplying both endpoints by $e^{2\pi i \rho}$). -/
noncomputable def rotateChord (ρ : ℝ) (c : Circle × Circle) : Circle × Circle :=
  (circleTurn ρ * c.1, circleTurn ρ * c.2)

/-- Unfolding equation for `rotateChord`. -/
theorem rotateChord_def (ρ : ℝ) (c : Circle × Circle) :
    rotateChord ρ c = (circleTurn ρ * c.1, circleTurn ρ * c.2) := by
  rfl

@[simp]
theorem rotateChord_apply (ρ : ℝ) (p q : Circle) :
    rotateChord ρ (p, q) = (circleTurn ρ * p, circleTurn ρ * q) := by
  rfl

@[simp]
theorem rotateChord_zero (c : Circle × Circle) : rotateChord 0 c = c := by
  rcases c with ⟨p, q⟩
  simp [rotateChord]

/-- Composition of chord rotations adds the turn angles. -/
theorem rotateChord_add (ρ₁ ρ₂ : ℝ) (c : Circle × Circle) :
    rotateChord (ρ₁ + ρ₂) c = rotateChord ρ₁ (rotateChord ρ₂ c) := by
  rcases c with ⟨p, q⟩
  simp [rotateChord, circleTurn_add, mul_assoc]

/-- Rotating `(circleTurn s, circleTurn t)` by `ρ` shifts both turn angles by `ρ`. -/
theorem rotateChord_circleTurn (ρ s t : ℝ) :
    rotateChord ρ (circleTurn s, circleTurn t) = (circleTurn (s + ρ), circleTurn (t + ρ)) := by
  simp [rotateChord, circleTurn_add, mul_comm]

/-- On `FlatTorus`, rotating a chord by `ρ` turns translates its torus coordinates along the
diagonal `(ρ, ρ)`. -/
theorem torusToChordHomeo_symm_rotateChord (ρ : ℝ) (c : Circle × Circle) :
    torusToChordHomeo.symm (rotateChord ρ c) =
      torusToChordHomeo.symm c + ((ρ : UnitAddCircle), (ρ : UnitAddCircle)) := by
  apply torusToChordHomeo.injective
  rw [torusToChordHomeo.apply_symm_apply, torusToChordHomeo_add,
    torusToChordHomeo.apply_symm_apply, torusToChordHomeo_coe]
  rcases c with ⟨p, q⟩
  simp [rotateChord, mul_comm]

/-- Rigid rotation of a set of directed chords by $\rho$ turns around the unit circle. -/
noncomputable def rotateChordSet (ρ : ℝ) (S : Set (Circle × Circle)) : Set (Circle × Circle) :=
  rotateChord ρ '' S

/-- Unfolding equation for `rotateChordSet`. -/
theorem rotateChordSet_def (ρ : ℝ) (S : Set (Circle × Circle)) :
    rotateChordSet ρ S = rotateChord ρ '' S := by
  rfl

@[simp]
theorem mem_rotateChordSet_iff {ρ : ℝ} {S : Set (Circle × Circle)} {c : Circle × Circle} :
    c ∈ rotateChordSet ρ S ↔ ∃ c₀ ∈ S, rotateChord ρ c₀ = c := by
  rfl

/-- Characterization of chords in a rotated planet dance `rotateChordSet ρ (planetDance α β)`. -/
theorem rotateChordSet_planetDance_iff {ρ : ℝ} {α β : ℤ} {c : Circle × Circle} :
    c ∈ rotateChordSet ρ (planetDance α β) ↔
      ∃ t : ℝ, c = (circleTurn ((α : ℝ) * t + ρ), circleTurn ((β : ℝ) * t + ρ)) := by
  rw [mem_rotateChordSet_iff]
  constructor
  · rintro ⟨c₀, hc₀, rfl⟩
    rcases mem_planetDance_iff_exists_real.mp hc₀ with ⟨t, rfl⟩
    exact ⟨t, by rw [rotateChord_circleTurn]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(circleTurn ((α : ℝ) * t), circleTurn ((β : ℝ) * t)), ?_, ?_⟩
    · exact mem_planetDance_iff_exists_real.mpr ⟨t, rfl⟩
    · rw [rotateChord_circleTurn]

end Papers.arxiv_2511_14828
