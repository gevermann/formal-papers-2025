module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "Incidence Gain Graphs and
   Generalized Quadrangles", arXiv:2502.01805, https://arxiv.org/abs/2502.01805. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01805.MainTheorem
public import PaperLib.Combinatorics.Configuration.AffinePlane

/-!
# Affine Plane Gain Graphs and Generalized Quadrangles over Arbitrary Fields

Formalizes Section 2 of the source paper on the canonical coordinate affine plane
`(K × K, Configuration.AffinePlaneLine K)` over an arbitrary field `K`: vertical/non-vertical line
classification `affinePlaneLineEquiv K`, the affine gain function `affineGainFun K`, Theorem 7
(`theorem7_isWeakGeneralizedQuadrangle`), finite-order parameter formulas (`theorem7_finite_params`,
yielding `GQ(q + 1, q - 1)`), and non-vacuity witnesses (`ZMod 2` firm non-thick `GQ(3, 1)`,
`ZMod 3` thick `Configuration.IsGeneralizedQuadrangle` `GQ(4, 2)`, and infinite `ℚ`).

## Main declarations

- `Papers.«arxiv-2502.01805».affinePlaneToIsLinearSpace`: every `Configuration.AffinePlane` is an
  `IsLinearSpace`.
- `Papers.«arxiv-2502.01805».verticalLine`, `Papers.«arxiv-2502.01805».nonverticalLine`,
  `Papers.«arxiv-2502.01805».affinePlaneLineEquiv`: explicit classification of
  `Configuration.AffinePlaneLine K` into vertical lines `L_b` and non-vertical lines `L_{m, b}`.
- `Papers.«arxiv-2502.01805».affineGainFun`: the `(K, +)`-valued incidence gain homomorphism on
  the coordinate affine plane over `K`.
- `Papers.«arxiv-2502.01805».theorem7_isWeakGeneralizedQuadrangle`: Theorem 7 for arbitrary
  fields `K`.
- `Papers.«arxiv-2502.01805».theorem7_toIsGeneralizedQuadrangle`,
  `Papers.«arxiv-2502.01805».theorem7_finite_params`,
  `Papers.«arxiv-2502.01805».theorem7_zmodTwo_firm_not_thick`,
  `Papers.«arxiv-2502.01805».theorem7_zmodThree_thick_gq`,
  `Papers.«arxiv-2502.01805».theorem7_rat_infinite`: thickness criterion, finite parameters
  `GQ(q + 1, q - 1)`, and finite/infinite non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2502.01805v1`), Section 2 (`main.tex:260-382`):
  - Coordinate affine plane (`main.tex:262`): `verticalLine`, `nonverticalLine`,
    `affinePlaneLineEquiv`.
  - Theorem 7 (`main.tex:264-379`): `affineGainFun`, `rho_affine_bijective`,
    `theorem7_isWeakGeneralizedQuadrangle`.
  - Finite order `GQ(q + 1, q - 1)` remark (`main.tex:381`): `theorem7_finite_params`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01805

universe u v

/-! ### Affine planes are linear spaces -/

/-- Every combinatorial `Configuration.AffinePlane P L` is an `IsLinearSpace P L`. -/
theorem affinePlaneToIsLinearSpace (P : Type u) (L : Type v) [Membership P L]
    [Configuration.AffinePlane P L] : IsLinearSpace P L :=
  { existsUnique_line := fun _ _ hne ↦ Configuration.AffinePlane.existsUnique_line hne
    two_le_pointsOn := Configuration.AffinePlane.exists_pair_mem_line (P := P) (L := L)
    exists_not_mem := by
      obtain ⟨p₁, p₂, p₃, h₁₂, _, _, hnc⟩ :=
        Configuration.AffinePlane.exists_noncollinear (P := P) (L := L)
      obtain ⟨l, ⟨hp₁, hp₂⟩, -⟩ :=
        Configuration.AffinePlane.existsUnique_line (P := P) (L := L) h₁₂
      exact ⟨p₃, l, fun hp₃ ↦ hnc ⟨l, hp₁, hp₂, hp₃⟩⟩ }

/-- Canonical `IsLinearSpace` instance on every `Configuration.AffinePlane`. -/
instance instIsLinearSpaceAffinePlane (P : Type u) (L : Type v) [Membership P L]
    [Configuration.AffinePlane P L] : IsLinearSpace P L :=
  affinePlaneToIsLinearSpace P L

/-! ### Vertical and non-vertical line classification on `Configuration.AffinePlaneLine K` -/

section CoordinateLines

variable (K : Type u) [Field K]

/-- Vertical line `L_b = { (b, y) | y ∈ K }` in `Configuration.AffinePlaneLine K`. -/
def verticalLine (b : K) : Configuration.AffinePlaneLine K :=
  ⟨AffineSubspace.mk' (b, 0) (Submodule.span K {(0, 1)}), by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (by simp)⟩

/-- Non-vertical line `L_{m, b} = { (x, m * x + b) | x ∈ K }` in
`Configuration.AffinePlaneLine K`. -/
def nonverticalLine (m b : K) : Configuration.AffinePlaneLine K :=
  ⟨AffineSubspace.mk' (0, b) (Submodule.span K {(1, m)}), by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (by simp)⟩

variable {K}

/-- Membership characterization for `verticalLine K b`. -/
lemma mem_verticalLine_iff {p : K × K} {b : K} :
    p ∈ verticalLine K b ↔ p.1 = b := by
  change p ∈ AffineSubspace.mk' (b, 0) (Submodule.span K {(0, 1)}) ↔ p.1 = b
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc1 := congrArg Prod.fst hc
    change c * 0 = p.1 - b at hc1
    rw [mul_zero] at hc1
    exact sub_eq_zero.mp hc1.symm
  · intro hp
    refine ⟨p.2, ?_⟩
    ext
    · change p.2 * 0 = p.1 - b
      simp [hp]
    · change p.2 * 1 = p.2 - 0
      simp

/-- Membership characterization for `verticalLine K b` coerced to `AffineSubspace`. -/
@[simp] lemma mem_coe_verticalLine_iff {p : K × K} {b : K} :
    p ∈ (verticalLine K b : AffineSubspace K (K × K)) ↔ p.1 = b :=
  mem_verticalLine_iff

/-- Membership characterization for `nonverticalLine K m b`. -/
lemma mem_nonverticalLine_iff {p : K × K} {m b : K} :
    p ∈ nonverticalLine K m b ↔ p.2 = m * p.1 + b := by
  change p ∈ AffineSubspace.mk' (0, b) (Submodule.span K {(1, m)}) ↔ p.2 = m * p.1 + b
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc1 : c * 1 = p.1 - 0 := congrArg Prod.fst hc
    have hc2 : c * m = p.2 - b := congrArg Prod.snd hc
    rw [mul_one, sub_zero] at hc1
    rw [hc1, mul_comm] at hc2
    exact eq_add_of_sub_eq hc2.symm
  · intro hp
    refine ⟨p.1, ?_⟩
    ext
    · change p.1 * 1 = p.1 - 0
      simp
    · change p.1 * m = p.2 - b
      rw [hp]
      ring

/-- Membership characterization for `nonverticalLine K m b` coerced to `AffineSubspace`. -/
@[simp] lemma mem_coe_nonverticalLine_iff {p : K × K} {m b : K} :
    p ∈ (nonverticalLine K m b : AffineSubspace K (K × K)) ↔ p.2 = m * p.1 + b :=
  mem_nonverticalLine_iff

/-- `verticalLine K` is injective. -/
@[simp] lemma verticalLine_inj {b₁ b₂ : K} :
    verticalLine K b₁ = verticalLine K b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h
    have hm : (b₁, (0 : K)) ∈ verticalLine K b₂ := h ▸ mem_verticalLine_iff.mpr rfl
    exact mem_verticalLine_iff.mp hm
  · rintro rfl; rfl

/-- `nonverticalLine K` is injective in slope and `y`-intercept. -/
@[simp] lemma nonverticalLine_inj {m₁ b₁ m₂ b₂ : K} :
    nonverticalLine K m₁ b₁ = nonverticalLine K m₂ b₂ ↔ m₁ = m₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hm0 : ((0 : K), b₁) ∈ nonverticalLine K m₂ b₂ :=
      h ▸ mem_nonverticalLine_iff.mpr (by simp)
    have hb : b₁ = b₂ := by simpa using mem_nonverticalLine_iff.mp hm0
    have hm1 : ((1 : K), m₁ + b₁) ∈ nonverticalLine K m₂ b₂ :=
      h ▸ mem_nonverticalLine_iff.mpr (by simp)
    have hm : m₁ + b₁ = m₂ + b₂ := by simpa using mem_nonverticalLine_iff.mp hm1
    rw [hb] at hm
    exact ⟨add_right_cancel hm, hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- No vertical line equals a non-vertical line. -/
@[simp] lemma verticalLine_ne_nonverticalLine (b m c : K) :
    verticalLine K b ≠ nonverticalLine K m c := by
  intro h
  have hm : (b, m * b + c + 1) ∈ nonverticalLine K m c :=
    h ▸ mem_verticalLine_iff.mpr rfl
  have heq := mem_nonverticalLine_iff.mp hm
  dsimp only at heq
  have h1 : (1 : K) = 0 :=
    add_left_cancel (a := m * b + c) (heq.trans (add_zero _).symm)
  exact one_ne_zero h1

/-- No non-vertical line equals a vertical line. -/
@[simp] lemma nonverticalLine_ne_verticalLine (m c b : K) :
    nonverticalLine K m c ≠ verticalLine K b :=
  (verticalLine_ne_nonverticalLine b m c).symm

/-- Every `1`-dimensional affine subspace of `K × K` is either vertical or non-vertical. -/
theorem eq_verticalLine_or_nonverticalLine (s : Configuration.AffinePlaneLine K) :
    (∃ b : K, s = verticalLine K b) ∨ (∃ m b : K, s = nonverticalLine K m b) := by
  have hs_ne : s.1 ≠ ⊥ := fun hbot ↦ by
    have hd := s.2
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot s.1).mpr hs_ne
  obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp s.2
  have hdir : s.1.direction = Submodule.span K {v} := by
    ext x
    rw [Submodule.mem_span_singleton]
    exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ s.1.direction.smul_mem c hv_mem⟩
  have hv_ne : v ≠ 0 := Subtype.coe_ne_coe.mpr hv₀
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h0 ↦ hv_ne (Prod.ext hv1 h0)
    have hdir' : s.1.direction = Submodule.span K {((0 : K), (1 : K))} := by
      rw [hdir]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        exact ⟨v.2, Prod.ext (by simp [hv1]) (by simp)⟩
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨(v.2)⁻¹, Prod.ext (by simp [hv1]) ?_⟩
        change (v.2)⁻¹ * v.2 = 1
        exact inv_mul_cancel₀ hv2
    refine Or.inl ⟨p₀.1, Subtype.ext ?_⟩
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨p₀, hp₀, by
        change p₀ ∈ AffineSubspace.mk' (p₀.1, 0) (Submodule.span K {(0, 1)})
        exact (mem_verticalLine_iff (K := K)).mpr rfl⟩
    rw [hdir', show (verticalLine K p₀.1).1.direction = Submodule.span K {(0, 1)} from
      AffineSubspace.direction_mk' _ _]
  · let m : K := v.2 * (v.1)⁻¹
    let b : K := p₀.2 - m * p₀.1
    have hdir' : s.1.direction = Submodule.span K {((1 : K), m)} := by
      rw [hdir]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨v.1, Prod.ext (by simp) ?_⟩
        change v.1 * (v.2 * (v.1)⁻¹) = v.2
        field_simp [hv1]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨(v.1)⁻¹, Prod.ext ?_ ?_⟩
        · change (v.1)⁻¹ * v.1 = 1
          exact inv_mul_cancel₀ hv1
        · change (v.1)⁻¹ * v.2 = v.2 * (v.1)⁻¹
          exact mul_comm _ _
    refine Or.inr ⟨m, b, Subtype.ext ?_⟩
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨p₀, hp₀, by
        change p₀ ∈ AffineSubspace.mk' (0, b) (Submodule.span K {(1, m)})
        exact (mem_nonverticalLine_iff (K := K)).mpr (by dsimp [b]; ring)⟩
    rw [hdir', show (nonverticalLine K m b).1.direction = Submodule.span K {(1, m)} from
      AffineSubspace.direction_mk' _ _]

variable (K) in
/-- Canonical map sending `K ⊕ (K × K)` to `Configuration.AffinePlaneLine K` via vertical and
non-vertical lines. -/
def toAffinePlaneLine :
    K ⊕ (K × K) → Configuration.AffinePlaneLine K
  | .inl b => verticalLine K b
  | .inr (m, b) => nonverticalLine K m b

variable (K) in
/-- `toAffinePlaneLine K` is bijective. -/
theorem toAffinePlaneLine_bijective :
    Function.Bijective (toAffinePlaneLine K) := by
  constructor
  · intro x y hxy
    rcases x with b₁ | ⟨m₁, b₁⟩ <;> rcases y with b₂ | ⟨m₂, b₂⟩
    · simp only [toAffinePlaneLine, verticalLine_inj] at hxy; subst hxy; rfl
    · exact False.elim (verticalLine_ne_nonverticalLine b₁ m₂ b₂ hxy)
    · exact False.elim (nonverticalLine_ne_verticalLine m₁ b₁ b₂ hxy)
    · simp only [toAffinePlaneLine, nonverticalLine_inj] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      rfl
  · intro s
    rcases eq_verticalLine_or_nonverticalLine s with ⟨b, rfl⟩ | ⟨m, b, rfl⟩
    · exact ⟨.inl b, rfl⟩
    · exact ⟨.inr (m, b), rfl⟩

variable (K) in
/-- Canonical equivalence between `Configuration.AffinePlaneLine K` and `K ⊕ (K × K)` sending
vertical lines `L_b` to `.inl b` and non-vertical lines `L_{m, b}` to `.inr (m, b)`. -/
noncomputable def affinePlaneLineEquiv :
    Configuration.AffinePlaneLine K ≃ K ⊕ (K × K) :=
  (Equiv.ofBijective _ (toAffinePlaneLine_bijective K)).symm

/-- `affinePlaneLineEquiv` sends `verticalLine K b` to `.inl b`. -/
@[simp] lemma affinePlaneLineEquiv_vertical (b : K) :
    affinePlaneLineEquiv K (verticalLine K b) = .inl b :=
  (Equiv.ofBijective _ (toAffinePlaneLine_bijective K)).symm_apply_apply (.inl b)

/-- `affinePlaneLineEquiv` sends `nonverticalLine K m b` to `.inr (m, b)`. -/
@[simp] lemma affinePlaneLineEquiv_nonvertical (m b : K) :
    affinePlaneLineEquiv K (nonverticalLine K m b) = .inr (m, b) :=
  (Equiv.ofBijective _ (toAffinePlaneLine_bijective K)).symm_apply_apply (.inr (m, b))

/-- `(affinePlaneLineEquiv K).symm (.inl b)` is `verticalLine K b`. -/
@[simp] lemma affinePlaneLineEquiv_symm_inl (b : K) :
    (affinePlaneLineEquiv K).symm (.inl b) = verticalLine K b := rfl

/-- `(affinePlaneLineEquiv K).symm (.inr (m, b))` is `nonverticalLine K m b`. -/
@[simp] lemma affinePlaneLineEquiv_symm_inr (m b : K) :
    (affinePlaneLineEquiv K).symm (.inr (m, b)) = nonverticalLine K m b := rfl

end CoordinateLines

/-! ### Gain function on the coordinate affine plane and Theorem 7 -/

section Theorem7

/-- Edge gain map `φ` on `Configuration.AffinePlaneLine K`: sends `{ L_b, (b, y) }` to `-b * y`
and `{ L_{m, b}, (x, mx + b) }` to `x * b` in `Multiplicative K`. -/
noncomputable def affineGainEdge (K : Type u) [Field K]
    (e : IncidenceEdge (K × K) (Configuration.AffinePlaneLine K)) : Multiplicative K :=
  match affinePlaneLineEquiv K e.1.1 with
  | .inl b => Multiplicative.ofAdd (-(b * e.1.2.2))
  | .inr (_, b) => Multiplicative.ofAdd (e.1.2.1 * b)

/-- Gain homomorphism `φ : FreeGroup E →* Multiplicative K` on the coordinate affine plane over
field `K` (`main.tex:267-271`). -/
noncomputable def affineGainFun (K : Type u) [Field K] :
    FreeGroup (IncidenceEdge (K × K) (Configuration.AffinePlaneLine K)) →* Multiplicative K :=
  FreeGroup.lift (affineGainEdge K)

/-- Evaluation of `affineGainFun K` on a vertical edge `{ L_b, p }`. -/
@[simp] lemma affineGainFun_vertical {K : Type u} [Field K] (b : K) {p : K × K}
    (h : p ∈ verticalLine K b) :
    affineGainFun K (FreeGroup.of ⟨(verticalLine K b, p), h⟩) =
      Multiplicative.ofAdd (-(b * p.2)) := by
  simp [affineGainFun, affineGainEdge]

/-- Evaluation of `affineGainFun K` on a non-vertical edge `{ L_{m, b}, p }`. -/
@[simp] lemma affineGainFun_nonvertical {K : Type u} [Field K] (m b : K) {p : K × K}
    (h : p ∈ nonverticalLine K m b) :
    affineGainFun K (FreeGroup.of ⟨(nonverticalLine K m b, p), h⟩) =
      Multiplicative.ofAdd (p.1 * b) := by
  simp [affineGainFun, affineGainEdge]

private lemma rho_affine_vertical {K : Type u} [Field K]
    (b : K) {x y : K} (hx : (x, y) ∉ verticalLine K b)
    (q : {q : K × K // q ∈ verticalLine K b}) :
    Multiplicative.toAdd
        (rho (affineGainFun K) (verticalLine K b) (x, y) hx q) =
      q.1.2 * (x - b) - y * b := by
  have hxb : x ≠ b := fun h ↦ hx (mem_verticalLine_iff.mpr h)
  have hq1 : q.1.1 = b := mem_verticalLine_iff.mp q.2
  let y₁ : K := q.1.2
  let m₁ : K := (y - y₁) * (x - b)⁻¹
  let b₁ : K := y₁ - m₁ * b
  let M₁ : Configuration.AffinePlaneLine K := nonverticalLine K m₁ b₁
  have hpx : (x, y) ∈ M₁ := by
    rw [mem_nonverticalLine_iff]
    dsimp only [b₁, m₁]
    field_simp [sub_ne_zero.mpr hxb]
    ring
  have hqx : q.1 ∈ M₁ := by
    rw [mem_nonverticalLine_iff, hq1]
    dsimp only [y₁, b₁, m₁]
    ring
  rw [rho_eq (affineGainFun K) (verticalLine K b) (x, y) hx q hpx hqx,
    affineGainFun_nonvertical, affineGainFun_nonvertical, affineGainFun_vertical]
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  rw [hq1]
  dsimp only [y₁, b₁, m₁]
  field_simp [sub_ne_zero.mpr hxb]
  ring

private lemma rho_affine_nonvertical {K : Type u} [Field K]
    (m b : K) {x y : K} (hxy : (x, y) ∉ nonverticalLine K m b)
    (q : {q : K × K // q ∈ nonverticalLine K m b}) :
    Multiplicative.toAdd
        (rho (affineGainFun K) (nonverticalLine K m b) (x, y) hxy q) =
      q.1.1 * (m * x + b - y) + x * b := by
  have hq2 : q.1.2 = m * q.1.1 + b := mem_nonverticalLine_iff.mp q.2
  by_cases hxx : x = q.1.1
  · let M₁ : Configuration.AffinePlaneLine K := verticalLine K x
    have hpx : (x, y) ∈ M₁ := mem_verticalLine_iff.mpr rfl
    have hqx : q.1 ∈ M₁ := mem_verticalLine_iff.mpr hxx.symm
    rw [rho_eq (affineGainFun K) (nonverticalLine K m b) (x, y) hxy q hpx hqx,
      affineGainFun_vertical, affineGainFun_vertical, affineGainFun_nonvertical]
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    rw [← hxx, hq2, ← hxx]
    ring
  · let m₁ : K := (y - q.1.2) * (x - q.1.1)⁻¹
    let b₁ : K := q.1.2 - m₁ * q.1.1
    let M₁ : Configuration.AffinePlaneLine K := nonverticalLine K m₁ b₁
    have hpx : (x, y) ∈ M₁ := by
      rw [mem_nonverticalLine_iff]
      dsimp only [b₁, m₁]
      field_simp [sub_ne_zero.mpr hxx]
      ring
    have hqx : q.1 ∈ M₁ := by
      rw [mem_nonverticalLine_iff]
      dsimp only [b₁, m₁]
      ring
    rw [rho_eq (affineGainFun K) (nonverticalLine K m b) (x, y) hxy q hpx hqx,
      affineGainFun_nonvertical, affineGainFun_nonvertical, affineGainFun_nonvertical]
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    dsimp only [b₁, m₁]
    rw [hq2]
    field_simp [sub_ne_zero.mpr hxx]
    ring

/-- Over any field `K`, every `ρ_{L, p}` (`p ∉ L`) for `affineGainFun K` is bijective. -/
theorem rho_affine_bijective (K : Type u) [Field K]
    (L : Configuration.AffinePlaneLine K) (p : K × K) (hp : p ∉ L) :
    Function.Bijective (rho (affineGainFun K) L p hp) := by
  rcases p with ⟨x, y⟩
  rcases eq_verticalLine_or_nonverticalLine L with ⟨b, rfl⟩ | ⟨m, b, rfl⟩
  · have hxb : x ≠ b := fun h ↦ hp (mem_verticalLine_iff.mpr h)
    have hsub : x - b ≠ 0 := sub_ne_zero.mpr hxb
    constructor
    · intro q₁ q₂ hq
      have hadd := congrArg Multiplicative.toAdd hq
      rw [rho_affine_vertical b hp q₁, rho_affine_vertical b hp q₂] at hadd
      have hmul : q₁.1.2 * (x - b) = q₂.1.2 * (x - b) := sub_left_injective hadd
      have hy12 : q₁.1.2 = q₂.1.2 := mul_right_cancel₀ hsub hmul
      have hx12 : q₁.1.1 = q₂.1.1 :=
        (mem_verticalLine_iff.mp q₁.2).trans (mem_verticalLine_iff.mp q₂.2).symm
      exact Subtype.ext (Prod.ext hx12 hy12)
    · intro g
      let y₁ : K := (x - b)⁻¹ * (Multiplicative.toAdd g + y * b)
      let q : {q : K × K // q ∈ verticalLine K b} :=
        ⟨(b, y₁), mem_verticalLine_iff.mpr rfl⟩
      refine ⟨q, Multiplicative.toAdd.injective ?_⟩
      rw [rho_affine_vertical b hp q]
      dsimp only [q, y₁]
      field_simp [hsub]
      ring
  · have hy : y ≠ m * x + b := fun h ↦ hp (mem_nonverticalLine_iff.mpr h)
    have hden : m * x + b - y ≠ 0 := sub_ne_zero.mpr hy.symm
    constructor
    · intro q₁ q₂ hq
      have hadd := congrArg Multiplicative.toAdd hq
      rw [rho_affine_nonvertical m b hp q₁, rho_affine_nonvertical m b hp q₂] at hadd
      have hmul : q₁.1.1 * (m * x + b - y) = q₂.1.1 * (m * x + b - y) :=
        add_right_cancel hadd
      have hx12 : q₁.1.1 = q₂.1.1 := mul_right_cancel₀ hden hmul
      have hy12 : q₁.1.2 = q₂.1.2 := by
        rw [mem_nonverticalLine_iff.mp q₁.2, mem_nonverticalLine_iff.mp q₂.2, hx12]
      exact Subtype.ext (Prod.ext hx12 hy12)
    · intro g
      let x₁ : K := (m * x + b - y)⁻¹ * (Multiplicative.toAdd g - x * b)
      let q : {q : K × K // q ∈ nonverticalLine K m b} :=
        ⟨(x₁, m * x₁ + b), mem_nonverticalLine_iff.mpr rfl⟩
      refine ⟨q, Multiplicative.toAdd.injective ?_⟩
      rw [rho_affine_nonvertical m b hp q]
      dsimp only [q, x₁]
      field_simp [hden]
      ring

/-- **Theorem 7** (`main.tex:264-379`): for every field `K`, Construction `M(Γ, φ)` applied to the
coordinate affine plane `(K × K, AffinePlaneLine K)` and `affineGainFun K` (acting regularly on
`Multiplicative K`) is a (weak) generalized quadrangle. -/
theorem theorem7_isWeakGeneralizedQuadrangle (K : Type u) [Field K] :
    IsWeakGeneralizedQuadrangle
      (MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K))
      (MLine (affineGainFun K) (Multiplicative K)) := by
  rw [theorem5_iff]
  intro p L hp lam
  exact (prop6_bijective_iff (affineGainFun K) L p hp lam).mpr
    (rho_affine_bijective K L p hp)

/-- Whenever `K` has at least three distinct elements, Theorem 7 produces a thick generalized
quadrangle (`Configuration.IsGeneralizedQuadrangle`). -/
theorem theorem7_toIsGeneralizedQuadrangle (K : Type u) [Field K]
    (h3 : ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Configuration.IsGeneralizedQuadrangle
      (MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K))
      (MLine (affineGainFun K) (Multiplicative K)) := by
  have _ : IsWeakGeneralizedQuadrangle
      (MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K))
      (MLine (affineGainFun K) (Multiplicative K)) :=
    theorem7_isWeakGeneralizedQuadrangle K
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  refine IsWeakGeneralizedQuadrangle.toIsGeneralizedQuadrangle (fun z ↦ ?_) (fun u ↦ ?_)
  · rcases z with ⟨p, mu⟩
    let L₁ := verticalLine K p.1
    let L₂ := nonverticalLine K 0 p.2
    have h₁ : p ∈ L₁ := mem_verticalLine_iff.mpr rfl
    have h₂ : p ∈ L₂ := mem_nonverticalLine_iff.mpr (by simp)
    refine ⟨.x p,
      .y L₁ ((affineGainFun K (FreeGroup.of ⟨(L₁, p), h₁⟩))⁻¹ • mu),
      .y L₂ ((affineGainFun K (FreeGroup.of ⟨(L₂, p), h₂⟩))⁻¹ • mu),
      rfl, ⟨h₁, by simp⟩, ⟨h₂, by simp⟩,
      MPoint.x_ne_y _ _ _, MPoint.x_ne_y _ _ _, fun h ↦ ?_⟩
    exact verticalLine_ne_nonverticalLine p.1 0 p.2 (MPoint.y_inj.mp h).1
  · rcases u with p | ⟨s, lam⟩
    · refine ⟨⟨p, Multiplicative.ofAdd a⟩, ⟨p, Multiplicative.ofAdd b⟩,
        ⟨p, Multiplicative.ofAdd c⟩, rfl, rfl, rfl,
        fun h ↦ hab (Multiplicative.ofAdd.injective (congrArg MLine.label h)),
        fun h ↦ hac (Multiplicative.ofAdd.injective (congrArg MLine.label h)),
        fun h ↦ hbc (Multiplicative.ofAdd.injective (congrArg MLine.label h))⟩
    · rcases eq_verticalLine_or_nonverticalLine s with ⟨d, rfl⟩ | ⟨m, d, rfl⟩
      · let q₁ : K × K := (d, a)
        let q₂ : K × K := (d, b)
        let q₃ : K × K := (d, c)
        have h₁ : q₁ ∈ verticalLine K d := mem_verticalLine_iff.mpr rfl
        have h₂ : q₂ ∈ verticalLine K d := mem_verticalLine_iff.mpr rfl
        have h₃ : q₃ ∈ verticalLine K d := mem_verticalLine_iff.mpr rfl
        refine ⟨⟨q₁, affineGainFun K (FreeGroup.of ⟨(verticalLine K d, q₁), h₁⟩) • lam⟩,
          ⟨q₂, affineGainFun K (FreeGroup.of ⟨(verticalLine K d, q₂), h₂⟩) • lam⟩,
          ⟨q₃, affineGainFun K (FreeGroup.of ⟨(verticalLine K d, q₃), h₃⟩) • lam⟩,
          ⟨h₁, rfl⟩, ⟨h₂, rfl⟩, ⟨h₃, rfl⟩,
          fun h ↦ hab (congrArg (Prod.snd ∘ MLine.point) h),
          fun h ↦ hac (congrArg (Prod.snd ∘ MLine.point) h),
          fun h ↦ hbc (congrArg (Prod.snd ∘ MLine.point) h)⟩
      · let q₁ : K × K := (a, m * a + d)
        let q₂ : K × K := (b, m * b + d)
        let q₃ : K × K := (c, m * c + d)
        have h₁ : q₁ ∈ nonverticalLine K m d := mem_nonverticalLine_iff.mpr rfl
        have h₂ : q₂ ∈ nonverticalLine K m d := mem_nonverticalLine_iff.mpr rfl
        have h₃ : q₃ ∈ nonverticalLine K m d := mem_nonverticalLine_iff.mpr rfl
        refine ⟨⟨q₁, affineGainFun K (FreeGroup.of ⟨(nonverticalLine K m d, q₁), h₁⟩) • lam⟩,
          ⟨q₂, affineGainFun K (FreeGroup.of ⟨(nonverticalLine K m d, q₂), h₂⟩) • lam⟩,
          ⟨q₃, affineGainFun K (FreeGroup.of ⟨(nonverticalLine K m d, q₃), h₃⟩) • lam⟩,
          ⟨h₁, rfl⟩, ⟨h₂, rfl⟩, ⟨h₃, rfl⟩,
          fun h ↦ hab (congrArg (Prod.fst ∘ MLine.point) h),
          fun h ↦ hac (congrArg (Prod.fst ∘ MLine.point) h),
          fun h ↦ hbc (congrArg (Prod.fst ∘ MLine.point) h)⟩

/-- For a finite field `K` of order `q = Nat.card K`, Theorem 7 produces a `GQ(q + 1, q - 1)`
with `q + 2` points on every line and `q` lines through every point (`main.tex:381`). -/
theorem theorem7_finite_params (K : Type u) [Field K] [Finite K] :
    IsWeakGeneralizedQuadrangle
      (MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K))
      (MLine (affineGainFun K) (Multiplicative K)) ∧
    2 ≤ Nat.card K ∧
    (∀ z : MLine (affineGainFun K) (Multiplicative K),
      Configuration.pointCount
        (MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K)) z =
        Nat.card K + 2) ∧
    (∀ u : MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K),
      Configuration.lineCount (MLine (affineGainFun K) (Multiplicative K)) u =
        Nat.card K) := by
  have hGQ := theorem7_isWeakGeneralizedQuadrangle K
  have ⟨_, _, hk2, _, hpts, hlns⟩ := theorem5_item3_finite (affineGainFun K) hGQ
  have hcardK : Nat.card (Multiplicative K) = Nat.card K :=
    Nat.card_congr Multiplicative.toAdd
  have hcardP : Nat.card (K × K) = Nat.card K * Nat.card K := by
    rw [Nat.card_prod]
  have hq2 : 2 ≤ Nat.card K := hcardK ▸ hk2
  have hdiv : (Nat.card K * Nat.card K - 1) / (Nat.card K - 1) = Nat.card K + 1 := by
    obtain ⟨m, hm⟩ : ∃ m, Nat.card K = m + 1 := ⟨Nat.card K - 1, by omega⟩
    rw [hm]
    have hid : (m + 1) * (m + 1) - 1 = (m + 2) * m := by
      rw [show (m + 1) * (m + 1) = (m + 2) * m + 1 by ring, Nat.add_sub_cancel]
    have hm_pos : 0 < m := by omega
    rw [Nat.add_sub_cancel, hid, Nat.mul_div_cancel _ hm_pos]
  refine ⟨hGQ, hq2, fun z ↦ ?_, fun u ↦ ?_⟩
  · have hz := hpts z
    rw [hcardP, hcardK, hdiv] at hz
    omega
  · have hu := hlns u
    rw [hcardK] at hu
    omega

/-- Non-vacuity witness (`K = ZMod 2`): Construction `M` over the affine plane of order `2` gives
a firm, non-thick generalized quadrangle `GQ(3, 1)` (`4` points per line, `2` lines per point). -/
theorem theorem7_zmodTwo_firm_not_thick :
    IsWeakGeneralizedQuadrangle
      (MPoint (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2)) (Multiplicative (ZMod 2)))
      (MLine (affineGainFun (ZMod 2)) (Multiplicative (ZMod 2))) ∧
    IsFirm
      (MPoint (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2)) (Multiplicative (ZMod 2)))
      (MLine (affineGainFun (ZMod 2)) (Multiplicative (ZMod 2))) ∧
    ¬ IsThick
      (MPoint (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2)) (Multiplicative (ZMod 2)))
      (MLine (affineGainFun (ZMod 2)) (Multiplicative (ZMod 2))) ∧
    (∀ z : MLine (affineGainFun (ZMod 2)) (Multiplicative (ZMod 2)),
      Configuration.pointCount
        (MPoint (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))
          (Multiplicative (ZMod 2))) z = 4) ∧
    (∀ u : MPoint (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))
        (Multiplicative (ZMod 2)),
      Configuration.lineCount (MLine (affineGainFun (ZMod 2)) (Multiplicative (ZMod 2))) u =
        2) := by
  obtain ⟨hGQ, _, hpts, hlns⟩ := theorem7_finite_params (ZMod 2)
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  rw [hcard] at hpts hlns
  refine ⟨hGQ, fun u ↦ ?_, fun hthick ↦ ?_, hpts, hlns⟩
  · rcases u with p | ⟨p, mu⟩
    · rcases p with q | ⟨s, lam⟩
      · refine ⟨.inr ⟨q, Multiplicative.ofAdd 0⟩, .inr ⟨q, Multiplicative.ofAdd 1⟩,
          fun h ↦ (by decide : (0 : ZMod 2) ≠ 1)
            (Multiplicative.ofAdd.injective (congrArg MLine.label (Sum.inr.inj h))),
          rfl, rfl⟩
      · obtain ⟨q₁, q₂, hq₁₂, hq₁, hq₂⟩ :=
          Configuration.AffinePlane.exists_pair_mem_line (P := ZMod 2 × ZMod 2) s
        refine ⟨.inr ⟨q₁, affineGainFun (ZMod 2) (FreeGroup.of ⟨(s, q₁), hq₁⟩) • lam⟩,
          .inr ⟨q₂, affineGainFun (ZMod 2) (FreeGroup.of ⟨(s, q₂), hq₂⟩) • lam⟩,
          fun h ↦ hq₁₂ (congrArg (fun x ↦ match x with | .inr l => some l.point | _ => none) h
            |> Option.some.inj),
          ⟨hq₁, rfl⟩, ⟨hq₂, rfl⟩⟩
    · let L₁ := verticalLine (ZMod 2) p.1
      have h₁ : p ∈ L₁ := mem_verticalLine_iff.mpr rfl
      refine ⟨.inl (.x p),
        .inl (.y L₁ ((affineGainFun (ZMod 2) (FreeGroup.of ⟨(L₁, p), h₁⟩))⁻¹ • mu)),
        fun h ↦ MPoint.x_ne_y _ _ _ (Sum.inl.inj h), rfl, ⟨h₁, by simp⟩⟩
  · obtain ⟨v₁, v₂, v₃, h₁₂, h₁₃, h₂₃, ha₁, ha₂, ha₃⟩ := hthick (.inl (.x (0, 0)))
    rcases v₁ with u₁ | ⟨p₁, lam₁⟩; · exact False.elim ha₁
    rcases v₂ with u₂ | ⟨p₂, lam₂⟩; · exact False.elim ha₂
    rcases v₃ with u₃ | ⟨p₃, lam₃⟩; · exact False.elim ha₃
    have hp₁ : (0, 0) = p₁ := ha₁
    have hp₂ : (0, 0) = p₂ := ha₂
    have hp₃ : (0, 0) = p₃ := ha₃
    subst hp₁ hp₂ hp₃
    let a₁ : ZMod 2 := Multiplicative.toAdd lam₁
    let a₂ : ZMod 2 := Multiplicative.toAdd lam₂
    let a₃ : ZMod 2 := Multiplicative.toAdd lam₃
    have h12' : a₁ ≠ a₂ := fun h ↦
      h₁₂ (congrArg Sum.inr (MLine.ext rfl (Multiplicative.toAdd.injective h)))
    have h13' : a₁ ≠ a₃ := fun h ↦
      h₁₃ (congrArg Sum.inr (MLine.ext rfl (Multiplicative.toAdd.injective h)))
    have h23' : a₂ ≠ a₃ := fun h ↦
      h₂₃ (congrArg Sum.inr (MLine.ext rfl (Multiplicative.toAdd.injective h)))
    exact (by decide : ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y ≠ z → False)
      a₁ a₂ a₃ h12' h13' h23'

/-- Non-vacuity witness (`K = ZMod 3`): Construction `M` over the affine plane of order `3` gives
a thick generalized quadrangle `GQ(4, 2)` (`Configuration.IsGeneralizedQuadrangle`) with `5` points
per line and `3` lines per point. -/
theorem theorem7_zmodThree_thick_gq :
    Configuration.IsGeneralizedQuadrangle
      (MPoint (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3)) (Multiplicative (ZMod 3)))
      (MLine (affineGainFun (ZMod 3)) (Multiplicative (ZMod 3))) ∧
    (∀ z : MLine (affineGainFun (ZMod 3)) (Multiplicative (ZMod 3)),
      Configuration.pointCount
        (MPoint (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3))
          (Multiplicative (ZMod 3))) z = 5) ∧
    (∀ u : MPoint (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3))
        (Multiplicative (ZMod 3)),
      Configuration.lineCount (MLine (affineGainFun (ZMod 3)) (Multiplicative (ZMod 3))) u =
        3) := by
  obtain ⟨_, _, hpts, hlns⟩ := theorem7_finite_params (ZMod 3)
  rw [Nat.card_zmod 3] at hpts hlns
  exact ⟨theorem7_toIsGeneralizedQuadrangle (ZMod 3) ⟨0, 1, 2, by decide, by decide, by decide⟩,
    hpts, hlns⟩

/-- Infinite non-vacuity witness (`K = ℚ`): Construction `M` over the rational affine plane yields
an infinite thick generalized quadrangle (`Configuration.IsGeneralizedQuadrangle`). -/
theorem theorem7_rat_infinite :
    Infinite (MPoint (ℚ × ℚ) (Configuration.AffinePlaneLine ℚ) (Multiplicative ℚ)) ∧
    Infinite (MLine (affineGainFun ℚ) (Multiplicative ℚ)) ∧
    Configuration.IsGeneralizedQuadrangle
      (MPoint (ℚ × ℚ) (Configuration.AffinePlaneLine ℚ) (Multiplicative ℚ))
      (MLine (affineGainFun ℚ) (Multiplicative ℚ)) := by
  refine ⟨?_, ?_, theorem7_toIsGeneralizedQuadrangle ℚ
      ⟨0, 1, 2, by norm_num, by norm_num, by norm_num⟩⟩
  · exact Infinite.of_injective (fun q : ℚ ↦ MPoint.x (q, 0))
      (fun a b h ↦ by simpa using congrArg Prod.fst (MPoint.x_inj.mp h))
  · exact Infinite.of_injective (fun q : ℚ ↦ (⟨(q, 0), 1⟩ : MLine (affineGainFun ℚ) _))
      (fun a b h ↦ by simpa using congrArg (Prod.fst ∘ MLine.point) h)

/-- Canonical `IsWeakGeneralizedQuadrangle` instance on `M(Γ_K, affineGainFun K)` for fields
`K`. -/
instance instIsWeakGeneralizedQuadrangleAffine (K : Type u) [Field K] :
    IsWeakGeneralizedQuadrangle
      (MPoint (K × K) (Configuration.AffinePlaneLine K) (Multiplicative K))
      (MLine (affineGainFun K) (Multiplicative K)) :=
  theorem7_isWeakGeneralizedQuadrangle K

/-- Canonical `IsSteinerSystem` instance on the coordinate affine plane over any field `K`, with
parameters `v = #(K × K)` and `k = #(Multiplicative K)`. -/
instance instIsSteinerSystemAffine (K : Type u) [Field K] :
    IsSteinerSystem (K × K) (Configuration.AffinePlaneLine K)
      (Cardinal.mk (K × K)) (Cardinal.mk (Multiplicative K)) :=
  theorem5_item2_steiner (affineGainFun K) (theorem7_isWeakGeneralizedQuadrangle K)

end Theorem7

end Papers.arxiv_2502_01805

end
