module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Sato, Kouichi Takemura,
   "Degenerations of $q$-Heun equation", arXiv:2505.06857v1, https://arxiv.org/abs/2505.06857.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06857.Defs

/-!
# Degenerations of $q$-Heun Equations from KNY Lax Pairs (`arXiv:2505.06857v1`)

Formalization of Section 4 (`\label{sec:KNY}`, lines 824–1163) of Chihiro Sato and Kouichi Takemura,
*Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11):

1. **Subsections 4.1–4.7 (Seven KNY scalar Lax operators $L_1$ and $f = \nu_4$ reductions)**:
   - $q\text{-P}(A_4^{(1)})$: `a41LaxOp`, `a41LaxEq`, `isQuadQShiftEqOn_a41LaxEq_nu4_iff`.
   - $q\text{-P}(E_3^{(1)}; a)$: `e31aLaxOp`, `e31aLaxEq`, `isQuadQShiftEqOn_e31aLaxEq_nu4_iff`,
     and the $q$-Pochhammer gauge reduction
     `isQuadQShiftEqOn_e31aLaxEq_nu4_qPochhammerInf_gauge_iff`.
   - $q\text{-P}(E_3^{(1)}; b)$: `e31bLaxOp`, `e31bLaxEq`, `isQuadQShiftEqOn_e31bLaxEq_nu4_iff`.
   - $q\text{-P}(E_2^{(1)}; a)$: `e21aLaxOp`, `e21aLaxEq`, `isQuadQShiftEqOn_e21aLaxEq_nu4_iff`,
     and the $q$-Pochhammer gauge reduction
     `isQuadQShiftEqOn_e21aLaxEq_nu4_qPochhammerInf_gauge_iff`.
   - $q\text{-P}(E_2^{(1)}; b)$: `e21bLaxOp`, `e21bLaxEq`, `isQuadQShiftEqOn_e21bLaxEq_nu4_iff`.
   - $q\text{-P}(A_1^{(1)})$: `a11LaxOp`, `a11LaxEq`, `isQuadQShiftEqOn_a11LaxEq_nu4_iff`.
   - Another $q\text{-P}(A_1^{(1)} / A_7^{(1)})$: `a11AltLaxOp`, `a11AltLaxEq`,
     `isQuadQShiftEqOn_a11AltLaxEq_nu4_iff`, and the $q$-Pochhammer gauge reduction
     `isQuadQShiftEqOn_a11AltLaxEq_nu4_qPochhammerInf_gauge_iff`.
2. **Subsection 4.8 (Newton polygons, $q$-Heun classification, and joint non-vacuity)**:
   - Exact convex-hull Newton polygons `quadNewtonPolygon_a41`, `quadNewtonPolygon_e31a_gauge`,
     `quadNewtonPolygon_e31b`, `quadNewtonPolygon_e21a_gauge`, `quadNewtonPolygon_e21b`,
     `quadNewtonPolygon_a11`, and `quadNewtonPolygon_a11Alt_gauge` matching all seven diagrams.
   - Classification membership into confluent (`IsConfluentQHeun1`), biconfluent
     (`IsBiconfluentQHeun4` and `IsBiconfluentQHeun6`), non-reduced doubly confluent
     (`IsNonReducedDoublyConfluentQHeun1`), singly-reduced doubly confluent
     (`IsReducedDoublyConfluentQHeun1`), and doubly-reduced doubly confluent
     (`IsDoublyReducedDoublyConfluentQHeun1`) $q$-Heun classes.
   - Concrete joint non-vacuity witness `exists_knyLax_joint_witness`.

## Source correspondence

* `main.tex` lines 824–1163:
  - Subsection 4.1 (`q-P(A_4^{(1)})`, lines 832–852): `a41LaxOp`, `a41LaxEq`,
    `isQuadQShiftEqOn_a41LaxEq_nu4_iff`.
  - Subsection 4.2 (`q-P(E_3^{(1)}; a)`, lines 854–883): `e31aLaxOp`, `e31aLaxEq`,
    `isQuadQShiftEqOn_e31aLaxEq_nu4_iff`, `isQuadQShiftEqOn_e31aLaxEq_nu4_qPochhammerInf_gauge_iff`.
  - Subsection 4.3 (`q-P(E_3^{(1)}; b)`, lines 885–901): `e31bLaxOp`, `e31bLaxEq`,
    `isQuadQShiftEqOn_e31bLaxEq_nu4_iff`.
  - Subsection 4.4 (`q-P(E_2^{(1)}; a)`, lines 903–932): `e21aLaxOp`, `e21aLaxEq`,
    `isQuadQShiftEqOn_e21aLaxEq_nu4_iff`, `isQuadQShiftEqOn_e21aLaxEq_nu4_qPochhammerInf_gauge_iff`.
  - Subsection 4.5 (`q-P(E_2^{(1)}; b)`, lines 934–951): `e21bLaxOp`, `e21bLaxEq`,
    `isQuadQShiftEqOn_e21bLaxEq_nu4_iff`.
  - Subsection 4.6 (`q-P(A_1^{(1)})`, lines 953–970): `a11LaxOp`, `a11LaxEq`,
    `isQuadQShiftEqOn_a11LaxEq_nu4_iff`.
  - Subsection 4.7 (Another `q-P(A_1^{(1)} / A_7^{(1)})`, lines 972–995): `a11AltLaxOp`,
    `a11AltLaxEq`, `isQuadQShiftEqOn_a11AltLaxEq_nu4_iff`,
    `isQuadQShiftEqOn_a11AltLaxEq_nu4_qPochhammerInf_gauge_iff`.
  - Subsection 4.8 (Summary table, Newton diagrams, and classification, lines 997–1163):
    `quadNewtonPolygon_*` and classification theorems.

## Formalization notes

See `README.md#formalization-notes` for sign/factor discrepancies in Section 4 intermediate
formulas (Eqs. (4.2), (4.4)–(4.5), (4.7), (4.9)–(4.10), (4.12), (4.14), (4.16)–(4.17)) derived
from $L_1 y = 0$ at $f = \nu_4$.
-/

@[expose] public section

namespace Papers.arxiv_2505_06857

open QCalculus

section Helpers

private theorem sub_ne_zero_and_sub_div_ne_zero {K : Type*} [Field K] {q f z : K}
    (hz : z ≠ f ∧ z ≠ q * f) :
    f - z ≠ 0 ∧ q * f - z ≠ 0 :=
  ⟨sub_ne_zero.mpr hz.1.symm, sub_ne_zero.mpr hz.2.symm⟩

private theorem laxEq_iff_isQuadQShiftEqOn_of_mul_factor {K : Type*} [Field K]
    {L m : K → K} {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} {y : K → K} {S : Set K}
    (hm : ∀ z ∈ S, m z ≠ 0)
    (hid : ∀ z ∈ S, m z * L z =
      (α₂ * z ^ 2 + α₁ * z + α₀) * y (q * z) -
        (β₂ * z ^ 2 + β₁ * z + β₀) * y z +
        (γ₂ * z ^ 2 + γ₁ * z + γ₀) * y (z / q)) :
    (∀ z ∈ S, L z = 0) ↔ IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q y S := by
  rw [isQuadQShiftEqOn_iff]
  refine forall₂_congr fun z hz ↦ ?_
  constructor
  · intro h
    rw [← hid z hz, h, mul_zero]
  · intro h
    have hmul : m z * L z = 0 := by rw [hid z hz]; exact h
    exact (mul_eq_zero.mp hmul).resolve_left (hm z hz)

private theorem laxEq_iff_isQuadQShiftEqOn_of_q_sub_nu3 {K : Type*} [Field K]
    {L : K → K} {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f : K} {y : K → K} {S : Set K}
    (hq : q ≠ 0) (hS : ∀ z ∈ S, z ≠ f ∧ z ≠ q * f)
    (hid : ∀ z ∈ S, f - z ≠ 0 → q * f - z ≠ 0 →
      q * (f - z) * L z =
        (α₂ * z ^ 2 + α₁ * z + α₀) * y (q * z) -
          (β₂ * z ^ 2 + β₁ * z + β₀) * y z +
          (γ₂ * z ^ 2 + γ₁ * z + γ₀) * y (z / q)) :
    (∀ z ∈ S, L z = 0) ↔ IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q y S :=
  laxEq_iff_isQuadQShiftEqOn_of_mul_factor
    (m := fun z ↦ q * (f - z))
    (fun z hz ↦ mul_ne_zero hq (sub_ne_zero_and_sub_div_ne_zero (hS z hz)).1)
    fun z hz ↦
      let ⟨hzf, hzqf⟩ := sub_ne_zero_and_sub_div_ne_zero (hS z hz)
      hid z hz hzf hzqf

private theorem laxEq_iff_isQuadQShiftEqOn_of_q_z_sub {K : Type*} [Field K]
    {L : K → K} {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f : K} {y : K → K} {S : Set K}
    (hq : q ≠ 0) (hS : ∀ z ∈ S, z ≠ f ∧ z ≠ q * f)
    (hid : ∀ z ∈ S, f - z ≠ 0 → q * f - z ≠ 0 →
      q * (z - f) * L z =
        (α₂ * z ^ 2 + α₁ * z + α₀) * y (q * z) -
          (β₂ * z ^ 2 + β₁ * z + β₀) * y z +
          (γ₂ * z ^ 2 + γ₁ * z + γ₀) * y (z / q)) :
    (∀ z ∈ S, L z = 0) ↔ IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q y S :=
  laxEq_iff_isQuadQShiftEqOn_of_mul_factor
    (m := fun z ↦ q * (z - f))
    (fun z hz ↦ mul_ne_zero hq (sub_ne_zero.mpr (hS z hz).1))
    fun z hz ↦
      let ⟨hzf, hzqf⟩ := sub_ne_zero_and_sub_div_ne_zero (hS z hz)
      hid z hz hzf hzqf

private theorem qPochhammerInf_nu4_gauge_quad_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α₁ α₀ β₂ β₁ β₀ c q ν₄ : 𝕜} (hν₄ : ν₄ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf (q * ν₄⁻¹ * z) q ≠ 0) :
    IsQuadQShiftEqOn (-q * α₁ / ν₄) (α₁ - q * α₀ / ν₄) α₀ β₂ β₁ β₀ 0 0 (-q * c * ν₄)
        q (fun z ↦ TauCeti.qPochhammerInf (q * ν₄⁻¹ * z) q * y z) S ↔
      IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ 0 (q * c) (-q * c * ν₄) q y S := by
  have hiff := isQuadQShiftEqOn_qPochhammerInf_gauge_iff
    (α₁ := α₁) (α₀ := α₀) (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
    (γ₁ := 0) (γ₀ := -q * c * ν₄) (r := ν₄⁻¹) (q := q) hq0 hq1 (y := y) (S := S) hne
  constructor
  · intro h
    have h1 : IsQuadQShiftEqOn
        (-q * ν₄⁻¹ * α₁) (α₁ - q * ν₄⁻¹ * α₀) α₀ β₂ β₁ β₀ 0 0 (-q * c * ν₄)
        q (fun z ↦ TauCeti.qPochhammerInf (q * ν₄⁻¹ * z) q * y z) S :=
      h.congr_coeffs (by field_simp [hν₄]) (by field_simp [hν₄])
        rfl rfl rfl rfl rfl rfl rfl
    exact (hiff.mp h1).congr_coeffs rfl rfl rfl rfl rfl rfl (by ring)
      (by field_simp [hν₄]; ring) rfl
  · intro h
    have h1 : IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀
        (-ν₄⁻¹ * 0) (0 - ν₄⁻¹ * (-q * c * ν₄)) (-q * c * ν₄) q y S :=
      h.congr_coeffs rfl rfl rfl rfl rfl rfl (by ring) (by field_simp [hν₄]; ring) rfl
    exact (hiff.mpr h1).congr_coeffs (by field_simp [hν₄])
      (by field_simp [hν₄]) rfl rfl rfl rfl rfl rfl rfl

private theorem mem_hull_of_mem {V : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ V) :
    p ∈ convexHull ℝ V :=
  subset_convexHull ℝ V hp

private theorem convexHull_mid_mem {V : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ V) (hq : q ∈ convexHull ℝ V) :
    ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ∈ convexHull ℝ V := by
  convert convex_convexHull ℝ V hp hq (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) using 1
  ext <;> dsimp <;> ring

private theorem mem_convexHull_of_mem_quadNewtonSupport {R : Type*} [Zero R]
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R} {V : Set (ℝ × ℝ)}
    (h12 : α₂ ≠ 0 → ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (h11 : α₁ ≠ 0 → ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h10 : α₀ ≠ 0 → ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (h02 : β₂ ≠ 0 → ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (h01 : β₁ ≠ 0 → ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (h00 : β₀ ≠ 0 → ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V)
    (hm12 : γ₂ ≠ 0 → ((-1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V)
    (hm11 : γ₁ ≠ 0 → ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V)
    (hm10 : γ₀ ≠ 0 → ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V) :
    ∀ p ∈ quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀,
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ convexHull ℝ V := by
  rintro ⟨i, j⟩ hp
  obtain ⟨hi, hj, hne⟩ := (mem_quadNewtonSupport_iff ..).mp hp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [quadCoeffAt_one_two, quadCoeffAt_one_one, quadCoeffAt_one_zero,
      quadCoeffAt_zero_two, quadCoeffAt_zero_one, quadCoeffAt_zero_zero,
      quadCoeffAt_neg_one_two, quadCoeffAt_neg_one_one, quadCoeffAt_neg_one_zero, ne_eq] at hne
  · push_cast; exact hm10 hne
  · push_cast; exact hm11 hne
  · push_cast; exact hm12 hne
  · push_cast; exact h00 hne
  · push_cast; exact h01 hne
  · push_cast; exact h02 hne
  · push_cast; exact h10 hne
  · push_cast; exact h11 hne
  · push_cast; exact h12 hne

end Helpers

/-! ### Subsection 4.1: $q\text{-P}(A_4^{(1)})$ -/

section A41

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(A_4^{(1)})$ applied to `y` at `z`. -/
def a41LaxOp [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) : K :=
  (ν 0 * ν 1 * ν 2 * ν 3 * (g - ν 4 / κ₂) * (g - ν 5 / κ₂) / (f * g) +
      (g * ν 0 - 1) * z / (q * g)) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
    (z - κ₁ / ν 6) * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g)

theorem a41LaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) :
    a41LaxOp ν κ₁ κ₂ q f g y z =
      (ν 0 * ν 1 * ν 2 * ν 3 * (g - ν 4 / κ₂) * (g - ν 5 / κ₂) / (f * g) +
          (g * ν 0 - 1) * z / (q * g)) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
        (z - κ₁ / ν 6) * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(A_4^{(1)})$ Lax
operator. -/
def a41LaxEq [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, a41LaxOp ν κ₁ κ₂ q f g y z = 0

theorem a41LaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    a41LaxEq ν κ₁ κ₂ q f g y S = ∀ z ∈ S, a41LaxOp ν κ₁ κ₂ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem a41LaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    a41LaxEq ν κ₁ κ₂ q f g y S ↔ ∀ z ∈ S, a41LaxOp ν κ₁ κ₂ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(A_4^{(1)})$ Lax equation $L_1 y = 0$ under
$\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ is equivalent on
$S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to the confluent quadratic $q$-difference
equation (Eq. (4.2)). -/
theorem isQuadQShiftEqOn_a41LaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ κ₂ q g : K} (hcon : qPD5ParameterConstraint κ₁ κ₂ q ν)
    (hν : ∀ i, ν i ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    a41LaxEq ν κ₁ κ₂ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        1
        (-(κ₁ / ν 6 + κ₁ / ν 7))
        (κ₁ ^ 2 / (ν 6 * ν 7))
        (ν 0)
        (-(ν 0 * (q * ν 1 * ν 2 * (ν 4 + ν 5) + κ₂ * ν 3) / κ₂ -
          (κ₁ - ν 3 * ν 6) * (κ₁ - ν 3 * ν 7) / (ν 3 * ν 6 * ν 7 * g)))
        (κ₁ ^ 2 * κ₂ * (ν 4 + ν 5) / (ν 4 * ν 5 * ν 6 * ν 7))
        0
        (-q * ν 0 * ν 1 * ν 2)
        (q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  have hprod : κ₁ ^ 2 * κ₂ ^ 2 =
      q * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4 * ν 5 * ν 6 * ν 7) := by
    rw [qPD5ParameterConstraint_def, Fin.prod_univ_eight] at hcon
    simpa only [mul_assoc] using hcon
  have hν3 : ν 3 ≠ 0 := hν 3
  have hν4 : ν 4 ≠ 0 := hν 4
  have hν5 : ν 5 ≠ 0 := hν 5
  have hν6 : ν 6 ≠ 0 := hν 6
  have hν7 : ν 7 ≠ 0 := hν 7
  rw [a41LaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_sub_nu3 hq hS fun z _ hzf hzqf ↦ ?_
  rw [a41LaxOp_def]
  field_simp [hν3, hν4, hν5, hν6, hν7, hκ₂, hq, hg, hzf, hzqf]
  linear_combination
    (-(ν 3 - z) * ν 4 * ν 5 + ν 3 * (ν 4 + ν 5) * g * κ₂) * (q * ν 3 - z) * y z * hprod

end A41

/-! ### Subsection 4.2: $q\text{-P}(E_3^{(1)}; a)$ -/

section E31a

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(E_3^{(1)}; a)$ applied to `y` at `z`. -/
def e31aLaxOp [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) : K :=
  (ν 0 * ν 1 * ν 2 * ν 3 * (g - ν 4 / κ₂) * (g - ν 5 / κ₂) / (f * g) + ν 0 * z / q) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) -
    (κ₁ / ν 7) * (z - κ₁ / ν 6) / (q * (f - z)) * (y (q * z) - y z / g)

theorem e31aLaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) :
    e31aLaxOp ν κ₁ κ₂ q f g y z =
      (ν 0 * ν 1 * ν 2 * ν 3 * (g - ν 4 / κ₂) * (g - ν 5 / κ₂) / (f * g) + ν 0 * z / q) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) -
        (κ₁ / ν 7) * (z - κ₁ / ν 6) / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(E_3^{(1)}; a)$ Lax
operator. -/
def e31aLaxEq [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, e31aLaxOp ν κ₁ κ₂ q f g y z = 0

theorem e31aLaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    e31aLaxEq ν κ₁ κ₂ q f g y S = ∀ z ∈ S, e31aLaxOp ν κ₁ κ₂ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem e31aLaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    e31aLaxEq ν κ₁ κ₂ q f g y S ↔ ∀ z ∈ S, e31aLaxOp ν κ₁ κ₂ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(E_3^{(1)}; a)$ Lax equation $L_1 y = 0$
under $\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ is equivalent on
$S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to Eq. (4.4). -/
theorem isQuadQShiftEqOn_e31aLaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ κ₂ q g : K} (hcon : qPD5ParameterConstraint κ₁ κ₂ q ν)
    (hν : ∀ i, ν i ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    e31aLaxEq ν κ₁ κ₂ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        0
        (κ₁ / ν 7)
        (-(κ₁ ^ 2 / (ν 6 * ν 7)))
        (-ν 0)
        (ν 0 * (q * ν 1 * ν 2 * (ν 4 + ν 5) + κ₂ * ν 3) / κ₂ -
          κ₁ * (κ₁ - ν 3 * ν 6) / (ν 3 * ν 6 * ν 7 * g))
        (-(κ₁ ^ 2 * κ₂ * (ν 4 + ν 5) / (ν 4 * ν 5 * ν 6 * ν 7)))
        0
        (q * ν 0 * ν 1 * ν 2)
        (-q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  have hprod : κ₁ ^ 2 * κ₂ ^ 2 =
      q * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4 * ν 5 * ν 6 * ν 7) := by
    rw [qPD5ParameterConstraint_def, Fin.prod_univ_eight] at hcon
    simpa only [mul_assoc] using hcon
  have hν3 : ν 3 ≠ 0 := hν 3
  have hν4 : ν 4 ≠ 0 := hν 4
  have hν5 : ν 5 ≠ 0 := hν 5
  have hν6 : ν 6 ≠ 0 := hν 6
  have hν7 : ν 7 ≠ 0 := hν 7
  rw [e31aLaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_z_sub hq hS fun z _ hzf hzqf ↦ ?_
  rw [e31aLaxOp_def]
  field_simp [hν3, hν4, hν5, hν6, hν7, hκ₂, hq, hg, hzf, hzqf]
  linear_combination
    ((ν 3 - z) * ν 4 * ν 5 - ν 3 * (ν 4 + ν 5) * g * κ₂) * (ν 3 - z) * (q * ν 3 - z) * y z * hprod

/-- Gauge transformation $u(z) = (q z / \nu_4; q)_\infty y(z)$ transforming Eq. (4.4) for
$q\text{-P}(E_3^{(1)}; a)$ into Eq. (4.5) (`lines 875–877`). -/
theorem isQuadQShiftEqOn_e31aLaxEq_nu4_qPochhammerInf_gauge_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ κ₂ q g : 𝕜} (hcon : qPD5ParameterConstraint κ₁ κ₂ q ν)
    (hν : ∀ i, ν i ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hg : g ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3)
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q ≠ 0) :
    IsQuadQShiftEqOn
        (-(q * κ₁ / (ν 3 * ν 7)))
        (κ₁ / ν 7 + q * κ₁ ^ 2 / (ν 3 * ν 6 * ν 7))
        (-(κ₁ ^ 2 / (ν 6 * ν 7)))
        (-ν 0)
        (ν 0 * (q * ν 1 * ν 2 * (ν 4 + ν 5) + κ₂ * ν 3) / κ₂ -
          κ₁ * (κ₁ - ν 3 * ν 6) / (ν 3 * ν 6 * ν 7 * g))
        (-(κ₁ ^ 2 * κ₂ * (ν 4 + ν 5) / (ν 4 * ν 5 * ν 6 * ν 7)))
        0
        0
        (-q * ν 0 * ν 1 * ν 2 * ν 3)
        q (fun z ↦ TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q * y z) S ↔
      e31aLaxEq ν κ₁ κ₂ q (ν 3) g y S := by
  have hν3 : ν 3 ≠ 0 := hν 3
  rw [isQuadQShiftEqOn_e31aLaxEq_nu4_iff hcon hν hκ₂ hq0 hg hS]
  have hiff := qPochhammerInf_nu4_gauge_quad_iff
    (α₁ := κ₁ / ν 7) (α₀ := -(κ₁ ^ 2 / (ν 6 * ν 7)))
    (β₂ := -ν 0)
    (β₁ := ν 0 * (q * ν 1 * ν 2 * (ν 4 + ν 5) + κ₂ * ν 3) / κ₂ -
      κ₁ * (κ₁ - ν 3 * ν 6) / (ν 3 * ν 6 * ν 7 * g))
    (β₀ := -(κ₁ ^ 2 * κ₂ * (ν 4 + ν 5) / (ν 4 * ν 5 * ν 6 * ν 7)))
    (c := ν 0 * ν 1 * ν 2) (q := q) (ν₄ := ν 3) hν3 hq0 hq1 (y := y) (S := S) hne
  constructor
  · intro h
    have h1 : IsQuadQShiftEqOn
        (-q * (κ₁ / ν 7) / ν 3) (κ₁ / ν 7 - q * -(κ₁ ^ 2 / (ν 6 * ν 7)) / ν 3)
        (-(κ₁ ^ 2 / (ν 6 * ν 7))) (-ν 0)
        (ν 0 * (q * ν 1 * ν 2 * (ν 4 + ν 5) + κ₂ * ν 3) / κ₂ -
          κ₁ * (κ₁ - ν 3 * ν 6) / (ν 3 * ν 6 * ν 7 * g))
        (-(κ₁ ^ 2 * κ₂ * (ν 4 + ν 5) / (ν 4 * ν 5 * ν 6 * ν 7)))
        0 0 (-q * (ν 0 * ν 1 * ν 2) * ν 3)
        q (fun z ↦ TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q * y z) S :=
      h.congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl (by ring)
    exact (hiff.mp h1).congr_coeffs rfl rfl rfl rfl rfl rfl rfl (by ring) (by ring)
  · intro h
    have h1 : IsQuadQShiftEqOn 0 (κ₁ / ν 7) (-(κ₁ ^ 2 / (ν 6 * ν 7)))
        (-ν 0)
        (ν 0 * (q * ν 1 * ν 2 * (ν 4 + ν 5) + κ₂ * ν 3) / κ₂ -
          κ₁ * (κ₁ - ν 3 * ν 6) / (ν 3 * ν 6 * ν 7 * g))
        (-(κ₁ ^ 2 * κ₂ * (ν 4 + ν 5) / (ν 4 * ν 5 * ν 6 * ν 7)))
        0 (q * (ν 0 * ν 1 * ν 2)) (-q * (ν 0 * ν 1 * ν 2) * ν 3) q y S :=
      h.congr_coeffs rfl rfl rfl rfl rfl rfl rfl (by ring) (by ring)
    exact (hiff.mpr h1).congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl (by ring)

end E31a

/-! ### Subsection 4.3: $q\text{-P}(E_3^{(1)}; b)$ -/

section E31b

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(E_3^{(1)}; b)$ applied to `y` at `z`. -/
def e31bLaxOp [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) : K :=
  ((g - ν 4 / κ₂) * (ν 0 * ν 1 * ν 2 * ν 3 / f) + (g * ν 0 - 1) * z / (q * g)) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
    z * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g)

theorem e31bLaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) :
    e31bLaxOp ν κ₁ κ₂ q f g y z =
      ((g - ν 4 / κ₂) * (ν 0 * ν 1 * ν 2 * ν 3 / f) + (g * ν 0 - 1) * z / (q * g)) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
        z * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(E_3^{(1)}; b)$ Lax
operator. -/
def e31bLaxEq [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, e31bLaxOp ν κ₁ κ₂ q f g y z = 0

theorem e31bLaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    e31bLaxEq ν κ₁ κ₂ q f g y S = ∀ z ∈ S, e31bLaxOp ν κ₁ κ₂ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem e31bLaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    e31bLaxEq ν κ₁ κ₂ q f g y S ↔ ∀ z ∈ S, e31bLaxOp ν κ₁ κ₂ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(E_3^{(1)}; b)$ Lax equation $L_1 y = 0$ is
equivalent on $S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to Eq. (4.7) with trailing term
$-q \nu_1 \nu_2 \nu_3 (z - \nu_4) y(z / q)$. -/
theorem isQuadQShiftEqOn_e31bLaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ κ₂ q g : K}
    (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    e31bLaxEq ν κ₁ κ₂ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        1
        (-(κ₁ / ν 7))
        0
        (ν 0)
        (-(q * (ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) +
          (κ₁ - ν 3 * ν 7) / (q * ν 7 * g))))
        (q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂)
        0
        (-q * ν 0 * ν 1 * ν 2)
        (q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  rw [e31bLaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_sub_nu3 hq hS fun z _ hzf hzqf ↦ ?_
  rw [e31bLaxOp_def]
  field_simp [hν3, hν7, hκ₂, hq, hg, hzf, hzqf]
  ring

end E31b

/-! ### Subsection 4.4: $q\text{-P}(E_2^{(1)}; a)$ -/

section E21a

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(E_2^{(1)}; a)$ applied to `y` at `z`. -/
def e21aLaxOp [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) : K :=
  ((g - ν 4 / κ₂) * (ν 0 * ν 1 * ν 2 * ν 3 / f) + ν 0 * z / q) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) -
    (κ₁ / ν 7) * z / (q * (f - z)) * (y (q * z) - y z / g)

theorem e21aLaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (z : K) :
    e21aLaxOp ν κ₁ κ₂ q f g y z =
      ((g - ν 4 / κ₂) * (ν 0 * ν 1 * ν 2 * ν 3 / f) + ν 0 * z / q) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) -
        (κ₁ / ν 7) * z / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(E_2^{(1)}; a)$ Lax
operator. -/
def e21aLaxEq [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, e21aLaxOp ν κ₁ κ₂ q f g y z = 0

theorem e21aLaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    e21aLaxEq ν κ₁ κ₂ q f g y S = ∀ z ∈ S, e21aLaxOp ν κ₁ κ₂ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem e21aLaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ κ₂ q f g : K) (y : K → K) (S : Set K) :
    e21aLaxEq ν κ₁ κ₂ q f g y S ↔ ∀ z ∈ S, e21aLaxOp ν κ₁ κ₂ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(E_2^{(1)}; a)$ Lax equation $L_1 y = 0$ is
equivalent on $S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to Eq. (4.9). -/
theorem isQuadQShiftEqOn_e21aLaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ κ₂ q g : K}
    (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    e21aLaxEq ν κ₁ κ₂ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        0
        (κ₁ / ν 7)
        0
        (-ν 0)
        (q * (ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) + κ₁ / (q * ν 7 * g)))
        (-(q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂))
        0
        (q * ν 0 * ν 1 * ν 2)
        (-q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  rw [e21aLaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_z_sub hq hS fun z _ hzf hzqf ↦ ?_
  rw [e21aLaxOp_def]
  field_simp [hν3, hν7, hκ₂, hq, hg, hzf, hzqf]
  ring

/-- Gauge transformation $u(z) = (q z / \nu_4; q)_\infty y(z)$ transforming Eq. (4.9) for
$q\text{-P}(E_2^{(1)}; a)$ into Eq. (4.10) (`lines 923–925`). -/
theorem isQuadQShiftEqOn_e21aLaxEq_nu4_qPochhammerInf_gauge_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ κ₂ q g : 𝕜}
    (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hg : g ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3)
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q ≠ 0) :
    IsQuadQShiftEqOn
        (-(q * κ₁ / (ν 3 * ν 7)))
        (κ₁ / ν 7)
        0
        (-ν 0)
        (q * (ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) + κ₁ / (q * ν 7 * g)))
        (-(q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂))
        0
        0
        (-q * ν 0 * ν 1 * ν 2 * ν 3)
        q (fun z ↦ TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q * y z) S ↔
      e21aLaxEq ν κ₁ κ₂ q (ν 3) g y S := by
  rw [isQuadQShiftEqOn_e21aLaxEq_nu4_iff hν3 hν7 hκ₂ hq0 hg hS]
  have hiff := qPochhammerInf_nu4_gauge_quad_iff
    (α₁ := κ₁ / ν 7) (α₀ := (0 : 𝕜)) (β₂ := -ν 0)
    (β₁ := q * (ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) + κ₁ / (q * ν 7 * g)))
    (β₀ := -(q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂))
    (c := ν 0 * ν 1 * ν 2) (q := q) (ν₄ := ν 3) hν3 hq0 hq1 (y := y) (S := S) hne
  constructor
  · intro h
    have h1 : IsQuadQShiftEqOn
        (-q * (κ₁ / ν 7) / ν 3) (κ₁ / ν 7 - q * 0 / ν 3) 0 (-ν 0)
        (q * (ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) + κ₁ / (q * ν 7 * g)))
        (-(q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂)) 0 0 (-q * (ν 0 * ν 1 * ν 2) * ν 3)
        q (fun z ↦ TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q * y z) S :=
      h.congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl (by ring)
    exact (hiff.mp h1).congr_coeffs rfl rfl rfl rfl rfl rfl rfl (by ring) (by ring)
  · intro h
    have h1 : IsQuadQShiftEqOn 0 (κ₁ / ν 7) 0 (-ν 0)
        (q * (ν 0 * (q * ν 1 * ν 2 * ν 4 + κ₂ * ν 3) / (q * κ₂) + κ₁ / (q * ν 7 * g)))
        (-(q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂))
        0 (q * (ν 0 * ν 1 * ν 2)) (-q * (ν 0 * ν 1 * ν 2) * ν 3) q y S :=
      h.congr_coeffs rfl rfl rfl rfl rfl rfl rfl (by ring) (by ring)
    exact (hiff.mpr h1).congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl (by ring)

end E21a

/-! ### Subsection 4.5: $q\text{-P}(E_2^{(1)}; b)$ -/

section E21b

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(E_2^{(1)}; b)$ applied to `y` at `z`. -/
def e21bLaxOp [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (z : K) : K :=
  (g * ν 0 * ν 1 * ν 2 * ν 3 / f + (g * ν 0 - 1) * z / (q * g)) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
    z * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g)

theorem e21bLaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (z : K) :
    e21bLaxOp ν κ₁ q f g y z =
      (g * ν 0 * ν 1 * ν 2 * ν 3 / f + (g * ν 0 - 1) * z / (q * g)) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
        z * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(E_2^{(1)}; b)$ Lax
operator. -/
def e21bLaxEq [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, e21bLaxOp ν κ₁ q f g y z = 0

theorem e21bLaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) :
    e21bLaxEq ν κ₁ q f g y S = ∀ z ∈ S, e21bLaxOp ν κ₁ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem e21bLaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) :
    e21bLaxEq ν κ₁ q f g y S ↔ ∀ z ∈ S, e21bLaxOp ν κ₁ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(E_2^{(1)}; b)$ Lax equation $L_1 y = 0$ is
equivalent on $S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to Eq. (4.12). -/
theorem isQuadQShiftEqOn_e21bLaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ q g : K} (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    e21bLaxEq ν κ₁ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        1
        (-(κ₁ / ν 7))
        0
        (ν 0)
        (-(q * (ν 0 * ν 3 / q + (κ₁ - ν 3 * ν 7) / (q * ν 7 * g))))
        0
        0
        (-q * ν 0 * ν 1 * ν 2)
        (q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  rw [e21bLaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_sub_nu3 hq hS fun z _ hzf hzqf ↦ ?_
  rw [e21bLaxOp_def]
  field_simp [hν3, hν7, hq, hg, hzf, hzqf]
  ring

end E21b

/-! ### Subsection 4.6: $q\text{-P}(A_1^{(1)})$ -/

section A11

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(A_1^{(1)})$ applied to `y` at `z`. -/
def a11LaxOp [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (z : K) : K :=
  (g * ν 0 * ν 1 * ν 2 * ν 3 / f - z / (q * g)) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
    z * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g)

theorem a11LaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (z : K) :
    a11LaxOp ν κ₁ q f g y z =
      (g * ν 0 * ν 1 * ν 2 * ν 3 / f - z / (q * g)) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) +
        z * (z - κ₁ / ν 7) / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(A_1^{(1)})$ Lax
operator. -/
def a11LaxEq [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, a11LaxOp ν κ₁ q f g y z = 0

theorem a11LaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) :
    a11LaxEq ν κ₁ q f g y S = ∀ z ∈ S, a11LaxOp ν κ₁ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem a11LaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) :
    a11LaxEq ν κ₁ q f g y S ↔ ∀ z ∈ S, a11LaxOp ν κ₁ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(A_1^{(1)})$ Lax equation $L_1 y = 0$ is
equivalent on $S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to Eq. (4.14). -/
theorem isQuadQShiftEqOn_a11LaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ q g : K} (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    a11LaxEq ν κ₁ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        1
        (-(κ₁ / ν 7))
        0
        0
        (-(q * ((κ₁ - ν 3 * ν 7) / (q * ν 7 * g))))
        0
        0
        (-q * ν 0 * ν 1 * ν 2)
        (q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  rw [a11LaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_sub_nu3 hq hS fun z _ hzf hzqf ↦ ?_
  rw [a11LaxOp_def]
  field_simp [hν3, hν7, hq, hg, hzf, hzqf]
  ring

end A11

/-! ### Subsection 4.7: Another $q\text{-P}(A_1^{(1)} / A_7^{(1)})$ -/

section A11Alt

variable {K : Type*}

/-- KNY scalar Lax operator $L_1$ for $q\text{-P}(A_1^{(1)} / A_7^{(1)})$ applied to `y` at
`z`. -/
def a11AltLaxOp [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (z : K) : K :=
  (g * ν 0 * ν 1 * ν 2 * ν 3 / f + ν 0 * z / q) * y z +
    ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) -
    (κ₁ / ν 7) * z / (q * (f - z)) * (y (q * z) - y z / g)

theorem a11AltLaxOp_def [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (z : K) :
    a11AltLaxOp ν κ₁ q f g y z =
      (g * ν 0 * ν 1 * ν 2 * ν 3 / f + ν 0 * z / q) * y z +
        ν 0 * ν 1 * ν 2 * (z / q - ν 3) / (f - z / q) * (g * y z - y (z / q)) -
        (κ₁ / ν 7) * z / (q * (f - z)) * (y (q * z) - y z / g) :=
  rfl

/-- Solution predicate `L₁ y z = 0` for all `z ∈ S` on the $q\text{-P}(A_1^{(1)} / A_7^{(1)})$
Lax operator. -/
def a11AltLaxEq [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) : Prop :=
  ∀ z ∈ S, a11AltLaxOp ν κ₁ q f g y z = 0

theorem a11AltLaxEq_def [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) :
    a11AltLaxEq ν κ₁ q f g y S = ∀ z ∈ S, a11AltLaxOp ν κ₁ q f g y z = 0 :=
  rfl

@[simp, grind =]
theorem a11AltLaxEq_iff [Field K] (ν : Fin 8 → K) (κ₁ q f g : K) (y : K → K) (S : Set K) :
    a11AltLaxEq ν κ₁ q f g y S ↔ ∀ z ∈ S, a11AltLaxOp ν κ₁ q f g y z = 0 :=
  Iff.rfl

/-- Setting $f = \nu_4$ (`ν 3`) in the $q\text{-P}(A_1^{(1)} / A_7^{(1)})$ Lax equation
$L_1 y = 0$ is equivalent on $S \subseteq K \setminus \{\nu_4, q \nu_4\}$ to Eq. (4.16). -/
theorem isQuadQShiftEqOn_a11AltLaxEq_nu4_iff [Field K]
    {ν : Fin 8 → K} {κ₁ q g : K} (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    {y : K → K} {S : Set K} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3) :
    a11AltLaxEq ν κ₁ q (ν 3) g y S ↔
      IsQuadQShiftEqOn
        0
        (κ₁ / ν 7)
        0
        (-ν 0)
        (q * (ν 0 * ν 3 / q + κ₁ / (q * ν 7 * g)))
        0
        0
        (q * ν 0 * ν 1 * ν 2)
        (-q * ν 0 * ν 1 * ν 2 * ν 3)
        q y S := by
  rw [a11AltLaxEq_iff]
  refine laxEq_iff_isQuadQShiftEqOn_of_q_z_sub hq hS fun z _ hzf hzqf ↦ ?_
  rw [a11AltLaxOp_def]
  field_simp [hν3, hν7, hq, hg, hzf, hzqf]
  ring

/-- Gauge transformation $u(z) = (q z / \nu_4; q)_\infty y(z)$ transforming Eq. (4.16) for
$q\text{-P}(A_1^{(1)} / A_7^{(1)})$ into Eq. (4.17) (`lines 991–993`). -/
theorem isQuadQShiftEqOn_a11AltLaxEq_nu4_qPochhammerInf_gauge_iff
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ q g : 𝕜}
    (hν3 : ν 3 ≠ 0) (hν7 : ν 7 ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hg : g ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ z ∈ S, z ≠ ν 3 ∧ z ≠ q * ν 3)
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q ≠ 0) :
    IsQuadQShiftEqOn
        (-(q * κ₁ / (ν 3 * ν 7)))
        (κ₁ / ν 7)
        0
        (-ν 0)
        (q * (ν 0 * ν 3 / q + κ₁ / (q * ν 7 * g)))
        0
        0
        0
        (-q * ν 0 * ν 1 * ν 2 * ν 3)
        q (fun z ↦ TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q * y z) S ↔
      a11AltLaxEq ν κ₁ q (ν 3) g y S := by
  rw [isQuadQShiftEqOn_a11AltLaxEq_nu4_iff hν3 hν7 hq0 hg hS]
  have hiff := qPochhammerInf_nu4_gauge_quad_iff
    (α₁ := κ₁ / ν 7) (α₀ := (0 : 𝕜)) (β₂ := -ν 0)
    (β₁ := q * (ν 0 * ν 3 / q + κ₁ / (q * ν 7 * g))) (β₀ := 0)
    (c := ν 0 * ν 1 * ν 2) (q := q) (ν₄ := ν 3) hν3 hq0 hq1 (y := y) (S := S) hne
  constructor
  · intro h
    have h1 : IsQuadQShiftEqOn
        (-q * (κ₁ / ν 7) / ν 3) (κ₁ / ν 7 - q * 0 / ν 3) 0
        (-ν 0) (q * (ν 0 * ν 3 / q + κ₁ / (q * ν 7 * g))) 0
        0 0 (-q * (ν 0 * ν 1 * ν 2) * ν 3)
        q (fun z ↦ TauCeti.qPochhammerInf (q * (ν 3)⁻¹ * z) q * y z) S :=
      h.congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl (by ring)
    exact (hiff.mp h1).congr_coeffs rfl rfl rfl rfl rfl rfl rfl (by ring) (by ring)
  · intro h
    have h1 : IsQuadQShiftEqOn 0 (κ₁ / ν 7) 0
        (-ν 0) (q * (ν 0 * ν 3 / q + κ₁ / (q * ν 7 * g))) 0
        0 (q * (ν 0 * ν 1 * ν 2)) (-q * (ν 0 * ν 1 * ν 2) * ν 3) q y S :=
      h.congr_coeffs rfl rfl rfl rfl rfl rfl rfl (by ring) (by ring)
    exact (hiff.mpr h1).congr_coeffs (by ring) (by ring) rfl rfl rfl rfl rfl rfl (by ring)

end A11Alt

/-! ### Subsection 4.8: Newton Polygons, $q$-Heun Classification, and Joint Non-Vacuity -/

section ClassificationAndNewton

/-- Newton polygon of the $q\text{-P}(A_4^{(1)})$ equation (Eq. (4.2)): the 5-gon
$\mathrm{conv}\{(-1, 0), (-1, 1), (0, 2), (1, 0), (1, 2)\}$. -/
theorem quadNewtonPolygon_a41 {R : Type*} [CommRing R] [IsDomain R]
    {α₁ β₂ β₁ β₀ γ₁ γ₀ : R} (hβ₂ : β₂ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon (1 : R) α₁ (1 : R) β₂ β₁ β₀ 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 0), (-1, 1), (0, 2), (1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 1), (0, 2), (1, 0), (1, 2)}
  have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h32 : ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h31 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := by simpa using convexHull_mid_mem h30 h32
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ h32) (fun _ ↦ h31) (fun _ ↦ h30) (fun _ ↦ mem_hull_of_mem (by simp))
    (fun _ ↦ by simpa using convexHull_mid_mem h11 h31)
    (fun _ ↦ by simpa using convexHull_mid_mem h10 h30)
    (fun h ↦ absurd rfl h) (fun _ ↦ h11) (fun _ ↦ h10))
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(-1, 1), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl), hγ₁⟩,
      by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inl rfl, one_ne_zero⟩, by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), one_ne_zero⟩, by simp⟩

/-- Newton polygon of the gauged $q\text{-P}(E_3^{(1)}; a)$ equation (Eq. (4.5)): the 4-gon
$\mathrm{conv}\{(-1, 0), (0, 2), (1, 0), (1, 2)\}$. -/
theorem quadNewtonPolygon_e31a_gauge {R : Type*} [CommRing R]
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₀ : R} (hα₂ : α₂ ≠ 0) (hα₀ : α₀ ≠ 0) (hβ₂ : β₂ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ 0 0 γ₀ =
      convexHull ℝ ({(-1, 0), (0, 2), (1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (0, 2), (1, 0), (1, 2)}
  have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h22 : ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h32 : ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h20 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := by simpa using convexHull_mid_mem h10 h30
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ h32) (fun _ ↦ by simpa using convexHull_mid_mem h30 h32) (fun _ ↦ h30)
    (fun _ ↦ h22) (fun _ ↦ by simpa using convexHull_mid_mem h20 h22) (fun _ ↦ h20)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ h10))
  rintro p (rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inr (Or.inr rfl), Or.inl rfl, hα₀⟩,
      by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hα₂⟩, by simp⟩

/-- Newton polygon of the $q\text{-P}(E_3^{(1)}; b)$ equation (Eq. (4.7)): the 6-gon
$\mathrm{conv}\{(-1, 0), (-1, 1), (0, 0), (0, 2), (1, 1), (1, 2)\}$. -/
theorem quadNewtonPolygon_e31b {R : Type*} [CommRing R] [IsDomain R]
    {α₁ β₂ β₁ β₀ γ₁ γ₀ : R}
    (hα₁ : α₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon (1 : R) α₁ 0 β₂ β₁ β₀ 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 0), (-1, 1), (0, 0), (0, 2), (1, 1), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 1), (0, 0), (0, 2), (1, 1), (1, 2)}
  have h20 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h22 : ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ mem_hull_of_mem (by simp)) (fun _ ↦ mem_hull_of_mem (by simp))
    (fun h ↦ absurd rfl h) (fun _ ↦ h22)
    (fun _ ↦ by simpa using convexHull_mid_mem h20 h22) (fun _ ↦ h20)
    (fun h ↦ absurd rfl h)
    (fun _ ↦ mem_hull_of_mem (by simp)) (fun _ ↦ mem_hull_of_mem (by simp)))
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(-1, 1), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl), hγ₁⟩,
      by simp⟩
  · exact ⟨(0, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inr (Or.inl rfl), Or.inl rfl, hβ₀⟩,
      by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), one_ne_zero⟩, by simp⟩

/-- Newton polygon of the gauged $q\text{-P}(E_2^{(1)}; a)$ equation (Eq. (4.10)): the 5-gon
$\mathrm{conv}\{(-1, 0), (0, 0), (0, 2), (1, 1), (1, 2)\}$. -/
theorem quadNewtonPolygon_e21a_gauge {R : Type*} [CommRing R]
    {α₂ α₁ β₂ β₁ β₀ γ₀ : R}
    (hα₂ : α₂ ≠ 0) (hα₁ : α₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ 0 β₂ β₁ β₀ 0 0 γ₀ =
      convexHull ℝ ({(-1, 0), (0, 0), (0, 2), (1, 1), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (0, 0), (0, 2), (1, 1), (1, 2)}
  have h20 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h22 : ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ mem_hull_of_mem (by simp)) (fun _ ↦ mem_hull_of_mem (by simp))
    (fun h ↦ absurd rfl h) (fun _ ↦ h22)
    (fun _ ↦ by simpa using convexHull_mid_mem h20 h22) (fun _ ↦ h20)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ mem_hull_of_mem (by simp)))
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(0, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inr (Or.inl rfl), Or.inl rfl, hβ₀⟩,
      by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hα₂⟩, by simp⟩

/-- Newton polygon of the $q\text{-P}(E_2^{(1)}; b)$ equation (Eq. (4.12)): the 5-gon
$\mathrm{conv}\{(-1, 0), (-1, 1), (0, 2), (1, 1), (1, 2)\}$. -/
theorem quadNewtonPolygon_e21b {R : Type*} [CommRing R] [IsDomain R]
    {α₁ β₂ β₁ γ₁ γ₀ : R} (hα₁ : α₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon (1 : R) α₁ 0 β₂ β₁ 0 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 0), (-1, 1), (0, 2), (1, 1), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 1), (0, 2), (1, 1), (1, 2)}
  have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h31 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ mem_hull_of_mem (by simp)) (fun _ ↦ h31) (fun h ↦ absurd rfl h)
    (fun _ ↦ mem_hull_of_mem (by simp))
    (fun _ ↦ by simpa using convexHull_mid_mem h11 h31) (fun h ↦ absurd rfl h)
    (fun h ↦ absurd rfl h) (fun _ ↦ h11) (fun _ ↦ mem_hull_of_mem (by simp)))
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(-1, 1), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl), hγ₁⟩,
      by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), one_ne_zero⟩, by simp⟩

/-- Newton polygon of the $q\text{-P}(A_1^{(1)})$ equation (Eq. (4.14)): the parallelogram
$\mathrm{conv}\{(-1, 0), (-1, 1), (1, 1), (1, 2)\}$. -/
theorem quadNewtonPolygon_a11 {R : Type*} [CommRing R] [IsDomain R]
    {α₁ β₁ γ₁ γ₀ : R} (hα₁ : α₁ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon (1 : R) α₁ 0 0 β₁ 0 0 γ₁ γ₀ =
      convexHull ℝ ({(-1, 0), (-1, 1), (1, 1), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 1), (1, 1), (1, 2)}
  have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h31 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ mem_hull_of_mem (by simp)) (fun _ ↦ h31) (fun h ↦ absurd rfl h)
    (fun h ↦ absurd rfl h) (fun _ ↦ by simpa using convexHull_mid_mem h11 h31)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ h11)
    (fun _ ↦ mem_hull_of_mem (by simp)))
  rintro p (rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(-1, 1), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl), hγ₁⟩,
      by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), one_ne_zero⟩, by simp⟩

/-- Newton polygon of the gauged $q\text{-P}(A_1^{(1)} / A_7^{(1)})$ equation (Eq. (4.17)):
the 4-gon $\mathrm{conv}\{(-1, 0), (0, 2), (1, 1), (1, 2)\}$. -/
theorem quadNewtonPolygon_a11Alt_gauge {R : Type*} [CommRing R]
    {α₂ α₁ β₂ β₁ γ₀ : R} (hα₂ : α₂ ≠ 0) (hα₁ : α₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hγ₀ : γ₀ ≠ 0) :
    quadNewtonPolygon α₂ α₁ 0 β₂ β₁ 0 0 0 γ₀ =
      convexHull ℝ ({(-1, 0), (0, 2), (1, 1), (1, 2)} : Set (ℝ × ℝ)) := by
  let V : Set (ℝ × ℝ) := {(-1, 0), (0, 2), (1, 1), (1, 2)}
  have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  have h32 : ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := mem_hull_of_mem (by simp [V])
  refine quadNewtonPolygon_eq_convexHull_of_subset ?_ (mem_convexHull_of_mem_quadNewtonSupport
    (fun _ ↦ h32) (fun _ ↦ mem_hull_of_mem (by simp)) (fun h ↦ absurd rfl h)
    (fun _ ↦ mem_hull_of_mem (by simp))
    (fun _ ↦ by simpa using convexHull_mid_mem h10 h32) (fun h ↦ absurd rfl h)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ h10))
  rintro p (rfl | rfl | rfl | rfl)
  · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, hγ₀⟩, by simp⟩
  · exact ⟨(0, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hβ₂⟩, by simp⟩
  · exact ⟨(1, 1), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hα₁⟩, by simp⟩
  · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hα₂⟩, by simp⟩

/-- Reverse $q$-Pochhammer gauge $y(z) = ((\nu_8 / \kappa_1) z; q)_\infty w(z)$ puts the
$q\text{-P}(A_4^{(1)})$ equation (Eq. (4.2)) into canonical confluent $q$-Heun form
(`IsConfluentQHeun1`). -/
theorem isConfluentQHeun1_a41_revGauge
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ β₂ β₁ β₀ q : 𝕜}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν6 : ν 6 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q ≠ 0)
    (hy : IsQuadQShiftEqOn 1 (-(κ₁ / ν 6 + κ₁ / ν 7)) (κ₁ ^ 2 / (ν 6 * ν 7))
      β₂ β₁ β₀ 0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S) :
    IsQuadQShiftEqOn 0 (-(κ₁ / ν 7)) (κ₁ ^ 2 / (ν 6 * ν 7)) β₂ β₁ β₀
      (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)
      (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3))
      (q * ν 0 * ν 1 * ν 2 * ν 3) q w S ∧
    IsConfluentQHeun1 (0 : 𝕜) (-(κ₁ / ν 7)) (κ₁ ^ 2 / (ν 6 * ν 7))
      (ν 0 * ν 1 * ν 2 * ν 7 / κ₁) (q * ν 0 * ν 1 * ν 2 * ν 3) := by
  have hiff := isQuadQShiftEqOn_qPochhammerInf_rev_gauge_iff
    (α₁ := -(κ₁ / ν 7)) (α₀ := κ₁ ^ 2 / (ν 6 * ν 7))
    (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
    (γ₁ := -q * ν 0 * ν 1 * ν 2) (γ₀ := q * ν 0 * ν 1 * ν 2 * ν 3)
    (r := ν 7 / κ₁) (q := q) hq0 hq1 (g := w) (S := S) hne
  have hy' : IsQuadQShiftEqOn
      (-(ν 7 / κ₁) * -(κ₁ / ν 7))
      (-(κ₁ / ν 7) - (ν 7 / κ₁) * (κ₁ ^ 2 / (ν 6 * ν 7)))
      (κ₁ ^ 2 / (ν 6 * ν 7))
      β₂ β₁ β₀ 0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S :=
    hy.congr_coeffs (by field_simp [hν7, hκ₁])
      (by field_simp [hν6, hν7, hκ₁]; ring) rfl rfl rfl rfl rfl rfl rfl
  have hw : IsQuadQShiftEqOn 0 (-(κ₁ / ν 7)) (κ₁ ^ 2 / (ν 6 * ν 7)) β₂ β₁ β₀
      (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)
      (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3))
      (q * ν 0 * ν 1 * ν 2 * ν 3) q w S :=
    (hiff.mp hy').congr_coeffs rfl rfl rfl rfl rfl rfl
      (by field_simp [hκ₁, hq0]) (by field_simp [hκ₁, hq0]) rfl
  refine ⟨hw, rfl, ?_⟩
  have h1 : -(κ₁ / ν 7) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hκ₁ hν7)
  have h2 : κ₁ ^ 2 / (ν 6 * ν 7) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hκ₁) (mul_ne_zero hν6 hν7)
  have h3 : ν 0 * ν 1 * ν 2 * ν 7 / κ₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hν0 hν1) hν2) hν7) hκ₁
  have h4 : q * ν 0 * ν 1 * ν 2 * ν 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 hν0) hν1) hν2) hν3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- Inversion $z \mapsto z^{-1}$ puts the $q\text{-P}(E_3^{(1)}; a)$ equation (Eq. (4.4)) into
biconfluent $q$-Heun form (`IsBiconfluentQHeun6`). -/
theorem isBiconfluentQHeun6_e31a_invSubst {K : Type*} [Field K]
    {ν : Fin 8 → K} {κ₁ β₁ β₀ q : K}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν6 : ν 6 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0)
    {y : K → K} {S T : Set K} (hT : ∀ z ∈ T, z ≠ 0 ∧ z⁻¹ ∈ S)
    (hy : IsQuadQShiftEqOn 0 (κ₁ / ν 7) (-(κ₁ ^ 2 / (ν 6 * ν 7)))
      (-ν 0) β₁ β₀ 0 (q * ν 0 * ν 1 * ν 2) (-q * ν 0 * ν 1 * ν 2 * ν 3) q y S) :
    IsQuadQShiftEqOn (-q * ν 0 * ν 1 * ν 2 * ν 3) (q * ν 0 * ν 1 * ν 2) 0
      β₀ β₁ (-ν 0) (-(κ₁ ^ 2 / (ν 6 * ν 7))) (κ₁ / ν 7) 0 q (fun z ↦ y z⁻¹) T ∧
    IsBiconfluentQHeun6 (-q * ν 0 * ν 1 * ν 2 * ν 3) (q * ν 0 * ν 1 * ν 2) (0 : K)
      (-ν 0) (-(κ₁ ^ 2 / (ν 6 * ν 7))) (κ₁ / ν 7) (0 : K) := by
  refine ⟨hy.invSubst hq hT, rfl, rfl, ?_⟩
  have h1 : -q * ν 0 * ν 1 * ν 2 * ν 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) hν0) hν1) hν2) hν3
  have h2 : q * ν 0 * ν 1 * ν 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq hν0) hν1) hν2
  have h3 : -ν 0 ≠ 0 := neg_ne_zero.mpr hν0
  have h4 : -(κ₁ ^ 2 / (ν 6 * ν 7)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hκ₁) (mul_ne_zero hν6 hν7))
  have h5 : κ₁ / ν 7 ≠ 0 := div_ne_zero hκ₁ hν7
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5

/-- Inversion $z \mapsto z^{-1}$ and scalar normalization put the gauged
$q\text{-P}(E_3^{(1)}; a)$ equation (Eq. (4.5)) into biconfluent $q$-Heun form
(`IsBiconfluentQHeun4`). -/
theorem isBiconfluentQHeun4_e31a_gauge_invSubst_scaled {K : Type*} [Field K]
    {ν : Fin 8 → K} {κ₁ β₁ β₀ q : K}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν6 : ν 6 ≠ 0) (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq : q ≠ 0)
    {u : K → K} {S T : Set K} (hT : ∀ z ∈ T, z ≠ 0 ∧ z⁻¹ ∈ S)
    (hu : IsQuadQShiftEqOn
      (-(q * κ₁ / (ν 3 * ν 7)))
      (κ₁ / ν 7 + q * κ₁ ^ 2 / (ν 3 * ν 6 * ν 7))
      (-(κ₁ ^ 2 / (ν 6 * ν 7)))
      (-ν 0) β₁ β₀ 0 0 (-q * ν 0 * ν 1 * ν 2 * ν 3) q u S) :
    let m := (-q * ν 0 * ν 1 * ν 2 * ν 3)⁻¹
    IsQuadQShiftEqOn 1 0 0 (m * β₀) (m * β₁) (m * -ν 0)
      (m * -(κ₁ ^ 2 / (ν 6 * ν 7)))
      (m * (κ₁ / ν 7 + q * κ₁ ^ 2 / (ν 3 * ν 6 * ν 7)))
      (m * -(q * κ₁ / (ν 3 * ν 7)))
      q (fun z ↦ u z⁻¹) T ∧
    IsBiconfluentQHeun4 (1 : K) (0 : K) (0 : K)
      (m * -ν 0) (m * -(κ₁ ^ 2 / (ν 6 * ν 7))) (m * -(q * κ₁ / (ν 3 * ν 7))) := by
  intro m
  have hγ₀ : -q * ν 0 * ν 1 * ν 2 * ν 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) hν0) hν1) hν2) hν3
  have hm : m ≠ 0 := inv_ne_zero hγ₀
  have hinv := hu.invSubst hq hT
  have hsc := (isQuadQShiftEqOn_const_mul_iff hm (q := q) (f := fun z ↦ u z⁻¹) (S := T)).mpr hinv
  have hsc' := hsc.congr_coeffs (inv_mul_cancel₀ hγ₀) (mul_zero m) (mul_zero m)
    rfl rfl rfl rfl rfl rfl
  refine ⟨hsc', rfl, rfl, rfl, ?_⟩
  have hb0 : m * -ν 0 ≠ 0 := mul_ne_zero hm (neg_ne_zero.mpr hν0)
  have hc2 : m * -(κ₁ ^ 2 / (ν 6 * ν 7)) ≠ 0 :=
    mul_ne_zero hm (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hκ₁) (mul_ne_zero hν6 hν7)))
  have hc0 : m * -(q * κ₁ / (ν 3 * ν 7)) ≠ 0 :=
    mul_ne_zero hm (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hq hκ₁) (mul_ne_zero hν3 hν7)))
  exact mul_ne_zero (mul_ne_zero hb0 hc2) hc0

/-- Shared reverse $q$-Pochhammer gauge $y(z) = ((\nu_8 / \kappa_1) z; q)_\infty w(z)$ and
scalar normalization reducing `z (z - κ₁ / ν₈) y(qz) - (β₂ z^2 + β₁ z + β₀) y(z)
- q ν₁ ν₂ ν₃ (z - ν₄) y(z/q) = 0` to `IsDoublyConfluentQHeun1`. -/
private theorem isDoublyConfluentQHeun1_of_singleRootPair_revGauge_scaled
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ β₂ β₁ β₀ q : 𝕜}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q ≠ 0)
    (hy : IsQuadQShiftEqOn 1 (-(κ₁ / ν 7)) 0 β₂ β₁ β₀
      0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S) :
    let m := -(ν 7 / κ₁)
    IsQuadQShiftEqOn 0 1 0 (m * β₂) (m * β₁) (m * β₀)
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁))
      (m * (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3)))
      (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) q w S ∧
    IsDoublyConfluentQHeun1 (0 : 𝕜) (1 : 𝕜) (0 : 𝕜)
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)) (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) := by
  intro m
  have hm : m ≠ 0 := neg_ne_zero.mpr (div_ne_zero hν7 hκ₁)
  have hiff := isQuadQShiftEqOn_qPochhammerInf_rev_gauge_iff
    (α₁ := -(κ₁ / ν 7)) (α₀ := (0 : 𝕜))
    (β₂ := β₂) (β₁ := β₁) (β₀ := β₀)
    (γ₁ := -q * ν 0 * ν 1 * ν 2) (γ₀ := q * ν 0 * ν 1 * ν 2 * ν 3)
    (r := ν 7 / κ₁) (q := q) hq0 hq1 (g := w) (S := S) hne
  have hy' : IsQuadQShiftEqOn
      (-(ν 7 / κ₁) * -(κ₁ / ν 7))
      (-(κ₁ / ν 7) - (ν 7 / κ₁) * 0) 0
      β₂ β₁ β₀ 0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S :=
    hy.congr_coeffs (by field_simp [hν7, hκ₁]) (by ring) rfl rfl rfl rfl rfl rfl rfl
  have hw : IsQuadQShiftEqOn 0 (-(κ₁ / ν 7)) 0 β₂ β₁ β₀
      (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)
      (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3))
      (q * ν 0 * ν 1 * ν 2 * ν 3) q w S :=
    (hiff.mp hy').congr_coeffs rfl rfl rfl rfl rfl rfl
      (by field_simp [hκ₁, hq0]) (by field_simp [hκ₁, hq0]) rfl
  have hsc := (isQuadQShiftEqOn_const_mul_iff hm (q := q) (f := w) (S := S)).mpr hw
  have hsc' : IsQuadQShiftEqOn 0 1 0 (m * β₂) (m * β₁) (m * β₀)
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁))
      (m * (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3)))
      (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) q w S :=
    hsc.congr_coeffs (mul_zero m) (by dsimp [m]; field_simp [hν7, hκ₁])
      (mul_zero m) rfl rfl rfl rfl rfl rfl
  refine ⟨hsc', rfl, rfl, rfl, ?_⟩
  have hγ₂ : m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁) ≠ 0 :=
    mul_ne_zero hm (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hν0 hν1) hν2) hν7) hκ₁)
  have hγ₀ : m * (q * ν 0 * ν 1 * ν 2 * ν 3) ≠ 0 :=
    mul_ne_zero hm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 hν0) hν1) hν2) hν3)
  exact mul_ne_zero hγ₂ hγ₀

/-- Reverse $q$-Pochhammer gauge and scalar normalization put the $q\text{-P}(E_3^{(1)}; b)$
equation (Eq. (4.7)) into non-reduced doubly confluent $q$-Heun form
(`IsNonReducedDoublyConfluentQHeun1`). -/
theorem isNonReducedDoublyConfluentQHeun1_e31b_revGauge_scaled
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ κ₂ β₁ q : 𝕜}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0) (hν4 : ν 4 ≠ 0)
    (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q ≠ 0)
    (hy : IsQuadQShiftEqOn 1 (-(κ₁ / ν 7)) 0
      (ν 0) β₁ (q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂)
      0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S) :
    let m := -(ν 7 / κ₁)
    IsQuadQShiftEqOn 0 1 0
      (m * ν 0) (m * β₁) (m * (q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂))
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁))
      (m * (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3)))
      (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) q w S ∧
    IsNonReducedDoublyConfluentQHeun1 (0 : 𝕜) (1 : 𝕜) (0 : 𝕜)
      (m * ν 0) (m * (q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂))
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)) (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) := by
  intro m
  have hm : m ≠ 0 := neg_ne_zero.mpr (div_ne_zero hν7 hκ₁)
  obtain ⟨hsc, hdc⟩ := isDoublyConfluentQHeun1_of_singleRootPair_revGauge_scaled
    hν0 hν1 hν2 hν3 hν7 hκ₁ hq0 hq1 hne hy
  refine ⟨hsc, hdc, mul_ne_zero hm hν0, ?_⟩
  have hβ₀ : q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hq0 hν0) hν1) hν2) hν3) hν4) hκ₂
  exact mul_ne_zero hm hβ₀

/-- Reverse $q$-Pochhammer gauge and scalar normalization put the $q\text{-P}(E_2^{(1)}; b)$
equation (Eq. (4.12)) into singly-reduced doubly confluent $q$-Heun form
(`IsReducedDoublyConfluentQHeun1`). -/
theorem isReducedDoublyConfluentQHeun1_e21b_revGauge_scaled
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ β₁ q : 𝕜}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q ≠ 0)
    (hy : IsQuadQShiftEqOn 1 (-(κ₁ / ν 7)) 0 (ν 0) β₁ 0
      0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S) :
    let m := -(ν 7 / κ₁)
    IsQuadQShiftEqOn 0 1 0 (m * ν 0) (m * β₁) 0
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁))
      (m * (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3)))
      (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) q w S ∧
    IsReducedDoublyConfluentQHeun1 (0 : 𝕜) (1 : 𝕜) (0 : 𝕜) (m * ν 0) (0 : 𝕜)
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)) (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) := by
  intro m
  obtain ⟨hsc, hdc⟩ := isDoublyConfluentQHeun1_of_singleRootPair_revGauge_scaled
    hν0 hν1 hν2 hν3 hν7 hκ₁ hq0 hq1 hne hy
  exact ⟨hsc.congr_coeffs rfl rfl rfl rfl rfl (mul_zero m) rfl rfl rfl, hdc, Or.inr rfl⟩

/-- Reverse $q$-Pochhammer gauge and scalar normalization put the $q\text{-P}(A_1^{(1)})$
equation (Eq. (4.14)) into doubly-reduced doubly confluent $q$-Heun form
(`IsDoublyReducedDoublyConfluentQHeun1`). -/
theorem isDoublyReducedDoublyConfluentQHeun1_a11_revGauge_scaled
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {ν : Fin 8 → 𝕜} {κ₁ β₁ q : 𝕜}
    (hν0 : ν 0 ≠ 0) (hν1 : ν 1 ≠ 0) (hν2 : ν 2 ≠ 0) (hν3 : ν 3 ≠ 0)
    (hν7 : ν 7 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {w : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ z ∈ S, TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q ≠ 0)
    (hy : IsQuadQShiftEqOn 1 (-(κ₁ / ν 7)) 0 0 β₁ 0
      0 (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) q
      (fun z ↦ TauCeti.qPochhammerInf ((ν 7 / κ₁) * z) q * w z) S) :
    let m := -(ν 7 / κ₁)
    IsQuadQShiftEqOn 0 1 0 0 (m * β₁) 0
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁))
      (m * (-q * ν 0 * ν 1 * ν 2 - (ν 7 / (q * κ₁)) * (q * ν 0 * ν 1 * ν 2 * ν 3)))
      (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) q w S ∧
    IsDoublyReducedDoublyConfluentQHeun1 (0 : 𝕜) (1 : 𝕜) (0 : 𝕜) (0 : 𝕜) (0 : 𝕜)
      (m * (ν 0 * ν 1 * ν 2 * ν 7 / κ₁)) (m * (q * ν 0 * ν 1 * ν 2 * ν 3)) := by
  intro m
  obtain ⟨hsc, hdc⟩ := isDoublyConfluentQHeun1_of_singleRootPair_revGauge_scaled
    hν0 hν1 hν2 hν3 hν7 hκ₁ hq0 hq1 hne hy
  exact ⟨hsc.congr_coeffs rfl rfl rfl (mul_zero m) rfl (mul_zero m) rfl rfl rfl,
    hdc, rfl, rfl⟩

/-- Concrete joint non-vacuity witness: under a single valid parameter tuple
$\kappa_1^2 \kappa_2^2 = q \prod_{i=1}^8 \nu_i$ in `ℚ`, all seven KNY scalar Lax equations at
$f = \nu_4$ simultaneously admit nonzero rational solutions on `{2}` while satisfying the
non-degeneracy hypotheses of all seven Newton polygon theorems. -/
theorem exists_knyLax_joint_witness :
    ∃ (ν : Fin 8 → ℚ) (κ₁ κ₂ q : ℚ) (g₁ g₂ g₃ g₄ g₅ g₆ g₇ : ℚ) (y : ℚ → ℚ),
      qPD5ParameterConstraint κ₁ κ₂ q ν ∧ (∀ i, ν i ≠ 0) ∧ κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧ q ≠ 0 ∧
      g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₃ ≠ 0 ∧ g₄ ≠ 0 ∧ g₅ ≠ 0 ∧ g₆ ≠ 0 ∧ g₇ ≠ 0 ∧ y 2 ≠ 0 ∧
      a41LaxEq ν κ₁ κ₂ q (ν 3) g₁ y {2} ∧
      e31aLaxEq ν κ₁ κ₂ q (ν 3) g₂ y {2} ∧
      e31bLaxEq ν κ₁ κ₂ q (ν 3) g₃ y {2} ∧
      e21aLaxEq ν κ₁ κ₂ q (ν 3) g₄ y {2} ∧
      e21bLaxEq ν κ₁ q (ν 3) g₅ y {2} ∧
      a11LaxEq ν κ₁ q (ν 3) g₆ y {2} ∧
      a11AltLaxEq ν κ₁ q (ν 3) g₇ y {2} ∧
      quadNewtonPolygon (1 : ℚ) (-(κ₁ / ν 6 + κ₁ / ν 7)) (1 : ℚ) (ν 0) 0 0 0
        (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) =
        convexHull ℝ ({(-1, 0), (-1, 1), (0, 2), (1, 0), (1, 2)} : Set (ℝ × ℝ)) ∧
      quadNewtonPolygon (1 : ℚ) (-(κ₁ / ν 7)) 0 (ν 0) 0
        (q * ν 0 * ν 1 * ν 2 * ν 3 * ν 4 / κ₂) 0
        (-q * ν 0 * ν 1 * ν 2) (q * ν 0 * ν 1 * ν 2 * ν 3) =
        convexHull ℝ ({(-1, 0), (-1, 1), (0, 0), (0, 2), (1, 1), (1, 2)} : Set (ℝ × ℝ)) := by
  let ν : Fin 8 → ℚ := ![1, 1, 1, 1, 1, 1, 2, 9]
  have hcon : qPD5ParameterConstraint (3 : ℚ) 1 (1 / 2) ν := by
    norm_num [qPD5ParameterConstraint_def, Fin.prod_univ_eight, ν]
  have hν : ∀ i : Fin 8, ν i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [ν]
  have hS : ∀ z ∈ ({2} : Set ℚ), z ≠ ν 3 ∧ z ≠ (1 / 2 : ℚ) * ν 3 := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    norm_num [ν]
  refine ⟨ν, 3, 1, 1 / 2, 1, -(1 / 5), 1, 1 / 4, 8 / 5, 8 / 17, 4 / 19, fun _ ↦ 1,
    hcon, hν, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isQuadQShiftEqOn_a41LaxEq_nu4_iff hcon hν one_ne_zero (by norm_num) (by norm_num) hS,
      isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · rw [isQuadQShiftEqOn_e31aLaxEq_nu4_iff hcon hν one_ne_zero (by norm_num) (by norm_num) hS,
      isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · rw [isQuadQShiftEqOn_e31bLaxEq_nu4_iff (hν 3) (hν 7) one_ne_zero (by norm_num)
      (by norm_num) hS, isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · rw [isQuadQShiftEqOn_e21aLaxEq_nu4_iff (hν 3) (hν 7) one_ne_zero (by norm_num)
      (by norm_num) hS, isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · rw [isQuadQShiftEqOn_e21bLaxEq_nu4_iff (hν 3) (hν 7) (by norm_num) (by norm_num) hS,
      isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · rw [isQuadQShiftEqOn_a11LaxEq_nu4_iff (hν 3) (hν 7) (by norm_num) (by norm_num) hS,
      isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · rw [isQuadQShiftEqOn_a11AltLaxEq_nu4_iff (hν 3) (hν 7) (by norm_num) (by norm_num) hS,
      isQuadQShiftEqOn_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num [ν]
  · exact quadNewtonPolygon_a41 (hν 0) (by norm_num [ν]) (by norm_num [ν])
  · exact quadNewtonPolygon_e31b (by norm_num [ν]) (hν 0) (by norm_num [ν])
      (by norm_num [ν]) (by norm_num [ν])

end ClassificationAndNewton

end Papers.arxiv_2505_06857
