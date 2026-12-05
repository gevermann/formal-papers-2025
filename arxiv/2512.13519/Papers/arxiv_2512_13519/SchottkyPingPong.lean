module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2512_13519.AsymptoticFineness
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Infinitely Generated Schottky Ping-Pong Algebra and Discreteness

This module defines an explicit countably generated Fuchsian Schottky group
`schottkyGroup ≤ PSL(2, ℝ)` on generators `hMat n` (`n : ℕ`) with isometric circle radii
`p_n = 4^{n + 1}`, proves pairwise disjointness of the Schottky ping-pong disks, establishes
freeness (`Function.Injective schottkyHom`), uniform height bound `Im(γ • I) ≤ 1`, and
discreteness (`DiscreteTopology schottkyGroup`).
-/

public section

noncomputable section

open Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_one_apply)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Explicit Generators and Ping-Pong Disks -/

/-- Radius parameter `p_n = 4^{n + 1}` for the `n`-th Schottky generator. -/
@[expose] def schottkyParam (n : ℕ) : ℝ :=
  (4 : ℝ) ^ (n + 1)

/-- Defining equation for `schottkyParam n`. -/
theorem schottkyParam_def (n : ℕ) : schottkyParam n = (4 : ℝ) ^ (n + 1) :=
  rfl

/-- Positivity of `schottkyParam n`. -/
theorem schottkyParam_pos (n : ℕ) : 0 < schottkyParam n := by
  rw [schottkyParam_def]
  positivity

/-- Lower bound `4 ≤ schottkyParam n`. -/
theorem four_le_schottkyParam (n : ℕ) : 4 ≤ schottkyParam n := by
  rw [schottkyParam_def]
  have h1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  linarith

/-- Growth separation `4 * schottkyParam m ≤ schottkyParam n` for `m < n`. -/
theorem four_mul_schottkyParam_le_of_lt {m n : ℕ} (hmn : m < n) :
    4 * schottkyParam m ≤ schottkyParam n := by
  simp only [schottkyParam_def]
  have h : (4 : ℝ) ^ (m + 2) ≤ (4 : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [show 4 * (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ (m + 2) by ring]

/-- The `n`-th hyperbolic generator matrix `h_n ∈ SL(2, ℝ)` with isometric circle radius
`p_n = 4^{n+1}`, forward isometric center `X_n = 3 p_n + 2 p_n^2 / (p_n^2 + 1)`, and backward
isometric center `Y_n = -(p_n^2 + 1)`. -/
@[expose] def hMat (n : ℕ) : SL(2, ℝ) :=
  let p := schottkyParam n
  ⟨!![3 + 2 * p / (p ^ 2 + 1), p + 3 * (p ^ 2 + 1); 1 / p, (p ^ 2 + 1) / p], by
    have hp : p ≠ 0 := (schottkyParam_pos n).ne'
    have hs : p ^ 2 + 1 ≠ 0 := by positivity
    simp only [Matrix.det_fin_two_of]
    field_simp [hp, hs]
    ring⟩

/-- `(0, 0)` entry of `hMat n`. -/
@[simp]
theorem hMat_zero_zero (n : ℕ) :
    hMat n 0 0 = 3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1) := rfl

/-- `(0, 1)` entry of `hMat n`. -/
@[simp]
theorem hMat_zero_one (n : ℕ) :
    hMat n 0 1 = schottkyParam n + 3 * (schottkyParam n ^ 2 + 1) := rfl

/-- `(1, 0)` entry of `hMat n`. -/
@[simp]
theorem hMat_one_zero (n : ℕ) : hMat n 1 0 = 1 / schottkyParam n := rfl

/-- `(1, 1)` entry of `hMat n`. -/
@[simp]
theorem hMat_one_one (n : ℕ) :
    hMat n 1 1 = (schottkyParam n ^ 2 + 1) / schottkyParam n := rfl

/-- `(0, 0)` entry of `(hMat n)⁻¹`. -/
theorem hMat_inv_zero_zero (n : ℕ) :
    ((hMat n)⁻¹ : SL(2, ℝ)) 0 0 = (schottkyParam n ^ 2 + 1) / schottkyParam n := by
  rw [show ((hMat n)⁻¹ : SL(2, ℝ)) 0 0 = (((hMat n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    from rfl, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp

/-- `(0, 1)` entry of `(hMat n)⁻¹`. -/
theorem hMat_inv_zero_one (n : ℕ) :
    ((hMat n)⁻¹ : SL(2, ℝ)) 0 1 = -(schottkyParam n + 3 * (schottkyParam n ^ 2 + 1)) := by
  rw [show ((hMat n)⁻¹ : SL(2, ℝ)) 0 1 = (((hMat n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    from rfl, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp

/-- `(1, 0)` entry of `(hMat n)⁻¹`. -/
theorem hMat_inv_one_zero (n : ℕ) :
    ((hMat n)⁻¹ : SL(2, ℝ)) 1 0 = -(1 / schottkyParam n) := by
  rw [show ((hMat n)⁻¹ : SL(2, ℝ)) 1 0 = (((hMat n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    from rfl, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp

/-- `(1, 1)` entry of `(hMat n)⁻¹`. -/
theorem hMat_inv_one_one (n : ℕ) :
    ((hMat n)⁻¹ : SL(2, ℝ)) 1 1 = 3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1) := by
  rw [show ((hMat n)⁻¹ : SL(2, ℝ)) 1 1 = (((hMat n)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    from rfl, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp

/-- Signed Schottky generator letter inverse `(n, b) ↦ (n, !b)`. -/
@[expose] def schottkyInvLetter (l : ℕ × Bool) : ℕ × Bool :=
  (l.1, !l.2)

/-- Signed Schottky generator matrix in `SL(2, ℝ)`. -/
@[expose] def schottkyLetterSL (l : ℕ × Bool) : SL(2, ℝ) :=
  if l.2 then hMat l.1 else (hMat l.1)⁻¹

/-- Signed Schottky generator in `PSL(2, ℝ)`. -/
@[expose] def schottkyLetterGen (l : ℕ × Bool) : PSL(2, ℝ) :=
  (schottkyLetterSL l : PSL(2, ℝ))

/-- Isometric circle radius `p_{l.1}` for a signed generator letter `l`. -/
@[expose] def schottkyLetterRadius (l : ℕ × Bool) : ℝ :=
  schottkyParam l.1

/-- Isometric circle center `C_l` (`X_n` for `true`, `Y_n` for `false`). -/
@[expose] def schottkyLetterCenter (l : ℕ × Bool) : ℝ :=
  let p := schottkyParam l.1
  if l.2 then 3 * p + 2 * p ^ 2 / (p ^ 2 + 1) else -(p ^ 2 + 1)

/-- Open ping-pong half-disk in `ℍ` for a signed generator letter `l`. -/
@[expose] def schottkyPingDisk (l : ℕ × Bool) : Set ℍ :=
  {z : ℍ | ‖(z : ℂ) - (schottkyLetterCenter l : ℂ)‖ < schottkyLetterRadius l}

/-- Closed real ping-pong interval `[C_l - R_l, C_l + R_l]`. -/
@[expose] def schottkyPingIcc (l : ℕ × Bool) : Set ℝ :=
  Set.Icc (schottkyLetterCenter l - schottkyLetterRadius l)
    (schottkyLetterCenter l + schottkyLetterRadius l)

/-- Open real ping-pong interval `(C_l - R_l, C_l + R_l)`. -/
@[expose] def schottkyPingIoo (l : ℕ × Bool) : Set ℝ :=
  Set.Ioo (schottkyLetterCenter l - schottkyLetterRadius l)
    (schottkyLetterCenter l + schottkyLetterRadius l)

/-- Unfolding lemma for `schottkyInvLetter`. -/
theorem schottkyInvLetter_def (l : ℕ × Bool) : schottkyInvLetter l = (l.1, !l.2) := rfl

/-- Unfolding lemma for `schottkyInvLetter (n, b)`. -/
theorem schottkyInvLetter_mk (n : ℕ) (b : Bool) : schottkyInvLetter (n, b) = (n, !b) := rfl

/-- Unfolding lemma for `schottkyLetterSL`. -/
theorem schottkyLetterSL_def (l : ℕ × Bool) :
    schottkyLetterSL l = if l.2 then hMat l.1 else (hMat l.1)⁻¹ := rfl

/-- Generator matrix for letter `(n, true)`. -/
theorem schottkyLetterSL_true (n : ℕ) : schottkyLetterSL (n, true) = hMat n := rfl

/-- Generator matrix for letter `(n, false)`. -/
theorem schottkyLetterSL_false (n : ℕ) : schottkyLetterSL (n, false) = (hMat n)⁻¹ := rfl

/-- Unfolding lemma for `schottkyLetterGen`. -/
theorem schottkyLetterGen_def (l : ℕ × Bool) :
    schottkyLetterGen l = (schottkyLetterSL l : PSL(2, ℝ)) := rfl

/-- Unfolding lemma for `schottkyLetterRadius`. -/
theorem schottkyLetterRadius_def (l : ℕ × Bool) :
    schottkyLetterRadius l = schottkyParam l.1 := rfl

/-- Unfolding lemma for `schottkyLetterCenter`. -/
theorem schottkyLetterCenter_def (l : ℕ × Bool) :
    schottkyLetterCenter l =
      let p := schottkyParam l.1
      if l.2 then 3 * p + 2 * p ^ 2 / (p ^ 2 + 1) else -(p ^ 2 + 1) := rfl

/-- Explicit center formula for `(n, true)`. -/
theorem schottkyLetterCenter_true (n : ℕ) :
    schottkyLetterCenter (n, true) =
      3 * schottkyParam n + 2 * schottkyParam n ^ 2 / (schottkyParam n ^ 2 + 1) := rfl

/-- Explicit center formula for `(n, false)`. -/
theorem schottkyLetterCenter_false (n : ℕ) :
    schottkyLetterCenter (n, false) = -(schottkyParam n ^ 2 + 1) := rfl

/-- Membership characterization for `schottkyPingDisk`. -/
@[simp]
theorem mem_schottkyPingDisk_iff {l : ℕ × Bool} {z : ℍ} :
    z ∈ schottkyPingDisk l ↔
      ‖(z : ℂ) - (schottkyLetterCenter l : ℂ)‖ < schottkyLetterRadius l := Iff.rfl

/-- Membership characterization for `schottkyPingIcc`. -/
@[simp]
theorem mem_schottkyPingIcc_iff {l : ℕ × Bool} {x : ℝ} :
    x ∈ schottkyPingIcc l ↔
      schottkyLetterCenter l - schottkyLetterRadius l ≤ x ∧
        x ≤ schottkyLetterCenter l + schottkyLetterRadius l := Iff.rfl

/-- Membership characterization for `schottkyPingIoo`. -/
@[simp]
theorem mem_schottkyPingIoo_iff {l : ℕ × Bool} {x : ℝ} :
    x ∈ schottkyPingIoo l ↔
      schottkyLetterCenter l - schottkyLetterRadius l < x ∧
        x < schottkyLetterCenter l + schottkyLetterRadius l := Iff.rfl

/-- `schottkyInvLetter` is an involution. -/
@[simp]
theorem schottkyInvLetter_inv (l : ℕ × Bool) :
    schottkyInvLetter (schottkyInvLetter l) = l := by
  cases l; simp [schottkyInvLetter]

/-- Invariance of `schottkyLetterRadius` under `schottkyInvLetter`. -/
@[simp]
theorem schottkyLetterRadius_inv (l : ℕ × Bool) :
    schottkyLetterRadius (schottkyInvLetter l) = schottkyLetterRadius l := rfl

/-- `schottkyLetterSL` maps `schottkyInvLetter l` to `(schottkyLetterSL l)⁻¹`. -/
theorem schottkyLetterSL_inv (l : ℕ × Bool) :
    schottkyLetterSL (schottkyInvLetter l) = (schottkyLetterSL l)⁻¹ := by
  rcases l with ⟨n, b⟩
  cases b <;> simp [schottkyInvLetter, schottkyLetterSL]

/-- Lower bound `4 ≤ schottkyLetterRadius l`. -/
theorem schottkyLetterRadius_ge_four (l : ℕ × Bool) : 4 ≤ schottkyLetterRadius l :=
  four_le_schottkyParam l.1

/-- Positivity of `schottkyLetterRadius l`. -/
theorem schottkyLetterRadius_pos (l : ℕ × Bool) : 0 < schottkyLetterRadius l :=
  schottkyParam_pos l.1

/-- Every isometric circle center satisfies `3 * R_l ≤ |C_l|`. -/
theorem three_mul_schottkyRadius_le_abs_center (l : ℕ × Bool) :
    3 * schottkyLetterRadius l ≤ |schottkyLetterCenter l| := by
  rcases l with ⟨n, b⟩
  have hp4 := four_le_schottkyParam n
  have hfrac : 0 < 2 * schottkyParam n ^ 2 / (schottkyParam n ^ 2 + 1) := by positivity
  cases b
  · simp only [schottkyLetterCenter, schottkyLetterRadius, Bool.false_eq_true, ↓reduceIte,
      abs_neg]
    rw [abs_of_pos (by positivity)]
    nlinarith
  · simp only [schottkyLetterCenter, schottkyLetterRadius, ↓reduceIte]
    rw [abs_of_pos (by linarith)]
    linarith

/-- Negativity of `schottkyLetterCenter (n, false)`. -/
theorem schottkyLetterCenter_lt_zero_of_false (n : ℕ) :
    schottkyLetterCenter (n, false) < 0 := by
  simp only [schottkyLetterCenter, Bool.false_eq_true, ↓reduceIte]
  nlinarith [four_le_schottkyParam n]

/-- Positivity of `schottkyLetterCenter (n, true)`. -/
theorem zero_lt_schottkyLetterCenter_of_true (n : ℕ) :
    0 < schottkyLetterCenter (n, true) := by
  have hp := schottkyParam_pos n
  simp only [schottkyLetterCenter, ↓reduceIte]
  positivity

private theorem letterCenter_true_bounds (n : ℕ) :
    3 * schottkyParam n < schottkyLetterCenter (n, true) ∧
      schottkyLetterCenter (n, true) < 3 * schottkyParam n + 2 := by
  have hp := schottkyParam_pos n
  have hs : 0 < schottkyParam n ^ 2 + 1 := by positivity
  simp only [schottkyLetterCenter, ↓reduceIte]
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  have hfrac : 2 * schottkyParam n ^ 2 / (schottkyParam n ^ 2 + 1) < 2 := by
    rw [div_lt_iff₀ hs]
    linarith
  linarith

/-- Pairwise separation between distinct Schottky isometric circles:
`R_{l₁} + R_{l₂} + 1 < |C_{l₁} - C_{l₂}|` for `l₁ ≠ l₂`. -/
theorem schottkySeparation_of_ne {l₁ l₂ : ℕ × Bool} (hne : l₁ ≠ l₂) :
    schottkyLetterRadius l₁ + schottkyLetterRadius l₂ + 1 <
      |schottkyLetterCenter l₁ - schottkyLetterCenter l₂| := by
  rcases l₁ with ⟨n₁, b₁⟩
  rcases l₂ with ⟨n₂, b₂⟩
  have hp1 := four_le_schottkyParam n₁
  have hp2 := four_le_schottkyParam n₂
  cases b₁ <;> cases b₂
  · have hne' : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h4 := four_mul_schottkyParam_le_of_lt hlt
      simp only [schottkyLetterCenter, schottkyLetterRadius, Bool.false_eq_true, ↓reduceIte]
      have heq : -(schottkyParam n₁ ^ 2 + 1) - -(schottkyParam n₂ ^ 2 + 1) =
          schottkyParam n₂ ^ 2 - schottkyParam n₁ ^ 2 := by ring
      rw [heq, abs_of_nonneg (by nlinarith)]
      nlinarith
    · have h4 := four_mul_schottkyParam_le_of_lt hgt
      simp only [schottkyLetterCenter, schottkyLetterRadius, Bool.false_eq_true, ↓reduceIte]
      have heq : -(schottkyParam n₁ ^ 2 + 1) - -(schottkyParam n₂ ^ 2 + 1) =
          -(schottkyParam n₁ ^ 2 - schottkyParam n₂ ^ 2) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by nlinarith)]
      nlinarith
  · have hb2 := letterCenter_true_bounds n₂
    simp only [schottkyLetterCenter, schottkyLetterRadius, Bool.false_eq_true, ↓reduceIte]
    have hneg : -(schottkyParam n₁ ^ 2 + 1) -
        (3 * schottkyParam n₂ + 2 * schottkyParam n₂ ^ 2 / (schottkyParam n₂ ^ 2 + 1)) < 0 := by
      have := hb2.1
      simp only [schottkyLetterCenter, ↓reduceIte] at this
      nlinarith
    rw [abs_of_neg hneg]
    have hpos : 0 < 2 * schottkyParam n₂ ^ 2 / (schottkyParam n₂ ^ 2 + 1) := by positivity
    nlinarith
  · have hb1 := letterCenter_true_bounds n₁
    simp only [schottkyLetterCenter, schottkyLetterRadius, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (3 * schottkyParam n₁ +
        2 * schottkyParam n₁ ^ 2 / (schottkyParam n₁ ^ 2 + 1)) -
        -(schottkyParam n₂ ^ 2 + 1) := by
      have := hb1.1
      simp only [schottkyLetterCenter, ↓reduceIte] at this
      nlinarith
    rw [abs_of_pos hpos]
    have hf : 0 < 2 * schottkyParam n₁ ^ 2 / (schottkyParam n₁ ^ 2 + 1) := by positivity
    nlinarith
  · have hne' : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
    have hb1 := letterCenter_true_bounds n₁
    have hb2 := letterCenter_true_bounds n₂
    simp only [schottkyLetterCenter, ↓reduceIte] at hb1 hb2
    simp only [schottkyLetterRadius]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h4 := four_mul_schottkyParam_le_of_lt hlt
      have hdiff : schottkyLetterCenter (n₁, true) - schottkyLetterCenter (n₂, true) < 0 := by
        simp only [schottkyLetterCenter, ↓reduceIte]
        nlinarith
      rw [abs_of_neg hdiff]
      simp only [schottkyLetterCenter, ↓reduceIte]
      nlinarith
    · have h4 := four_mul_schottkyParam_le_of_lt hgt
      have hdiff : 0 < schottkyLetterCenter (n₁, true) - schottkyLetterCenter (n₂, true) := by
        simp only [schottkyLetterCenter, ↓reduceIte]
        nlinarith
      rw [abs_of_pos hdiff]
      simp only [schottkyLetterCenter, ↓reduceIte]
      nlinarith

/-- Any point inside `schottkyPingDisk l₂` (`l₁ ≠ l₂`) lies strictly outside the isometric disk
of `l₁`. -/
theorem schottkyRadius_lt_norm_sub_of_mem_pingDisk {l₁ l₂ : ℕ × Bool} (hne : l₁ ≠ l₂)
    {z : ℍ} (hz : z ∈ schottkyPingDisk l₂) :
    schottkyLetterRadius l₁ < ‖(z : ℂ) - (schottkyLetterCenter l₁ : ℂ)‖ := by
  have hsep := schottkySeparation_of_ne hne
  have hnorm : ‖(z : ℂ) - (schottkyLetterCenter l₂ : ℂ)‖ < schottkyLetterRadius l₂ := hz
  have htri := norm_add_le ((schottkyLetterCenter l₁ : ℂ) - (z : ℂ))
    ((z : ℂ) - (schottkyLetterCenter l₂ : ℂ))
  have heq : ((schottkyLetterCenter l₁ : ℂ) - (z : ℂ)) +
      ((z : ℂ) - (schottkyLetterCenter l₂ : ℂ)) =
      (schottkyLetterCenter l₁ : ℂ) - (schottkyLetterCenter l₂ : ℂ) := by ring
  rw [heq, norm_sub_rev (schottkyLetterCenter l₁ : ℂ) (z : ℂ),
    show ‖(schottkyLetterCenter l₁ : ℂ) - (schottkyLetterCenter l₂ : ℂ)‖ =
      |schottkyLetterCenter l₁ - schottkyLetterCenter l₂| by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]] at htri
  linarith

/-- Any real point in `schottkyPingIcc l₂` (`l₁ ≠ l₂`) lies strictly outside
`schottkyPingIcc l₁`. -/
theorem schottkyRadius_lt_abs_sub_of_mem_pingIcc {l₁ l₂ : ℕ × Bool} (hne : l₁ ≠ l₂)
    {x : ℝ} (hx : x ∈ schottkyPingIcc l₂) :
    schottkyLetterRadius l₁ < |x - schottkyLetterCenter l₁| := by
  have hsep := schottkySeparation_of_ne hne
  have hbx : |x - schottkyLetterCenter l₂| ≤ schottkyLetterRadius l₂ := abs_le.mpr (by
    rcases hx with ⟨hlo, hhi⟩
    constructor <;> linarith)
  have htri : |schottkyLetterCenter l₁ - schottkyLetterCenter l₂| ≤
      |schottkyLetterCenter l₁ - x| + |x - schottkyLetterCenter l₂| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (schottkyLetterCenter l₁ - x) (x - schottkyLetterCenter l₂)
  rw [abs_sub_comm (schottkyLetterCenter l₁) x] at htri
  linarith

/-- Complex Mobius inversion identity relating `(schottkyLetterGen l • z) - C_l` to
`z - C_{inv l}`. -/
theorem schottkyLetterGen_smul_sub_center (l : ℕ × Bool) (z : ℍ) :
    ((schottkyLetterGen l • z : ℍ) : ℂ) - (schottkyLetterCenter l : ℂ) =
      -((schottkyLetterRadius l : ℂ) ^ 2) /
        ((z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)) := by
  rcases l with ⟨n, b⟩
  have hp : schottkyParam n ≠ 0 := (schottkyParam_pos n).ne'
  have hs : schottkyParam n ^ 2 + 1 ≠ 0 := by positivity
  have hpc : (schottkyParam n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hsc : (schottkyParam n : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hs
  have hz_ne : ((z : ℂ) - (schottkyLetterCenter (schottkyInvLetter (n, b)) : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    exact z.im_ne_zero him
  rw [schottkyLetterGen, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  cases b
  · have hinv : (((schottkyLetterSL (n, false) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        !![(schottkyParam n ^ 2 + 1) / schottkyParam n,
            -(schottkyParam n + 3 * (schottkyParam n ^ 2 + 1));
          -(1 / schottkyParam n), 3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1)] := by
      rw [schottkyLetterSL_false, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp [hMat]
    rw [hinv]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, schottkyLetterCenter, schottkyLetterRadius, schottkyInvLetter,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hz_ne ⊢
    have hden : ((-(1 / schottkyParam n) : ℝ) : ℂ) * (z : ℂ) +
        ((3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him
      have h1 : -(1 / schottkyParam n) = 0 := (mul_eq_zero.mp him).resolve_right z.im_ne_zero
      simp [hp] at h1
    push_cast at hden hz_ne ⊢
    rw [div_sub' hden, div_eq_div_iff hden hz_ne]
    field_simp [hpc, hsc]
    ring
  · have hmat_eq : (((schottkyLetterSL (n, true) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        !![3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1),
            schottkyParam n + 3 * (schottkyParam n ^ 2 + 1);
          1 / schottkyParam n, (schottkyParam n ^ 2 + 1) / schottkyParam n] := by
      rw [schottkyLetterSL_true]
      simp [hMat]
    rw [hmat_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, schottkyLetterCenter, schottkyLetterRadius, schottkyInvLetter,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz_ne ⊢
    have hden : ((1 / schottkyParam n : ℝ) : ℂ) * (z : ℂ) +
        (((schottkyParam n ^ 2 + 1) / schottkyParam n : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him
      have h1 : 1 / schottkyParam n = 0 := (mul_eq_zero.mp him).resolve_right z.im_ne_zero
      simp [hp] at h1
    push_cast at hden hz_ne ⊢
    rw [div_sub' hden, div_eq_div_iff hden hz_ne]
    field_simp [hpc, hsc]
    ring

/-- Isometric circle inversion norm formula for `schottkyLetterGen l • z`. -/
theorem norm_schottkyLetterGen_smul_sub_center (l : ℕ × Bool) (z : ℍ) :
    ‖((schottkyLetterGen l • z : ℍ) : ℂ) - (schottkyLetterCenter l : ℂ)‖ =
      schottkyLetterRadius l ^ 2 /
        ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ := by
  rw [schottkyLetterGen_smul_sub_center, norm_div, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (schottkyLetterRadius_pos l).le]

/-- Imaginary part formula for `schottkyLetterGen l • z`. -/
theorem im_schottkyLetterGen_smul (l : ℕ × Bool) (z : ℍ) :
    (schottkyLetterGen l • z).im =
      schottkyLetterRadius l ^ 2 * z.im /
        ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ ^ 2 := by
  have him : (schottkyLetterGen l • z).im =
      (((schottkyLetterGen l • z : ℍ) : ℂ) - (schottkyLetterCenter l : ℂ)).im := by
    simp
  rw [him, schottkyLetterGen_smul_sub_center]
  let u : ℂ := (z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)
  have hu_im : u.im = z.im := by simp [u]
  have h1 : (-((schottkyLetterRadius l : ℂ) ^ 2) / u).im =
      schottkyLetterRadius l ^ 2 * u.im / Complex.normSq u := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.neg_re, Complex.neg_im]
    have hre : ((schottkyLetterRadius l : ℂ) ^ 2).re = schottkyLetterRadius l ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have him0 : ((schottkyLetterRadius l : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    rw [hre, him0, Complex.inv_im]
    simp only [neg_zero, zero_mul, add_zero]
    ring
  rw [h1, hu_im, Complex.normSq_eq_norm_sq]

/-- Single-letter ping-pong step: exterior of the inverse isometric disk maps inside
`schottkyPingDisk l` with strictly smaller imaginary part. -/
theorem mem_schottkyPingDisk_and_im_lt (l : ℕ × Bool) {z : ℍ}
    (hz : schottkyLetterRadius l < ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖) :
    schottkyLetterGen l • z ∈ schottkyPingDisk l ∧ (schottkyLetterGen l • z).im < z.im := by
  have hrad := schottkyLetterRadius_pos l
  have hnorm_pos : 0 < ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ :=
    lt_trans hrad hz
  refine ⟨?_, ?_⟩
  · rw [mem_schottkyPingDisk_iff, norm_schottkyLetterGen_smul_sub_center, div_lt_iff₀ hnorm_pos]
    nlinarith
  · rw [im_schottkyLetterGen_smul, div_lt_iff₀ (sq_pos_of_pos hnorm_pos)]
    have hsq : schottkyLetterRadius l ^ 2 <
        ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ ^ 2 := by
      nlinarith
    rw [mul_comm z.im]
    exact mul_lt_mul_of_pos_right hsq z.im_pos

/-- Every point on the vertical geodesic `geodesicLine 1 t` lies outside every isometric disk. -/
theorem schottkyRadius_lt_norm_geodesicLine_one (l : ℕ × Bool) (t : ℝ) :
    schottkyLetterRadius l <
      ‖(geodesicLine 1 t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ := by
  have hge3 := three_mul_schottkyRadius_le_abs_center (schottkyInvLetter l)
  rw [schottkyLetterRadius_inv] at hge3
  have hre : ((geodesicLine 1 t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)).re =
      -schottkyLetterCenter (schottkyInvLetter l) := by
    rw [geodesicLine_one_apply]
    simp
  have habs_le : |-schottkyLetterCenter (schottkyInvLetter l)| ≤
      ‖(geodesicLine 1 t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ := by
    simpa [hre] using Complex.abs_re_le_norm
      ((geodesicLine 1 t : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ))
  rw [abs_neg] at habs_le
  linarith [schottkyLetterRadius_pos l]

/-! ### Word Evaluation, Free Group Injectivity, and Discreteness -/

/-- Evaluation of a word of signed generator letters in `PSL(2, ℝ)`. -/
@[expose] def schottkyEvalWord (L : List (ℕ × Bool)) : PSL(2, ℝ) :=
  (L.map schottkyLetterGen).prod

/-- Unfolding lemma for `schottkyEvalWord`. -/
theorem schottkyEvalWord_def (L : List (ℕ × Bool)) :
    schottkyEvalWord L = (L.map schottkyLetterGen).prod := rfl

/-- Evaluation of the empty word in `PSL(2, ℝ)`. -/
@[simp]
theorem schottkyEvalWord_nil : schottkyEvalWord [] = 1 := rfl

/-- Word evaluation on a cons list. -/
@[simp]
theorem schottkyEvalWord_cons (l : ℕ × Bool) (L : List (ℕ × Bool)) :
    schottkyEvalWord (l :: L) = schottkyLetterGen l * schottkyEvalWord L := by
  simp [schottkyEvalWord]

/-- Word evaluation on a singleton letter list. -/
theorem schottkyEvalWord_singleton (l : ℕ × Bool) :
    schottkyEvalWord [l] = schottkyLetterGen l := by
  rw [schottkyEvalWord_cons, schottkyEvalWord_nil, mul_one]

/-- Word evaluation distributes over list append. -/
@[simp]
theorem schottkyEvalWord_append (L₁ L₂ : List (ℕ × Bool)) :
    schottkyEvalWord (L₁ ++ L₂) = schottkyEvalWord L₁ * schottkyEvalWord L₂ := by
  simp [schottkyEvalWord]

/-- Tail of a reduced free-group word is reduced. -/
theorem isReduced_tail {α : Type*} {a : α × Bool} {L : List (α × Bool)}
    (h : FreeGroup.IsReduced (a :: L)) : FreeGroup.IsReduced L := by
  cases L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons b L' => exact (FreeGroup.isReduced_cons_cons.mp h).2

/-- Homomorphism `FreeGroup ℕ →* PSL(2, ℝ)` sending the `n`-th free generator to `hMat n`. -/
@[expose] def schottkyHom : FreeGroup ℕ →* PSL(2, ℝ) :=
  FreeGroup.lift fun n ↦ (hMat n : PSL(2, ℝ))

/-- Image of the `n`-th free generator under `schottkyHom`. -/
@[simp]
theorem schottkyHom_of (n : ℕ) : schottkyHom (FreeGroup.of n) = (hMat n : PSL(2, ℝ)) := by
  simp [schottkyHom]

private theorem schottkyHom_mk (L : List (ℕ × Bool)) :
    schottkyHom (FreeGroup.mk L) = schottkyEvalWord L := by
  induction L with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, schottkyEvalWord_nil]
  | cons l L ih =>
    have hcons : FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L := rfl
    have hgen : schottkyHom (FreeGroup.mk [l]) = schottkyLetterGen l := by
      rcases l with ⟨n, b⟩
      cases b
      · have hinv : FreeGroup.mk [(n, false)] = (FreeGroup.of n)⁻¹ := rfl
        rw [hinv, map_inv, schottkyHom_of, schottkyLetterGen_def, schottkyLetterSL_false,
          QuotientGroup.mk_inv]
      · have hof : FreeGroup.mk [(n, true)] = FreeGroup.of n := rfl
        rw [hof, schottkyHom_of, schottkyLetterGen_def, schottkyLetterSL_true]
    rw [hcons, map_mul, hgen, ih, schottkyEvalWord_cons]

/-- `schottkyHom x` agrees with `schottkyEvalWord (FreeGroup.toWord x)`. -/
theorem schottkyHom_eq_evalWord (x : FreeGroup ℕ) :
    schottkyHom x = schottkyEvalWord (FreeGroup.toWord x) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), schottkyHom_mk]

/-- Ping-pong lemma for nonempty reduced words: `schottkyEvalWord L • z` lies in the first
letter's ping-pong disk and has strictly smaller imaginary part than `z`. -/
theorem schottkyEvalWord_mem_pingDisk_and_im_lt {L : List (ℕ × Bool)}
    (hne : L ≠ []) (hred : FreeGroup.IsReduced L) {z : ℍ}
    (hz : ∀ l : ℕ × Bool,
      schottkyLetterRadius l < ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖) :
    ∃ h ∈ L.head?,
      schottkyEvalWord L • z ∈ schottkyPingDisk h ∧ (schottkyEvalWord L • z).im < z.im := by
  induction L with
  | nil => exact absurd rfl hne
  | cons l L ih =>
    cases L with
    | nil =>
      refine ⟨l, rfl, ?_⟩
      simpa [schottkyEvalWord_cons, schottkyEvalWord_nil] using
        mem_schottkyPingDisk_and_im_lt l (hz l)
    | cons l' L' =>
      have hne' : l' :: L' ≠ [] := List.cons_ne_nil _ _
      have hred' : FreeGroup.IsReduced (l' :: L') := isReduced_tail hred
      obtain ⟨h, hh, hdisk, him⟩ := ih hne' hred'
      simp only [List.head?_cons, Option.mem_some_iff] at hh
      subst hh
      have hne_inv : l' ≠ schottkyInvLetter l :=
        FreeGroup.ne_inv_of_isReduced_cons_cons hred
      have hz' : schottkyLetterRadius l <
          ‖((schottkyEvalWord (l' :: L') • z : ℍ) : ℂ) -
            (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ := by
        rw [← schottkyLetterRadius_inv l]
        exact schottkyRadius_lt_norm_sub_of_mem_pingDisk hne_inv.symm hdisk
      obtain ⟨hd, him2⟩ := mem_schottkyPingDisk_and_im_lt l hz'
      refine ⟨l, rfl, ?_, lt_trans ?_ him⟩
      · simpa [schottkyEvalWord_cons, mul_smul] using hd
      · simpa [schottkyEvalWord_cons, mul_smul] using him2

/-- Prepending letters `A` to a reduced suffix `B ≠ []` can only decrease imaginary part. -/
theorem im_schottkyEvalWord_append_le (A B : List (ℕ × Bool)) (hB : B ≠ [])
    (hred : FreeGroup.IsReduced (A ++ B)) {z : ℍ}
    (hz : ∀ l : ℕ × Bool,
      schottkyLetterRadius l < ‖(z : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖) :
    (schottkyEvalWord (A ++ B) • z).im ≤ (schottkyEvalWord B • z).im := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hne : A ++ B ≠ [] := List.append_ne_nil_of_right_ne_nil A hB
    have hred' : FreeGroup.IsReduced (A ++ B) := isReduced_tail hred
    have hih := ih hred'
    obtain ⟨h, hh, hdisk, -⟩ := schottkyEvalWord_mem_pingDisk_and_im_lt hne hred' hz
    have hcons_head : ∃ b, (A ++ B) = b :: (A ++ B).tail ∧ b = h := by
      cases heq : A ++ B with
      | nil => exact absurd heq hne
      | cons b bs =>
        simp only [heq, List.head?_cons, Option.mem_some_iff] at hh
        exact ⟨b, rfl, hh⟩
    obtain ⟨b, hAB, rfl⟩ := hcons_head
    have hred_ab : FreeGroup.IsReduced (a :: b :: (A ++ B).tail) := by
      rw [← hAB]
      exact hred
    have hne_inv : b ≠ schottkyInvLetter a := FreeGroup.ne_inv_of_isReduced_cons_cons hred_ab
    have hsep : schottkyLetterRadius a <
        ‖((schottkyEvalWord (A ++ B) • z : ℍ) : ℂ) -
          (schottkyLetterCenter (schottkyInvLetter a) : ℂ)‖ := by
      rw [← schottkyLetterRadius_inv a]
      exact schottkyRadius_lt_norm_sub_of_mem_pingDisk hne_inv.symm hdisk
    have him2 := (mem_schottkyPingDisk_and_im_lt a hsep).2
    have him_step :
        (schottkyEvalWord (a :: (A ++ B)) • z).im < (schottkyEvalWord (A ++ B) • z).im := by
      simpa [schottkyEvalWord_cons, mul_smul] using him2
    exact le_trans him_step.le hih

/-- Every point `w ∈ schottkyPingDisk l` satisfies `2 * R_l < |w.re|`. -/
theorem abs_re_gt_two_mul_radius_of_mem_pingDisk {l : ℕ × Bool} {w : ℍ}
    (hw : w ∈ schottkyPingDisk l) :
    2 * schottkyLetterRadius l < |w.re| := by
  have h3 := three_mul_schottkyRadius_le_abs_center l
  have hre : |(w : ℂ).re - schottkyLetterCenter l| < schottkyLetterRadius l := by
    have h1 : |(w : ℂ).re - schottkyLetterCenter l| ≤
        ‖(w : ℂ) - (schottkyLetterCenter l : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((w : ℂ) - (schottkyLetterCenter l : ℂ))
    exact lt_of_le_of_lt h1 hw
  have htri : |schottkyLetterCenter l| ≤ |schottkyLetterCenter l - w.re| + |w.re| := by
    simpa [sub_add_cancel] using abs_add_le (schottkyLetterCenter l - w.re) w.re
  rw [abs_sub_comm] at htri
  change |w.re - schottkyLetterCenter l| < schottkyLetterRadius l at hre
  linarith

private theorem abs_re_gt_eight_of_mem_pingDisk {l : ℕ × Bool} {w : ℍ}
    (hw : w ∈ schottkyPingDisk l) :
    8 < |w.re| := by
  have h1 := abs_re_gt_two_mul_radius_of_mem_pingDisk hw
  have h2 := schottkyLetterRadius_ge_four l
  linarith

/-- Separation between `UpperHalfPlane.I` and every Schottky isometric circle center. -/
theorem schottkyRadius_lt_norm_I (l : ℕ × Bool) :
    schottkyLetterRadius l <
      ‖(UpperHalfPlane.I : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ := by
  have hI : (UpperHalfPlane.I : ℂ) = (geodesicLine 1 0 : ℂ) := by
    apply Complex.ext <;> simp [geodesicLine_one_apply]
  rw [hI]
  exact schottkyRadius_lt_norm_geodesicLine_one l 0

/-- The homomorphism `schottkyHom : FreeGroup ℕ →* PSL(2, ℝ)` is injective. -/
theorem schottkyHom_injective : Function.Injective schottkyHom := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hx1
  have hne : FreeGroup.toWord x ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx1
  have hred : FreeGroup.IsReduced (FreeGroup.toWord x) := FreeGroup.isReduced_toWord
  obtain ⟨h, -, hdisk, -⟩ :=
    schottkyEvalWord_mem_pingDisk_and_im_lt hne hred schottkyRadius_lt_norm_I
  have heq : schottkyEvalWord (FreeGroup.toWord x) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [← schottkyHom_eq_evalWord, hx, one_smul]
  have hgt := abs_re_gt_eight_of_mem_pingDisk hdisk
  rw [heq] at hgt
  norm_num at hgt

/-- The infinitely generated Schottky subgroup `schottkyGroup ≤ PSL(2, ℝ)`. -/
@[expose] def schottkyGroup : Subgroup PSL(2, ℝ) :=
  schottkyHom.range

/-- Unfolding lemma for `schottkyGroup`. -/
theorem schottkyGroup_def : schottkyGroup = schottkyHom.range :=
  rfl

/-- Every generator `(hMat n : PSL(2, ℝ))` belongs to `schottkyGroup`. -/
theorem hMat_mem_schottkyGroup (n : ℕ) : (hMat n : PSL(2, ℝ)) ∈ schottkyGroup :=
  ⟨FreeGroup.of n, schottkyHom_of n⟩

/-- Every inverse generator `((hMat n)⁻¹ : PSL(2, ℝ))` belongs to `schottkyGroup`. -/
theorem inv_hMat_mem_schottkyGroup (n : ℕ) :
    (((hMat n)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ schottkyGroup := by
  refine ⟨(FreeGroup.of n)⁻¹, ?_⟩
  rw [map_inv, schottkyHom_of, QuotientGroup.mk_inv]

/-- Membership characterization for `schottkyGroup` via `schottkyHom`. -/
theorem mem_schottkyGroup_iff {γ : PSL(2, ℝ)} :
    γ ∈ schottkyGroup ↔ ∃ x : FreeGroup ℕ, schottkyHom x = γ :=
  Iff.rfl

/-- `schottkyGroup` equals the subgroup closure of `{hMat n | n : ℕ}`. -/
theorem schottkyGroup_eq_closure :
    schottkyGroup = Subgroup.closure (Set.range fun n : ℕ ↦ (hMat n : PSL(2, ℝ))) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using FreeGroup.induction_on with
    | one =>
      rw [map_one]
      exact Subgroup.one_mem _
    | of n =>
      rw [schottkyHom_of]
      exact Subgroup.subset_closure ⟨n, rfl⟩
    | inv_of n =>
      rw [map_inv, schottkyHom_of]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨n, rfl⟩)
    | mul x y hx hy =>
      rw [map_mul]
      exact Subgroup.mul_mem _ hx hy
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact hMat_mem_schottkyGroup n

private theorem smul_I_bounds_of_ne_one {γ : PSL(2, ℝ)} (hγ : γ ∈ schottkyGroup) (hne : γ ≠ 1) :
    8 < |(γ • UpperHalfPlane.I).re| ∧ (γ • UpperHalfPlane.I).im < 1 := by
  obtain ⟨x, rfl⟩ := mem_schottkyGroup_iff.mp hγ
  have hx1 : x ≠ 1 := by
    rintro rfl
    exact hne (map_one schottkyHom)
  have hne_w : FreeGroup.toWord x ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx1
  obtain ⟨h, -, hdisk, him⟩ :=
    schottkyEvalWord_mem_pingDisk_and_im_lt hne_w FreeGroup.isReduced_toWord
      schottkyRadius_lt_norm_I
  rw [← schottkyHom_eq_evalWord] at hdisk him
  exact ⟨abs_re_gt_eight_of_mem_pingDisk hdisk, by simpa using him⟩

/-- Every `γ ∈ schottkyGroup` satisfies `(γ • UpperHalfPlane.I).im ≤ 1`. -/
theorem smul_I_im_le_one_schottkyGroup (γ : schottkyGroup) :
    ((γ : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤ 1 := by
  by_cases h1 : (γ : PSL(2, ℝ)) = 1
  · simp [h1]
  · exact (smul_I_bounds_of_ne_one γ.2 h1).2.le

/-- `schottkyGroup` is a discrete subgroup of `PSL(2, ℝ)`. -/
theorem discreteTopology_schottkyGroup : DiscreteTopology schottkyGroup := by
  apply discreteTopology_of_isOpen_singleton_one
  let f : PSL(2, ℝ) → ℝ := fun g ↦ |(g • UpperHalfPlane.I).re|
  have hf_cont : Continuous f := by
    have hsmul : Continuous fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I :=
      continuous_smul.comp (continuous_id.prodMk continuous_const)
    have hre : Continuous fun z : ℍ ↦ z.re :=
      Complex.continuous_re.comp UpperHalfPlane.continuous_coe
    exact continuous_abs.comp (hre.comp hsmul)
  let U : Set PSL(2, ℝ) := f ⁻¹' Set.Iio 1
  have hU_open : IsOpen U := isOpen_Iio.preimage hf_cont
  have hsub_open : IsOpen ((Subtype.val : schottkyGroup → PSL(2, ℝ)) ⁻¹' U) :=
    hU_open.preimage continuous_subtype_val
  have heq : (Subtype.val : schottkyGroup → PSL(2, ℝ)) ⁻¹' U = {1} := by
    ext γ
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff, U, f]
    refine ⟨fun hlt ↦ ?_, fun h1 ↦ by simp [h1]⟩
    by_contra hne
    have hgt := (smul_I_bounds_of_ne_one γ.2 (fun h ↦ hne (Subtype.ext h))).1
    linarith
  rwa [heq] at hsub_open

end Papers.arxiv_2512_13519
