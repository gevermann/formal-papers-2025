module

/- Source paper attribution (adapted work):
Title: Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six
Authors: Altaf Alshuhail
Source: arXiv:2508.16344 (v1), https://arxiv.org/abs/2508.16344
Copyright: Copyright (c) 2025 Altaf Alshuhail
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2508_16344.HzCodeSymplectic

/-!
# Symplectic Duals, Nice Codes, and Self-Orthogonal Constructions over `H₂₃` and `H₃₂`

This module formalizes the first half of Section 4 of Altaf Alshuhail (`arXiv:2508.16344v1`),
characterizing symplectic duals, double duals, symplectic nice codes, symplectic
self-orthogonality, and binary-ternary code assemblies over `H₂₃` and `H₃₂`.

## Main declarations

- **Symplectic dual and double-dual formulas**:
  `Papers.arxiv_2508_16344.h23_symplecticDual_eq`,
  `Papers.arxiv_2508_16344.h23_symplecticDual_assemble`,
  `Papers.arxiv_2508_16344.h23_symplecticDual_symplecticDual_eq`,
  `Papers.arxiv_2508_16344.h23_symplecticDual_symplecticDual_eq_iff`,
  `Papers.arxiv_2508_16344.h32_symplecticDual_eq`,
  `Papers.arxiv_2508_16344.h32_symplecticDual_assemble`,
  `Papers.arxiv_2508_16344.h32_symplecticDual_symplecticDual_eq`, and
  `Papers.arxiv_2508_16344.h32_symplecticDual_symplecticDual_eq_iff`.
- **Size-product identities and symplectic nice codes**:
  `Papers.arxiv_2508_16344.h23_natCard_mul_natCard_symplecticDual`,
  `Papers.arxiv_2508_16344.h32_natCard_mul_natCard_symplecticDual`,
  `Papers.arxiv_2508_16344.h23_isSymplecticNice_iff`, and
  `Papers.arxiv_2508_16344.h32_isSymplecticNice_iff`.
- **Symplectic self-orthogonality and binary-ternary constructions**:
  `Papers.arxiv_2508_16344.h23_isSymplecticSelfOrthogonal_iff`,
  `Papers.arxiv_2508_16344.h32_isSymplecticSelfOrthogonal_iff`,
  `Papers.arxiv_2508_16344.hzCode_isSymplecticSelfOrthogonal_iff`,
  `Papers.arxiv_2508_16344.h23_assemble_isSymplecticSelfOrthogonal`,
  `Papers.arxiv_2508_16344.h23_assemble_isSymplecticQSD`,
  `Papers.arxiv_2508_16344.h23_assemble_isSymplecticSelfOrthogonal_and_qsd`,
  `Papers.arxiv_2508_16344.h32_assemble_isSymplecticSelfOrthogonal`,
  `Papers.arxiv_2508_16344.h32_assemble_isSymplecticQSD`, and
  `Papers.arxiv_2508_16344.h32_assemble_isSymplecticSelfOrthogonal_and_qsd`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`),
  `\label{sec:duality}`:
  - `\label{thmdualH23}` (lines 352–404): `h23_symplecticDual_eq`,
    `h23_symplecticDual_symplecticDual_eq`, `h23_symplecticDual_symplecticDual_eq_iff`.
  - `\label{thmdualH32}` (lines 405–432): `h32_symplecticDual_eq`,
    `h32_symplecticDual_symplecticDual_eq`, `h32_symplecticDual_symplecticDual_eq_iff`.
  - `\label{nice1}`, `\label{nice2}` (lines 462–508): `h23_natCard_mul_natCard_symplecticDual`,
    `h32_natCard_mul_natCard_symplecticDual`, `h23_isSymplecticNice_iff`,
    `h32_isSymplecticNice_iff`.
  - `\label{thmorthH23}` (lines 530–575): `h23_isSymplecticSelfOrthogonal_iff`,
    `h32_isSymplecticSelfOrthogonal_iff`, `hzCode_isSymplecticSelfOrthogonal_iff`.
  - `\label{thmbinaryternary1}`, `\label{thmbinaryternary2}` (lines 605–658):
    `h23_assemble_isSymplecticSelfOrthogonal`, `h23_assemble_isSymplecticQSD`,
    `h23_assemble_isSymplecticSelfOrthogonal_and_qsd`,
    `h32_assemble_isSymplecticSelfOrthogonal`, `h32_assemble_isSymplecticQSD`,
    `h32_assemble_isSymplecticSelfOrthogonal_and_qsd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16344

open Module Submodule

/-! ### Part 1: Symplectic Dual and Double-Dual Formulas -/

section DualFormulas

variable {m : ℕ}

/-- The symplectic dual of an `H₂₃`-code `C` of length `2 * m` dualizes its binary component
`compA C` and extends its ternary component to the full ambient space `⊤`. -/
theorem h23_symplecticDual_eq (C : HzCode .h23 (2 * m)) :
    C.symplecticDual = assemble (symplecticDual (compA C)) ⊤ := by
  ext y
  rw [HzCode.mem_symplecticDual, mem_assemble, mem_symplecticDual]
  simp only [Submodule.mem_top, and_true]
  constructor
  · intro hy u hu
    have hmem : aVec (z := .h23) u ∈ C := mem_compA.mp hu
    have hdot := (symplecticDot_h23_eq_zero_iff (aVec u) y).mp (hy (aVec u) hmem)
    simpa only [fst_aVec] using hdot
  · intro hy x hx
    rw [symplecticDot_h23_eq_zero_iff]
    exact hy (fun i ↦ (x i).fst) (mem_compA_iff_exists.mpr ⟨x, hx, rfl⟩)

/-- Symplectic dual of an assembled `H₂₃`-code `assemble C₁ C₂`. -/
@[simp]
theorem h23_symplecticDual_assemble
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))) :
    (assemble (z := .h23) C₁ C₂).symplecticDual = assemble (symplecticDual C₁) ⊤ := by
  rw [h23_symplecticDual_eq, compA_assemble]

/-- The symplectic double dual of an `H₂₃`-code `C` equals `assemble (compA C) ⊤`. -/
theorem h23_symplecticDual_symplecticDual_eq (C : HzCode .h23 (2 * m)) :
    C.symplecticDual.symplecticDual = assemble (compA C) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [h23_symplecticDual_eq C, h23_symplecticDual_assemble, symplecticDual_symplecticDual]

/-- An `H₂₃`-code `C` of length `2 * m` equals its symplectic double dual if and only if its
ternary component `compB C` is the full space `⊤`. -/
theorem h23_symplecticDual_symplecticDual_eq_iff (C : HzCode .h23 (2 * m)) :
    C.symplecticDual.symplecticDual = C ↔ compB C = ⊤ := by
  nth_rw 2 [← assemble_compA_compB C]
  rw [h23_symplecticDual_symplecticDual_eq, assemble_inj, eq_comm (a := ⊤)]
  simp

/-- The symplectic dual of an `H₃₂`-code `C` of length `2 * m` extends its binary component to `⊤`
and dualizes its ternary component `compB C`. -/
theorem h32_symplecticDual_eq (C : HzCode .h32 (2 * m)) :
    C.symplecticDual = assemble ⊤ (symplecticDual (compB C)) := by
  ext y
  rw [HzCode.mem_symplecticDual, mem_assemble, mem_symplecticDual]
  simp only [Submodule.mem_top, true_and]
  constructor
  · intro hy v hv
    have hmem : bVec (z := .h32) v ∈ C := mem_compB.mp hv
    have hdot := (symplecticDot_h32_eq_zero_iff (bVec v) y).mp (hy (bVec v) hmem)
    simpa only [snd_bVec] using hdot
  · intro hy x hx
    rw [symplecticDot_h32_eq_zero_iff]
    exact hy (fun i ↦ (x i).snd) (mem_compB_iff_exists.mpr ⟨x, hx, rfl⟩)

/-- Symplectic dual of an assembled `H₃₂`-code `assemble C₁ C₂`. -/
@[simp]
theorem h32_symplecticDual_assemble
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))) :
    (assemble (z := .h32) C₁ C₂).symplecticDual = assemble ⊤ (symplecticDual C₂) := by
  rw [h32_symplecticDual_eq, compB_assemble]

/-- The symplectic double dual of an `H₃₂`-code `C` equals `assemble ⊤ (compB C)`. -/
theorem h32_symplecticDual_symplecticDual_eq (C : HzCode .h32 (2 * m)) :
    C.symplecticDual.symplecticDual = assemble ⊤ (compB C) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [h32_symplecticDual_eq C, h32_symplecticDual_assemble, symplecticDual_symplecticDual]

/-- An `H₃₂`-code `C` of length `2 * m` equals its symplectic double dual if and only if its
binary component `compA C` is the full space `⊤`. -/
theorem h32_symplecticDual_symplecticDual_eq_iff (C : HzCode .h32 (2 * m)) :
    C.symplecticDual.symplecticDual = C ↔ compA C = ⊤ := by
  nth_rw 2 [← assemble_compA_compB C]
  rw [h32_symplecticDual_symplecticDual_eq, assemble_inj, eq_comm (a := ⊤)]
  simp

end DualFormulas

/-! ### Part 2: Size-Product Identities and Symplectic Nice Codes -/

section SymplecticNice

variable {m : ℕ}

/-- Cardinality of the full `n`-dimensional linear code over `ZMod p`. -/
lemma natCard_top_linearCode (p n : ℕ) [Fact p.Prime] :
    Nat.card (⊤ : TauCeti.LinearCode (ZMod p) (Fin n)) = p ^ n := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), finrank_top, Module.finrank_fin_fun,
    Nat.card_zmod]

private lemma linearCode_natCard_eq_one_iff_eq_bot {p n : ℕ} [Fact p.Prime]
    (U : TauCeti.LinearCode (ZMod p) (Fin n)) :
    Nat.card U = 1 ↔ U = ⊥ := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    ← Submodule.finrank_eq_zero]
  exact ⟨fun h ↦ (Nat.pow_right_injective hp) (h.trans (pow_zero p).symm),
    fun h ↦ by rw [h, pow_zero]⟩

/-- For any `H₂₃`-code `C` of length `2 * m`, the product of the cardinalities of `C` and its
symplectic dual equals `36 ^ m * Nat.card (compB C)`. -/
theorem h23_natCard_mul_natCard_symplecticDual (C : HzCode .h23 (2 * m)) :
    Nat.card C * Nat.card C.symplecticDual = 36 ^ m * Nat.card (compB C) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hA : Nat.card (compA C) * Nat.card (symplecticDual (compA C)) = 2 ^ (2 * m) := by
    simpa only [Nat.card_zmod] using natCard_mul_natCard_symplecticDual (compA C)
  have htop : Nat.card (⊤ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))) = 3 ^ (2 * m) :=
    natCard_top_linearCode 3 (2 * m)
  have hpow : 2 ^ (2 * m) * 3 ^ (2 * m) = 36 ^ m := by
    rw [← Nat.mul_pow, show 2 * 3 = 6 from rfl, pow_mul, show 6 ^ 2 = 36 from rfl]
  rw [natCard_hzCode_eq, h23_symplecticDual_eq, natCard_assemble, htop]
  calc
    (Nat.card (compA C) * Nat.card (compB C)) *
        (Nat.card (symplecticDual (compA C)) * 3 ^ (2 * m))
      = (Nat.card (compA C) * Nat.card (symplecticDual (compA C))) * 3 ^ (2 * m) *
          Nat.card (compB C) := by ring
    _ = 36 ^ m * Nat.card (compB C) := by rw [hA, hpow]

/-- For any `H₃₂`-code `C` of length `2 * m`, the product of the cardinalities of `C` and its
symplectic dual equals `36 ^ m * Nat.card (compA C)`. -/
theorem h32_natCard_mul_natCard_symplecticDual (C : HzCode .h32 (2 * m)) :
    Nat.card C * Nat.card C.symplecticDual = 36 ^ m * Nat.card (compA C) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hB : Nat.card (compB C) * Nat.card (symplecticDual (compB C)) = 3 ^ (2 * m) := by
    simpa only [Nat.card_zmod] using natCard_mul_natCard_symplecticDual (compB C)
  have htop : Nat.card (⊤ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) = 2 ^ (2 * m) :=
    natCard_top_linearCode 2 (2 * m)
  have hpow : 2 ^ (2 * m) * 3 ^ (2 * m) = 36 ^ m := by
    rw [← Nat.mul_pow, show 2 * 3 = 6 from rfl, pow_mul, show 6 ^ 2 = 36 from rfl]
  rw [natCard_hzCode_eq, h32_symplecticDual_eq, natCard_assemble, htop]
  calc
    (Nat.card (compA C) * Nat.card (compB C)) *
        (2 ^ (2 * m) * Nat.card (symplecticDual (compB C)))
      = 2 ^ (2 * m) * (Nat.card (compB C) * Nat.card (symplecticDual (compB C))) *
          Nat.card (compA C) := by ring
    _ = 36 ^ m * Nat.card (compA C) := by rw [hB, hpow]

/-- An `H₂₃`-code `C` of length `2 * m` is symplectic nice if and only if `compB C = ⊥`. -/
theorem h23_isSymplecticNice_iff (C : HzCode .h23 (2 * m)) :
    C.IsSymplecticNice ↔ compB C = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpos : 0 < 36 ^ m := Nat.pos_of_ne_zero (by positivity)
  rw [HzCode.isSymplecticNice_iff, h23_natCard_mul_natCard_symplecticDual,
    ← linearCode_natCard_eq_one_iff_eq_bot]
  exact ⟨fun h ↦ Nat.mul_left_cancel hpos (h.trans (mul_one (36 ^ m)).symm),
    fun h ↦ by rw [h, mul_one]⟩

/-- An `H₃₂`-code `C` of length `2 * m` is symplectic nice if and only if `compA C = ⊥`. -/
theorem h32_isSymplecticNice_iff (C : HzCode .h32 (2 * m)) :
    C.IsSymplecticNice ↔ compA C = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpos : 0 < 36 ^ m := Nat.pos_of_ne_zero (by positivity)
  rw [HzCode.isSymplecticNice_iff, h32_natCard_mul_natCard_symplecticDual,
    ← linearCode_natCard_eq_one_iff_eq_bot]
  exact ⟨fun h ↦ Nat.mul_left_cancel hpos (h.trans (mul_one (36 ^ m)).symm),
    fun h ↦ by rw [h, mul_one]⟩

end SymplecticNice

/-! ### Part 3: Symplectic Self-Orthogonality and Binary-Ternary Constructions -/

section SelfOrthogonalAndConstructions

variable {m : ℕ}

/-- An `H₂₃`-code `C` of length `2 * m` is symplectic self-orthogonal if and only if its binary
component `compA C` is symplectic self-orthogonal. -/
theorem h23_isSymplecticSelfOrthogonal_iff (C : HzCode .h23 (2 * m)) :
    C.IsSymplecticSelfOrthogonal ↔ IsSymplecticSelfOrthogonal (compA C) := by
  rw [HzCode.isSymplecticSelfOrthogonal_def, isSymplecticSelfOrthogonal_def, h23_symplecticDual_eq]
  nth_rw 1 [← assemble_compA_compB C]
  rw [assemble_le_assemble_iff]
  simp [le_top]

/-- An `H₃₂`-code `C` of length `2 * m` is symplectic self-orthogonal if and only if its ternary
component `compB C` is symplectic self-orthogonal. -/
theorem h32_isSymplecticSelfOrthogonal_iff (C : HzCode .h32 (2 * m)) :
    C.IsSymplecticSelfOrthogonal ↔ IsSymplecticSelfOrthogonal (compB C) := by
  rw [HzCode.isSymplecticSelfOrthogonal_def, isSymplecticSelfOrthogonal_def, h32_symplecticDual_eq]
  nth_rw 1 [← assemble_compA_compB C]
  rw [assemble_le_assemble_iff]
  simp [le_top]

/-- Unified characterization of symplectic self-orthogonality for any `H_z`-code `C` of length
`2 * m`: binary self-orthogonality of `compA C` when `z = .h23` and ternary self-orthogonality of
`compB C` when `z = .h32`. -/
theorem hzCode_isSymplecticSelfOrthogonal_iff {z : OrderSixKind} (C : HzCode z (2 * m)) :
    C.IsSymplecticSelfOrthogonal ↔
      match z with
      | .h23 => IsSymplecticSelfOrthogonal (compA C)
      | .h32 => IsSymplecticSelfOrthogonal (compB C) := by
  cases z
  · exact h23_isSymplecticSelfOrthogonal_iff C
  · exact h32_isSymplecticSelfOrthogonal_iff C

/-- Assembling a binary symplectic self-orthogonal code `C₁` with any ternary linear code `C₂` of
length `2 * m` produces a symplectic self-orthogonal `H₂₃`-code. -/
theorem h23_assemble_isSymplecticSelfOrthogonal
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))}
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)))
    (hSO : IsSymplecticSelfOrthogonal C₁) :
    (assemble (z := .h23) C₁ C₂).IsSymplecticSelfOrthogonal := by
  rwa [h23_isSymplecticSelfOrthogonal_iff, compA_assemble]

/-- If `C₁` is binary symplectic self-orthogonal and `Nat.card C₁ * Nat.card C₂ = 6 ^ m`, then
`assemble (z := .h23) C₁ C₂` is symplectic-QSD. -/
theorem h23_assemble_isSymplecticQSD
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))}
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))}
    (hSO : IsSymplecticSelfOrthogonal C₁)
    (hcard : Nat.card C₁ * Nat.card C₂ = 6 ^ m) :
    (assemble (z := .h23) C₁ C₂).IsSymplecticQSD := by
  rw [HzCode.isSymplecticQSD_iff, natCard_assemble]
  exact ⟨h23_assemble_isSymplecticSelfOrthogonal C₂ hSO, hcard⟩

/-- Complete binary-ternary assembly theorem for `H₂₃`: if `C₁` is binary symplectic
self-orthogonal, then `assemble C₁ C₂` is a symplectic self-orthogonal `H₂₃`-code with components
`C₁` and `C₂`, and is symplectic-QSD whenever `Nat.card C₁ * Nat.card C₂ = 6 ^ m`. -/
theorem h23_assemble_isSymplecticSelfOrthogonal_and_qsd
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)))
    (hSO : IsSymplecticSelfOrthogonal C₁) :
    (assemble (z := .h23) C₁ C₂).IsSymplecticSelfOrthogonal ∧
      compA (assemble (z := .h23) C₁ C₂) = C₁ ∧
      compB (assemble (z := .h23) C₁ C₂) = C₂ ∧
      (Nat.card C₁ * Nat.card C₂ = 6 ^ m → (assemble (z := .h23) C₁ C₂).IsSymplecticQSD) :=
  ⟨h23_assemble_isSymplecticSelfOrthogonal C₂ hSO, compA_assemble C₁ C₂, compB_assemble C₁ C₂,
    h23_assemble_isSymplecticQSD hSO⟩

/-- Assembling any binary linear code `C₁` with a ternary symplectic self-orthogonal code `C₂` of
length `2 * m` produces a symplectic self-orthogonal `H₃₂`-code. -/
theorem h32_assemble_isSymplecticSelfOrthogonal
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))}
    (hSO : IsSymplecticSelfOrthogonal C₂) :
    (assemble (z := .h32) C₁ C₂).IsSymplecticSelfOrthogonal := by
  rwa [h32_isSymplecticSelfOrthogonal_iff, compB_assemble]

/-- If `C₂` is ternary symplectic self-orthogonal and `Nat.card C₁ * Nat.card C₂ = 6 ^ m`, then
`assemble (z := .h32) C₁ C₂` is symplectic-QSD. -/
theorem h32_assemble_isSymplecticQSD
    {C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))}
    {C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))}
    (hSO : IsSymplecticSelfOrthogonal C₂)
    (hcard : Nat.card C₁ * Nat.card C₂ = 6 ^ m) :
    (assemble (z := .h32) C₁ C₂).IsSymplecticQSD := by
  rw [HzCode.isSymplecticQSD_iff, natCard_assemble]
  exact ⟨h32_assemble_isSymplecticSelfOrthogonal C₁ hSO, hcard⟩

/-- Complete binary-ternary assembly theorem for `H₃₂`: if `C₂` is ternary symplectic
self-orthogonal, then `assemble C₁ C₂` is a symplectic self-orthogonal `H₃₂`-code with components
`C₁` and `C₂`, and is symplectic-QSD whenever `Nat.card C₁ * Nat.card C₂ = 6 ^ m`. -/
theorem h32_assemble_isSymplecticSelfOrthogonal_and_qsd
    (C₁ : TauCeti.LinearCode (ZMod 2) (Fin (2 * m)))
    (C₂ : TauCeti.LinearCode (ZMod 3) (Fin (2 * m)))
    (hSO : IsSymplecticSelfOrthogonal C₂) :
    (assemble (z := .h32) C₁ C₂).IsSymplecticSelfOrthogonal ∧
      compA (assemble (z := .h32) C₁ C₂) = C₁ ∧
      compB (assemble (z := .h32) C₁ C₂) = C₂ ∧
      (Nat.card C₁ * Nat.card C₂ = 6 ^ m → (assemble (z := .h32) C₁ C₂).IsSymplecticQSD) :=
  ⟨h32_assemble_isSymplecticSelfOrthogonal C₁ hSO, compA_assemble C₁ C₂, compB_assemble C₁ C₂,
    h32_assemble_isSymplecticQSD hSO⟩

end SelfOrthogonalAndConstructions

end Papers.arxiv_2508_16344
