module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.PostProcessing

/-!
# Proposed $P = 6500$ Code Parameters, Example 5 Matrices, and Blue-Cycle Erratum

Concrete code parameters and Example 5 matrix verification for `arXiv:2506.15636`:
1. Proposed $P = 6500$ CSS code parameters `[[312000, \ge 104000]]` (`main.tex:2310–2346`).
2. Full $16 \times 48$ matrices $(H_\Gamma, H_\Delta)$ of Example 5 (`main.tex:876–969`), exact
   match to `example5BlueRowVec`, `example5BlueSubmatrix`, and `example5RedSubmatrix`, and
   **Erratum 9** (`main.tex:1450–1460`, `blue_row.tex`, `blue_matrix.tex`).
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

private lemma gf256_charP : CharP (AdjoinRoot gf256PrimitivePoly) 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) (AdjoinRoot gf256PrimitivePoly)) 2).1
    (ZMod.charP 2)

private lemma gf256_gen_pow_mod {a b : ℕ} (h : a % 255 = b % 255) :
    gf256.gen ^ a = gf256.gen ^ b := by
  have hp (n : ℕ) : gf256.gen ^ n = gf256.gen ^ (n % 255) := by
    conv_lhs =>
      rw [← Nat.div_add_mod n 255, pow_add, pow_mul, gf256_gen_pow_255, one_pow, one_mul]
  rw [hp a, hp b, h]

private lemma gf256_pow_add_zero {a b : ℕ} (h : a % 255 = b % 255) :
    gf256.gen ^ a + gf256.gen ^ b = 0 := by
  have := gf256_charP
  rw [gf256_gen_pow_mod h, CharTwo.add_self_eq_zero]

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by omega
private lemma z3_ne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide

/-! ### 1. Proposed $P = 6500$ CSS Parameters (`main.tex:2310–2346`) -/

section ProposedCode6500
/-- Unit-edge assignment lifts binary protograph orthogonality to `H_Γ * H_Δᵀ = 0` over any
characteristic-`2` ring `F`. -/
theorem matrixOfUnitsEdgeVec_one_mul_transpose_eq_zero {m P : ℕ} [NeZero m] [NeZero P]
    {F : Type*} [Ring F] [CharP F 2] (f g : ZMod m → Equiv.Perm (ZMod P))
    (horth : IsOrthogonalProtographPair 2 f g) :
    matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) (fun _ ↦ (1 : Fˣ)) *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) (fun _ ↦ (1 : Fˣ)))ᵀ = 0 := by
  let φ : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hmap (Pa : Fin 2 → ZMod m ⊕ ZMod m → Equiv.Perm (ZMod P)) :
      matrixOfUnitsEdgeVec Pa (fun _ ↦ (1 : Fˣ)) = (expandPermArray Pa).map φ := by
    ext p q
    simp only [matrixOfUnitsEdgeVec_apply, Units.val_one, Matrix.map_apply, expandPermArray_apply]
    split_ifs <;> simp [φ]
  rw [hmap, hmap, ← Matrix.transpose_map, ← Matrix.map_mul,
    expandPermArray_protographPermArrayX_mul_transpose_Z 2 f g horth,
    Matrix.map_zero φ (map_zero φ)]

/-- Proposed $P = 6500$, $\mathbb{F}_{256}$ CSS parameters for any orthogonal pair `(γ, δ)`:
physical qubit count `312000`, rank bounds `≤ 104000`, code-space dimension `≥ 2 ^ 104000`,
Requirement 1, and distinct UTCBC check rows for `k = 1`. -/
theorem proposedCode6500_css_params_of_orthogonal
    (γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) → (AdjoinRoot gf256PrimitivePoly)ˣ)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 tableII6500F tableII6500G) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 tableII6500F tableII6500G) δ)ᵀ = 0) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 tableII6500F tableII6500G) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 tableII6500F tableII6500G) δ
    let hcard : Fintype.card ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) * gf256.dim = 312000 := by
      simp [ZMod.card, gf256_dim]
    let e : ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) × Fin gf256.dim ≃ Fin 312000 :=
      (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) gf256.dim).trans (finCongr hcard)
    let H_X := (expandCompanionX gf256 H_Γ).submatrix id e.symm
    let H_Z := (expandCompanionZ gf256 H_Δ).submatrix id e.symm
    H_X * H_Zᵀ = 0 ∧ H_X.rank ≤ 104000 ∧ H_Z.rank ≤ 104000 ∧
      104000 ≤ 312000 - H_X.rank - H_Z.rank ∧
      2 ^ 104000 ≤ Module.finrank ℂ (cssCodeSpace H_X H_Z) ∧
      IsOrthogonalProtographPair 2 tableII6500F tableII6500G ∧
      HasDistinctUTCBCRows tableII6500F tableII6500G 1 := by
  intro H_Γ H_Δ hcard e H_X H_Z
  have horth0 : expandCompanionX gf256 H_Γ * (expandCompanionZ gf256 H_Δ)ᵀ = 0 :=
    (expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff gf256 H_Γ H_Δ).mpr hH
  have horth : H_X * H_Zᵀ = 0 := by
    change (expandCompanionX gf256 H_Γ).submatrix id e.symm *
      ((expandCompanionZ gf256 H_Δ).submatrix id e.symm)ᵀ = 0
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, horth0]
    ext; rfl
  have hrcard : Fintype.card ((Fin 2 × ZMod 6500) × Fin gf256.dim) = 104000 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Fintype.card_fin, gf256_dim]
  have hrX : H_X.rank ≤ 104000 := hrcard ▸ Matrix.rank_le_card_height H_X
  have hrZ : H_Z.rank ≤ 104000 := hrcard ▸ Matrix.rank_le_card_height H_Z
  have hk : 104000 ≤ 312000 - H_X.rank - H_Z.rank := by omega
  have hfin : 2 ^ 104000 ≤ Module.finrank ℂ (cssCodeSpace H_X H_Z) := by
    rw [finrank_cssCodeSpace horth]
    gcongr
  exact ⟨horth, hrX, hrZ, hk, hfin, isOrthogonalProtographPair_tableII6500,
    hasDistinctUTCBCRows_tableII6500_one⟩

/-- Concrete instantiation of the proposed `P = 6500`, `[[312000, ≥ 104000]]` CSS code parameters
via all-`1` edge labels. -/
theorem proposedCode6500_css_params :
    let γ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) → (AdjoinRoot gf256PrimitivePoly)ˣ :=
      fun _ ↦ 1
    let δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) → (AdjoinRoot gf256PrimitivePoly)ˣ :=
      fun _ ↦ 1
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 tableII6500F tableII6500G) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 tableII6500F tableII6500G) δ
    let hcard : Fintype.card ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) * gf256.dim = 312000 := by
      simp [ZMod.card, gf256_dim]
    let e : ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) × Fin gf256.dim ≃ Fin 312000 :=
      (blockQubitEquiv ((ZMod 3 ⊕ ZMod 3) × ZMod 6500) gf256.dim).trans (finCongr hcard)
    let H_X := (expandCompanionX gf256 H_Γ).submatrix id e.symm
    let H_Z := (expandCompanionZ gf256 H_Δ).submatrix id e.symm
    H_X * H_Zᵀ = 0 ∧ H_X.rank ≤ 104000 ∧ H_Z.rank ≤ 104000 ∧
      104000 ≤ 312000 - H_X.rank - H_Z.rank ∧
      2 ^ 104000 ≤ Module.finrank ℂ (cssCodeSpace H_X H_Z) := by
  have := gf256_charP
  have h := proposedCode6500_css_params_of_orthogonal (fun _ ↦ 1) (fun _ ↦ 1)
    (matrixOfUnitsEdgeVec_one_mul_transpose_eq_zero tableII6500F tableII6500G
      isOrthogonalProtographPair_tableII6500)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
end ProposedCode6500

/-! ### 2. Example 5 Full $16 \times 48$ Matrices and Erratum 9 (`main.tex:876–937, 1450–1460`) -/

section Example5Matrices
/-- Maps `ZMod 3 ⊕ ZMod 3` block-column index to `Fin 6`. -/
def col3ToFin6 : ZMod 3 ⊕ ZMod 3 → Fin 6
  | Sum.inl i => ⟨i.val, Nat.lt_trans i.val_lt (by decide)⟩
  | Sum.inr i => ⟨3 + i.val, Nat.add_lt_add_left i.val_lt 3⟩

/-- Inverse block-column map from `Fin 6` to `ZMod 3 ⊕ ZMod 3`. -/
def fin6ToCol3 : Fin 6 → ZMod 3 ⊕ ZMod 3
  | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2
  | 3 => Sum.inr 0 | 4 => Sum.inr 1 | _ => Sum.inr 2

/-- Explicit $2 \times 8 \times 6$ exponent table for $H_\Gamma$ in Example 5
(`main.tex:876–897`). -/
def example5GammaBlkTbl (b : Fin 2) (r : Fin 8) : Fin 6 → ℕ :=
  match b, r with
  | 0, 0 => fun | 0 => 0x3F | 1 => 0x4F | 2 => 0x40 | 3 => 0x89 | 4 => 0x0A | _ => 0xF1
  | 0, 1 => fun | 0 => 0xD9 | 1 => 0x68 | 2 => 0x0D | 3 => 0xBC | 4 => 0x4B | _ => 0x18
  | 0, 2 => fun | 0 => 0xA9 | 1 => 0x4C | 2 => 0x63 | 3 => 0x81 | 4 => 0x78 | _ => 0x5C
  | 0, 3 => fun | 0 => 0x79 | 1 => 0x0B | 2 => 0xE1 | 3 => 0x89 | 4 => 0x98 | _ => 0x77
  | 0, 4 => fun | 0 => 0xB9 | 1 => 0xFE | 2 => 0x5F | 3 => 0x86 | 4 => 0xAA | _ => 0x0B
  | 0, 5 => fun | 0 => 0x01 | 1 => 0xF6 | 2 => 0x30 | 3 => 0x41 | 4 => 0x4B | _ => 0xC7
  | 0, 6 => fun | 0 => 0xA9 | 1 => 0xD1 | 2 => 0x3F | 3 => 0xC7 | 4 => 0x5A | _ => 0xEA
  | 0, 7 => fun | 0 => 0xC8 | 1 => 0xC8 | 2 => 0xAA | 3 => 0xEE | 4 => 0xA7 | _ => 0x5F
  | 1, 0 => fun | 0 => 0xBD | 1 => 0x68 | 2 => 0x3B | 3 => 0xE7 | 4 => 0x37 | _ => 0xB1
  | 1, 1 => fun | 0 => 0x61 | 1 => 0x88 | 2 => 0x02 | 3 => 0x44 | 4 => 0x80 | _ => 0xD7
  | 1, 2 => fun | 0 => 0xCA | 1 => 0x5D | 2 => 0x6F | 3 => 0xF3 | 4 => 0xC7 | _ => 0x43
  | 1, 3 => fun | 0 => 0x8C | 1 => 0x4E | 2 => 0xD3 | 3 => 0x16 | 4 => 0xCD | _ => 0x6D
  | 1, 4 => fun | 0 => 0x97 | 1 => 0xBE | 2 => 0xA4 | 3 => 0x2D | 4 => 0x85 | _ => 0xB7
  | 1, 5 => fun | 0 => 0x0E | 1 => 0xA7 | 2 => 0xAC | 3 => 0x92 | 4 => 0x0C | _ => 0x58
  | 1, 6 => fun | 0 => 0xD7 | 1 => 0xF3 | 2 => 0x7C | 3 => 0x89 | 4 => 0x08 | _ => 0xD4
  | 1, 7 => fun | 0 => 0xC3 | 1 => 0x75 | 2 => 0x30 | 3 => 0x4D | 4 => 0x87 | _ => 0x5C

/-- Explicit $2 \times 8 \times 6$ exponent table for $H_\Delta$ in Example 5
(`main.tex:915–936`). -/
def example5DeltaBlkTbl (b : Fin 2) (r : Fin 8) : Fin 6 → ℕ :=
  match b, r with
  | 0, 0 => fun | 0 => 0xED | 1 => 0xAC | 2 => 0xA6 | 3 => 0x16 | 4 => 0xEF | _ => 0x93
  | 0, 1 => fun | 0 => 0xC4 | 1 => 0x7C | 2 => 0x91 | 3 => 0xB4 | 4 => 0xC7 | _ => 0xE5
  | 0, 2 => fun | 0 => 0xD6 | 1 => 0x78 | 2 => 0x2E | 3 => 0x0A | 4 => 0x13 | _ => 0xD5
  | 0, 3 => fun | 0 => 0xB1 | 1 => 0x5C | 2 => 0xD8 | 3 => 0x71 | 4 => 0xC3 | _ => 0xAC
  | 0, 4 => fun | 0 => 0x34 | 1 => 0xAB | 2 => 0x12 | 3 => 0x16 | 4 => 0x15 | _ => 0x9B
  | 0, 5 => fun | 0 => 0x3E | 1 => 0xEF | 2 => 0x59 | 3 => 0x18 | 4 => 0x0E | _ => 0x83
  | 0, 6 => fun | 0 => 0xD0 | 1 => 0x06 | 2 => 0xCD | 3 => 0x86 | 4 => 0x8F | _ => 0xF9
  | 0, 7 => fun | 0 => 0x7F | 1 => 0x58 | 2 => 0x21 | 3 => 0x9C | 4 => 0x06 | _ => 0x87
  | 1, 0 => fun | 0 => 0x3D | 1 => 0xDC | 2 => 0xF3 | 3 => 0xE6 | 4 => 0x72 | _ => 0x5C
  | 1, 1 => fun | 0 => 0x0F | 1 => 0x1D | 2 => 0x14 | 3 => 0xF6 | 4 => 0x9D | _ => 0x1B
  | 1, 2 => fun | 0 => 0x58 | 1 => 0x50 | 2 => 0xC2 | 3 => 0x16 | 4 => 0x89 | _ => 0x0E
  | 1, 3 => fun | 0 => 0x14 | 1 => 0x59 | 2 => 0x47 | 3 => 0x05 | 4 => 0xF4 | _ => 0x9B
  | 1, 4 => fun | 0 => 0x5A | 1 => 0x7D | 2 => 0xCC | 3 => 0x48 | 4 => 0x69 | _ => 0xC1
  | 1, 5 => fun | 0 => 0xC0 | 1 => 0x88 | 2 => 0x4C | 3 => 0x0A | 4 => 0x76 | _ => 0xA0
  | 1, 6 => fun | 0 => 0x21 | 1 => 0x3F | 2 => 0x40 | 3 => 0xB7 | 4 => 0x70 | _ => 0xAA
  | 1, 7 => fun | 0 => 0x6F | 1 => 0x88 | 2 => 0x24 | 3 => 0x3E | 4 => 0x90 | _ => 0x72

/-- Exponent lookup for the $16 \times 48$ matrix $H_\Gamma$ of Example 5 (`main.tex:876–897`). -/
def example5GammaBlkExp (b : Fin 2) (r : ZMod 8) (c : ZMod 3 ⊕ ZMod 3) : ℕ :=
  example5GammaBlkTbl b ⟨r.val, r.val_lt⟩ (col3ToFin6 c)
theorem example5GammaBlkExp_def (b : Fin 2) (r : ZMod 8) (c : ZMod 3 ⊕ ZMod 3) :
    example5GammaBlkExp b r c = example5GammaBlkTbl b ⟨r.val, r.val_lt⟩ (col3ToFin6 c) := by rfl
@[simp, grind =] theorem example5GammaBlkExp_apply (b : Fin 2) (r : ZMod 8)
    (c : ZMod 3 ⊕ ZMod 3) :
    example5GammaBlkExp b r c = example5GammaBlkTbl b ⟨r.val, r.val_lt⟩ (col3ToFin6 c) := by rfl

/-- Exponent lookup for the $16 \times 48$ matrix $H_\Delta$ of Example 5 (`main.tex:915–936`). -/
def example5DeltaBlkExp (b : Fin 2) (r : ZMod 8) (c : ZMod 3 ⊕ ZMod 3) : ℕ :=
  example5DeltaBlkTbl b ⟨r.val, r.val_lt⟩ (col3ToFin6 c)
theorem example5DeltaBlkExp_def (b : Fin 2) (r : ZMod 8) (c : ZMod 3 ⊕ ZMod 3) :
    example5DeltaBlkExp b r c = example5DeltaBlkTbl b ⟨r.val, r.val_lt⟩ (col3ToFin6 c) := by rfl
@[simp, grind =] theorem example5DeltaBlkExp_apply (b : Fin 2) (r : ZMod 8)
    (c : ZMod 3 ⊕ ZMod 3) :
    example5DeltaBlkExp b r c = example5DeltaBlkTbl b ⟨r.val, r.val_lt⟩ (col3ToFin6 c) := by rfl

/-- Edge-unit vector `γ` of Example 5 $H_\Gamma$ (`main.tex:876–897`). -/
noncomputable def example5GammaUnit :
    Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 8) → (AdjoinRoot gf256PrimitivePoly)ˣ :=
  fun p ↦ gf256GenUnit ^ example5GammaBlkExp p.1
    (protographPermArrayX 2 example3F example3G p.1 p.2.1 p.2.2) p.2.1
theorem example5GammaUnit_def : example5GammaUnit = fun p ↦ gf256GenUnit ^ example5GammaBlkExp p.1
    (protographPermArrayX 2 example3F example3G p.1 p.2.1 p.2.2) p.2.1 := by rfl
@[simp, grind =] theorem example5GammaUnit_apply
    (p : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 8)) :
    example5GammaUnit p = gf256GenUnit ^ example5GammaBlkExp p.1
      (protographPermArrayX 2 example3F example3G p.1 p.2.1 p.2.2) p.2.1 := by rfl

/-- Edge-unit vector `δ` of Example 5 $H_\Delta$ (`main.tex:915–936`). -/
noncomputable def example5DeltaUnit :
    Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 8) → (AdjoinRoot gf256PrimitivePoly)ˣ :=
  fun p ↦ gf256GenUnit ^ example5DeltaBlkExp p.1
    (protographPermArrayZ 2 example3F example3G p.1 p.2.1 p.2.2) p.2.1
theorem example5DeltaUnit_def : example5DeltaUnit = fun p ↦ gf256GenUnit ^ example5DeltaBlkExp p.1
    (protographPermArrayZ 2 example3F example3G p.1 p.2.1 p.2.2) p.2.1 := by rfl
@[simp, grind =] theorem example5DeltaUnit_apply
    (p : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod 8)) :
    example5DeltaUnit p = gf256GenUnit ^ example5DeltaBlkExp p.1
      (protographPermArrayZ 2 example3F example3G p.1 p.2.1 p.2.2) p.2.1 := by rfl

/-- Full $16 \times 48$ parity-check matrix $H_\Gamma$ over $\mathbb{F}_{256}$ of Example 5. -/
noncomputable def example5Gamma :
    Matrix (Fin 2 × ZMod 8) ((ZMod 3 ⊕ ZMod 3) × ZMod 8) (AdjoinRoot gf256PrimitivePoly) :=
  matrixOfUnitsEdgeVec (protographPermArrayX 2 example3F example3G) example5GammaUnit
theorem example5Gamma_def : example5Gamma =
    matrixOfUnitsEdgeVec (protographPermArrayX 2 example3F example3G) example5GammaUnit := by rfl
@[simp, grind =] theorem example5Gamma_apply (p : Fin 2 × ZMod 8)
    (q : (ZMod 3 ⊕ ZMod 3) × ZMod 8) : example5Gamma p q =
      if protographPermArrayX 2 example3F example3G p.1 q.1 q.2 = p.2 then
        gf256.gen ^ example5GammaBlkExp p.1 p.2 q.1 else 0 := by
  rw [example5Gamma_def, matrixOfUnitsEdgeVec_apply]
  split_ifs with h
  · rw [example5GammaUnit_apply, h]; simp
  · rfl

/-- Full $16 \times 48$ parity-check matrix $H_\Delta$ over $\mathbb{F}_{256}$ of Example 5. -/
noncomputable def example5Delta :
    Matrix (Fin 2 × ZMod 8) ((ZMod 3 ⊕ ZMod 3) × ZMod 8) (AdjoinRoot gf256PrimitivePoly) :=
  matrixOfUnitsEdgeVec (protographPermArrayZ 2 example3F example3G) example5DeltaUnit
theorem example5Delta_def : example5Delta =
    matrixOfUnitsEdgeVec (protographPermArrayZ 2 example3F example3G) example5DeltaUnit := by rfl
@[simp, grind =] theorem example5Delta_apply (p : Fin 2 × ZMod 8)
    (q : (ZMod 3 ⊕ ZMod 3) × ZMod 8) : example5Delta p q =
      if protographPermArrayZ 2 example3F example3G p.1 q.1 q.2 = p.2 then
        gf256.gen ^ example5DeltaBlkExp p.1 p.2 q.1 else 0 := by
  rw [example5Delta_def, matrixOfUnitsEdgeVec_apply]
  split_ifs with h
  · rw [example5DeltaUnit_apply, h]; simp
  · rfl

private lemma sum_fin6_comp_col (f : ZMod 3 ⊕ ZMod 3 → AdjoinRoot gf256PrimitivePoly) :
    (∑ c : ZMod 3 ⊕ ZMod 3, f c) = ∑ k : Fin 6, f (fin6ToCol3 k) := by
  let e : Fin 6 ≃ ZMod 3 ⊕ ZMod 3 := ⟨fin6ToCol3, col3ToFin6, by decide, by decide⟩
  exact (Equiv.sum_comp e f).symm

private def ex3F (k : ZMod 3) (x : ZMod 8) : ZMod 8 :=
  if k = 0 then 5 * x + 7 else if k = 1 then 5 * x + 3 else x + 6
private def ex3Fi (k : ZMod 3) (x : ZMod 8) : ZMod 8 :=
  if k = 0 then 5 * x + 5 else if k = 1 then 5 * x + 1 else x + 2
private def ex3G (k : ZMod 3) (x : ZMod 8) : ZMod 8 :=
  if k = 1 then 5 * x + 5 else 5 * x + 7
private def ex3Gi (k : ZMod 3) (x : ZMod 8) : ZMod 8 :=
  if k = 1 then 5 * x + 7 else 5 * x + 5

private lemma ex3F_eq (k : ZMod 3) (x : ZMod 8) : example3F k x = ex3F k x :=
  example3F_apply k x
private lemma ex3Fi_eq (k : ZMod 3) (x : ZMod 8) : (example3F k)⁻¹ x = ex3Fi k x :=
  example3F_inv_apply k x
private lemma ex3G_eq (k : ZMod 3) (x : ZMod 8) : example3G k x = ex3G k x :=
  example3G_apply k x
private lemma ex3Gi_eq (k : ZMod 3) (x : ZMod 8) : (example3G k)⁻¹ x = ex3Gi k x :=
  example3G_inv_apply k x

private def ex5PX (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 8) : ZMod 8 :=
  match c with
  | Sum.inl i => ex3F (i - (b.val : ZMod 3)) x
  | Sum.inr i => ex3G (i - (b.val : ZMod 3)) x
private def ex5PXi (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 8) : ZMod 8 :=
  match c with
  | Sum.inl i => ex3Fi (i - (b.val : ZMod 3)) x
  | Sum.inr i => ex3Gi (i - (b.val : ZMod 3)) x
private def ex5PZ (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 8) : ZMod 8 :=
  match c with
  | Sum.inl i => ex3Gi ((b.val : ZMod 3) - i) x
  | Sum.inr i => ex3Fi ((b.val : ZMod 3) - i) x

private lemma ex5PX_eq (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 8) :
    protographPermArrayX 2 example3F example3G b c x = ex5PX b c x := by
  cases c <;> simp only [protographPermArrayX_inl, protographPermArrayX_inr,
    ex3F_eq, ex3G_eq, ex5PX]
private lemma ex5PXi_eq (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 8) :
    (protographPermArrayX 2 example3F example3G b c)⁻¹ x = ex5PXi b c x := by
  cases c <;> simp only [protographPermArrayX_inl, protographPermArrayX_inr,
    ex3Fi_eq, ex3Gi_eq, ex5PXi]
private lemma ex5PZ_eq (b : Fin 2) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 8) :
    protographPermArrayZ 2 example3F example3G b c x = ex5PZ b c x := by
  cases c <;> simp only [protographPermArrayZ_inl, protographPermArrayZ_inr,
    ex3Fi_eq, ex3Gi_eq, ex5PZ, neg_sub]

private lemma z3_ne' :
    (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 ∧
    (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide

private lemma example3_comm : ∀ i j : ZMod 3, Commute (example3F i) (example3G j) := by
  intro i j; ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, example3F_apply, example3G_apply, mul_ite]
  revert i j x; decide

private def ex5HitList (b₁ : Fin 2) (r₁ : ZMod 8) (b₂ : Fin 2) (r₂ : ZMod 8) : List ℕ :=
  (List.finRange 6).filterMap fun k ↦
    let c := fin6ToCol3 k
    let x := ex5PXi b₁ c r₁
    if ex5PZ b₂ c x = r₂ then
      some ((example5GammaBlkExp b₁ r₁ c + example5DeltaBlkExp b₂ r₂ c) % 255)
    else none

private def ex5PairMatch : List ℕ → Bool
  | [] => true
  | [a, b] => a == b
  | _ => false

private lemma ex5PairMatch_00 (r₁ r₂ : ZMod 8) :
    ex5PairMatch (ex5HitList 0 r₁ 0 r₂) = true := by revert r₁ r₂; decide
private lemma ex5PairMatch_01 (r₁ r₂ : ZMod 8) :
    ex5PairMatch (ex5HitList 0 r₁ 1 r₂) = true := by revert r₁ r₂; decide
private lemma ex5PairMatch_10 (r₁ r₂ : ZMod 8) :
    ex5PairMatch (ex5HitList 1 r₁ 0 r₂) = true := by revert r₁ r₂; decide
private lemma ex5PairMatch_11 (r₁ r₂ : ZMod 8) :
    ex5PairMatch (ex5HitList 1 r₁ 1 r₂) = true := by revert r₁ r₂; decide

private lemma ex5PairMatch_all (b₁ : Fin 2) (r₁ : ZMod 8) (b₂ : Fin 2) (r₂ : ZMod 8) :
    ex5PairMatch (ex5HitList b₁ r₁ b₂ r₂) = true := by
  rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
  · exact ex5PairMatch_00 r₁ r₂
  · exact ex5PairMatch_01 r₁ r₂
  · exact ex5PairMatch_10 r₁ r₂
  · exact ex5PairMatch_11 r₁ r₂

private lemma sum_filterMap_ite_list {α R : Type*} [AddCommMonoid R] (p : α → Prop)
    [DecidablePred p] (v : α → ℕ) (g : ℕ → R) : ∀ l : List α,
    (l.map fun a ↦ if p a then g (v a) else 0).sum =
      ((l.filterMap fun a ↦ if p a then some (v a) else none).map g).sum
  | [] => by simp
  | a :: t => by
    by_cases hp : p a <;> simp [hp, sum_filterMap_ite_list p v g t]

/-- Full orthogonality $H_\Gamma H_\Delta^\top = 0$ of the Example 5 $16 \times 48$ matrices over
$\mathbb{F}_{256}$ (`\label{035757_2Jun25}`, `main.tex:876–969`). -/
theorem example5_orthogonality : example5Gamma * example5Deltaᵀ = 0 := by
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type, sum_fin6_comp_col]
  have hcol : ∀ k : Fin 6,
      (∑ x : ZMod 8, example5Gamma (b₁, r₁) (fin6ToCol3 k, x) *
        example5Deltaᵀ (fin6ToCol3 k, x) (b₂, r₂)) =
        if ex5PZ b₂ (fin6ToCol3 k) (ex5PXi b₁ (fin6ToCol3 k) r₁) = r₂ then
          gf256.gen ^ ((example5GammaBlkExp b₁ r₁ (fin6ToCol3 k) +
            example5DeltaBlkExp b₂ r₂ (fin6ToCol3 k)) % 255)
        else 0 := fun k ↦ by
    set x₀ := (protographPermArrayX 2 example3F example3G b₁ (fin6ToCol3 k))⁻¹ r₁
    have hx₀_def : x₀ = ex5PXi b₁ (fin6ToCol3 k) r₁ := ex5PXi_eq b₁ (fin6ToCol3 k) r₁
    rw [Finset.sum_eq_single x₀]
    · rw [Matrix.transpose_apply, example5Gamma_apply, example5Delta_apply]
      have hx₀ : protographPermArrayX 2 example3F example3G b₁ (fin6ToCol3 k) x₀ = r₁ := by
        simp [x₀]
      rw [ite_eq_left hx₀, ex5PZ_eq, hx₀_def]
      split_ifs with h2
      · rw [← pow_add, gf256_gen_pow_mod (Nat.mod_mod _ _).symm]
      · simp
    · intro x _ hx
      rw [example5Gamma_apply]
      have hne : protographPermArrayX 2 example3F example3G b₁ (fin6ToCol3 k) x ≠ r₁ := fun he ↦
        hx (by subst he; simp [x₀])
      rw [ite_eq_right hne, zero_mul]
    · simp
  simp_rw [hcol]
  have hsum : (∑ k : Fin 6,
      if ex5PZ b₂ (fin6ToCol3 k) (ex5PXi b₁ (fin6ToCol3 k) r₁) = r₂ then
        gf256.gen ^ ((example5GammaBlkExp b₁ r₁ (fin6ToCol3 k) +
          example5DeltaBlkExp b₂ r₂ (fin6ToCol3 k)) % 255)
      else 0) =
      ((ex5HitList b₁ r₁ b₂ r₂).map fun e ↦ gf256.gen ^ e).sum := by
    rw [Fin.sum_univ_six, ex5HitList, ← sum_filterMap_ite_list]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, add_assoc]
    rfl
  rw [hsum]
  have hm := ex5PairMatch_all b₁ r₁ b₂ r₂
  rcases hl : ex5HitList b₁ r₁ b₂ r₂ with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> rw [hl] at hm
  · simp
  · simp [ex5PairMatch] at hm
  · simp only [ex5PairMatch, beq_iff_eq] at hm
    simpa [hm] using gf256_pow_add_zero (a := a) (b := b) (by simp [hm])
  · simp [ex5PairMatch] at hm

/-- Row `(0, 7)` of `example5Gamma` equals `example5BlueRowVec` (`blue_row.tex`). -/
theorem example5Gamma_row_0_7_eq_example5BlueRowVec :
    (fun q ↦ example5Gamma (0, 7) q) = example5BlueRowVec := by
  ext ⟨c, x⟩
  rw [example5Gamma_apply, example5BlueRowVec_apply, ex5PX_eq]
  rcases c with i | i <;> rcases zmod3_cases i with rfl | rfl | rfl
  · by_cases hx : x = 0
    · subst hx
      rw [ite_eq_left (by decide : ex5PX 0 (Sum.inl 0) 0 = 7),
        show example5GammaBlkExp 0 7 (Sum.inl 0) = 200 by decide, ite_eq_left rfl]
    · rw [ite_eq_right (by revert x hx; decide)]; simp [hx, z3_ne'.1, z3_ne'.2.1]
  · by_cases hx : x = 4
    · subst hx
      rw [ite_eq_left (by decide : ex5PX 0 (Sum.inl 1) 4 = 7),
        show example5GammaBlkExp 0 7 (Sum.inl 1) = 200 by decide]; simp [z3_ne'.2.2.1]
    · rw [ite_eq_right (by revert x hx; decide)]
      simp [hx, z3_ne'.2.2.1, z3_ne'.2.2.2.1]
  · by_cases hx : x = 1
    · subst hx
      rw [ite_eq_left (by decide : ex5PX 0 (Sum.inl 2) 1 = 7),
        show example5GammaBlkExp 0 7 (Sum.inl 2) = 170 by decide]
      simp [z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2]
    · rw [ite_eq_right (by revert x hx; decide)]
      simp [hx, z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2]
  · by_cases hx : x = 0
    · subst hx
      rw [ite_eq_left (by decide : ex5PX 0 (Sum.inr 0) 0 = 7),
        show example5GammaBlkExp 0 7 (Sum.inr 0) = 238 by decide]; simp
    · rw [ite_eq_right (by revert x hx; decide)]; simp [hx, z3_ne'.1, z3_ne'.2.1]
  · by_cases hx : x = 2
    · subst hx
      rw [ite_eq_left (by decide : ex5PX 0 (Sum.inr 1) 2 = 7),
        show example5GammaBlkExp 0 7 (Sum.inr 1) = 167 by decide]; simp [z3_ne'.2.2.1]
    · rw [ite_eq_right (by revert x hx; decide)]
      simp [hx, z3_ne'.2.2.1, z3_ne'.2.2.2.1]
  · by_cases hx : x = 0
    · subst hx
      rw [ite_eq_left (by decide : ex5PX 0 (Sum.inr 2) 0 = 7),
        show example5GammaBlkExp 0 7 (Sum.inr 2) = 95 by decide]
      simp [z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2]
    · rw [ite_eq_right (by revert x hx; decide)]
      simp [hx, z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2]

/-- Exact match between the blue `6 × 6` submatrix of `example5Delta` (`k = 0, r = 7`) and
`example5BlueSubmatrix` (`blue_matrix.tex`). -/
theorem example5Delta_submatrix_blue :
    example5Delta.submatrix
        (utcbcRowSumEmbedZ example3F example3G 0 7 hasDistinctUTCBCRows_example3_zero)
        (utcbcColEmbedX example3F example3G 0 7) =
      example5BlueSubmatrix := by
  have hcomm : ∀ (j : Fin 2) (ℓ : ZMod 3),
      Commute (example3F (ℓ - 0)) (example3G ((j.val : ZMod 3) - ℓ)) :=
    fun _ _ ↦ example3_comm _ _
  have hsub := submatrix_matrixOfEdgeVec_protographPermArrayZ_utcbc example3F example3G 0 7 hcomm
    hasDistinctUTCBCRows_example3_zero
    (fun p ↦ (example5DeltaUnit p : AdjoinRoot gf256PrimitivePoly))
  rw [← matrixOfUnitsEdgeVec_def, ← example5Delta_def] at hsub
  rw [hsub, example5BlueSubmatrix_def]
  congr 1 <;> ext s <;> rcases zmod3_cases s with rfl | rfl | rfl <;>
    simp only [utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply,
      utcbcCycleEdge₃_apply, example5DeltaUnit_apply, gf256Vec3_apply, Units.val_pow_eq_pow_val,
      val_gf256GenUnit, utcbcColL_apply, utcbcColR_apply, ex5PZ_eq, ex3Fi_eq, ex3Gi_eq,
      ↓reduceIte, z3_ne.1, z3_ne.2.1, z3_ne.2.2] <;>
    exact congrArg (gf256.gen ^ ·) (by decide)

/-- `(example3F, example3G)` has distinct UTCBC rows on $H_\Gamma$ at `k = 2`. -/
theorem hasDistinctUTCBCRowsZ_example3_two : HasDistinctUTCBCRowsZ example3F example3G 2 := by
  rw [hasDistinctUTCBCRowsZ_iff, hasDistinctUTCBCRows_iff]
  intro j r ℓ₁ ℓ₂ heq
  simp only [dualPermSeq_at, inv_inv, ex3F_eq, ex3G_eq] at heq
  rcases fin2_cases j with rfl | rfl
  · revert r ℓ₁ ℓ₂ heq; decide
  · revert r ℓ₁ ℓ₂ heq; decide

/-- Exact match between the red `6 × 6` submatrix of `example5Gamma` (`k = 2, r = 6`) and
`example5RedSubmatrix` (`red_matrix.tex`). -/
theorem example5Gamma_submatrix_red :
    example5Gamma.submatrix
        (utcbcRowSumEmbedZ (dualPermSeq example3G) (dualPermSeq example3F) 2 6
          ((hasDistinctUTCBCRowsZ_iff example3F example3G 2).mp hasDistinctUTCBCRowsZ_example3_two))
        (utcbcColEmbedX (dualPermSeq example3G) (dualPermSeq example3F) 2 6) =
      example5RedSubmatrix := by
  have hcomm : ∀ (j : Fin 2) (ℓ : ZMod 3),
      Commute (example3G (2 - ℓ)) (example3F (ℓ - (j.val : ZMod 3))) :=
    fun _ _ ↦ (example3_comm _ _).symm
  have hsub := submatrix_matrixOfEdgeVec_protographPermArrayX_utcbc example3F example3G 2 6 hcomm
    hasDistinctUTCBCRowsZ_example3_two
    (fun p ↦ (example5GammaUnit p : AdjoinRoot gf256PrimitivePoly))
  rw [← matrixOfUnitsEdgeVec_def, ← example5Gamma_def] at hsub
  rw [hsub, example5RedSubmatrix_def]
  congr 1 <;> ext s <;> rcases zmod3_cases s with rfl | rfl | rfl <;>
    simp only [utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply,
      utcbcCycleEdge₃_apply, example5GammaUnit_apply, gf256Vec3_apply, Units.val_pow_eq_pow_val,
      val_gf256GenUnit, utcbcColL_apply, utcbcColR_apply, dualPermSeq_at, inv_inv, ex5PX_eq,
      ex3F_eq, ex3G_eq, ↓reduceIte, z3_ne.1, z3_ne.2.1, z3_ne.2.2] <;>
    exact congrArg (gf256.gen ^ ·) (by decide)

private def ex5Gf256Mat : Matrix (Fin gf256.dim) (Fin gf256.dim) (ZMod 2) :=
  Matrix.of fun i j ↦ if j.val < 7 then (if i.val = j.val + 1 then 1 else 0)
    else (![1, 0, 1, 1, 1, 0, 0, 0] : Fin gf256.dim → ZMod 2) i

private lemma gf256_blue_self_dot :
    gf256.gen ^ 200 * gf256.gen ^ 200 + gf256.gen ^ 200 * gf256.gen ^ 200 +
      gf256.gen ^ 170 * gf256.gen ^ 170 + gf256.gen ^ 238 * gf256.gen ^ 238 +
      gf256.gen ^ 167 * gf256.gen ^ 167 + gf256.gen ^ 95 * gf256.gen ^ 95 =
      gf256.gen ^ 12 := by
  have := gf256_charP
  rw [CharTwo.add_self_eq_zero, zero_add]
  have hpow (a : ℕ) : gf256.gen ^ a * gf256.gen ^ a = gf256.gen ^ ((2 * a) % 255) := by
    rw [← pow_add, ← two_mul]; exact gf256_gen_pow_mod (Nat.mod_mod _ _).symm
  rw [hpow 170, hpow 238, hpow 167, hpow 95,
    show (2 * 170) % 255 = 85 by decide, show (2 * 238) % 255 = 221 by decide,
    show (2 * 167) % 255 = 79 by decide, show (2 * 95) % 255 = 190 by decide]
  apply companionRep_injective gf256
  simp only [map_add, companionRep_gen_pow]
  have hA : companionRep gf256 gf256.gen = ex5Gf256Mat := by
    have hdim : gf256.dim = 8 := gf256_dim
    ext i j; rw [congrFun (companionRep_gen_col gf256 j) i, ex5Gf256Mat, Matrix.of_apply]
    have hjlt : j.val < 8 := hdim ▸ j.isLt
    by_cases hj : j.val < 7
    · rw [ite_eq_left hj, coordVecV_gen_pow gf256 (by omega)]
      fin_cases j <;> fin_cases i <;> rfl
    · rw [ite_eq_right hj, show j.val = 7 by omega, show 7 + 1 = 8 by rfl,
        gf256_coordVecV_gen_pow_eight]
  have hc :
      let A := ex5Gf256Mat
      let A2 := A * A; let A4 := A2 * A2; let A8 := A4 * A4
      let A16 := A8 * A8; let A32 := A16 * A16; let A64 := A32 * A32; let A128 := A64 * A64
      A * A4 * A16 * A64 + A * A4 * A8 * A16 * A64 * A128 +
        A * A2 * A4 * A8 * A64 + A2 * A4 * A8 * A16 * A32 * A128 = A4 * A8 := by
    decide
  have hsq (n : ℕ) : ex5Gf256Mat ^ n * ex5Gf256Mat ^ n = ex5Gf256Mat ^ (n + n) :=
    (pow_add ex5Gf256Mat n n).symm
  simp only [← sq ex5Gf256Mat, hsq, Nat.reduceAdd] at hc
  have h85 : ex5Gf256Mat ^ 85 =
      ex5Gf256Mat * ex5Gf256Mat ^ 4 * ex5Gf256Mat ^ 16 * ex5Gf256Mat ^ 64 := by
    rw [show (85 : ℕ) = 1 + 4 + 16 + 64 by rfl, pow_add, pow_add, pow_add, pow_one]
  have h221 : ex5Gf256Mat ^ 221 = ex5Gf256Mat * ex5Gf256Mat ^ 4 * ex5Gf256Mat ^ 8 *
      ex5Gf256Mat ^ 16 * ex5Gf256Mat ^ 64 * ex5Gf256Mat ^ 128 := by
    rw [show (221 : ℕ) = 1 + 4 + 8 + 16 + 64 + 128 by rfl,
      pow_add, pow_add, pow_add, pow_add, pow_add, pow_one]
  have h79 : ex5Gf256Mat ^ 79 =
      ex5Gf256Mat * ex5Gf256Mat ^ 2 * ex5Gf256Mat ^ 4 * ex5Gf256Mat ^ 8 * ex5Gf256Mat ^ 64 := by
    rw [show (79 : ℕ) = 1 + 2 + 4 + 8 + 64 by rfl,
      pow_add, pow_add, pow_add, pow_add, pow_one]
  have h190 : ex5Gf256Mat ^ 190 = ex5Gf256Mat ^ 2 * ex5Gf256Mat ^ 4 * ex5Gf256Mat ^ 8 *
      ex5Gf256Mat ^ 16 * ex5Gf256Mat ^ 32 * ex5Gf256Mat ^ 128 := by
    rw [show (190 : ℕ) = 2 + 4 + 8 + 16 + 32 + 128 by rfl,
      pow_add, pow_add, pow_add, pow_add, pow_add]
  have h12 : ex5Gf256Mat ^ 12 = ex5Gf256Mat ^ 4 * ex5Gf256Mat ^ 8 := by
    rw [show (12 : ℕ) = 4 + 8 by rfl, pow_add]
  rw [hA, h85, h221, h79, h190, h12]; exact hc

/-- **Erratum 9 (`main.tex:1451–1458`, `blue_row.tex`, `blue_matrix.tex`)**: `main.tex:1453`
identifies `example5BlueRowVec` as row `(0, 7)` of `example5Gamma`, whereas `main.tex:1452` swaps
the containment to $N(\tilde{C}; H_\Gamma) \le C_\Delta^\perp$. In fact, `cycleSubcode K
example5Delta = span {example5BlueRowVec} ≤ example5Gamma.checkedBy.euclideanDual`, whereas
`example5BlueRowVec ∉ example5Delta.checkedBy.euclideanDual` (`self-dot = α^12 ≠ 0`) and
`cycleSubcode K example5Gamma = ⊥`. -/
theorem erratum_blueExample_swapped_matrices :
    let K := Set.range (utcbcColEmbedX example3F example3G 0 7)
    example5BlueRowVec ∈ cycleSubcode K example5Delta ∧
      example5BlueRowVec ≠ 0 ∧
      cycleSubcode K example5Delta =
        Submodule.span (AdjoinRoot gf256PrimitivePoly) {example5BlueRowVec} ∧
      cycleSubcode K example5Delta ≤ example5Gamma.checkedBy.euclideanDual ∧
      example5BlueRowVec ∉ example5Delta.checkedBy.euclideanDual ∧
      cycleSubcode K example5Gamma = ⊥ := by
  intro K
  have hcomm : ∀ (j : Fin 2) (ℓ : ZMod 3),
      Commute (example3F (ℓ - 0)) (example3G ((j.val : ZMod 3) - ℓ)) :=
    fun _ _ ↦ example3_comm _ _
  have hsupp : ∀ q, q ∉ K → example5Gamma (0, 7) q = 0 := fun q hq ↦ by
    rw [congrFun example5Gamma_row_0_7_eq_example5BlueRowVec q]
    exact example5BlueRowVec_eq_zero_of_not_mem hq
  have horth : (colRestrictMatrix (Set.range (utcbcColEmbedX example3F example3G
      ((0 : Fin 2).val : ZMod 3) 7)) example5Delta).mulVec
      (colRestrictVec (Set.range (utcbcColEmbedX example3F example3G
        ((0 : Fin 2).val : ZMod 3) 7)) (fun q ↦ example5Gamma (0, 7) q)) = 0 := by
    have hcv : colRestrictVec (Set.range (utcbcColEmbedX example3F example3G
        ((0 : Fin 2).val : ZMod 3) 7)) (fun q ↦ example5Gamma (0, 7) q) =
        fun q ↦ example5Gamma (0, 7) q := by
      ext q; rw [colRestrictVec_apply]; split_ifs with hq
      · rfl
      · rw [Fin.val_zero, Nat.cast_zero] at hq; exact (hsupp q hq).symm
    rw [mulVec_colRestrictMatrix_colRestrictVec, hcv]
    ext p
    have hm := congr_fun (congr_fun example5_orthogonality (0, 7)) p
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hm
  have := gf256_charP
  have ht5 := cycleSubcode_utcbc_eq_span_rowX example3F example3G example5GammaUnit
    example5DeltaUnit 0 7 hcomm hasDistinctUTCBCRows_example3_zero (by
      simpa only [← example5Gamma_def, ← example5Delta_def] using horth)
  rw [← example5Gamma_def, ← example5Delta_def] at ht5
  simp_rw [Fin.val_zero, Nat.cast_zero, example5Gamma_row_0_7_eq_example5BlueRowVec] at ht5
  obtain ⟨_, hne, hspan, _, hdual, _⟩ := ht5
  have hmem : example5BlueRowVec ∈ cycleSubcode K example5Delta := by
    rw [hspan]; exact Submodule.subset_span rfl
  have hnot_dual : example5BlueRowVec ∉ example5Delta.checkedBy.euclideanDual := by
    intro hmemD
    have hchk : example5BlueRowVec ∈ example5Delta.checkedBy :=
      cycleSubcode_le_checkedBy K example5Delta hmem
    have hdot0 : example5BlueRowVec ⬝ᵥ example5BlueRowVec = 0 :=
      (Submodule.mem_euclideanDual.mp hmemD) _ hchk
    have hdot_calc : example5BlueRowVec ⬝ᵥ example5BlueRowVec = gf256.gen ^ 12 := by
      have hZ (c : ZMod 3 ⊕ ZMod 3) (x₀ : ZMod 8) (v : AdjoinRoot gf256PrimitivePoly)
          (h0 : example5BlueRowVec (c, x₀) = v)
          (h1 : ∀ x, x ≠ x₀ → example5BlueRowVec (c, x) = 0) :
          (∑ x : ZMod 8, example5BlueRowVec (c, x) * example5BlueRowVec (c, x)) = v * v := by
        rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ by rw [h1 x hx, zero_mul]) (by simp), h0]
      have hL0 := hZ (Sum.inl 0) 0 (gf256.gen ^ 200)
        (by simp [example5BlueRowVec_apply])
        (fun x hx ↦ by simp [example5BlueRowVec_apply, hx, z3_ne'.1, z3_ne'.2.1])
      have hL1 := hZ (Sum.inl 1) 4 (gf256.gen ^ 200)
        (by simp [example5BlueRowVec_apply, z3_ne'.2.2.1])
        (fun x hx ↦ by simp [example5BlueRowVec_apply, hx, z3_ne'.2.2.1, z3_ne'.2.2.2.1])
      have hL2 := hZ (Sum.inl 2) 1 (gf256.gen ^ 170)
        (by simp [example5BlueRowVec_apply, z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2])
        (fun x hx ↦ by simp [example5BlueRowVec_apply, hx, z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2])
      have hR0 := hZ (Sum.inr 0) 0 (gf256.gen ^ 238)
        (by simp [example5BlueRowVec_apply])
        (fun x hx ↦ by simp [example5BlueRowVec_apply, hx, z3_ne'.1, z3_ne'.2.1])
      have hR1 := hZ (Sum.inr 1) 2 (gf256.gen ^ 167)
        (by simp [example5BlueRowVec_apply, z3_ne'.2.2.1])
        (fun x hx ↦ by simp [example5BlueRowVec_apply, hx, z3_ne'.2.2.1, z3_ne'.2.2.2.1])
      have hR2 := hZ (Sum.inr 2) 0 (gf256.gen ^ 95)
        (by simp [example5BlueRowVec_apply, z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2])
        (fun x hx ↦ by simp [example5BlueRowVec_apply, hx, z3_ne'.2.2.2.2.1, z3_ne'.2.2.2.2.2])
      rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
        show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
      simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
        Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
        Finset.sum_singleton, hL0, hL1, hL2, hR0, hR1, hR2,
        ← add_assoc]
      exact gf256_blue_self_dot
    exact pow_ne_zero 12 gf256_gen_ne_zero (hdot_calc.symm.trans hdot0)
  have hbot : cycleSubcode K example5Gamma = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro η hη
    obtain ⟨hzero, hmul⟩ := mem_cycleSubcode_iff.mp hη
    have huniq (r : ZMod 8) (q₀ : (ZMod 3 ⊕ ZMod 3) × ZMod 8)
        (hhit : ex5PX 1 q₀.1 q₀.2 = r)
        (hother : ∀ s : ZMod 3 ⊕ ZMod 3,
          let x := match s with | Sum.inl ℓ => ex3Fi ℓ 7 | Sum.inr ℓ => ex3Gi ℓ 7
          (s, x) ≠ q₀ → ex5PX 1 s x ≠ r) : η q₀ = 0 := by
      have hp := congrFun hmul (1, r)
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hp
      rw [Finset.sum_eq_single q₀ ?_ (by simp)] at hp
      · rw [example5Gamma_apply, ex5PX_eq, ite_eq_left hhit, mul_eq_zero] at hp
        exact hp.resolve_left (pow_ne_zero _ gf256_gen_ne_zero)
      · intro q _ hqne
        by_cases hqK : q ∈ K
        · rcases hqK with ⟨ℓ | ℓ, rfl⟩
          · have hx : ex5PX 1 (Sum.inl ℓ) (utcbcColL example3F 0 7 ℓ) ≠ r := by
              rw [utcbcColL_apply, sub_zero, ex3Fi_eq]
              rw [utcbcColEmbedX_inl, utcbcColL_apply, sub_zero, ex3Fi_eq] at hqne
              exact hother (Sum.inl ℓ) hqne
            rw [example5Gamma_apply, utcbcColEmbedX_inl, ex5PX_eq, ite_eq_right hx, zero_mul]
          · have hx : ex5PX 1 (Sum.inr ℓ) (utcbcColR example3G 0 7 ℓ) ≠ r := by
              rw [utcbcColR_apply, sub_zero, ex3Gi_eq]
              rw [utcbcColEmbedX_inr, utcbcColR_apply, sub_zero, ex3Gi_eq] at hqne
              exact hother (Sum.inr ℓ) hqne
            rw [example5Gamma_apply, utcbcColEmbedX_inr, ex5PX_eq, ite_eq_right hx, zero_mul]
        · rw [hzero q hqK, mul_zero]
    ext ⟨c, x⟩; rw [Pi.zero_apply]
    by_cases hmem : (c, x) ∈ K
    · rcases hmem with ⟨ℓ | ℓ, hq⟩ <;>
        simp only [utcbcColEmbedX_inl, utcbcColEmbedX_inr, utcbcColL_apply, utcbcColR_apply,
          sub_zero, ex3Fi_eq, ex3Gi_eq] at hq <;>
        rcases zmod3_cases ℓ with rfl | rfl | rfl <;> rw [← hq]
      · exact huniq 6 _ (by decide) (by decide)
      · exact huniq 3 _ (by decide) (by decide)
      · exact huniq 0 _ (by decide) (by decide)
      · exact huniq 7 _ (by decide) (by decide)
      · exact huniq 1 _ (by decide) (by decide)
      · exact huniq 5 _ (by decide) (by decide)
    · exact hzero (c, x) hmem
  exact ⟨hmem, hne, hspan, hdual, hnot_dual, hbot⟩

end Example5Matrices

end Papers.arxiv_2506_15636
end
