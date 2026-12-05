module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import Papers.arxiv_2511_08278.CauchyStaircase
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Generic Staircase Zero-Forcing Parity Construction and $X$-Security Bijection

Generic staircase update noise construction, zero-forcing parity row solver, active-block
truncation, dropout invariance, and $X$-security observation bijectivity for any `StaircaseSpec`
and Cauchy/MDS-like evaluation matrix `C` (`arXiv:2511.08278v1`,
`rdcds.tex`).

## Main declarations

- **Noise types and row embeddings**: `ScFullNoise`, `ScSecNoise`, `zeroForceRowEmb`,
  `secZeroForceRowEmb`, `packNoiseRows`, `packNoiseRows_def`, `packNoiseRows_apply`.
- **Zero-forcing parity matrix**: `zeroForceH`, `zeroForceH_def`, `mul_assembleBlock_zeroForceH`.
- **Recursive staircase update noise and properties**: `scGen_smul`, `scUpdatePairAux`,
  `scUpdateNoise`, `scUpdateNoise_def`, `scUpdateNoise_eq_zero_of_ge`, `scUpdateNoise_add`,
  `scUpdateNoise_smul`, `scUpdateNoise_zero`, `scGen_scUpdateNoise_zero_rows_of_lt`,
  `scGen_scUpdateNoise_zero_of_ge`, `scGen_scUpdateNoise_drop_zero_of_lt`,
  `scGen_scUpdateNoise_drop_zero`, `scGen_scUpdateNoise_sec_bijective`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`), Section V-B (`Execution of
the Update Operation`, lines 871–957): `packNoiseRows` formalizes the blockwise stacking of
$X^{(t)}$ security noise rows, $|\mathcal{D}^{(t)}|$ zero-forcing parity rows $\mathbf{H}^{(t)}_i$,
and $\Omega - X^{(t)} - |\mathcal{D}^{(t)}|$ zero rows; `zeroForceH` and
`mul_assembleBlock_zeroForceH` formalize the inductive zero-forcing matrix $\mathbf{H}^{(t)}_i$
ensuring $(\mathbf{C}\dot{\mathbf{M}}^{(t)})(\mathcal{D}^{(t)}, :) = \mathbf{0}$;
`scGen_scUpdateNoise_zero_of_ge` formalizes active-block truncation beyond $G^{(t)}$; and
`scGen_scUpdateNoise_sec_bijective` proves bijectivity of the $X^{(t)}$-security observation map
on any available $X^{(t)}$-subset $\mathcal{X} \subseteq [N] \setminus \mathcal{D}^{(t)}$.

## Formalization Notes

None in this generic staircase layer; see `Papers/arxiv_2511_08278/AlgebraicUpdate.lean` and
`README.md#formalization-notes` for Section V-B specialization errata.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2511_08278

section GenericUpdate

/-- Type of staircase noise matrices across all blocks `j : Fin sp.G`. -/
abbrev ScFullNoise (sp : StaircaseSpec) (F : Type*) :=
  ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F
/-- Type of `X`-row security noise matrices across `G_act ≤ sp.G` active blocks. -/
abbrev ScSecNoise (sp : StaircaseSpec) (X G_act : ℕ) (hG_act_le : G_act ≤ sp.G) (F : Type*) :=
  ∀ j : Fin G_act, Matrix (Fin X) (Fin (sp.γ ⟨j.1, j.2.trans_le hG_act_le⟩)) F

/-- Scalar-multiplication linearity of `scGen`. -/
theorem scGen_smul (sp : StaircaseSpec) {F : Type*} [Semiring F] (a : F)
    (W : Fin sp.L_msg → F) (Z : ScFullNoise sp F) (j : Fin sp.G) :
    scGen sp (a • W) (a • Z) j = a • scGen sp W Z j := by
  rcases j with ⟨jVal, hj⟩
  induction jVal using Nat.strong_induction_on with
  | ind jVal ih =>
    cases jVal with
    | zero =>
      rw [scGen_def_zero, scGen_def_zero, reshapeMat_smul]
      exact assembleBlock_smul sp ⟨0, sp.hG_pos⟩ a _ (Z _)
    | succ k =>
      rw [scGen_def_succ, scGen_def_succ]
      have hrep_eq : (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp (a • W) (a • Z)
            ⟨r.1, r.isLt.trans hj⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) =
          a • (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp W Z
            ⟨r.1, r.isLt.trans hj⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) := by
        ext r col; exact congrFun (congrFun (ih r.1 r.2 (r.isLt.trans hj)) _) col
      rw [hrep_eq, concatVec_smul, reshapeMat_smul]
      exact assembleBlock_smul sp ⟨k + 1, hj⟩ a _ (Z _)

/-- Row-index embedding for the `D.card` zero-forcing parity rows in block `j`. -/
def zeroForceRowEmb (sp : StaircaseSpec) (Ω : ℕ)
    (hβ_eq : ∀ j : Fin sp.G, sp.β j = sp.α j + Ω) {M_srv : ℕ}
    (D : Finset (Fin M_srv)) (X : ℕ) (hDX : D.card + X ≤ Ω) (j : Fin sp.G) :
    Fin D.card ↪ Fin sp.R_rows where
  toFun i := ⟨sp.α j + X + i.1, by have := hβ_eq j; have := sp.hβ_le j; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Row-index embedding for the `X + D.card` combined security and parity rows in block `j`. -/
def secZeroForceRowEmb (sp : StaircaseSpec) (Ω : ℕ)
    (hβ_eq : ∀ j : Fin sp.G, sp.β j = sp.α j + Ω) {M_srv : ℕ}
    (D : Finset (Fin M_srv)) (X : ℕ) (hDX : D.card + X ≤ Ω) (j : Fin sp.G) :
    Fin (X + D.card) ↪ Fin sp.R_rows where
  toFun i := ⟨sp.α j + i.1, by have := hβ_eq j; have := sp.hβ_le j; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Packs `X` security noise rows `Z_s`, `D.card` parity rows `H_j`, and zero padding into the
`sp.β j - sp.α j` noise rows of block `j`. -/
def packNoiseRows (sp : StaircaseSpec) {M_srv c : ℕ} {F : Type*} [Zero F]
    (D : Finset (Fin M_srv)) (X : ℕ) (j : Fin sp.G)
    (Z_s : Matrix (Fin X) (Fin c) F) (H_j : Matrix (Fin D.card) (Fin c) F) :
    Matrix (Fin (sp.β j - sp.α j)) (Fin c) F :=
  Matrix.of fun r col ↦ if h1 : r.1 < X then Z_s ⟨r.1, h1⟩ col
    else if h2 : r.1 < X + D.card then H_j ⟨r.1 - X, by omega⟩ col else 0

/-- Definitional unfolding of `packNoiseRows`. -/
lemma packNoiseRows_def (sp : StaircaseSpec) {M_srv c : ℕ} {F : Type*} [Zero F]
    (D : Finset (Fin M_srv)) (X : ℕ) (j : Fin sp.G)
    (Z_s : Matrix (Fin X) (Fin c) F) (H_j : Matrix (Fin D.card) (Fin c) F) :
    packNoiseRows sp D X j Z_s H_j = Matrix.of fun r col ↦
      if h1 : r.1 < X then Z_s ⟨r.1, h1⟩ col
      else if h2 : r.1 < X + D.card then H_j ⟨r.1 - X, by omega⟩ col else 0 := rfl

/-- Entrywise evaluation of `packNoiseRows`. -/
@[simp, grind =]
lemma packNoiseRows_apply (sp : StaircaseSpec) {M_srv c : ℕ} {F : Type*} [Zero F]
    (D : Finset (Fin M_srv)) (X : ℕ) (j : Fin sp.G)
    (Z_s : Matrix (Fin X) (Fin c) F) (H_j : Matrix (Fin D.card) (Fin c) F)
    (r : Fin (sp.β j - sp.α j)) (col : Fin c) :
    packNoiseRows sp D X j Z_s H_j r col =
      if h1 : r.1 < X then Z_s ⟨r.1, h1⟩ col
      else if h2 : r.1 < X + D.card then H_j ⟨r.1 - X, by omega⟩ col else 0 := rfl

private lemma packNoiseRows_add (sp : StaircaseSpec) {M_srv c : ℕ} {F : Type*} [AddZeroClass F]
    (D : Finset (Fin M_srv)) (X : ℕ) (j : Fin sp.G)
    (Z₁ Z₂ : Matrix (Fin X) (Fin c) F) (H₁ H₂ : Matrix (Fin D.card) (Fin c) F) :
    packNoiseRows sp D X j (Z₁ + Z₂) (H₁ + H₂) =
      packNoiseRows sp D X j Z₁ H₁ + packNoiseRows sp D X j Z₂ H₂ := by
  ext r col; dsimp [packNoiseRows]; split_ifs <;> simp

private lemma packNoiseRows_smul (sp : StaircaseSpec) {M_srv c : ℕ} {F : Type*} [Semiring F]
    (D : Finset (Fin M_srv)) (X : ℕ) (j : Fin sp.G)
    (a : F) (Z_s : Matrix (Fin X) (Fin c) F) (H_j : Matrix (Fin D.card) (Fin c) F) :
    packNoiseRows sp D X j (a • Z_s) (a • H_j) =
      a • packNoiseRows sp D X j Z_s H_j := by
  ext r col; dsimp [packNoiseRows]; split_ifs <;> simp

private lemma packNoiseRows_zero (sp : StaircaseSpec) {M_srv c : ℕ} {F : Type*} [Zero F]
    (D : Finset (Fin M_srv)) (X : ℕ) (j : Fin sp.G) :
    packNoiseRows sp D X j
      (0 : Matrix (Fin X) (Fin c) F) (0 : Matrix (Fin D.card) (Fin c) F) = 0 := by
  ext r col; dsimp [packNoiseRows]; split_ifs <;> rfl

section ZeroForce

variable (sp : StaircaseSpec) (Ω : ℕ) (hβ_eq : ∀ j : Fin sp.G, sp.β j = sp.α j + Ω)
  {M_srv : ℕ} {F : Type*} [Field F] (C : Matrix (Fin M_srv) (Fin sp.R_rows) F)
  (D : Finset (Fin M_srv)) (X : ℕ) (hDX : D.card + X ≤ Ω)

/-- Zero-forcing parity matrix `H_j` ensuring `(C.submatrix (D.orderEmbOfFin rfl) id) * M_j = 0`.
-/
noncomputable def zeroForceH (j : Fin sp.G) (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (Z_s : Matrix (Fin X) (Fin (sp.γ j)) F) : Matrix (Fin D.card) (Fin (sp.γ j)) F :=
  let C_D := C.submatrix (D.orderEmbOfFin rfl) id
  let C_DD := C_D.submatrix id (zeroForceRowEmb sp Ω hβ_eq D X hDX j)
  let M_known := assembleBlock sp j top (packNoiseRows sp D X j Z_s 0)
  Neg.neg (C_DD⁻¹ * (C_D * M_known))

/-- Definitional unfolding of `zeroForceH`. -/
lemma zeroForceH_def (j : Fin sp.G) (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (Z_s : Matrix (Fin X) (Fin (sp.γ j)) F) :
    zeroForceH sp Ω hβ_eq C D X hDX j top Z_s =
      let C_D := C.submatrix (D.orderEmbOfFin rfl) id
      let C_DD := C_D.submatrix id (zeroForceRowEmb sp Ω hβ_eq D X hDX j)
      let M_known := assembleBlock sp j top (packNoiseRows sp D X j Z_s 0)
      Neg.neg (C_DD⁻¹ * (C_D * M_known)) := rfl

private lemma zeroForceH_add (j : Fin sp.G)
    (t₁ t₂ : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F) (Z₁ Z₂ : Matrix (Fin X) (Fin (sp.γ j)) F) :
    zeroForceH sp Ω hβ_eq C D X hDX j (t₁ + t₂) (Z₁ + Z₂) =
      zeroForceH sp Ω hβ_eq C D X hDX j t₁ Z₁ + zeroForceH sp Ω hβ_eq C D X hDX j t₂ Z₂ := by
  dsimp [zeroForceH]
  have h0 : (0 : Matrix (Fin D.card) (Fin (sp.γ j)) F) = 0 + 0 := (zero_add 0).symm
  rw [h0, packNoiseRows_add, assembleBlock_add, Matrix.mul_add, Matrix.mul_add, neg_add, ← h0]

private lemma zeroForceH_smul (j : Fin sp.G) (a : F)
    (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F) (Z_s : Matrix (Fin X) (Fin (sp.γ j)) F) :
    zeroForceH sp Ω hβ_eq C D X hDX j (a • top) (a • Z_s) =
      a • zeroForceH sp Ω hβ_eq C D X hDX j top Z_s := by
  dsimp [zeroForceH]
  have h0 : (0 : Matrix (Fin D.card) (Fin (sp.γ j)) F) = a • 0 := (smul_zero a).symm
  rw [h0, packNoiseRows_smul, assembleBlock_smul, Matrix.mul_smul, Matrix.mul_smul, smul_neg,
    ← h0]

private lemma zeroForceH_zero (j : Fin sp.G) :
    zeroForceH sp Ω hβ_eq C D X hDX j
      (0 : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F) (0 : Matrix (Fin X) (Fin (sp.γ j)) F) = 0 := by
  have h1 : (0 : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F) = (0 : F) • 0 := (zero_smul F _).symm
  have h2 : (0 : Matrix (Fin X) (Fin (sp.γ j)) F) = (0 : F) • 0 := (zero_smul F _).symm
  conv_lhs => rw [h1, h2]; rw [zeroForceH_smul, zero_smul]

/-- Zero-forcing identity: multiplying the assembled block with `zeroForceH` on the left by
`C(D, :)` produces the zero matrix. -/
theorem mul_assembleBlock_zeroForceH
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (j : Fin sp.G) (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (Z_s : Matrix (Fin X) (Fin (sp.γ j)) F) :
    (C.submatrix (D.orderEmbOfFin rfl) id) *
      assembleBlock sp j top (packNoiseRows sp D X j Z_s
        (zeroForceH sp Ω hβ_eq C D X hDX j top Z_s)) = 0 := by
  let c := zeroForceRowEmb sp Ω hβ_eq D X hDX j
  let C_D := C.submatrix (D.orderEmbOfFin rfl) id; let C_DD := C_D.submatrix id c
  let H_j := zeroForceH sp Ω hβ_eq C D X hDX j top Z_s
  let M := assembleBlock sp j top (packNoiseRows sp D X j Z_s H_j)
  let M_kn := assembleBlock sp j top (packNoiseRows sp D X j Z_s 0)
  have hc_pos : ∀ i : Fin D.card, ¬ (c i).1 < sp.α j ∧ (c i).1 < sp.β j ∧
      ¬ ((c i).1 - sp.α j < X) ∧ (c i).1 - sp.α j < X + D.card := fun i ↦ by
    have := hβ_eq j; have := sp.hβ_le j; have := i.2
    have hval : (c i).1 = sp.α j + X + i.1 := rfl; exact ⟨by omega, by omega, by omega, by omega⟩
  have hsub : M.submatrix c id = H_j := by
    ext i col; obtain ⟨hα, hβ, h1, h2⟩ := hc_pos i
    rw [Matrix.submatrix_apply, id_eq]; dsimp only [M]
    rw [assembleBlock_apply, dite_eq_right hα, dite_eq_left hβ,
      packNoiseRows_apply, dite_eq_right h1, dite_eq_left h2]
    have hfin : (⟨(c i).1 - sp.α j - X, by omega⟩ : Fin D.card) = i := by
      ext; change sp.α j + X + i.1 - sp.α j - X = i.1; omega
    rw [hfin]
  have hzero : ∀ i : Fin D.card, M_kn (c i) = 0 := fun i ↦ by
    ext col; obtain ⟨hα, hβ, h1, _⟩ := hc_pos i
    dsimp only [M_kn]
    rw [assembleBlock_apply, dite_eq_right hα, dite_eq_left hβ,
      packNoiseRows_apply, dite_eq_right h1]
    split_ifs <;> rfl
  have heq : ∀ r : Fin sp.R_rows, r ∉ Set.range c → M r = M_kn r := fun r hr ↦ by
    ext col; dsimp only [M, M_kn]
    rw [assembleBlock_apply, assembleBlock_apply]
    by_cases hα : r.1 < sp.α j
    · rw [dite_eq_left hα, dite_eq_left hα]
    · rw [dite_eq_right hα, dite_eq_right hα]; by_cases hβ : r.1 < sp.β j
      · rw [dite_eq_left hβ, dite_eq_left hβ, packNoiseRows_apply, packNoiseRows_apply]
        by_cases h1 : r.1 - sp.α j < X
        · rw [dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right h1, dite_eq_right h1]; by_cases h2 : r.1 - sp.α j < X + D.card
          · exfalso; exact hr ⟨⟨r.1 - (sp.α j + X), by omega⟩,
              Fin.ext (by change sp.α j + X + (r.1 - (sp.α j + X)) = r.1; omega)⟩
          · rw [dite_eq_right h2, dite_eq_right h2]
      · rw [dite_eq_right hβ, dite_eq_right hβ]
  have hsplit := matrix_mul_split_rows C_D M M_kn c.injective hzero heq
  have hdet : IsUnit C_DD.det := (Matrix.isUnit_iff_isUnit_det (A := C_DD)).mp
    (by dsimp [C_DD, C_D]; rw [Matrix.submatrix_submatrix]
        exact hC (D.orderEmbOfFin rfl).injective c.injective)
  change C_D * M = 0; rw [hsplit, hsub]; dsimp [H_j, zeroForceH]
  change C_DD * (-(C_DD⁻¹ * (C_D * M_kn))) + C_D * M_kn = 0
  rw [Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left C_DD (C_D * M_kn) hdet, neg_add_cancel]

/-- Joint recursive kernel constructing both the zero-forced update noise matrices and the
resulting staircase blocks for `scGen`. -/
noncomputable def scUpdatePairAux (G_act : ℕ) (hG_act_le : G_act ≤ sp.G) (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) :
    ∀ (j : ℕ) (hj : j < sp.G),
      Matrix (Fin (sp.β ⟨j, hj⟩ - sp.α ⟨j, hj⟩)) (Fin (sp.γ ⟨j, hj⟩)) F ×
        Matrix (Fin sp.R_rows) (Fin (sp.γ ⟨j, hj⟩)) F
  | 0, hj =>
    let jG : Fin sp.G := ⟨0, hj⟩; let top := reshapeMat sp.hblock_zero Δ
    let Z := if hact : 0 < G_act then
      packNoiseRows sp D X jG (Z_sec ⟨0, hact⟩)
        (zeroForceH sp Ω hβ_eq C D X hDX jG top (Z_sec ⟨0, hact⟩)) else 0
    (Z, assembleBlock sp jG top Z)
  | k + 1, hk =>
    let jG : Fin sp.G := ⟨k + 1, hk⟩
    let rep : ∀ r : Fin (k + 1), Fin (sp.γ ⟨r.1, r.isLt.trans hk⟩) → F := fun r col ↦
      (scUpdatePairAux G_act hG_act_le Δ Z_sec r.1 (r.isLt.trans hk)).2
        ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col
    let top := reshapeMat (sp.hblock_succ k hk) (concatVec rep)
    let Z := if hact : k + 1 < G_act then
      packNoiseRows sp D X jG (Z_sec ⟨k + 1, hact⟩)
        (zeroForceH sp Ω hβ_eq C D X hDX jG top (Z_sec ⟨k + 1, hact⟩)) else 0
    (Z, assembleBlock sp jG top Z)
termination_by j => j
decreasing_by exact r.isLt

end ZeroForce

section ScUpdate

variable (sp : StaircaseSpec) (Ω : ℕ) (hβ_eq : ∀ j : Fin sp.G, sp.β j = sp.α j + Ω)
  {M_srv : ℕ} {F : Type*} [Field F] (C : Matrix (Fin M_srv) (Fin sp.R_rows) F)
  (D : Finset (Fin M_srv)) (X : ℕ) (hDX : D.card + X ≤ Ω)
  (G_act : ℕ) (hG_act_le : G_act ≤ sp.G)

/-- Recursively constructed zero-forcing update noise matrices `Z_full` for `scGen`. -/
noncomputable def scUpdateNoise (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) : ScFullNoise sp F :=
  fun j ↦ (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j.1 j.2).1

/-- Definitional unfolding of `scUpdateNoise`. -/
lemma scUpdateNoise_def (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) (j : Fin sp.G) :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j =
      (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j.1 j.2).1 := rfl

private lemma scUpdatePairAux_snd_eq_scGen (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) (j : ℕ) (hj : j < sp.G) :
    (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j hj).2 =
      scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec) ⟨j, hj⟩ := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [scGen_def_zero]; simp [scUpdatePairAux, scUpdateNoise]
    | succ k =>
      rw [scGen_def_succ]
      have hrep : (fun r : Fin (k + 1) ↦ fun col ↦
            (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec r.1
              (r.isLt.trans hj)).2 ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) =
          (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp Δ
            (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec)
            ⟨r.1, r.isLt.trans hj⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) := by
        ext r col; rw [ih r.1 r.2 (r.isLt.trans hj)]
      simp only [scUpdatePairAux, scUpdateNoise, hrep]

private lemma scUpdateNoise_def_zero (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec ⟨0, sp.hG_pos⟩ =
      if hact : 0 < G_act then
        packNoiseRows sp D X ⟨0, sp.hG_pos⟩ (Z_sec ⟨0, hact⟩)
          (zeroForceH sp Ω hβ_eq C D X hDX ⟨0, sp.hG_pos⟩
            (reshapeMat sp.hblock_zero Δ) (Z_sec ⟨0, hact⟩))
      else 0 := by simp [scUpdateNoise, scUpdatePairAux]

private lemma scUpdateNoise_def_succ (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) (k : ℕ) (hk : k + 1 < sp.G) :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec ⟨k + 1, hk⟩ =
      if hact : k + 1 < G_act then
        let top := reshapeMat (sp.hblock_succ k hk) (concatVec fun r : Fin (k + 1) ↦ fun col ↦
          scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec)
            ⟨r.1, r.isLt.trans hk⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col)
        packNoiseRows sp D X ⟨k + 1, hk⟩ (Z_sec ⟨k + 1, hact⟩)
          (zeroForceH sp Ω hβ_eq C D X hDX ⟨k + 1, hk⟩ top (Z_sec ⟨k + 1, hact⟩))
      else 0 := by
  have hrep : (fun r : Fin (k + 1) ↦ fun col ↦
        (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec r.1
          (r.isLt.trans hk)).2 ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col) =
      (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp Δ
        (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec)
        ⟨r.1, r.isLt.trans hk⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col) := by
    ext r col; rw [scUpdatePairAux_snd_eq_scGen]
  simp only [scUpdateNoise, scUpdatePairAux, hrep]

/-- Noise matrices produced by `scUpdateNoise` vanish at all blocks `j ≥ G_act`. -/
theorem scUpdateNoise_eq_zero_of_ge (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) (j : Fin sp.G) (hj : G_act ≤ j.1) :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j = 0 := by
  rcases j with ⟨_ | k, hk⟩
  · rw [scUpdateNoise_def_zero, dite_eq_right (not_lt_of_ge hj)]
  · rw [scUpdateNoise_def_succ, dite_eq_right (not_lt_of_ge hj)]

private lemma scUpdatePairAux_linear (a : F) (Δ₁ Δ₂ : Fin sp.L_msg → F)
    (Z₁ Z₂ : ScSecNoise sp X G_act hG_act_le F) (j : ℕ) (hj : j < sp.G) :
    scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le (a • Δ₁ + Δ₂) (a • Z₁ + Z₂) j hj =
      a • scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₁ Z₁ j hj +
        scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₂ Z₂ j hj := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [scUpdatePairAux]; split_ifs
      · rw [Prod.smul_mk, Prod.mk_add_mk]; congr 1
        · simp only [Pi.add_apply, Pi.smul_apply]
          rw [reshapeMat_add, reshapeMat_smul, zeroForceH_add, zeroForceH_smul,
            packNoiseRows_add, packNoiseRows_smul]
        · simp only [Pi.add_apply, Pi.smul_apply]
          rw [reshapeMat_add, reshapeMat_smul, zeroForceH_add, zeroForceH_smul,
            packNoiseRows_add, packNoiseRows_smul, assembleBlock_add,
            assembleBlock_smul]
      · rw [Prod.smul_mk, Prod.mk_add_mk]; congr 1
        · simp
        · conv_lhs =>
            rw [show (0 : Matrix (Fin (sp.β ⟨0, hj⟩ - sp.α ⟨0, hj⟩)) (Fin (sp.γ ⟨0, hj⟩)) F) =
              a • 0 + 0 by simp, reshapeMat_add, reshapeMat_smul, assembleBlock_add,
              assembleBlock_smul]
    | succ k =>
      have hrep : (fun r : Fin (k + 1) ↦ fun col ↦
            (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le (a • Δ₁ + Δ₂) (a • Z₁ + Z₂) r.1
              (r.isLt.trans hj)).2 ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) =
          a • (fun r : Fin (k + 1) ↦ fun col ↦
            (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₁ Z₁ r.1
              (r.isLt.trans hj)).2 ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) +
          (fun r : Fin (k + 1) ↦ fun col ↦
            (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₂ Z₂ r.1
              (r.isLt.trans hj)).2 ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) := by
        ext r col
        exact congrFun (congrFun (congrArg Prod.snd (ih r.1 r.2 (r.isLt.trans hj))) _) col
      simp only [scUpdatePairAux]
      rw [hrep, concatVec_add, concatVec_smul, reshapeMat_add, reshapeMat_smul]
      split_ifs
      · rw [Prod.smul_mk, Prod.mk_add_mk]; congr 1
        · simp only [Pi.add_apply, Pi.smul_apply]
          rw [zeroForceH_add, zeroForceH_smul, packNoiseRows_add, packNoiseRows_smul]
        · simp only [Pi.add_apply, Pi.smul_apply]
          rw [zeroForceH_add, zeroForceH_smul, packNoiseRows_add, packNoiseRows_smul,
            assembleBlock_add, assembleBlock_smul]
      · rw [Prod.smul_mk, Prod.mk_add_mk]; congr 1
        · simp
        · conv_lhs =>
            rw [show (0 : Matrix (Fin (sp.β ⟨k + 1, hj⟩ - sp.α ⟨k + 1, hj⟩))
                (Fin (sp.γ ⟨k + 1, hj⟩)) F) = a • 0 + 0 by simp,
              assembleBlock_add, assembleBlock_smul]

private lemma scUpdatePairAux_zero (j : ℕ) (hj : j < sp.G) :
    scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le 0 0 j hj = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [scUpdatePairAux]; split_ifs
      · rw [reshapeMat_zero, Pi.zero_apply, zeroForceH_zero, packNoiseRows_zero,
          assembleBlock_zero]; rfl
      · rw [reshapeMat_zero, assembleBlock_zero]; rfl
    | succ k =>
      have hrep : (fun r : Fin (k + 1) ↦ fun col ↦
            (scUpdatePairAux sp Ω hβ_eq C D X hDX G_act hG_act_le 0 0 r.1
              (r.isLt.trans hj)).2 ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) = 0 := by
        ext r col; rw [ih r.1 r.2 (r.isLt.trans hj)]; rfl
      simp only [scUpdatePairAux]; rw [hrep, concatVec_zero, reshapeMat_zero]; split_ifs
      · rw [Pi.zero_apply, zeroForceH_zero, packNoiseRows_zero, assembleBlock_zero]; rfl
      · rw [assembleBlock_zero]; rfl

/-- Additivity of `scUpdateNoise` in `(Δ, Z_sec)`. -/
theorem scUpdateNoise_add (Δ₁ Δ₂ : Fin sp.L_msg → F) (Z₁ Z₂ : ScSecNoise sp X G_act hG_act_le F) :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le (Δ₁ + Δ₂) (Z₁ + Z₂) =
      scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₁ Z₁ +
        scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₂ Z₂ := by
  ext j r c
  have h := scUpdatePairAux_linear sp Ω hβ_eq C D X hDX G_act hG_act_le 1 Δ₁ Δ₂ Z₁ Z₂ j.1 j.2
  rw [one_smul, one_smul, one_smul] at h; exact congrFun (congrFun (congrArg Prod.fst h) r) c

/-- Scalar-multiplication linearity of `scUpdateNoise`. -/
theorem scUpdateNoise_smul (a : F) (Δ : Fin sp.L_msg → F)
    (Z : ScSecNoise sp X G_act hG_act_le F) :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le (a • Δ) (a • Z) =
      a • scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z := by
  ext j r c
  have h := scUpdatePairAux_linear sp Ω hβ_eq C D X hDX G_act hG_act_le a Δ 0 Z 0 j.1 j.2
  rw [add_zero, add_zero, scUpdatePairAux_zero, add_zero] at h
  exact congrFun (congrFun (congrArg Prod.fst h) r) c

/-- `scUpdateNoise` maps zero inputs `(0, 0)` to `0`. -/
theorem scUpdateNoise_zero :
    scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le (0 : Fin sp.L_msg → F) 0 = 0 := by
  ext j r c
  exact congrFun (congrFun (congrArg Prod.fst
    (scUpdatePairAux_zero sp Ω hβ_eq C D X hDX G_act hG_act_le j.1 j.2)) r) c

private lemma scGen_scUpdateNoise_eq_assembleBlock_of_lt (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) (j : Fin sp.G) (hj : j.1 < G_act) :
    ∃ top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F,
      scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec) j =
        assembleBlock sp j top (packNoiseRows sp D X j (Z_sec ⟨j.1, hj⟩)
          (zeroForceH sp Ω hβ_eq C D X hDX j top (Z_sec ⟨j.1, hj⟩))) := by
  rcases j with ⟨_ | k, hk⟩
  · refine ⟨reshapeMat sp.hblock_zero Δ, ?_⟩
    rw [scGen_def_zero, scUpdateNoise_def_zero, dite_eq_left hj]
  · refine ⟨reshapeMat (sp.hblock_succ k hk) (concatVec fun r : Fin (k + 1) ↦ fun col ↦
        scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec)
          ⟨r.1, r.isLt.trans hk⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col), ?_⟩
    rw [scGen_def_succ, scUpdateNoise_def_succ, dite_eq_left hj]

/-- For an active block `j.1 < G_act`, all rows at index `row.1 ≥ sp.α j + X + D.card` vanish. -/
theorem scGen_scUpdateNoise_zero_rows_of_lt (Δ : Fin sp.L_msg → F)
    (Z_sec : ScSecNoise sp X G_act hG_act_le F) (j : Fin sp.G) (hj : j.1 < G_act)
    {row : Fin sp.R_rows} (hrow : sp.α j + X + D.card ≤ row.1) (col : Fin (sp.γ j)) :
    scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec) j row col = 0 := by
  obtain ⟨top, hblock⟩ :=
    scGen_scUpdateNoise_eq_assembleBlock_of_lt sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j hj
  rw [hblock]; simp only [assembleBlock_apply, packNoiseRows_apply]
  rw [dite_eq_right (by omega : ¬ row.1 < sp.α j)]
  by_cases h2 : row.1 < sp.β j
  · rw [dite_eq_left h2, dite_eq_right (by omega : ¬ row.1 - sp.α j < X),
      dite_eq_right (by omega : ¬ row.1 - sp.α j < X + D.card)]
  · rw [dite_eq_right h2]

/-- Active-block truncation: when `sp.α j` steps down by `1` per block and
`sp.α 0 + X + D.card ≤ sp.R_thresh + (G_act - 1)`, all blocks `j ≥ G_act` vanish identically. -/
theorem scGen_scUpdateNoise_zero_of_ge (hG_act_pos : 0 < G_act)
    (hα_step : ∀ j : Fin sp.G, sp.α j = sp.α ⟨0, sp.hG_pos⟩ - j.1)
    (hG_act_bound : sp.α ⟨0, sp.hG_pos⟩ + X + D.card ≤ sp.R_thresh + (G_act - 1))
    (Δ : Fin sp.L_msg → F) (Z_sec : ScSecNoise sp X G_act hG_act_le F)
    (j : Fin sp.G) (hj : G_act ≤ j.1) :
    scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec) j = 0 := by
  rcases j with ⟨jVal, hjG⟩; dsimp only at hj
  induction jVal using Nat.strong_induction_on with
  | ind jVal ih =>
    cases jVal with
    | zero => exfalso; omega
    | succ k =>
      have hk_ge : G_act - 1 ≤ k := by omega
      rw [scGen_def_succ, scUpdateNoise_def_succ, dite_eq_right (not_lt_of_ge hj)]
      have hrep_zero : (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp Δ
            (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec)
            ⟨r.1, r.isLt.trans hjG⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hjG r⟩ col) = 0 := by
        ext r col
        by_cases hr_act : G_act ≤ r.1
        · rw [ih r.1 r.2 (r.isLt.trans hjG) hr_act]; rfl
        · push Not at hr_act; let rG : Fin sp.G := ⟨r.1, r.isLt.trans hjG⟩
          have hαr_pos : 0 < sp.α rG := sp.hα_pos rG
          have hαr_eq : sp.α rG = sp.α ⟨0, sp.hG_pos⟩ - r.1 := hα_step rG
          have hrow_ge : sp.α rG + X + D.card ≤ sp.R_thresh + k - r.1 := by
            rw [hαr_eq]; dsimp [rG] at hαr_eq hαr_pos; omega
          exact scGen_scUpdateNoise_zero_rows_of_lt sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec
            rG hr_act hrow_ge col
      rw [hrep_zero, concatVec_zero, reshapeMat_zero]; exact assembleBlock_zero sp ⟨k + 1, hjG⟩

/-- Dropout servers `n ∈ D` observe `0` in every active block `j.1 < G_act`. -/
theorem scGen_scUpdateNoise_drop_zero_of_lt
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (Δ : Fin sp.L_msg → F) (Z_sec : ScSecNoise sp X G_act hG_act_le F)
    (j : Fin sp.G) (hj : j.1 < G_act) {n : Fin M_srv} (hn : n ∈ D) :
    (C * scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec) j) n = 0 := by
  obtain ⟨top, hblock⟩ :=
    scGen_scUpdateNoise_eq_assembleBlock_of_lt sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec j hj
  have hD_zero := mul_assembleBlock_zeroForceH sp Ω hβ_eq C D X hDX hC j top (Z_sec ⟨j.1, hj⟩)
  rw [← hblock] at hD_zero
  let idx : Fin D.card := (D.orderIsoOfFin rfl).symm ⟨n, hn⟩
  have hidx : D.orderEmbOfFin rfl idx = n := by
    change ((D.orderIsoOfFin rfl ((D.orderIsoOfFin rfl).symm ⟨n, hn⟩) : D) : Fin M_srv) = n; simp
  ext col
  simpa [Matrix.mul_apply, Matrix.submatrix_apply, hidx] using congrFun (congrFun hD_zero idx) col

/-- Dropout servers `n ∈ D` observe `0` across all blocks `j : Fin sp.G`. -/
theorem scGen_scUpdateNoise_drop_zero
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (hG_act_pos : 0 < G_act)
    (hα_step : ∀ j : Fin sp.G, sp.α j = sp.α ⟨0, sp.hG_pos⟩ - j.1)
    (hG_act_bound : sp.α ⟨0, sp.hG_pos⟩ + X + D.card ≤ sp.R_thresh + (G_act - 1))
    (Δ : Fin sp.L_msg → F) (Z_sec : ScSecNoise sp X G_act hG_act_le F)
    (j : Fin sp.G) {n : Fin M_srv} (hn : n ∈ D) :
    (C * scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec) j) n = 0 := by
  by_cases hj : j.1 < G_act
  · exact scGen_scUpdateNoise_drop_zero_of_lt sp Ω hβ_eq C D X hDX G_act hG_act_le hC Δ Z_sec j
      hj hn
  · push Not at hj
    rw [scGen_scUpdateNoise_zero_of_ge sp Ω hβ_eq C D X hDX G_act hG_act_le hG_act_pos hα_step
      hG_act_bound Δ Z_sec j hj, Matrix.mul_zero]; rfl

private lemma scGen_scUpdateNoise_zero_of_prefix_zero
    (Z_sec : ScSecNoise sp X G_act hG_act_le F)
    (k : ℕ) (hk : ∀ r : Fin G_act, r.1 < k → Z_sec r = 0)
    (r : ℕ) (hr_lt : r < k) (hr_act : r < G_act) :
    scGen sp 0 (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le 0 Z_sec)
      ⟨r, hr_act.trans_le hG_act_le⟩ = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      rw [scGen_def_zero, scUpdateNoise_def_zero, dite_eq_left hr_act]
      rw [hk ⟨0, hr_act⟩ hr_lt, reshapeMat_zero, zeroForceH_zero, packNoiseRows_zero]
      exact assembleBlock_zero sp ⟨0, sp.hG_pos⟩
    | succ m =>
      rw [scGen_def_succ, scUpdateNoise_def_succ, dite_eq_left hr_act]; dsimp only
      have hrep : (fun r' : Fin (m + 1) ↦ fun col ↦ scGen sp 0
            (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le 0 Z_sec)
            ⟨r'.1, r'.isLt.trans (hr_act.trans_le hG_act_le)⟩
            ⟨sp.R_thresh + m - r'.1, sp.hrep_bounds m (hr_act.trans_le hG_act_le) r'⟩ col) = 0 := by
        ext r' col; rw [ih r'.1 r'.2 (lt_trans r'.2 hr_lt) (lt_trans r'.2 hr_act)]; rfl
      rw [hrep, concatVec_zero, reshapeMat_zero, hk ⟨m + 1, hr_act⟩ hr_lt,
        zeroForceH_zero, packNoiseRows_zero]
      exact assembleBlock_zero sp ⟨m + 1, hr_act.trans_le hG_act_le⟩

private lemma scGen_scUpdateNoise_add_apply (Δ₁ Δ₂ : Fin sp.L_msg → F)
    (Z₁ Z₂ : ScSecNoise sp X G_act hG_act_le F) (j : Fin sp.G) :
    scGen sp (Δ₁ + Δ₂) (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le (Δ₁ + Δ₂) (Z₁ + Z₂)) j =
      scGen sp Δ₁ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₁ Z₁) j +
        scGen sp Δ₂ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ₂ Z₂) j := by
  rw [scUpdateNoise_add, scGen_add]

/-- Bijectivity of the $X$-security observation map `Z_sec ↦ Q(𝒳)` for any fixed increment `Δ`
and any `X`-subset `𝒳` of available servers (`Disjoint 𝒳 D`). -/
theorem scGen_scUpdateNoise_sec_bijective
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (𝒳 : Finset (Fin M_srv)) (hdisj : Disjoint 𝒳 D) (h𝒳 : 𝒳.card = X)
    (Δ : Fin sp.L_msg → F) :
    Function.Bijective
      (fun Z_sec : ScSecNoise sp X G_act hG_act_le F ↦ fun j : Fin G_act ↦
        (C.submatrix (𝒳.orderEmbOfFin h𝒳) id) *
          scGen sp Δ (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ Z_sec)
            ⟨j.1, j.2.trans_le hG_act_le⟩) := by
  classical
  let V := ScSecNoise sp X G_act hG_act_le F; let C_𝒳 := C.submatrix (𝒳.orderEmbOfFin h𝒳) id
  let Φ : (Fin sp.L_msg → F) → V → V := fun Δ' Z_sec j ↦
    C_𝒳 * scGen sp Δ' (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le Δ' Z_sec)
      ⟨j.1, j.2.trans_le hG_act_le⟩
  have hshift : Φ Δ = fun Z_sec ↦ Φ 0 Z_sec + Φ Δ 0 := by
    ext Z_sec j r col; dsimp [Φ]; conv_lhs => rw [← zero_add Δ, ← add_zero Z_sec]
    rw [scGen_scUpdateNoise_add_apply, Matrix.mul_add]; rfl
  let linΦ : V →ₗ[F] V :=
    { toFun := Φ 0
      map_add' := fun Z₁ Z₂ ↦ by
        ext j r col; dsimp [Φ]; conv_lhs => rw [← zero_add (0 : Fin sp.L_msg → F)]
        rw [scGen_scUpdateNoise_add_apply, Matrix.mul_add]; rfl
      map_smul' := fun a Z ↦ by
        ext j r col; have h0 : (0 : Fin sp.L_msg → F) = a • 0 := (smul_zero a).symm
        have hgen : scGen sp 0 (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le 0 (a • Z))
              ⟨j.1, j.2.trans_le hG_act_le⟩ =
            a • scGen sp 0 (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le 0 Z)
              ⟨j.1, j.2.trans_le hG_act_le⟩ := by
          conv_lhs => rw [h0, scUpdateNoise_smul, scGen_smul]
        dsimp [Φ]; rw [hgen, Matrix.mul_smul]; rfl }
  have hinj : Function.Injective linΦ := by
    rw [injective_iff_map_eq_zero]; intro Z_sec hΦ
    suffices hkey : ∀ (jVal : ℕ) (hj : jVal < G_act), Z_sec ⟨jVal, hj⟩ = 0 by
      ext j r col; exact congrFun (congrFun (hkey j.1 j.2) r) col
    intro jVal
    induction jVal using Nat.strong_induction_on with
    | ind jVal ih =>
      intro hj; let jAct : Fin G_act := ⟨jVal, hj⟩
      let jG : Fin sp.G := ⟨jVal, hj.trans_le hG_act_le⟩
      have hprefix : ∀ r : Fin G_act, r.1 < jVal → Z_sec r = 0 := fun r hr ↦ ih r.1 hr r.2
      let M_j := scGen sp 0 (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le 0 Z_sec) jG
      have hM_j_eq : M_j = assembleBlock sp jG 0 (packNoiseRows sp D X jG
          (Z_sec jAct) (zeroForceH sp Ω hβ_eq C D X hDX jG 0 (Z_sec jAct))) := by
        cases jVal with
        | zero =>
          change scGen sp 0 _ ⟨0, _⟩ = _
          rw [scGen_def_zero, scUpdateNoise_def_zero, dite_eq_left hj, reshapeMat_zero]
        | succ k =>
          change scGen sp 0 _ ⟨k + 1, _⟩ = _
          rw [scGen_def_succ, scUpdateNoise_def_succ, dite_eq_left hj]
          have hrep : (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp 0
                (scUpdateNoise sp Ω hβ_eq C D X hDX G_act hG_act_le 0 Z_sec)
                ⟨r.1, r.isLt.trans (hj.trans_le hG_act_le)⟩
                ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k (hj.trans_le hG_act_le) r⟩ col) = 0 := by
            ext r col
            rw [scGen_scUpdateNoise_zero_of_prefix_zero sp Ω hβ_eq C D X hDX G_act hG_act_le
              Z_sec (k + 1) hprefix r.1 r.2 (lt_trans r.2 hj)]; rfl
          simp only [hrep, concatVec_zero, reshapeMat_zero]; dsimp [jG, jAct]
      let 𝒳D := 𝒳 ∪ D
      have h𝒳D : 𝒳D.card = X + D.card := by rw [Finset.card_union_of_disjoint hdisj, h𝒳]
      have hmul_XD : (C.submatrix (𝒳D.orderEmbOfFin h𝒳D) id) * M_j = 0 := by
        ext a col; let n := 𝒳D.orderEmbOfFin h𝒳D a; change (∑ x, C n x * M_j x col) = 0
        rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem 𝒳D h𝒳D a) with hnX | hnD
        · let a' := (𝒳.orderIsoOfFin h𝒳).symm ⟨n, hnX⟩
          have ha' : 𝒳.orderEmbOfFin h𝒳 a' = n := by
            change ((𝒳.orderIsoOfFin h𝒳 ((𝒳.orderIsoOfFin h𝒳).symm ⟨n, hnX⟩) : 𝒳) : Fin M_srv) = n
            simp
          have hrow := congrFun (congrFun (congrFun hΦ jAct) a') col
          change (∑ x, C (𝒳.orderEmbOfFin h𝒳 a') x * M_j x col) = 0 at hrow; rwa [ha'] at hrow
        · have hdrop' := congrFun (scGen_scUpdateNoise_drop_zero_of_lt sp Ω hβ_eq C D X hDX G_act
            hG_act_le hC 0 Z_sec jG hj hnD) col
          rw [Matrix.mul_apply] at hdrop'; exact hdrop'
      let c := secZeroForceRowEmb sp Ω hβ_eq D X hDX jG
      have hzero : ∀ i : Fin (X + D.card),
          (0 : Matrix (Fin sp.R_rows) (Fin (sp.γ jG)) F) (c i) = 0 := fun _ ↦ rfl
      have heq : ∀ r : Fin sp.R_rows, r ∉ Set.range c → M_j r = 0 := fun r hr ↦ by
        ext col; rw [hM_j_eq]; simp only [assembleBlock_apply, packNoiseRows_apply]
        by_cases hα : r.1 < sp.α jG
        · rw [dite_eq_left hα]; rfl
        · rw [dite_eq_right hα]; by_cases hβ : r.1 < sp.β jG
          · rw [dite_eq_left hβ]; by_cases h1 : r.1 - sp.α jG < X
            · exfalso; exact hr ⟨⟨r.1 - sp.α jG, by omega⟩,
                Fin.ext (by change sp.α jG + (r.1 - sp.α jG) = r.1; omega)⟩
            · rw [dite_eq_right h1]; by_cases h2 : r.1 - sp.α jG < X + D.card
              · exfalso; exact hr ⟨⟨r.1 - sp.α jG, by omega⟩,
                  Fin.ext (by change sp.α jG + (r.1 - sp.α jG) = r.1; omega)⟩
              · rw [dite_eq_right h2]; rfl
          · rw [dite_eq_right hβ]; rfl
      have hsplit := matrix_mul_split_rows (C.submatrix (𝒳D.orderEmbOfFin h𝒳D) id) M_j 0
        c.injective hzero heq
      rw [hmul_XD, Matrix.mul_zero, add_zero, Matrix.submatrix_submatrix] at hsplit
      have hdet : IsUnit (C.submatrix (𝒳D.orderEmbOfFin h𝒳D) c).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hC (𝒳D.orderEmbOfFin h𝒳D).injective c.injective)
      have hsub_zero : M_j.submatrix c id = 0 := by
        have h := congrArg ((C.submatrix (𝒳D.orderEmbOfFin h𝒳D) c)⁻¹ * ·) hsplit
        simpa [Matrix.nonsing_inv_mul_cancel_left _ _ hdet] using h.symm
      ext i col; let idx : Fin (X + D.card) := ⟨i.1, by omega⟩
      have hi := congrFun (congrFun hsub_zero idx) col
      have hc_val : (c idx).1 = sp.α jG + i.1 := rfl
      have hβ_jG := hβ_eq jG; have hi_lt := i.2
      have hval : M_j (c idx) col = Z_sec jAct i col := by
        rw [hM_j_eq]; simp only [assembleBlock_apply, packNoiseRows_apply]
        have hα : ¬ (c idx).1 < sp.α jG := by omega
        have hβ : (c idx).1 < sp.β jG := by omega
        have h1 : (c idx).1 - sp.α jG < X := by omega
        rw [dite_eq_right hα, dite_eq_left hβ, dite_eq_left h1]
        have hfin : (⟨(c idx).1 - sp.α jG, h1⟩ : Fin X) = i := by ext; dsimp; omega
        rw [hfin]
      change Z_sec jAct i col = 0; rwa [← hval]
  have hbij0 : Function.Bijective (Φ 0) := ⟨hinj, linΦ.injective_iff_surjective.mp hinj⟩
  change Function.Bijective (Φ Δ); rw [hshift]; exact (Equiv.addRight (Φ Δ 0)).bijective.comp hbij0

end ScUpdate

end GenericUpdate

end Papers.arxiv_2511_08278
