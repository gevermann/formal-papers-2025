module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2512_23872.DisjunctConstruction
public import TauCeti.InformationTheory.Coding.Equivalence

/-!
# Chen–Bai–Wang Construction II and Equivalence-Class Correspondence

This module formalizes Construction `\label{construction:LDPC}` (Chen–Bai–Wang) and the first
proposition of Section `\label{sec:equivalence}` (non-equivalence, surgical matrix/puncturing
correspondence, and bijection between permutation equivalence classes of Construction I and
Construction II codes built from `[n, 2, n - 1]_q` Reed–Solomon codes) of `arXiv:2512.23872v1`.

## Main declarations

* `Papers.arxiv_2512_23872.IsProjectiveLineReps`,
  `Papers.arxiv_2512_23872.exists_isProjectiveLineReps`: partitioning `C \ {0}` for a
  `2`-dimensional `F`-linear code into `q + 1` projective lines (`construction:LDPC`).
* `Papers.arxiv_2512_23872.unitPowEquiv`, `Papers.arxiv_2512_23872.projectiveLineEquiv`:
  canonical bijections `Fin (q - 1) ≃ Fˣ` and `Fin (q + 1) × Fin (q - 1) ≃ {c : C // c ≠ 0}`.
* `Papers.arxiv_2512_23872.cbwDispersion`, `Papers.arxiv_2512_23872.cbwDispMatrix`,
  `Papers.arxiv_2512_23872.cbwHII`, `Papers.arxiv_2512_23872.cbwHII_block_isCirculant`,
  `Papers.arxiv_2512_23872.cbwHII_isQuasiCyclic_equiv`,
  `Papers.arxiv_2512_23872.not_prime_dvd_pow_sub_one`: the `(q - 1)`-fold matrix dispersion
  $H_{\mathrm{disp}}(W_{\mathrm{MDS}})$, its transpose $H_{\mathrm{II}}$, quasi-cyclic index
  `q - 1`, and coprimality `¬ p ∣ q - 1`.
* `Papers.arxiv_2512_23872.isEmpty_coordEquiv_mh_cbwHII`,
  `Papers.arxiv_2512_23872.mh_cbwHII_dimensions_ne`,
  `Papers.arxiv_2512_23872.cbwHII_eq_submatrix_ksMatrix`,
  `Papers.arxiv_2512_23872.mem_checkedBy_ksMatrix_iff_cbwHII`,
  `Papers.arxiv_2512_23872.ksMatrix_translation_aut`,
  `Papers.arxiv_2512_23872.isPermutationEquivalent_ksMatrix_iff_cbwHII`,
  `Papers.arxiv_2512_23872.permEquivSetoid`, `Papers.arxiv_2512_23872.mhRSClass`,
  `Papers.arxiv_2512_23872.cbwRSClass`, `Papers.arxiv_2512_23872.mhCbwEquivClassesEquiv`:
  non-equivalence of Construction I and Construction II, exact parity-extension/puncturing
  correspondence, and explicit bijection between permutation equivalence classes.

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{construction:LDPC}` (lines 486–494) and Section `\label{sec:equivalence}`, first
  proposition (lines 764–787).

## Formalization Notes

None.
-/

public section

open Matrix Finset
open scoped BigOperators LinearAlgebra.Projectivization

namespace Papers.arxiv_2512_23872

/-! ### 1. Chen–Bai–Wang Construction (`construction:LDPC`) -/

section ChenBaiWang

private lemma orderOf_primitive {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    orderOf α = q - 1 := by
  classical
  have hcard_u : Nat.card Fˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have htop : Nat.card (Subgroup.zpowers α) = q - 1 := by
    rw [hα, Subgroup.card_top, hcard_u]
  rwa [Nat.card_zpowers] at htop

private lemma pow_inj_of_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  have heq : a % orderOf g = b % orderOf g := pow_eq_pow_iff_modEq.mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq

/-- A tuple `w : Fin (q + 1) → {c : C // c ≠ 0}` is a system of projective line representatives
for `C : TauCeti.LinearCode F (Fin n)` if the `q + 1` nonzero vectors `w i` represent all
`1`-dimensional subspaces of `C` bijectively (`construction:LDPC`). -/
def IsProjectiveLineReps {F : Type*} [Field F] {n q : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0}) : Prop :=
  Function.Bijective fun i : Fin (q + 1) ↦ Projectivization.mk F (w i).1 (w i).2

/-- Unfolding `IsProjectiveLineReps`. -/
theorem isProjectiveLineReps_iff {F : Type*} [Field F] {n q : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0}) :
    IsProjectiveLineReps C w ↔
      Function.Bijective fun i : Fin (q + 1) ↦ Projectivization.mk F (w i).1 (w i).2 := Iff.rfl

/-- Every `2`-dimensional linear code `C` over a finite field `F` of cardinality `q` admits a
system of `q + 1` projective line representatives `w : Fin (q + 1) → {c : C // c ≠ 0}`. -/
theorem exists_isProjectiveLineReps {F : Type*} [Field F] [Fintype F] {n q : ℕ}
    (hcard : Fintype.card F = q) (C : TauCeti.LinearCode F (Fin n))
    (hk : Module.finrank F C = 2) :
    ∃ w : Fin (q + 1) → {c : C // c ≠ 0}, IsProjectiveLineReps C w := by
  classical
  have hP : Nat.card (ℙ F C) = q + 1 := by
    rw [Projectivization.card_of_finrank_two F C hk, Nat.card_eq_fintype_card, hcard]
  let _ : Fintype (ℙ F C) := Fintype.ofFinite (ℙ F C)
  have hcardP : Fintype.card (ℙ F C) = q + 1 := by
    rwa [← Nat.card_eq_fintype_card]
  let e : Fin (q + 1) ≃ ℙ F C := (Fintype.equivFinOfCardEq hcardP).symm
  let w : Fin (q + 1) → {c : C // c ≠ 0} := fun i ↦ ⟨(e i).rep, (e i).rep_ne_zero⟩
  refine ⟨w, ?_⟩
  have hfun : (fun i : Fin (q + 1) ↦ Projectivization.mk F (w i).1 (w i).2) = e := by
    funext i
    exact Projectivization.mk_rep (e i)
  rw [isProjectiveLineReps_iff, hfun]
  exact e.bijective

/-- For a primitive element `α : Fˣ` (`Subgroup.zpowers α = ⊤`) of a finite field `F` of
cardinality `q`, the canonical exponent bijection `Fin (q - 1) ≃ Fˣ` sending `t ↦ α ^ t`. -/
noncomputable def unitPowEquiv {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    Fin (q - 1) ≃ Fˣ := by
  classical
  have hord := orderOf_primitive hcard hα
  have hinj : Function.Injective (fun t : Fin (q - 1) ↦ α ^ (t : ℕ)) := fun t₁ t₂ h ↦
    Fin.ext (pow_inj_of_lt_orderOf (by omega : (t₁ : ℕ) < orderOf α)
      (by omega : (t₂ : ℕ) < orderOf α) h)
  have hbij : Function.Bijective (fun t : Fin (q - 1) ↦ α ^ (t : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_units, hcard]⟩
  exact Equiv.ofBijective _ hbij

/-- Evaluation of `unitPowEquiv`. -/
@[simp]
theorem unitPowEquiv_apply {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (t : Fin (q - 1)) :
    unitPowEquiv hcard hα t = α ^ (t : ℕ) := (rfl)

/-- The canonical bijection `Fin (q + 1) × Fin (q - 1) ≃ {c : C // c ≠ 0}` sending
`(i, s) ↦ (α ^ s : F) • w i` induced by a system `w` of projective line representatives. -/
noncomputable def projectiveLineEquiv {F : Type*} [Field F] [Fintype F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {C : TauCeti.LinearCode F (Fin n)} {w : Fin (q + 1) → {c : C // c ≠ 0}}
    (hw : IsProjectiveLineReps C w) :
    Fin (q + 1) × Fin (q - 1) ≃ {c : C // c ≠ 0} := by
  classical
  let f : Fin (q + 1) × Fin (q - 1) → {c : C // c ≠ 0} :=
    fun p ↦ ⟨((α ^ (p.2 : ℕ) : Fˣ) : F) • (w p.1).1,
      smul_ne_zero (Units.ne_zero _) (w p.1).2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ h
      have hval : ((α ^ (p₁.2 : ℕ) : Fˣ) : F) • (w p₁.1).1 =
          ((α ^ (p₂.2 : ℕ) : Fˣ) : F) • (w p₂.1).1 := congrArg Subtype.val h
      have hmk : Projectivization.mk F (w p₁.1).1 (w p₁.1).2 =
          Projectivization.mk F (w p₂.1).1 (w p₂.1).2 := by
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨(α ^ (p₁.2 : ℕ))⁻¹ * α ^ (p₂.2 : ℕ), ?_⟩
        rw [Units.smul_def, Units.val_mul, mul_smul, ← hval, ← mul_smul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      have hi : p₁.1 = p₂.1 := hw.1 hmk
      have hval' : ((α ^ (p₁.2 : ℕ) : Fˣ) : F) • (w p₂.1).1 =
          ((α ^ (p₂.2 : ℕ) : Fˣ) : F) • (w p₂.1).1 := by
        simpa [hi] using hval
      have hsc : ((α ^ (p₁.2 : ℕ) : Fˣ) : F) = ((α ^ (p₂.2 : ℕ) : Fˣ) : F) :=
        smul_left_injective F (w p₂.1).2 hval'
      have hs : p₁.2 = p₂.2 := (unitPowEquiv hcard hα).injective (Units.ext hsc)
      exact Prod.ext hi hs
    · intro c
      obtain ⟨i, hi⟩ := hw.2 (Projectivization.mk F c.1 c.2)
      obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F (w i).1 c.1 (w i).2 c.2).mp hi
      let s := (unitPowEquiv hcard hα).symm u⁻¹
      refine ⟨(i, s), Subtype.ext ?_⟩
      change ((unitPowEquiv hcard hα s : Fˣ) : F) • (w i).1 = c.1
      rw [Equiv.apply_symm_apply]
      have h1 : (u : F) • c.1 = (w i).1 := by simpa [Units.smul_def] using hu
      rw [← h1, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  exact Equiv.ofBijective f hbij

/-- Evaluation of `projectiveLineEquiv`. -/
@[simp]
theorem projectiveLineEquiv_apply {F : Type*} [Field F] [Fintype F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {C : TauCeti.LinearCode F (Fin n)} {w : Fin (q + 1) → {c : C // c ≠ 0}}
    (hw : IsProjectiveLineReps C w) (i : Fin (q + 1)) (s : Fin (q - 1)) :
    (projectiveLineEquiv hcard hα hw (i, s)).1 = ((α ^ (s : ℕ) : Fˣ) : F) • (w i).1 := (rfl)

/-- The `(q - 1)`-fold binary matrix dispersion (`construction:LDPC`) sending `0 : F` to the
`(q - 1) × (q - 1)` zero matrix and `α^t` to the right-shifted circulant permutation matrix whose
row `0` has its `1` in column `t` (so entry `(s, m)` is `1` iff `(s + t) % (q - 1) = m`). -/
noncomputable def cbwDispersion {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (x : F) :
    Matrix (Fin (q - 1)) (Fin (q - 1)) (ZMod 2) :=
  if hx : x = 0 then 0
  else
    let t := (unitPowEquiv hcard hα).symm (Units.mk0 x hx)
    Matrix.of fun s m : Fin (q - 1) ↦ if (s.1 + t.1) % (q - 1) = m.1 then (1 : ZMod 2) else 0

/-- Entry formula for `cbwDispersion`: entry `(s, m)` is `1` iff `(α ^ s : F) * x = (α ^ m : F)`. -/
theorem cbwDispersion_apply_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (x : F) (s m : Fin (q - 1)) :
    cbwDispersion hcard hα x s m =
      if ((α ^ (s : ℕ) : Fˣ) : F) * x = ((α ^ (m : ℕ) : Fˣ) : F) then (1 : ZMod 2) else 0 := by
  have hord := orderOf_primitive hcard hα
  have hq1 : 0 < q - 1 := by
    have h2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
    omega
  by_cases hx : x = 0
  · subst hx
    simp only [cbwDispersion, ↓reduceDIte, Matrix.zero_apply, mul_zero]
    have hne : (0 : F) ≠ ((α ^ (m : ℕ) : Fˣ) : F) := (Units.ne_zero _).symm
    rw [ite_eq_right hne]
  · simp only [cbwDispersion, hx, ↓reduceDIte, Matrix.of_apply]
    set t := (unitPowEquiv hcard hα).symm (Units.mk0 x hx)
    have ht_eq : ((α ^ (t : ℕ) : Fˣ) : F) = x :=
      congrArg Units.val (Equiv.apply_symm_apply (unitPowEquiv hcard hα) (Units.mk0 x hx))
    have hiff : (s.1 + t.1) % (q - 1) = m.1 ↔
        ((α ^ (s : ℕ) : Fˣ) : F) * x = ((α ^ (m : ℕ) : Fˣ) : F) := by
      rw [← ht_eq, ← Units.val_mul, ← pow_add, Units.ext_iff.symm]
      have hpow_mod : α ^ (s.1 + t.1) = α ^ ((s.1 + t.1) % (q - 1)) := by
        have hpm := pow_mod_orderOf α (s.1 + t.1)
        rw [hord] at hpm
        exact hpm.symm
      rw [hpow_mod]
      constructor
      · intro h; rw [h]
      · intro h
        have h1 : (s.1 + t.1) % (q - 1) < orderOf α := by
          have := Nat.mod_lt (s.1 + t.1) hq1
          omega
        exact pow_inj_of_lt_orderOf h1 (by omega : m.1 < orderOf α) h
    by_cases h : (s.1 + t.1) % (q - 1) = m.1
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Each `(q - 1) × (q - 1)` dispersion block transpose equals `0` or a shifted identity matrix
`shiftedId (ZMod 2) (q - 1) t`. -/
theorem cbwDispersion_eq_circulant_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (x : F) :
    (cbwDispersion hcard hα x)ᵀ =
      if hx : x = 0 then (0 : Matrix (Fin (q - 1)) (Fin (q - 1)) (ZMod 2))
      else
        shiftedId (ZMod 2) (q - 1)
          ((unitPowEquiv hcard hα).symm (Units.mk0 x hx) : ℕ) := by
  by_cases hx : x = 0
  · simp [cbwDispersion, hx]
  · simp only [cbwDispersion, hx, ↓reduceDIte]
    ext m s
    simp [Matrix.transpose_apply, shiftedId_apply]

/-- The Chen–Bai–Wang dispersed matrix `H_{\mathrm{disp}}(W_{\mathrm{MDS}})` (`construction:LDPC`),
of size `(Fin (q + 1) × Fin (q - 1)) × (Fin n × Fin (q - 1))`. -/
noncomputable def cbwDispMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0}) :
    Matrix (Fin (q + 1) × Fin (q - 1)) (Fin n × Fin (q - 1)) (ZMod 2) :=
  Matrix.of fun ⟨i, s⟩ ⟨j, m⟩ ↦ cbwDispersion hcard hα ((w i).1.1 j) s m

/-- The Chen–Bai–Wang parity-check matrix `H_{\mathrm{II}} = H_{\mathrm{disp}}(W_{\mathrm{MDS}})^T`
(`construction:LDPC`), of size `(Fin n × Fin (q - 1)) × (Fin (q + 1) × Fin (q - 1))`. -/
noncomputable def cbwHII {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0}) :
    Matrix (Fin n × Fin (q - 1)) (Fin (q + 1) × Fin (q - 1)) (ZMod 2) :=
  (cbwDispMatrix hcard hα C w)ᵀ

/-- Entry formula for `cbwHII`. -/
@[simp]
theorem cbwHII_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0})
    (j : Fin n) (m : Fin (q - 1)) (i : Fin (q + 1)) (s : Fin (q - 1)) :
    cbwHII hcard hα C w (j, m) (i, s) = cbwDispersion hcard hα ((w i).1.1 j) s m := (rfl)

/-- Every `(j, i)` block of `cbwHII` is a `(q - 1) × (q - 1)` circulant matrix (`Matrix.circulant`,
line 493 of `arXiv:2512.23872v1`). -/
theorem cbwHII_block_isCirculant {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0})
    (j : Fin n) (i : Fin (q + 1)) :
    ∃ v : Fin (q - 1) → ZMod 2,
      (Matrix.of fun m s : Fin (q - 1) ↦ cbwHII hcard hα C w (j, m) (i, s)) =
        Matrix.circulant v := by
  have hblk : (Matrix.of fun m s : Fin (q - 1) ↦ cbwHII hcard hα C w (j, m) (i, s)) =
      (cbwDispersion hcard hα ((w i).1.1 j))ᵀ := rfl
  rw [hblk, cbwDispersion_eq_circulant_transpose]
  split_ifs with hx
  · refine ⟨0, ?_⟩
    ext m s; simp [Matrix.circulant_apply]
  · rw [shiftedId_eq_circulant]
    exact ⟨_, rfl⟩

/-- The binary code checked by `cbwHII` is permutation-equivalent to a quasi-cyclic code on
`Fin ((q - 1) * (q + 1))` with shifting constraint `q + 1` (i.e., index `q - 1`, line 493 of
`arXiv:2512.23872v1`). -/
theorem cbwHII_isQuasiCyclic_equiv {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0}) :
    ∃ D : TauCeti.LinearCode (ZMod 2) (Fin ((q - 1) * (q + 1))),
      TauCeti.IsPermutationEquivalent (cbwHII hcard hα C w).checkedBy D ∧
        TauCeti.IsQuasiCyclicCode (q + 1) D := by
  have hq1 : 0 < q - 1 := by
    have h2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
    omega
  have _ : NeZero (q - 1) := ⟨Nat.ne_of_gt hq1⟩
  have _ : NeZero ((q - 1) * (q + 1)) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt hq1) (Nat.succ_ne_zero q)⟩
  let eCol : Fin (q + 1) × Fin (q - 1) ≃ Fin ((q - 1) * (q + 1)) :=
    (Equiv.prodComm (Fin (q + 1)) (Fin (q - 1))).trans finProdFinEquiv
  let H' := Matrix.reindex (Equiv.refl (Fin n × Fin (q - 1))) eCol (cbwHII hcard hα C w)
  refine ⟨H'.checkedBy, ?_, ?_⟩
  · rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨eCol, ?_⟩
    rw [checkedBy_reindex]
  · rw [TauCeti.isQuasiCyclicCode_iff]
    intro v hv
    have hshift_prod : ∀ (s : Fin (q - 1)) (i : Fin (q + 1)),
        ((TauCeti.cyclicShiftPerm ((q - 1) * (q + 1))) ^ (q + 1)).symm (eCol (i, s)) =
          eCol (i, (TauCeti.cyclicShiftPerm (q - 1)).symm s) := by
      intro s i
      have hpow_val : ∀ (k : ℕ) (x : Fin ((q - 1) * (q + 1))),
          (((TauCeti.cyclicShiftPerm ((q - 1) * (q + 1))) ^ k) x : ℕ) =
            ((x : ℕ) + k) % ((q - 1) * (q + 1)) := by
        intro k x
        induction k with
        | zero => simp [Nat.mod_eq_of_lt x.2]
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih,
            Nat.mod_add_mod, Nat.add_assoc]
      apply ((TauCeti.cyclicShiftPerm ((q - 1) * (q + 1))) ^ (q + 1)).injective
      rw [Equiv.apply_symm_apply]
      ext
      rw [hpow_val]
      change (finProdFinEquiv (s, i) : ℕ) =
        ((finProdFinEquiv ((TauCeti.cyclicShiftPerm (q - 1)).symm s, i) : ℕ) + (q + 1)) %
          ((q - 1) * (q + 1))
      have hfp : ∀ (a : Fin (q - 1)) (b : Fin (q + 1)),
          (finProdFinEquiv (a, b) : ℕ) = a.1 * (q + 1) + b.1 := fun a b ↦ by
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        ring
      rw [hfp, hfp, TauCeti.cyclicShiftPerm_symm_apply_val]
      have hs : s.1 < q - 1 := s.2
      have hi : i.1 < q + 1 := i.2
      have hmod_s : (s.1 + (q - 1 - 1)) % (q - 1) * (q + 1) + i.1 + (q + 1) =
          (((s.1 + (q - 1 - 1)) % (q - 1) + 1) * (q + 1) + i.1) := by ring
      rw [hmod_s]
      by_cases hs0 : s.1 = 0
      · rw [hs0, zero_add, Nat.mod_eq_of_lt (by omega : q - 1 - 1 < q - 1)]
        have h1 : (q - 1 - 1 + 1) * (q + 1) + i.1 = (q - 1) * (q + 1) + i.1 := by
          have : q - 1 - 1 + 1 = q - 1 := by omega
          rw [this]
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by nlinarith : i.1 < (q - 1) * (q + 1)),
          zero_mul, zero_add]
      · have h2 : (s.1 + (q - 1 - 1)) % (q - 1) = s.1 - 1 := by
          have heq : s.1 + (q - 1 - 1) = (q - 1) + (s.1 - 1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2, show s.1 - 1 + 1 = s.1 by omega,
          Nat.mod_eq_of_lt (by nlinarith : s.1 * (q + 1) + i.1 < (q - 1) * (q + 1))]
    rw [Matrix.mem_checkedBy_iff] at hv ⊢
    ext ⟨j, m⟩
    have hv_row := congrFun hv (j, (TauCeti.cyclicShiftPerm (q - 1)).symm m)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv_row ⊢
    rw [← eCol.sum_comp] at hv_row ⊢
    rw [← hv_row]
    let σ : Equiv.Perm (Fin (q + 1) × Fin (q - 1)) :=
      Equiv.prodCongr (Equiv.refl _) (TauCeti.cyclicShiftPerm (q - 1)).symm
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun ⟨i, s⟩ _ ↦ ?_
    have hpow_vec : (((TauCeti.cyclicShiftEquiv (ZMod 2) ((q - 1) * (q + 1))) ^ (q + 1)) v)
        (eCol (σ.symm (i, s))) = v (eCol (i, s)) := by
      have hpow_app : ∀ (k : ℕ) (w : Fin ((q - 1) * (q + 1)) → ZMod 2)
          (x : Fin ((q - 1) * (q + 1))),
          (((TauCeti.cyclicShiftEquiv (ZMod 2) ((q - 1) * (q + 1))) ^ k) w) x =
            w (((TauCeti.cyclicShiftPerm ((q - 1) * (q + 1))) ^ k).symm x) := by
        intro k w x
        induction k generalizing x with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_apply, ih]
          rfl
      rw [hpow_app]
      have hσ : σ.symm (i, s) = (i, TauCeti.cyclicShiftPerm (q - 1) s) := rfl
      rw [hσ, hshift_prod, Equiv.symm_apply_apply]
    rw [hpow_vec]
    congr 1
    simp only [H', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_apply_apply, cbwHII_apply]
    have hσ2 : σ.symm (i, s) = (i, TauCeti.cyclicShiftPerm (q - 1) s) := rfl
    rw [hσ2]
    change cbwDispersion hcard hα ((w i).1.1 j) (TauCeti.cyclicShiftPerm (q - 1) s) m =
      cbwDispersion hcard hα ((w i).1.1 j) s ((TauCeti.cyclicShiftPerm (q - 1)).symm m)
    rw [cbwDispersion_apply_eq_ite, cbwDispersion_apply_eq_ite]
    have hpow_succ : ∀ u : Fin (q - 1),
        ((α ^ ((TauCeti.cyclicShiftPerm (q - 1) u : Fin (q - 1)) : ℕ) : Fˣ) : F) =
          (α : F) * ((α ^ (u : ℕ) : Fˣ) : F) := by
      intro u
      have hord := orderOf_primitive hcard hα
      rw [TauCeti.cyclicShiftPerm_apply_val]
      have hpm : α ^ ((u : ℕ) + 1) = α ^ (((u : ℕ) + 1) % (q - 1)) := by
        have h := pow_mod_orderOf α ((u : ℕ) + 1)
        rw [hord] at h
        exact h.symm
      rw [← hpm, pow_succ', Units.val_mul]
    have hpow_m : ((α ^ (m : ℕ) : Fˣ) : F) =
        (α : F) *
          ((α ^ (((TauCeti.cyclicShiftPerm (q - 1)).symm m : Fin (q - 1)) : ℕ) : Fˣ) : F) := by
      simpa using hpow_succ ((TauCeti.cyclicShiftPerm (q - 1)).symm m)
    rw [hpow_succ s, hpow_m, mul_assoc]
    have hiff : (α : F) * (((α ^ (s : ℕ) : Fˣ) : F) * (w i).1.1 j) =
        (α : F) * ((α ^ (((TauCeti.cyclicShiftPerm (q - 1)).symm m : Fin (q - 1)) : ℕ) : Fˣ) : F) ↔
        ((α ^ (s : ℕ) : Fˣ) : F) * (w i).1.1 j =
          ((α ^ (((TauCeti.cyclicShiftPerm (q - 1)).symm m : Fin (q - 1)) : ℕ) : Fˣ) : F) :=
      mul_right_inj' (Units.ne_zero α)
    by_cases h : ((α ^ (s : ℕ) : Fˣ) : F) * (w i).1.1 j =
        ((α ^ (((TauCeti.cyclicShiftPerm (q - 1)).symm m : Fin (q - 1)) : ℕ) : Fˣ) : F)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- For a prime `p` and `1 ≤ r`, `p` does not divide `p ^ r - 1` (line 493 of
`arXiv:2512.23872v1`), distinguishing the quasi-cyclic index `q - 1` of Construction II from the
index `p` of Construction I. -/
theorem not_prime_dvd_pow_sub_one {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) : ¬ (p ∣ p ^ r - 1) := by
  intro hdvd
  have hp_pow : p ∣ p ^ r := dvd_pow_self p (by omega)
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hsub : p ^ r - (p ^ r - 1) = 1 := by omega
  have hdvd1 : p ∣ 1 := by
    rw [← hsub]
    exact Nat.dvd_sub hp_pow hdvd
  exact hp.not_dvd_one hdvd1

end ChenBaiWang

/-! ### 2. Non-Equivalence and Equivalence-Class Bijection (Section `sec:equivalence`) -/

section NonEquivalenceAndBijection

/-- Construction I produces binary codes of block length `q ^ 2` (`k = 2`), whereas Construction II
produces binary codes of block length `(q + 1) * (q - 1) = q ^ 2 - 1 ≠ q ^ 2`, so no coordinate
bijection exists between them (Proposition in Section `sec:equivalence`, lines 764–769). -/
theorem isEmpty_coordEquiv_mh_cbwHII {q : ℕ} (hq : 1 ≤ q) :
    IsEmpty (Fin (q ^ 2) ≃ Fin ((q + 1) * (q - 1))) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin] at hcard
  have hne : q ^ 2 ≠ (q + 1) * (q - 1) := by
    have hmul : (q + 1) * (q - 1) + 1 = q ^ 2 := by
      zify [hq]; ring
    omega
  exact hne hcard

/-- Distinct parity-check matrix dimensions for Construction I (`n * q × q ^ 2`) versus
Construction II (`n * (q - 1) × ((q + 1) * (q - 1))`). -/
theorem mh_cbwHII_dimensions_ne {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    n * q ≠ n * (q - 1) ∧ q ^ 2 ≠ (q + 1) * (q - 1) := by
  constructor
  · have : n * (q - 1) + n = n * q := by zify [hq]; ring
    omega
  · have : (q + 1) * (q - 1) + 1 = q ^ 2 := by zify [hq]; ring
    omega

/-- Surgical submatrix correspondence (lines 779–786): under `projectiveLineEquiv` on columns and
`unitPowEquiv` on nonzero field symbols, `cbwHII` equals the submatrix of `ksMatrix C` obtained by
deleting the `0 : C` column and deleting the `0 : F` row in each of the `n` coordinate blocks. -/
theorem cbwHII_eq_submatrix_ksMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) (w : Fin (q + 1) → {c : C // c ≠ 0})
    (hw : IsProjectiveLineReps C w) :
    cbwHII hcard hα C w =
      (ksMatrix C).submatrix
        (fun p : Fin n × Fin (q - 1) ↦ (p.1, (unitPowEquiv hcard hα p.2 : F)))
        (fun p : Fin (q + 1) × Fin (q - 1) ↦ (projectiveLineEquiv hcard hα hw p).1) := by
  ext ⟨j, m⟩ ⟨i, s⟩
  simp only [cbwHII_apply, Matrix.submatrix_apply, ksMatrix_apply, unitPowEquiv_apply,
    projectiveLineEquiv_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  exact cbwDispersion_apply_eq_ite hcard hα ((w i).1.1 j) s m

/-- Exact parity-extension / puncturing characterization (lines 779–786): for `1 ≤ n`, a binary
word `x : C → ZMod 2` lies in `(ksMatrix C).checkedBy` if and only if its restriction to nonzero
codewords lies in `(cbwHII hcard hα C w).checkedBy` (transferred via `projectiveLineEquiv`) AND
its zero-codeword bit equals the parity of the nonzero coordinates `x 0 = ∑ c ≠ 0, x c`. -/
theorem mem_checkedBy_ksMatrix_iff_cbwHII {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n q : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = q) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C : TauCeti.LinearCode F (Fin n)) [Fintype C]
    (w : Fin (q + 1) → {c : C // c ≠ 0}) (hw : IsProjectiveLineReps C w) (x : C → ZMod 2) :
    x ∈ (ksMatrix C).checkedBy ↔
      (fun p ↦ x (projectiveLineEquiv hcard hα hw p).1) ∈ (cbwHII hcard hα C w).checkedBy ∧
        x 0 = ∑ p : Fin (q + 1) × Fin (q - 1), x (projectiveLineEquiv hcard hα hw p).1 := by
  classical
  let eCol := projectiveLineEquiv hcard hα hw
  have hsum_split : ∀ (f : C → ZMod 2),
      (∑ c : C, f c) = f 0 + ∑ p : Fin (q + 1) × Fin (q - 1), f (eCol p).1 := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : C))]
    congr 1
    have hsub : (∑ c ∈ Finset.univ.erase (0 : C), f c) = ∑ c : {c : C // c ≠ 0}, f c.1 :=
      Finset.sum_subtype (Finset.univ.erase (0 : C)) (fun c ↦ by simp) f
    rw [hsub, ← Equiv.sum_comp eCol]
  have hmul_nz : ∀ (j : Fin n) (m : Fin (q - 1)),
      (ksMatrix C *ᵥ x) (j, ((α ^ (m : ℕ) : Fˣ) : F)) =
        (cbwHII hcard hα C w *ᵥ fun p ↦ x (eCol p).1) (j, m) := by
    intro j m
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum_split]
    have h0 : ksMatrix C (j, ((α ^ (m : ℕ) : Fˣ) : F)) 0 = 0 := by
      simp only [ksMatrix_apply, Submodule.coe_zero, Pi.zero_apply]
      rw [ite_eq_right (Units.ne_zero _).symm]
    rw [h0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    exact (congrFun (congrFun (cbwHII_eq_submatrix_ksMatrix hcard hα C w hw) (j, m)) p).symm
  have hrow_sum : ∀ (j : Fin n),
      (∑ β : F, (ksMatrix C *ᵥ x) (j, β)) = ∑ c : C, x c := by
    intro j
    simp only [Matrix.mulVec, dotProduct, ksMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ (c.1 j) fun _ ↦ (1 : ZMod 2)]
    simp
  have hrow_split : ∀ (j : Fin n),
      (∑ β : F, (ksMatrix C *ᵥ x) (j, β)) =
        (ksMatrix C *ᵥ x) (j, 0) +
          ∑ m : Fin (q - 1), (ksMatrix C *ᵥ x) (j, ((α ^ (m : ℕ) : Fˣ) : F)) := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    congr 1
    have hsub1 : (∑ β ∈ Finset.univ.erase (0 : F), (ksMatrix C *ᵥ x) (j, β)) =
        ∑ b : {β : F // β ≠ 0}, (ksMatrix C *ᵥ x) (j, b.1) :=
      Finset.sum_subtype (Finset.univ.erase (0 : F)) (fun β ↦ by simp)
        (fun β ↦ (ksMatrix C *ᵥ x) (j, β))
    let eU : Fˣ ≃ {β : F // β ≠ 0} :=
      { toFun := fun u ↦ ⟨u.1, Units.ne_zero u⟩
        invFun := fun b ↦ Units.mk0 b.1 b.2
        left_inv := fun u ↦ Units.ext rfl
        right_inv := fun b ↦ Subtype.ext rfl }
    rw [hsub1, ← Equiv.sum_comp eU (fun b : {β : F // β ≠ 0} ↦ (ksMatrix C *ᵥ x) (j, b.1)),
      ← Equiv.sum_comp (unitPowEquiv hcard hα)]
    rfl
  constructor
  · intro hx
    rw [Matrix.mem_checkedBy_iff] at hx
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_checkedBy_iff]
      ext ⟨j, m⟩
      rw [← hmul_nz j m, hx]
      rfl
    · have h0 := hrow_sum ⟨0, hn⟩
      have hzero : (∑ β : F, (ksMatrix C *ᵥ x) (⟨0, hn⟩, β)) = 0 := by simp [hx]
      rw [hzero, hsum_split] at h0
      have hchar : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hchar _ _ h0.symm
  · rintro ⟨hcbw, hpar⟩
    rw [Matrix.mem_checkedBy_iff] at hcbw ⊢
    ext ⟨j, β⟩
    by_cases hβ : β = 0
    · subst hβ
      have htot := hrow_split j
      rw [hrow_sum j, hsum_split] at htot
      have hnz0 : (∑ m : Fin (q - 1), (ksMatrix C *ᵥ x) (j, ((α ^ (m : ℕ) : Fˣ) : F))) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hmul_nz j m, hcbw]
        rfl
      have hpar0 : x 0 + ∑ p : Fin (q + 1) × Fin (q - 1), x (eCol p).1 = 0 := by
        rw [hpar]
        exact CharTwo.add_self_eq_zero _
      rw [hpar0, hnz0, add_zero] at htot
      exact htot.symm
    · let m := (unitPowEquiv hcard hα).symm (Units.mk0 β hβ)
      have hβm : β = ((α ^ (m : ℕ) : Fˣ) : F) :=
        (congrArg Units.val (Equiv.apply_symm_apply (unitPowEquiv hcard hα)
          (Units.mk0 β hβ))).symm
      rw [hβm, hmul_nz j m, hcbw]
      rfl

/-- Translation invariance of `(ksMatrix C).checkedBy`: for every `d : C`, shifting codeword
coordinates by `c ↦ c + d` defines an automorphism in `TauCeti.permutationAut` of
`(ksMatrix C).checkedBy`. -/
theorem ksMatrix_translation_aut {F ι : Type*} [Ring F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) [Fintype C] (d : C) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight d).symm ∈
      TauCeti.permutationAut (ksMatrix C).checkedBy := by
  rw [TauCeti.mem_permutationAut]
  refine ⟨TauCeti.funCongrLeft_mem_permutationGroup (Equiv.addRight d), ?_⟩
  let eRow' : ι × F ≃ ι × F :=
    { toFun := fun p ↦ (p.1, p.2 + d.1 p.1)
      invFun := fun p ↦ (p.1, p.2 - d.1 p.1)
      left_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun p ↦ Prod.ext rfl (sub_add_cancel _ _) }
  have hre : Matrix.reindex eRow' (Equiv.addRight d) (ksMatrix C) = ksMatrix C := by
    ext ⟨i, β⟩ c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ksMatrix_apply, eRow',
      Equiv.coe_fn_symm_mk, Equiv.addRight_symm_apply]
    have hiff : (c + -d).1 i = β - d.1 i ↔ c.1 i = β := by
      change c.1 i + -d.1 i = β - d.1 i ↔ c.1 i = β
      rw [← sub_eq_add_neg]
      exact sub_left_inj
    by_cases h : c.1 i = β
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hchk := checkedBy_reindex (ksMatrix C) eRow' (Equiv.addRight d)
  rw [hre] at hchk
  exact hchk.symm

/-- Bijection criterion for permutation equivalence (Proposition in Section `sec:equivalence`,
lines 766–767): for any two `2`-dimensional `[n, 2]_q` codes `C₁, C₂` (`1 ≤ n`), their
Construction I binary codes `(ksMatrix C₁).checkedBy` and `(ksMatrix C₂).checkedBy` are
permutation equivalent if and only if their Construction II binary codes `(cbwHII ... C₁ ...)` and
`(cbwHII ... C₂ ...)` are permutation equivalent. -/
theorem isPermutationEquivalent_ksMatrix_iff_cbwHII {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n q : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = q)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (C₁ C₂ : TauCeti.LinearCode F (Fin n)) [Fintype C₁] [Fintype C₂]
    (w₁ : Fin (q + 1) → {c : C₁ // c ≠ 0}) (hw₁ : IsProjectiveLineReps C₁ w₁)
    (w₂ : Fin (q + 1) → {c : C₂ // c ≠ 0}) (hw₂ : IsProjectiveLineReps C₂ w₂) :
    TauCeti.IsPermutationEquivalent (ksMatrix C₁).checkedBy (ksMatrix C₂).checkedBy ↔
      TauCeti.IsPermutationEquivalent
        (cbwHII hcard hα C₁ w₁).checkedBy (cbwHII hcard hα C₂ w₂).checkedBy := by
  let e₁ := projectiveLineEquiv hcard hα hw₁
  let e₂ := projectiveLineEquiv hcard hα hw₂
  constructor
  · intro h
    rw [TauCeti.isPermutationEquivalent_iff] at h ⊢
    obtain ⟨σ, hσ⟩ := h
    let d : C₂ := σ 0
    have hd_aut := ksMatrix_translation_aut C₂ (-d)
    rw [TauCeti.mem_permutationAut] at hd_aut
    let τ : C₁ ≃ C₂ := σ.trans (Equiv.addRight (-d))
    have hτ0 : τ 0 = 0 := by simp [τ, d]
    have hτ_map : (ksMatrix C₁).checkedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) τ.symm).toLinearMap =
        (ksMatrix C₂).checkedBy := by
      have hcomp : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) τ.symm).toLinearMap =
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight (-d)).symm).toLinearMap.comp
            (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap := by
        ext x c; rfl
      rw [hcomp, Submodule.map_comp, hσ, hd_aut.2]
    let τ_nz : {c : C₁ // c ≠ 0} ≃ {c : C₂ // c ≠ 0} :=
      { toFun := fun c ↦ ⟨τ c.1, fun h0 ↦ c.2 (τ.injective (h0.trans hτ0.symm))⟩
        invFun := fun c ↦ ⟨τ.symm c.1, fun h0 ↦ c.2 (by
          have h1 : τ (τ.symm c.1) = τ 0 := congrArg τ h0
          rwa [Equiv.apply_symm_apply, hτ0] at h1)⟩
        left_inv := fun c ↦ Subtype.ext (τ.symm_apply_apply c.1)
        right_inv := fun c ↦ Subtype.ext (τ.apply_symm_apply c.1) }
    let π : Fin (q + 1) × Fin (q - 1) ≃ Fin (q + 1) × Fin (q - 1) :=
      (e₁.trans τ_nz).trans e₂.symm
    refine ⟨π, ?_⟩
    ext y
    rw [Submodule.mem_map_equiv]
    let extY : C₂ → ZMod 2 := fun c ↦
      if hc : c = 0 then ∑ p, y p else y (e₂.symm ⟨c, hc⟩)
    have hrestY : (fun p ↦ extY (e₂ p).1) = y := by
      funext p
      have hp : (e₂ p).1 ≠ 0 := (e₂ p).2
      simp only [extY, hp, ↓reduceDIte]
      have hsub : (⟨(e₂ p).1, hp⟩ : {c : C₂ // c ≠ 0}) = e₂ p := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    have hparY : extY 0 = ∑ p, y p := by simp [extY]
    have hy_iff : y ∈ (cbwHII hcard hα C₂ w₂).checkedBy ↔ extY ∈ (ksMatrix C₂).checkedBy := by
      rw [mem_checkedBy_ksMatrix_iff_cbwHII hn hcard hα C₂ w₂ hw₂ extY, hrestY]
      exact ⟨fun h ↦ ⟨h, hparY⟩, fun h ↦ h.1⟩
    let extX : C₁ → ZMod 2 := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) τ extY
    have hrestX : (fun p ↦ extX (e₁ p).1) =
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π y := by
      funext p
      have hp : τ (e₁ p).1 ≠ 0 := (τ_nz (e₁ p)).2
      change extY (τ (e₁ p).1) = y (π p)
      simp only [extY, hp, ↓reduceDIte]
      rfl
    have hparX : extX 0 = ∑ p, LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π y p := by
      change extY (τ 0) = _
      rw [hτ0]
      simp only [extY, ↓reduceDIte]
      exact (Equiv.sum_comp π y).symm
    have hx_iff : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π y ∈
        (cbwHII hcard hα C₁ w₁).checkedBy ↔ extX ∈ (ksMatrix C₁).checkedBy := by
      rw [mem_checkedBy_ksMatrix_iff_cbwHII hn hcard hα C₁ w₁ hw₁ extX, hrestX]
      exact ⟨fun h ↦ ⟨h, hparX⟩, fun h ↦ h.1⟩
    change (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π y) ∈ (cbwHII hcard hα C₁ w₁).checkedBy ↔
      y ∈ (cbwHII hcard hα C₂ w₂).checkedBy
    rw [hx_iff, hy_iff, ← hτ_map, Submodule.mem_map_equiv]
    rfl
  · intro h
    rw [TauCeti.isPermutationEquivalent_iff] at h ⊢
    obtain ⟨π, hπ⟩ := h
    let τ_nz : {c : C₁ // c ≠ 0} ≃ {c : C₂ // c ≠ 0} := (e₁.symm.trans π).trans e₂
    let σ : C₁ ≃ C₂ :=
      { toFun := fun c ↦ if hc : c = 0 then 0 else (τ_nz ⟨c, hc⟩).1
        invFun := fun c ↦ if hc : c = 0 then 0 else (τ_nz.symm ⟨c, hc⟩).1
        left_inv := fun c ↦ by
          by_cases hc : c = 0
          · simp [hc]
          · have hne : (τ_nz ⟨c, hc⟩).1 ≠ 0 := (τ_nz ⟨c, hc⟩).2
            simp only [hc, ↓reduceDIte, hne]
            have hsub : (⟨(τ_nz ⟨c, hc⟩).1, hne⟩ : {c : C₂ // c ≠ 0}) = τ_nz ⟨c, hc⟩ :=
              Subtype.ext rfl
            rw [hsub, Equiv.symm_apply_apply]
        right_inv := fun c ↦ by
          by_cases hc : c = 0
          · simp [hc]
          · have hne : (τ_nz.symm ⟨c, hc⟩).1 ≠ 0 := (τ_nz.symm ⟨c, hc⟩).2
            simp only [hc, ↓reduceDIte, hne]
            have hsub : (⟨(τ_nz.symm ⟨c, hc⟩).1, hne⟩ : {c : C₁ // c ≠ 0}) = τ_nz.symm ⟨c, hc⟩ :=
              Subtype.ext rfl
            rw [hsub, Equiv.apply_symm_apply] }
    refine ⟨σ, ?_⟩
    ext y
    rw [Submodule.mem_map_equiv]
    change (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ y) ∈ (ksMatrix C₁).checkedBy ↔
      y ∈ (ksMatrix C₂).checkedBy
    rw [mem_checkedBy_ksMatrix_iff_cbwHII hn hcard hα C₁ w₁ hw₁,
      mem_checkedBy_ksMatrix_iff_cbwHII hn hcard hα C₂ w₂ hw₂]
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hσ_nz : ∀ p : Fin (q + 1) × Fin (q - 1), σ (e₁ p).1 = (e₂ (π p)).1 := by
      intro p
      have hp : (e₁ p).1 ≠ 0 := (e₁ p).2
      simp only [σ, Equiv.coe_fn_mk, hp, ↓reduceDIte, τ_nz, Equiv.trans_apply]
      have hsub : (⟨(e₁ p).1, hp⟩ : {c : C₁ // c ≠ 0}) = e₁ p := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    have hrest : (fun p ↦ LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ y (e₁ p).1) =
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π (fun p ↦ y (e₂ p).1) := by
      funext p
      change y (σ (e₁ p).1) = y (e₂ (π p)).1
      rw [hσ_nz p]
    have hpar_eq : (∑ p, y (σ (e₁ p).1)) = ∑ p, y (e₂ p).1 := by
      have : (∑ p, y (σ (e₁ p).1)) = ∑ p, y (e₂ (π p)).1 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hσ_nz p]
      rw [this]
      exact Equiv.sum_comp π (fun p ↦ y (e₂ p).1)
    have hmem_cbw : (fun p ↦ LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ y (e₁ p).1) ∈
        (cbwHII hcard hα C₁ w₁).checkedBy ↔
        (fun p ↦ y (e₂ p).1) ∈ (cbwHII hcard hα C₂ w₂).checkedBy := by
      rw [hrest, ← hπ, Submodule.mem_map_equiv]
      rfl
    have hpar_iff : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ y 0 =
        ∑ p, LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ y (e₁ p).1 ↔
        y 0 = ∑ p, y (e₂ p).1 := by
      change y (σ 0) = ∑ p, y (σ (e₁ p).1) ↔ y 0 = ∑ p, y (e₂ p).1
      rw [hσ0, hpar_eq]
    exact and_congr hmem_cbw hpar_iff

/-- Permutation equivalence setoid on binary linear codes of length `N`. -/
def permEquivSetoid (N : ℕ) : Setoid (TauCeti.LinearCode (ZMod 2) (Fin N)) where
  r C D := TauCeti.IsPermutationEquivalent C D
  iseqv := ⟨TauCeti.IsPermutationEquivalent.refl, TauCeti.IsPermutationEquivalent.symm,
    TauCeti.IsPermutationEquivalent.trans⟩

/-- The Construction I binary code of an `[n, 2]_q` Reed–Solomon code `β : Fin n ↪ F` (`2 ≤ n`),
represented as a quotient class under `TauCeti.IsPermutationEquivalent`. -/
noncomputable def mhRSClass {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p r n : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hn : 2 ≤ n) (β : Fin n ↪ F) :
    Quotient (permEquivSetoid ((p ^ r) ^ 2)) :=
  let C := TauCeti.reedSolomonCode β 2
  have hk : Module.finrank F C = 2 := by
    rw [TauCeti.finrank_reedSolomonCode β.injective (by simpa using hn)]
  Quotient.mk (permEquivSetoid _)
    (mhParityCheckMatrix hcard hα C (codewordPAryEquiv hcard hα C hk)).checkedBy

/-- The Construction II binary code of an `[n, 2]_q` Reed–Solomon code `β : Fin n ↪ F` (`2 ≤ n`),
flattened to `Fin ((p ^ r + 1) * (p ^ r - 1))` as a quotient class under
`TauCeti.IsPermutationEquivalent`. -/
noncomputable def cbwRSClass {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p r n : ℕ}
    (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hn : 2 ≤ n) (β : Fin n ↪ F) :
    Quotient (permEquivSetoid ((p ^ r + 1) * (p ^ r - 1))) :=
  let C := TauCeti.reedSolomonCode β 2
  have hk : Module.finrank F C = 2 := by
    rw [TauCeti.finrank_reedSolomonCode β.injective (by simpa using hn)]
  let w := (exists_isProjectiveLineReps hcard C hk).choose
  Quotient.mk (permEquivSetoid _)
    (Matrix.reindex (Equiv.refl _) finProdFinEquiv (cbwHII hcard hα C w)).checkedBy

/-- Explicit bijection between the permutation-equivalence classes of Construction I codes
`{C(H_{C_RS})}` and Construction II codes `{C(H_II(C_RS))}` over all `[n, 2, n - 1]_q`
Reed–Solomon codes `β : Fin n ↪ F` (`2 ≤ n`, Proposition in Section `sec:equivalence`,
lines 766–767). -/
noncomputable def mhCbwEquivClassesEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hn : 2 ≤ n) :
    Set.range (mhRSClass hcard hα hn) ≃ Set.range (cbwRSClass hcard hα hn) := by
  classical
  have hiff : ∀ β₁ β₂ : Fin n ↪ F,
      mhRSClass hcard hα hn β₁ = mhRSClass hcard hα hn β₂ ↔
        cbwRSClass hcard hα hn β₁ = cbwRSClass hcard hα hn β₂ := by
    intro β₁ β₂
    simp only [mhRSClass, cbwRSClass, Quotient.eq]
    change TauCeti.IsPermutationEquivalent _ _ ↔ TauCeti.IsPermutationEquivalent _ _
    let C₁ := TauCeti.reedSolomonCode β₁ 2
    let C₂ := TauCeti.reedSolomonCode β₂ 2
    have hk₁ : Module.finrank F C₁ = 2 :=
      TauCeti.finrank_reedSolomonCode β₁.injective (by simpa using hn)
    have hk₂ : Module.finrank F C₂ = 2 :=
      TauCeti.finrank_reedSolomonCode β₂.injective (by simpa using hn)
    let _ : Fintype C₁ := Fintype.ofFinite C₁
    let _ : Fintype C₂ := Fintype.ofFinite C₂
    have hmh₁ := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix
      hcard hα C₁ (codewordPAryEquiv hcard hα C₁ hk₁)
    have hmh₂ := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix
      hcard hα C₂ (codewordPAryEquiv hcard hα C₂ hk₂)
    have hcbw₁ : TauCeti.IsPermutationEquivalent
        (cbwHII hcard hα C₁ (exists_isProjectiveLineReps hcard C₁ hk₁).choose).checkedBy
        (Matrix.reindex (Equiv.refl _) finProdFinEquiv
          (cbwHII hcard hα C₁ (exists_isProjectiveLineReps hcard C₁ hk₁).choose)).checkedBy := by
      rw [TauCeti.isPermutationEquivalent_iff]
      exact ⟨finProdFinEquiv, (checkedBy_reindex _ _ _).symm⟩
    have hcbw₂ : TauCeti.IsPermutationEquivalent
        (cbwHII hcard hα C₂ (exists_isProjectiveLineReps hcard C₂ hk₂).choose).checkedBy
        (Matrix.reindex (Equiv.refl _) finProdFinEquiv
          (cbwHII hcard hα C₂ (exists_isProjectiveLineReps hcard C₂ hk₂).choose)).checkedBy := by
      rw [TauCeti.isPermutationEquivalent_iff]
      exact ⟨finProdFinEquiv, (checkedBy_reindex _ _ _).symm⟩
    have hks_iff := isPermutationEquivalent_ksMatrix_iff_cbwHII (by omega : 1 ≤ n) hcard hα C₁ C₂
      (exists_isProjectiveLineReps hcard C₁ hk₁).choose
      (exists_isProjectiveLineReps hcard C₁ hk₁).choose_spec
      (exists_isProjectiveLineReps hcard C₂ hk₂).choose
      (exists_isProjectiveLineReps hcard C₂ hk₂).choose_spec
    exact ⟨fun h ↦ hcbw₁.symm.trans ((hks_iff.mp (hmh₁.trans (h.trans hmh₂.symm))).trans hcbw₂),
      fun h ↦ hmh₁.symm.trans ((hks_iff.mpr (hcbw₁.trans (h.trans hcbw₂.symm))).trans hmh₂)⟩
  refine
    { toFun := fun x ↦ ⟨cbwRSClass hcard hα hn x.2.choose, x.2.choose, rfl⟩
      invFun := fun y ↦ ⟨mhRSClass hcard hα hn y.2.choose, y.2.choose, rfl⟩
      left_inv := fun x ↦ Subtype.ext ?_
      right_inv := fun y ↦ Subtype.ext ?_ }
  · have h2 : cbwRSClass hcard hα hn (⟨cbwRSClass hcard hα hn x.2.choose,
        x.2.choose, rfl⟩ : Set.range (cbwRSClass hcard hα hn)).2.choose =
        cbwRSClass hcard hα hn x.2.choose :=
      (⟨cbwRSClass hcard hα hn x.2.choose, x.2.choose, rfl⟩ :
        Set.range (cbwRSClass hcard hα hn)).2.choose_spec
    exact ((hiff _ _).mpr h2).trans x.2.choose_spec
  · have h1 : mhRSClass hcard hα hn (⟨mhRSClass hcard hα hn y.2.choose,
        y.2.choose, rfl⟩ : Set.range (mhRSClass hcard hα hn)).2.choose =
        mhRSClass hcard hα hn y.2.choose :=
      (⟨mhRSClass hcard hα hn y.2.choose, y.2.choose, rfl⟩ :
        Set.range (mhRSClass hcard hα hn)).2.choose_spec
    exact ((hiff _ _).mp h1).trans y.2.choose_spec

end NonEquivalenceAndBijection

end Papers.arxiv_2512_23872
