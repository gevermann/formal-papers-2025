module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.GroupoidBackground
public import Papers.arxiv_2511_05454.ProjectiveStabilizer
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Klein Configuration $(60_3, 30_6)$ and $\mathrm{Aut}_{(\mathcal{L},\Pi)} \cong S_4$

Section 5 of Kettinger (arXiv:2511.05454) under standard Lean axioms: the 60 Klein points
$\mathcal{K}$ (with repaired entry $(1, -1, -i, i)$ in place of printed $(1, -1, -i, 1)$), the
10 skew lines $L_0, \dots, L_9$, the octahedral parameter set $E \subset \mathbb{P}^1_\mathbb{C}$,
Lemma 5 (`kleinocta`), Corollary 3 (`kleinary`), and Theorem `ks4`.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### 1. The 60 Klein Points, 10 Skew Lines, and Set $E$ -/

section KleinPointsAndLines

/-- The Gaussian imaginary unit $i = \langle 0, 1 \rangle \in \mathbb{Z}[i]$. -/
def kleinI : GaussianInt := ⟨0, 1⟩
@[simp] private lemma kleinI_toComplex : GaussianInt.toComplex kleinI = Complex.I := by
  simp [kleinI, GaussianInt.toComplex_def']
private lemma gi_ne_zero {x : GaussianInt} (hx : x ≠ 0) : GaussianInt.toComplex x ≠ 0 :=
  fun h ↦ hx (GaussianInt.toComplex_eq_zero.mp h)
private lemma gi_vec_ne_zero {n : ℕ} {v : Fin n → GaussianInt} (hv : v ≠ 0) :
    GaussianInt.toComplex ∘ v ≠ 0 :=
  fun h ↦ hv (funext fun k ↦ GaussianInt.toComplex_eq_zero.mp (congrFun h k))
private def det4G (a b c d : Fin 4 → GaussianInt) : GaussianInt :=
  (a 0 * d 1 - a 1 * d 0) * (b 2 * c 3 - b 3 * c 2) - (a 0 * d 2 - a 2 * d 0) *
  (b 1 * c 3 - b 3 * c 1) + (a 0 * d 3 - a 3 * d 0) * (b 1 * c 2 - b 2 * c 1) +
  (a 1 * d 2 - a 2 * d 1) * (b 0 * c 3 - b 3 * c 0) - (a 1 * d 3 - a 3 * d 1) *
  (b 0 * c 2 - b 2 * c 0) + (a 2 * d 3 - a 3 * d 2) * (b 0 * c 1 - b 1 * c 0)
private lemma det4G_eq (a b c d : Fin 4 → GaussianInt) : det4G a b c d = det4 a b c d := by
  simp only [det4G, det4_eq]; ring

/-- The $15 \times 4$ table of 60 Klein points in $\mathbb{P}^3_{\mathbb{C}}$ over $\mathbb{Z}[i]$
(with row 11 col 3 repaired to $(1, -1, -i, i)$). -/
def kleinTableVecG : Fin 15 → Fin 4 → (Fin 4 → GaussianInt) :=
  let gi : GaussianInt := kleinI
  ![![![0, 0, 1, 1], ![0, 0, 1, gi], ![0, 0, 1, -1], ![0, 0, 1, -gi]],
    ![![0, 1, 0, 1], ![0, 1, 0, gi], ![0, 1, 0, -1], ![0, 1, 0, -gi]],
    ![![0, 1, 1, 0], ![0, 1, gi, 0], ![0, 1, -1, 0], ![0, 1, -gi, 0]],
    ![![1, 0, 0, 1], ![1, 0, 0, gi], ![1, 0, 0, -1], ![1, 0, 0, -gi]],
    ![![1, 0, 1, 0], ![1, 0, gi, 0], ![1, 0, -1, 0], ![1, 0, -gi, 0]],
    ![![1, 1, 0, 0], ![1, gi, 0, 0], ![1, -1, 0, 0], ![1, -gi, 0, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1]],
    ![![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1]],
    ![![1, 1, gi, gi], ![1, 1, gi, -gi], ![1, 1, -gi, gi], ![1, 1, -gi, -gi]],
    ![![1, -1, gi, gi], ![1, -1, gi, -gi], ![1, -1, -gi, gi], ![1, -1, -gi, -gi]],
    ![![1, gi, 1, gi], ![1, gi, 1, -gi], ![1, -gi, 1, gi], ![1, -gi, 1, -gi]],
    ![![1, gi, -1, gi], ![1, gi, -1, -gi], ![1, -gi, -1, gi], ![1, -gi, -1, -gi]],
    ![![1, gi, gi, 1], ![1, gi, -gi, 1], ![1, -gi, gi, 1], ![1, -gi, -gi, 1]],
    ![![1, gi, gi, -1], ![1, gi, -gi, -1], ![1, -gi, gi, -1], ![1, -gi, -gi, -1]]]

/-- Gaussian integer homogeneous representative for the `n`-th Klein point (`n : Fin 60`). -/
def klein60VecG (n : Fin 60) : Fin 4 → GaussianInt :=
  kleinTableVecG ⟨n.1 / 4, Nat.div_lt_of_lt_mul n.2⟩ ⟨n.1 % 4, Nat.mod_lt _ (by decide)⟩

/-- The `n`-th Klein point in $\mathbb{P}^3_{\mathbb{C}}$ (`n : Fin 60`). -/
noncomputable def klein60Point (n : Fin 60) : ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ (GaussianInt.toComplex ∘ klein60VecG n)
    (gi_vec_ne_zero ((by decide : ∀ k : Fin 60, klein60VecG k ≠ 0) n))

/-- The 60-point Klein configuration $\mathcal{K} \subset \mathbb{P}^3_{\mathbb{C}}$. -/
noncomputable def klein60Set : Set (ℙ ℂ (Fin 4 → ℂ)) := Set.range klein60Point

/-- Generating $2 \times 4$ Gaussian integer matrices $\mathbf{L}_0, \dots, \mathbf{L}_9$
for the 10 skew lines of the Klein configuration. -/
def kleinMatG : Fin 10 → Fin 2 → Fin 4 → GaussianInt :=
  ![![![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, -kleinI], ![1, 0, kleinI, 0]],
    ![![0, 1, 1, 0], ![1, 0, 0, -1]], ![![0, 1, kleinI, 0], ![1, 0, 0, kleinI]],
    ![![0, 1, -1, 0], ![1, 0, 0, 1]], ![![0, 1, -kleinI, 0], ![1, 0, 0, -kleinI]],
    ![![0, 1, 0, 1], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 1, 0, kleinI], ![1, 0, -kleinI, 0]], ![![0, 1, 0, -1], ![1, 0, -1, 0]]]

private lemma kleinMatG_det4_complex_ne_zero {i j : Fin 10} (hij : i ≠ j) :
    det4 (GaussianInt.toComplex ∘ kleinMatG i 0) (GaussianInt.toComplex ∘ kleinMatG i 1)
      (GaussianInt.toComplex ∘ kleinMatG j 0) (GaussianInt.toComplex ∘ kleinMatG j 1) ≠ 0 := by
  rw [← det4_map GaussianInt.toComplex, ← det4G_eq]
  exact gi_ne_zero ((by decide : ∀ a b : Fin 10, a ≠ b →
    det4G (kleinMatG a 0) (kleinMatG a 1) (kleinMatG b 0) (kleinMatG b 1) ≠ 0) i j hij)

/-- The `k`-th parametrized projective line $L_k \subset \mathbb{P}^3_{\mathbb{C}}$
(`k : Fin 10`). -/
noncomputable def kleinParamLine (k : Fin 10) : ParamLine ℂ where
  p₀ := GaussianInt.toComplex ∘ kleinMatG k 0
  p₁ := GaussianInt.toComplex ∘ kleinMatG k 1
  linIndep := by
    have hdet := kleinMatG_det4_complex_ne_zero
      (show k ≠ (if k = 0 then 1 else 0) by fin_cases k <;> decide)
    rw [det4_def] at hdet
    convert (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp
      ![(0 : Fin 4), 1] (by decide)
    ext i; fin_cases i <;> rfl

/-- The `k`-th projective line $L_k : \mathrm{ProjLine}\ \mathbb{C}$ (`k : Fin 10`). -/
noncomputable abbrev kleinLine (k : Fin 10) : ProjLine ℂ := (kleinParamLine k).line

/-- The 10-line set $\mathcal{L} = \{L_0, \dots, L_9\}$ of the Klein configuration. -/
noncomputable def kleinLineSet : Set (ProjLine ℂ) := Set.range kleinLine

/-- All 10 lines $L_0, \dots, L_9$ are pairwise skew. -/
theorem kleinLines_pairwise_skew :
    ∀ i j : Fin 10, i ≠ j → AreSkew (kleinLine i) (kleinLine j) := fun i j hij ↦
  (areSkew_span_iff_det4_ne_zero (kleinParamLine i).line_submodule.symm
    (kleinParamLine j).line_submodule.symm).mpr (kleinMatG_det4_complex_ne_zero hij)

/-- The indexing `k ↦ kleinLine k` is injective on `Fin 10`. -/
theorem kleinLines_injective : Function.Injective kleinLine := fun i j hij ↦ by
  by_contra hne; exact (kleinLines_pairwise_skew i j hne).ne hij

/-- Homogeneous Gaussian-integer pairs representing $E = \{\infty, 0, 1, -1, i, -i\}$. -/
def kleinEG : Fin 6 → GaussianInt × GaussianInt :=
  ![(1, 0), (0, 1), (1, 1), (-1, 1), (kleinI, 1), (-kleinI, 1)]

/-- The `j`-th point of $E \subset \mathbb{P}^1_{\mathbb{C}}$ (`j : Fin 6`). -/
noncomputable def kleinE (j : Fin 6) : OnePoint ℂ :=
  ptOfVec GaussianInt.toComplex (kleinEG j).1 (kleinEG j).2

/-- The parameter set $E = \{\infty, 0, 1, -1, i, -i\} \subset \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def kleinESet : Set (OnePoint ℂ) := Set.range kleinE

private lemma kleinEG_ne_zero : ∀ j : Fin 6, (kleinEG j).1 ≠ 0 ∨ (kleinEG j).2 ≠ 0 := by decide

/-- The parametrization `j ↦ kleinE j` is injective on `Fin 6`. -/
theorem kleinE_injective : Function.Injective kleinE := fun j₁ j₂ h ↦ by
  rw [kleinE, kleinE, ptOfVec_eq_iff GaussianInt.toComplex GaussianInt.toComplex_injective
    (kleinEG_ne_zero j₁) (kleinEG_ne_zero j₂)] at h
  exact (by decide : ∀ a b : Fin 6,
    (kleinEG a).1 * (kleinEG b).2 = (kleinEG b).1 * (kleinEG a).2 → a = b) j₁ j₂ h

private def kleinTableIndex : Fin 10 → Fin 6 → Fin 60 :=
  ![![26, 27, 0, 2, 3, 1], ![7, 17, 37, 40, 52, 58], ![8, 14, 29, 35, 56, 59],
    ![9, 13, 36, 42, 48, 46], ![10, 12, 30, 32, 53, 54], ![11, 15, 39, 41, 45, 51],
    ![4, 16, 28, 33, 44, 47], ![24, 25, 20, 22, 23, 21], ![5, 19, 38, 43, 57, 55],
    ![6, 18, 31, 34, 49, 50]]
private lemma kleinTableIndex_surj (n : Fin 60) :
    ∃ k : Fin 10, ∃ j : Fin 6, kleinTableIndex k j = n := by
  have h := List.all_eq_true.mp (by decide : (List.finRange 60).all (fun m ↦
    (List.finRange 10).any fun k ↦ (List.finRange 6).any fun j ↦
      kleinTableIndex k j == m) = true) n (List.mem_finRange n)
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h; obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hk
  exact ⟨k, j, beq_iff_eq.mp hj⟩
private def checkLinCombK (k : Fin 10) : Bool :=
  (List.finRange 6).all fun j ↦
    let v := (kleinEG j).1 • kleinMatG k 0 + (kleinEG j).2 • kleinMatG k 1
    let w := klein60VecG (kleinTableIndex k j)
    v 0 * w 1 == v 1 * w 0 && v 0 * w 2 == v 2 * w 0 && v 0 * w 3 == v 3 * w 0 &&
      v 1 * w 2 == v 2 * w 1 && v 1 * w 3 == v 3 * w 1 && v 2 * w 3 == v 3 * w 2
private lemma klein_linComb_bool : (List.finRange 10).all checkLinCombK = true := by decide
private lemma klein_linComb_proportional (k : Fin 10) (j : Fin 6) (r s : Fin 4) :
    ((kleinEG j).1 • kleinMatG k 0 + (kleinEG j).2 • kleinMatG k 1) r *
        klein60VecG (kleinTableIndex k j) s =
      ((kleinEG j).1 • kleinMatG k 0 + (kleinEG j).2 • kleinMatG k 1) s *
        klein60VecG (kleinTableIndex k j) r := by
  have hk := List.all_eq_true.mp (List.all_eq_true.mp klein_linComb_bool k
    (List.mem_finRange k)) j (List.mem_finRange j)
  dsimp only [checkLinCombK] at hk; simp only [Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases s <;> dsimp <;>
    (first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
      exact h01.symm | exact h02.symm | exact h03.symm | exact h12.symm | exact h13.symm |
      exact h23.symm)
private lemma projectivization_mk_eq_of_minors {u v : Fin 4 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hm : ∀ r s : Fin 4, u r * v s = u s * v r) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4, u r ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  have hvr : v r ≠ 0 := fun h0 ↦ hv <| funext fun s ↦
    (mul_eq_zero.mp (by simpa [h0] using hm r s)).resolve_left hr
  refine (Projectivization.mk_eq_mk_iff ℂ u v hu hv).mpr
    ⟨Units.mk0 (u r / v r) (div_ne_zero hr hvr), funext fun s ↦ ?_⟩
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, div_mul_eq_mul_div,
    div_eq_iff hvr]; exact hm r s
private lemma paramEquiv_ptOfVec_map (u : ParamLine ℂ) {a b : GaussianInt}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    Projectivization.map u.line.coe.submodule.subtype (Submodule.subtype_injective _)
        (u.paramEquiv (ptOfVec GaussianInt.toComplex a b)) =
      Projectivization.mk ℂ (GaussianInt.toComplex a • u.p₀ + GaussianInt.toComplex b • u.p₁)
        (fun h ↦ by
          have hc := Fintype.linearIndependent_iff.mp u.linIndep
            ![GaussianInt.toComplex a, GaussianInt.toComplex b]
            (by simpa [Fin.sum_univ_two] using h)
          exact hab.elim (fun ha ↦ gi_ne_zero ha (hc 0)) (fun hb ↦ gi_ne_zero hb (hc 1))) := by
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    simp only [hb, ptOfVec_zero, ParamLine.paramEquiv_infty, Projectivization.map_mk,
      Submodule.coe_subtype, map_zero, zero_smul, add_zero]
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      ⟨Units.mk0 (GaussianInt.toComplex a)⁻¹ (inv_ne_zero (gi_ne_zero ha)), by
        rw [Units.smul_def, Units.val_mk0, smul_smul, inv_mul_cancel₀ (gi_ne_zero ha), one_smul]⟩
  · have hbc := gi_ne_zero hb
    rw [ptOfVec_of_ne_zero GaussianInt.toComplex hbc, ParamLine.paramEquiv_coe,
      Projectivization.map_mk]
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      ⟨Units.mk0 (GaussianInt.toComplex b)⁻¹ (inv_ne_zero hbc), funext fun m ↦ ?_⟩
    simp only [Submodule.coe_subtype, Pi.smul_apply, Pi.add_apply, Units.smul_def, Units.val_mk0,
      smul_eq_mul]; field_simp [hbc]
private lemma klein60Point_eq_paramEquiv (k : Fin 10) (j : Fin 6) :
    klein60Point (kleinTableIndex k j) =
      Projectivization.map (kleinLine k).coe.submodule.subtype (Submodule.subtype_injective _)
        ((kleinParamLine k).paramEquiv (kleinE j)) := by
  rw [kleinE, paramEquiv_ptOfVec_map (kleinParamLine k) (kleinEG_ne_zero j)]
  refine projectivization_mk_eq_of_minors _ _ fun r s ↦ ?_
  have hm := congrArg GaussianInt.toComplex (klein_linComb_proportional k j r s)
  simp only [kleinParamLine, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul] at hm ⊢
  rw [mul_comm (GaussianInt.toComplex (klein60VecG (kleinTableIndex k j) r)),
    mul_comm (GaussianInt.toComplex (klein60VecG (kleinTableIndex k j) s))]; exact hm.symm
private lemma kleinLine_eq_of_map_eq {k₁ k₂ : Fin 10} {P₁ : ℙ ℂ (kleinLine k₁).coe.submodule}
    {P₂ : ℙ ℂ (kleinLine k₂).coe.submodule}
    (h : Projectivization.map (kleinLine k₁).coe.submodule.subtype (Submodule.subtype_injective _)
        P₁ =
      Projectivization.map (kleinLine k₂).coe.submodule.subtype (Submodule.subtype_injective _)
        P₂) :
    k₁ = k₂ := by
  by_contra hne
  have hm {L : ProjLine ℂ} (P : ℙ ℂ L.coe.submodule) :
      Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        (L.coe : Set (ℙ ℂ (Fin 4 → ℂ))) := by
    induction P using Projectivization.ind with | h v _ =>
    exact (Projectivization.Subspace.mem_submodule_iff L.coe _).mp v.2
  exact Set.notMem_empty _ ((areSkew_iff_inter_eq_empty.mp
    (kleinLines_pairwise_skew k₁ k₂ hne)) ▸ Set.mem_inter (hm P₁) (h ▸ hm P₂))

/-- All 60 Klein points are pairwise distinct in $\mathbb{P}^3_{\mathbb{C}}$. -/
theorem klein60Point_injective : Function.Injective klein60Point := fun a b hab ↦ by
  obtain ⟨k₁, j₁, rfl⟩ := kleinTableIndex_surj a; obtain ⟨k₂, j₂, rfl⟩ := kleinTableIndex_surj b
  rw [klein60Point_eq_paramEquiv, klein60Point_eq_paramEquiv] at hab
  obtain rfl := kleinLine_eq_of_map_eq hab
  rw [kleinE_injective ((kleinParamLine k₁).paramEquiv.injective
    (Projectivization.map_injective _ (Submodule.subtype_injective _) hab))]

/-- The 60-point Klein set equals the union of the images of $E$ across $L_0, \dots, L_9$. -/
theorem klein60Set_eq_union :
    klein60Set = { p : ℙ ℂ (Fin 4 → ℂ) | ∃ k : Fin 10, ∃ e ∈ kleinESet,
      Projectivization.map (kleinLine k).coe.submodule.subtype (Submodule.subtype_injective _)
        ((kleinParamLine k).paramEquiv e) = p } := by
  ext p; constructor
  · rintro ⟨n, rfl⟩; obtain ⟨k, j, rfl⟩ := kleinTableIndex_surj n
    exact ⟨k, kleinE j, ⟨j, rfl⟩, (klein60Point_eq_paramEquiv k j).symm⟩
  · rintro ⟨k, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨kleinTableIndex k j, klein60Point_eq_paramEquiv k j⟩

/-- A point of $L_k$ belongs to $\mathcal{K}$ iff its parameter on $\mathbb{P}^1_{\mathbb{C}}$
belongs to $E$. -/
theorem kleinLine_inter_klein60Set (k : Fin 10) (P : ℙ ℂ (kleinLine k).coe.submodule) :
    Projectivization.map (kleinLine k).coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        klein60Set ↔ (kleinParamLine k).paramEquiv.symm P ∈ kleinESet := by
  rw [klein60Set_eq_union]
  refine ⟨fun ⟨k', e, he, hk'⟩ ↦ ?_, fun he ↦ ⟨k, (kleinParamLine k).paramEquiv.symm P, he, by
    simp⟩⟩
  obtain rfl := kleinLine_eq_of_map_eq hk'.symm
  rwa [← Projectivization.map_injective _ (Submodule.subtype_injective _) hk',
    Equiv.symm_apply_apply]

end KleinPointsAndLines

/-! ### 2. Constructive Upper Bound $|\mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}})| \le 24$ -/

section OctahedralUpperBound

private lemma kleinESet_finite : kleinESet.Finite := Set.finite_range kleinE
private lemma kleinESet_three_distinct :
    ∃ z₁ z₂ z₃ : OnePoint ℂ,
      z₁ ∈ kleinESet ∧ z₂ ∈ kleinESet ∧ z₃ ∈ kleinESet ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ :=
  ⟨kleinE 0, kleinE 1, kleinE 2, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩,
    kleinE_injective.ne (by decide), kleinE_injective.ne (by decide),
    kleinE_injective.ne (by decide)⟩

/-- The projective stabilizer $\mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}})$ is finite. -/
instance instFiniteStabSetPGLKleinESet : Finite (stabSetPGL kleinESet) :=
  let _ : Finite kleinESet := kleinESet_finite
  Finite.of_injective (stabSetPGL.toPerm kleinESet)
    (stabSetPGL.toPerm_injective kleinESet_three_distinct)

private lemma mem_kleinESet_coe_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ kleinESet ↔ z ∈ ({0, 1, -1, Complex.I, -Complex.I} : Finset ℂ) := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j <;> simp [kleinE, kleinEG, ptOfVec_of_ne_zero] at hj <;> simp [hj]
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [⟨1, by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]⟩,
      ⟨2, by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]⟩,
      ⟨3, by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]⟩,
      ⟨4, by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]⟩,
      ⟨5, by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]⟩]
private lemma pgl_eq_of_smul_zero_one_infty {γ₁ γ₂ : PGL(2, ℂ)}
    (h0 : γ₁ • ((0 : ℂ) : OnePoint ℂ) = γ₂ • ((0 : ℂ) : OnePoint ℂ))
    (h1 : γ₁ • ((1 : ℂ) : OnePoint ℂ) = γ₂ • ((1 : ℂ) : OnePoint ℂ))
    (hinf : γ₁ • (∞ : OnePoint ℂ) = γ₂ • (∞ : OnePoint ℂ)) : γ₁ = γ₂ :=
  (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq ((MulAction.injective γ₂).ne (by simp))
    ((MulAction.injective γ₂).ne (by simp))
    ((MulAction.injective γ₂).ne (by simp))).unique ⟨h0, h1, hinf⟩ ⟨rfl, rfl, rfl⟩

/-- Constructive upper bound $|\mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}})| \le 24$ via
orbit-stabilizer at $\infty$. -/
theorem kleinStab_card_le : Nat.card (stabSetPGL kleinESet) ≤ 24 := by
  let S₅ : Finset ℂ := {0, 1, -1, Complex.I, -Complex.I}
  let S₄ : Finset ℂ := {1, -1, Complex.I, -Complex.I}
  have hS₅_card : S₅.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals norm_num [Complex.ext_iff]
  have hS₅_sum : ∑ z ∈ S₅, z = 0 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]; · ring
    all_goals norm_num [Complex.ext_iff]
  have hchar : ∀ τ ∈ stabSetPGL kleinESet, τ • (∞ : OnePoint ℂ) = ∞ →
      (τ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) ∧
      (τ • (∞ : OnePoint ℂ) = ∞) ∧
      ∃ w ∈ S₄, τ • ((1 : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
    intro τ hτ hinf
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective τ
    have hinf_eq := hinf; rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff] at hinf
    have hg00 : g 0 0 ≠ 0 := fun h0 ↦ g.det_ne_zero (by simp [Matrix.det_fin_two, hinf, h0])
    have hg11 : g 1 1 ≠ 0 := fun h0 ↦ g.det_ne_zero (by simp [Matrix.det_fin_two, hinf, h0])
    let a : ℂ := g 0 0 / g 1 1; let b : ℂ := g 0 1 / g 1 1
    have ha : a ≠ 0 := div_ne_zero hg00 hg11
    have hact (z : ℂ) : Matrix.ProjGenLinGroup.mk g • (z : OnePoint ℂ) =
        ((a * z + b : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
      simp only [hinf, zero_mul, zero_add, hg11, ↓reduceIte, OnePoint.coe_eq_coe, a, b]; ring
    have himg_sub : S₅.image (fun z ↦ a * z + b) ⊆ S₅ := fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw; rw [← mem_kleinESet_coe_iff, ← hact z]
      exact (mem_stabSetPGL_iff.mp hτ (z : OnePoint ℂ)).mpr ((mem_kleinESet_coe_iff z).mpr hz)
    have hinj_aff : Set.InjOn (fun z : ℂ ↦ a * z + b) (S₅ : Set ℂ) :=
      fun _ _ _ _ huv ↦ mul_left_cancel₀ ha (add_right_cancel huv)
    have himg_eq : S₅.image (fun z ↦ a * z + b) = S₅ :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj_aff])
    have hb : b = 0 := by
      have hsum : ∑ w ∈ S₅, w = ∑ z ∈ S₅, (a * z + b) := by
        conv_lhs => rw [← himg_eq, Finset.sum_image (fun u hu v hv h ↦ hinj_aff hu hv h)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS₅_sum, mul_zero, zero_add,
        Finset.sum_const, hS₅_card, nsmul_eq_mul] at hsum
      exact (mul_eq_zero.mp hsum.symm).resolve_left (by norm_num)
    refine ⟨by rw [hact 0, hb, mul_zero, add_zero], hinf_eq, a, ?_,
      by rw [hact 1, mul_one, hb, add_zero]⟩
    have ha_mem := himg_sub (Finset.mem_image_of_mem _ (show (1 : ℂ) ∈ S₅ by simp [S₅]))
    simp only [mul_one, hb, add_zero, S₅, Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with h | h | h | h | h
    · exact absurd h ha
    all_goals simp [S₄, h]
  let cosetMatG : Fin 6 → Matrix (Fin 2) (Fin 2) GaussianInt :=
    ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 1, -1],
      !![1, -1; 1, 1], !![1, kleinI; 1, -kleinI], !![1, -kleinI; 1, kleinI]]
  let cosetPerm : Fin 6 → Fin 6 → Fin 6 :=
    ![![0, 1, 2, 3, 4, 5], ![1, 0, 2, 3, 5, 4], ![2, 3, 0, 1, 5, 4],
      ![2, 3, 1, 0, 4, 5], ![2, 3, 4, 5, 0, 1], ![2, 3, 5, 4, 1, 0]]
  have hcosetMat_det : ∀ j : Fin 6, (cosetMatG j).det ≠ 0 := by decide
  have hcoset_prop : ∀ j i : Fin 6,
      ((cosetMatG j 0 0 * (kleinEG i).1 + cosetMatG j 0 1 * (kleinEG i).2) *
          (kleinEG (cosetPerm j i)).2 =
        (kleinEG (cosetPerm j i)).1 *
          (cosetMatG j 1 0 * (kleinEG i).1 + cosetMatG j 1 1 * (kleinEG i).2)) ∧
      ((cosetMatG j 0 0 * (kleinEG i).1 + cosetMatG j 0 1 * (kleinEG i).2) ≠ 0 ∨
        (cosetMatG j 1 0 * (kleinEG i).1 + cosetMatG j 1 1 * (kleinEG i).2) ≠ 0) := by
    decide
  let cosetPGL : Fin 6 → PGL(2, ℂ) := fun j ↦
    RingHom.mapPGL GaussianInt.toComplex (cosetMatG j) (gi_ne_zero (hcosetMat_det j))
  have hcoset_act : ∀ j i : Fin 6, cosetPGL j • kleinE i = kleinE (cosetPerm j i) := by
    intro j i
    have hamb : GaussianInt.toComplex (kleinEG i).1 ≠ 0 ∨
        GaussianInt.toComplex (kleinEG i).2 ≠ 0 :=
      (kleinEG_ne_zero i).elim (fun h ↦ Or.inl (gi_ne_zero h)) (fun h ↦ Or.inr (gi_ne_zero h))
    dsimp only [cosetPGL]
    rw [kleinE, kleinE, RingHom.mapPGL_smul_ptOfVec _ _ _ _ _ hamb]
    exact (ptOfVec_eq_iff _ GaussianInt.toComplex_injective
      (hcoset_prop j i).2 (kleinEG_ne_zero _)).mpr (hcoset_prop j i).1
  have hcoset : ∀ x ∈ kleinESet, ∃ σ ∈ stabSetPGL kleinESet, σ • x = (∞ : OnePoint ℂ) := by
    rintro x ⟨j, rfl⟩
    have hmem : cosetPGL j ∈ stabSetPGL kleinESet := by
      refine mem_stabSetPGL_of_finite kleinESet_finite ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨cosetPerm j i, (hcoset_act j i).symm⟩
    refine ⟨cosetPGL j, hmem, ?_⟩
    rw [hcoset_act j j]
    have hperm0 : cosetPerm j j = 0 := by fin_cases j <;> decide
    rw [hperm0]; simp [kleinE, kleinEG]
  let σOf : kleinESet → stabSetPGL kleinESet := fun x ↦
    ⟨Classical.choose (hcoset x.1 x.2), (Classical.choose_spec (hcoset x.1 x.2)).1⟩
  let imgInf : stabSetPGL kleinESet → kleinESet := fun γ ↦
    ⟨(γ : PGL(2, ℂ)) • (∞ : OnePoint ℂ),
      (mem_stabSetPGL_iff.mp γ.2 ∞).mpr ⟨0, by simp [kleinE, kleinEG]⟩⟩
  have hstabInf : ∀ γ : stabSetPGL kleinESet,
      ((σOf (imgInf γ) * γ : stabSetPGL kleinESet) : PGL(2, ℂ)) • (∞ : OnePoint ℂ) = ∞ := by
    intro γ
    rw [Subgroup.coe_mul, mul_smul]
    exact (Classical.choose_spec (hcoset (imgInf γ).1 (imgInf γ).2)).2
  let f : stabSetPGL kleinESet → kleinESet × S₄ := fun γ ↦
    let τ := σOf (imgInf γ) * γ
    let hw := (hchar τ.1 τ.2 (hstabInf γ)).2.2
    (imgInf γ, ⟨Classical.choose hw, (Classical.choose_spec hw).1⟩)
  have hf : Function.Injective f := fun γ₁ γ₂ h12 ↦ by
    have himg : imgInf γ₁ = imgInf γ₂ := congrArg Prod.fst h12
    have hw12 : Classical.choose (hchar (σOf (imgInf γ₁) * γ₁).1
        (σOf (imgInf γ₁) * γ₁).2 (hstabInf γ₁)).2.2 =
      Classical.choose (hchar (σOf (imgInf γ₂) * γ₂).1
        (σOf (imgInf γ₂) * γ₂).2 (hstabInf γ₂)).2.2 :=
      congrArg (fun p : kleinESet × S₄ ↦ (p.2 : ℂ)) h12
    have hτ₁ := hchar (σOf (imgInf γ₁) * γ₁).1 (σOf (imgInf γ₁) * γ₁).2 (hstabInf γ₁)
    have hτ₂ := hchar (σOf (imgInf γ₂) * γ₂).1 (σOf (imgInf γ₂) * γ₂).2 (hstabInf γ₂)
    have hτ_eq : (σOf (imgInf γ₁) * γ₁ : stabSetPGL kleinESet) = σOf (imgInf γ₂) * γ₂ :=
      Subtype.ext <| pgl_eq_of_smul_zero_one_infty (hτ₁.1.trans hτ₂.1.symm)
        ((Classical.choose_spec hτ₁.2.2).2.trans
          ((congrArg ((↑) : ℂ → OnePoint ℂ) hw12).trans
            (Classical.choose_spec hτ₂.2.2).2.symm))
        (hτ₁.2.1.trans hτ₂.2.1.symm)
    rw [himg] at hτ_eq
    exact mul_left_cancel hτ_eq
  have : Finite kleinESet := kleinESet_finite
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_prod]
  have h1 : Nat.card kleinESet ≤ 6 :=
    (Nat.card_le_card_of_surjective (fun j : Fin 6 ↦ (⟨kleinE j, ⟨j, rfl⟩⟩ : kleinESet))
      (fun ⟨_, j, rfl⟩ ↦ ⟨j, rfl⟩)).trans (by rw [Nat.card_fin])
  have h2 : Nat.card S₄ ≤ 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_four
  exact Nat.mul_le_mul h1 h2

end OctahedralUpperBound

/-! ### 3. $\mathrm{SO}(3)$ Representation, Stereographic Equivariance, and Lemma 5 (`Kleinocta`) -/

section SO3AndKleinocta

/-- The first $\mathrm{SO}(3)$ generator $R_1$ corresponding to $z \mapsto i z$. -/
def kleinR₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 1]
/-- The second $\mathrm{SO}(3)$ generator $R_2$ corresponding to $z \mapsto \frac{z - 1}{z + 1}$. -/
def kleinR₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]

/-- `kleinR₁` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem kleinR₁_mem_so3 : kleinR₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [kleinR₁, Matrix.mul_apply, Fin.sum_univ_three],
    by rw [Matrix.det_fin_three]; simp [kleinR₁]⟩

/-- `kleinR₂` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem kleinR₂_mem_so3 : kleinR₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [kleinR₂, Matrix.mul_apply, Fin.sum_univ_three],
    by rw [Matrix.det_fin_three]; simp [kleinR₂]⟩

/-- The subgroup $H_{\mathrm{SO}(3)} = \langle R_1, R_2 \rangle \le \mathrm{SO}(3)$. -/
def kleinSO3Subgroup : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  Subgroup.closure {⟨kleinR₁, kleinR₁_mem_so3⟩, ⟨kleinR₂, kleinR₂_mem_so3⟩}

/-- The four antipodal octahedron face-diagonal directions in $\mathbb{R}^3$. -/
def octDiagVec : Fin 4 → (Fin 3 → ℝ) :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private lemma octDiagVec_eq_of_smul {j k : Fin 4} {s : ℝ} (hs : s ^ 2 = 1)
    (h : octDiagVec j = s • octDiagVec k) : j = k := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
    simp only [octDiagVec, funext_iff, Fin.forall_fin_succ, Fin.isValue, Pi.smul_apply,
      smul_eq_mul] at h
  all_goals (first | rfl | (exfalso; norm_num at h))
private lemma smul_eq_of_sq_one {s : ℝ} {u v : Fin 3 → ℝ} (hs : s ^ 2 = 1) (h : u = s • v) :
    v = s • u := by rw [h, smul_smul, show s * s = 1 by nlinarith, one_smul]
private lemma so3_mul_transpose (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    A.1ᵀ *ᵥ (A.1 *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp A.2.1, Matrix.one_mulVec]
private lemma octDiag_choose_inj (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hA : ∀ k : Fin 4, ∃ j : Fin 4, ∃ s : ℝ, s ^ 2 = 1 ∧ A.1 *ᵥ octDiagVec k = s • octDiagVec j) :
    Function.Injective (fun m ↦ Classical.choose (hA m)) := fun m₁ m₂ hm ↦ by
  dsimp only at hm
  obtain ⟨s₁, hs₁, h₁⟩ := Classical.choose_spec (hA m₁)
  obtain ⟨s₂, hs₂, h₂⟩ := Classical.choose_spec (hA m₂)
  have hv₁ : A.1ᵀ *ᵥ octDiagVec (Classical.choose (hA m₁)) = s₁ • octDiagVec m₁ := by
    rw [smul_eq_of_sq_one hs₁ h₁, Matrix.mulVec_smul, so3_mul_transpose]
  have hv₂ : A.1ᵀ *ᵥ octDiagVec (Classical.choose (hA m₁)) = s₂ • octDiagVec m₂ := by
    rw [hm, smul_eq_of_sq_one hs₂ h₂, Matrix.mulVec_smul, so3_mul_transpose]
  refine octDiagVec_eq_of_smul (s := s₁ * s₂) (by nlinarith) ?_
  rw [smul_eq_of_sq_one hs₁ hv₁, hv₂, smul_smul]
private def octDiagStab : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {A | ∀ k : Fin 4, ∃ j : Fin 4, ∃ s : ℝ, s ^ 2 = 1 ∧
    A.1 *ᵥ octDiagVec k = s • octDiagVec j}
  one_mem' k := ⟨k, 1, by norm_num, by simp [Matrix.one_mulVec]⟩
  mul_mem' {A B} hA hB k := by
    obtain ⟨j, s₁, hs₁, h1⟩ := hB k; obtain ⟨l, s₂, hs₂, h2⟩ := hA j
    exact ⟨l, s₁ * s₂, by nlinarith, by
      change (A.1 * B.1) *ᵥ octDiagVec k = _
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul, mul_comm]⟩
  inv_mem' {A} hA k := by
    obtain ⟨m, hm⟩ := (Finite.surjective_of_injective (octDiag_choose_inj A hA)) k
    obtain ⟨s, hs, hms⟩ := Classical.choose_spec (hA m)
    exact ⟨m, s, hs, by
      change A.1ᵀ *ᵥ octDiagVec k = _
      rw [← hm, smul_eq_of_sq_one hs hms, Matrix.mulVec_smul, so3_mul_transpose]⟩
private noncomputable def octDiagPerm : octDiagStab →* Equiv.Perm (Fin 4) where
  toFun A := Equiv.ofBijective (fun k ↦ Classical.choose (A.2 k))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨octDiag_choose_inj A.1 A.2, rfl⟩)
  map_one' := Equiv.ext fun k ↦ by
    obtain ⟨s, hs, hk⟩ := Classical.choose_spec ((1 : octDiagStab).2 k)
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ octDiagVec k = _ at hk
    rw [Matrix.one_mulVec] at hk; exact (octDiagVec_eq_of_smul hs hk).symm
  map_mul' A B := Equiv.ext fun k ↦ by
    obtain ⟨sB, hsB, hkB⟩ := Classical.choose_spec (B.2 k)
    obtain ⟨sA, hsA, hkA⟩ := Classical.choose_spec (A.2 (Classical.choose (B.2 k)))
    obtain ⟨sAB, hsAB, hkAB⟩ := Classical.choose_spec ((A * B).2 k)
    change (A.1.1 * B.1.1) *ᵥ octDiagVec k = _ at hkAB
    rw [← Matrix.mulVec_mulVec, hkB, Matrix.mulVec_smul, hkA, smul_smul] at hkAB
    refine octDiagVec_eq_of_smul (s := sAB * (sB * sA)) (by
      linear_combination sAB ^ 2 * (sB ^ 2 * hsA + hsB) + hsAB) ?_
    dsimp; rw [smul_eq_of_sq_one hsAB hkAB, smul_smul]
private lemma octDiagPerm_injective : Function.Injective octDiagPerm := by
  suffices hker : ∀ C : octDiagStab, octDiagPerm C = 1 → C = 1 from fun A B hAB ↦
    eq_of_inv_mul_eq_one (hker (A⁻¹ * B) (by rw [map_mul, map_inv, hAB, inv_mul_cancel]))
  intro C hC
  have hfix : ∀ k : Fin 4, ∃ s : ℝ, s ^ 2 = 1 ∧ C.1.1 *ᵥ octDiagVec k = s • octDiagVec k :=
    fun k ↦ by
      have hk := Classical.choose_spec (C.2 k)
      rwa [show Classical.choose (C.2 k) = k from DFunLike.congr_fun hC k] at hk
  choose s hs_sq hs_eq using hfix
  have hpair (k : Fin 4) (hk : octDiagVec 0 ⬝ᵥ octDiagVec k = -1) : s k = s 0 := by
    have hd : (C.1.1 *ᵥ octDiagVec 0) ⬝ᵥ (C.1.1 *ᵥ octDiagVec k) =
        octDiagVec 0 ⬝ᵥ octDiagVec k := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, so3_mul_transpose]
    rw [hs_eq 0, hs_eq k, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hk] at hd
    linear_combination -s k * hs_sq 0 + s 0 * (by linarith : s 0 * s k - 1 = 0)
  have hs0 (k : Fin 4) : s k = s 0 := by
    fin_cases k
    · rfl
    all_goals exact hpair _ (by simp [octDiagVec, dotProduct, Fin.sum_univ_three])
  have hv (m : Fin 3) : C.1.1 *ᵥ ((2 : ℝ) • Pi.single m 1) = s 0 • ((2 : ℝ) • Pi.single m 1) := by
    have heq : ((2 : ℝ) • Pi.single m (1 : ℝ) : Fin 3 → ℝ) =
        octDiagVec 0 + octDiagVec ⟨m.1 + 1, by omega⟩ := by
      fin_cases m <;> ext i <;> fin_cases i <;> simp [octDiagVec] <;> norm_num
    rw [heq, Matrix.mulVec_add, hs_eq 0, hs_eq ⟨m.1 + 1, by omega⟩,
      hs0 ⟨m.1 + 1, by omega⟩, smul_add]
  have hmat : C.1.1 = s 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; have h := congrFun (hv j) i
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, smul_comm] at h
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using mul_left_cancel₀ (by norm_num) h
  have hdet : (s 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 1 := by
    simpa [hmat] using (Matrix.mem_specialOrthogonalGroup_iff.mp C.1.2).2
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  have hs0_one : s 0 = 1 := by linear_combination -s 0 * hs_sq 0 + hdet
  exact Subtype.ext (Subtype.ext (by rw [hmat, hs0_one, one_smul]; rfl))
private lemma kleinR₁_oct (k : Fin 4) :
    kleinR₁ *ᵥ octDiagVec k = (-1 : ℝ) • octDiagVec (![2, 0, 3, 1] k) := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [kleinR₁, octDiagVec]
private lemma kleinR₂_oct (k : Fin 4) :
    kleinR₂ *ᵥ octDiagVec k = (-1 : ℝ) • octDiagVec (![3, 0, 1, 2] k) := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [kleinR₂, octDiagVec]
private lemma kleinSO3Subgroup_le_octDiagStab : kleinSO3Subgroup ≤ octDiagStab := by
  rw [kleinSO3Subgroup, Subgroup.closure_le]; rintro x (rfl | rfl) k
  exacts [⟨![2, 0, 3, 1] k, -1, by norm_num, kleinR₁_oct k⟩,
    ⟨![3, 0, 1, 2] k, -1, by norm_num, kleinR₂_oct k⟩]
private lemma octDiagPerm_eq_of {A : octDiagStab} {π : Fin 4 → Fin 4}
    (h : ∀ k : Fin 4, A.1.1 *ᵥ octDiagVec k = (-1 : ℝ) • octDiagVec (π k)) (k : Fin 4) :
    octDiagPerm A k = π k := by
  obtain ⟨s, hs, hk⟩ := Classical.choose_spec (A.2 k)
  exact octDiagVec_eq_of_smul (s := -s) (by rw [neg_sq]; exact hs)
    (by rw [show octDiagPerm A k = Classical.choose (A.2 k) from rfl,
      smul_eq_of_sq_one hs hk, h k]; simp)

/-- Isomorphism $H_{\mathrm{SO}(3)} = \langle R_1, R_2 \rangle \simeq^* S_4$ via the
signed-axis permutation action on the four antipodal octahedron diagonals. -/
noncomputable def kleinSO3IsoSymm4 : kleinSO3Subgroup ≃* Equiv.Perm (Fin 4) :=
  let φ : kleinSO3Subgroup →* Equiv.Perm (Fin 4) :=
    octDiagPerm.comp (Subgroup.inclusion kleinSO3Subgroup_le_octDiagStab)
  let r₁ : kleinSO3Subgroup := ⟨⟨kleinR₁, kleinR₁_mem_so3⟩, Subgroup.subset_closure (by simp)⟩
  let r₂ : kleinSO3Subgroup := ⟨⟨kleinR₂, kleinR₂_mem_so3⟩, Subgroup.subset_closure (by simp)⟩
  have hr₁ : ∀ k : Fin 4, φ r₁ k = ![2, 0, 3, 1] k := octDiagPerm_eq_of kleinR₁_oct
  have hr₂ : ∀ k : Fin 4, φ r₂ k = ![3, 0, 1, 2] k := octDiagPerm_eq_of kleinR₂_oct
  have hx1 : φ (r₁ * r₂) ≠ 1 := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
      hr₁, hr₂] at h0; norm_num at h0
  have hx3 : φ (r₁ * r₂) ^ 3 = 1 := Equiv.ext fun k ↦ by
    simp only [map_mul, pow_three, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one,
      id_eq, hr₁, hr₂]; fin_cases k <;> simp
  have hy2 : φ r₁ ^ 2 ≠ 1 := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp only [pow_two, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
      hr₁] at h0; norm_num at h0
  have hy4 : φ r₁ ^ 4 = 1 := Equiv.ext fun k ↦ by
    simp only [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.Perm.coe_one, id_eq, hr₁]; fin_cases k <;> simp
  MulEquiv.ofBijective φ ⟨octDiagPerm_injective.comp (Subgroup.inclusion_injective _),
    MonoidHom.range_eq_top.mp
      (subgroup_perm_fin_four_eq_top_of_orders ⟨r₁ * r₂, rfl⟩ hx1 hx3 ⟨r₁, rfl⟩ hy2 hy4)⟩

/-- Gaussian-integer matrix $\begin{pmatrix} i & 0 \\ 0 & 1 \end{pmatrix}$ representing $M_1$. -/
def kleinM₁MatG : Matrix (Fin 2) (Fin 2) GaussianInt := !![kleinI, 0; 0, 1]
/-- Gaussian-integer matrix $\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ representing $M_2$. -/
def kleinM₂MatG : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, -1; 1, 1]
/-- Projective automorphism $M_1 = \begin{pmatrix} i & 0 \\ 0 & 1 \end{pmatrix} \in
\mathrm{PGL}(2, \mathbb{C})$. -/
noncomputable def kleinM₁ : PGL(2, ℂ) :=
  RingHom.mapPGL GaussianInt.toComplex kleinM₁MatG (gi_ne_zero (by decide))
/-- Projective automorphism $M_2 = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix} \in
\mathrm{PGL}(2, \mathbb{C})$. -/
noncomputable def kleinM₂ : PGL(2, ℂ) :=
  RingHom.mapPGL GaussianInt.toComplex kleinM₂MatG (gi_ne_zero (by decide))

/-- Stereographic projection $\varphi(x, y, z) = \frac{x - i y}{1 - z}$ from
$S^2 \subset \mathbb{R}^3$ to $\mathbb{P}^1_{\mathbb{C}} = \mathrm{OnePoint}\ \mathbb{C}$. -/
noncomputable def stereoProj (x : Fin 3 → ℝ) : OnePoint ℂ :=
  if x 2 = 1 then ∞ else ((((x 0 : ℂ) - Complex.I * x 1) / (1 - x 2 : ℂ) : ℂ) : OnePoint ℂ)

/-- The 6 coordinate poles $(0, 0, \pm 1), (\pm 1, 0, 0), (0, \mp 1, 0)$ on $S^2$. -/
def poleVec : Fin 6 → (Fin 3 → ℝ) :=
  ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 1, 0]]
private lemma poleVec_normSq (j : Fin 6) :
    poleVec j 0 ^ 2 + poleVec j 1 ^ 2 + poleVec j 2 ^ 2 = 1 := by fin_cases j <;> simp [poleVec]

/-- Stereographic projection maps the 6 coordinate poles onto `kleinE 0 .. kleinE 5`. -/
theorem stereoProj_poleVec (j : Fin 6) : stereoProj (poleVec j) = kleinE j := by
  fin_cases j <;> simp [stereoProj, poleVec, kleinE, kleinEG, ptOfVec_of_ne_zero]; norm_num

/-- Stereographic equivariance for $R_1$ and $M_1$: $\varphi(R_1 x) = M_1 \cdot \varphi(x)$. -/
theorem stereoProj_kleinR₁ (x : Fin 3 → ℝ) :
    stereoProj (kleinR₁ *ᵥ x) = kleinM₁ • stereoProj x := by
  have hmul : kleinR₁ *ᵥ x = ![x 1, -x 0, x 2] := by
    ext i; fin_cases i <;> simp [kleinR₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hmul, stereoProj, stereoProj, kleinM₁, RingHom.mapPGL_def]; dsimp
  by_cases hz : x 2 = 1
  · simp [hz, kleinM₁MatG]
  · simp only [hz, ↓reduceIte, pglOfMat_smul_coe, kleinM₁MatG, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one, zero_mul,
      zero_add, add_zero, one_ne_zero, ↓reduceIte, div_one, kleinI_toComplex, OnePoint.coe_eq_coe]
    have hc : (1 - (x 2 : ℂ)) ≠ 0 := fun h ↦ hz (by exact_mod_cast (sub_eq_zero.mp h).symm)
    field_simp [hc]; simp only [Complex.ofReal_neg]; linear_combination (x 1 : ℂ) * Complex.I_sq

/-- Stereographic equivariance for $R_2$ and $M_2$ on $S^2$: $\varphi(R_2 x) = M_2 \cdot
\varphi(x)$. -/
theorem stereoProj_kleinR₂ {x : Fin 3 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    stereoProj (kleinR₂ *ᵥ x) = kleinM₂ • stereoProj x := by
  have hmul : kleinR₂ *ᵥ x = ![x 2, x 1, -x 0] := by
    ext i; fin_cases i <;> simp [kleinR₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hmul, stereoProj, stereoProj, kleinM₂, RingHom.mapPGL_def]; dsimp
  by_cases hz : x 2 = 1
  · have hsum : x 0 ^ 2 + x 1 ^ 2 = 0 := by rw [hz, one_pow] at hx; linarith
    have ⟨h0sq, h1sq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))).mp hsum
    have hx0 := sq_eq_zero_iff.mp h0sq
    have hx1 := sq_eq_zero_iff.mp h1sq
    simp [hz, hx0, hx1, kleinM₂MatG]
  · simp only [hz, ↓reduceIte, pglOfMat_smul_coe, kleinM₂MatG, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, one_mul]
    by_cases hx0 : -x 0 = 1
    · have h0sq : x 0 = -1 := by linarith
      have hsum : x 1 ^ 2 + x 2 ^ 2 = 0 := by rw [h0sq] at hx; linarith
      have ⟨h1sq, h2sq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))).mp hsum
      have hx1 := sq_eq_zero_iff.mp h1sq
      have hx2 := sq_eq_zero_iff.mp h2sq
      simp [h0sq, hx1, hx2, sub_eq_add_neg]
    · have h1z : (1 - (x 2 : ℂ)) ≠ 0 := fun h ↦ hz (by exact_mod_cast (sub_eq_zero.mp h).symm)
      have h1x : (1 + (x 0 : ℂ)) ≠ 0 := fun h ↦
        hx0 (by have h' : (1 : ℝ) + x 0 = 0 := (by exact_mod_cast h); linarith)
      have hden' : (x 0 : ℂ) - Complex.I * x 1 + (1 - x 2) ≠ 0 := fun hnum ↦ by
        have him : -x 1 = 0 := by simpa using congrArg Complex.im hnum
        have hre : x 0 + (1 - x 2) = 0 := by simpa using congrArg Complex.re hnum
        rcases mul_eq_zero.mp (show 2 * x 0 * (x 0 + 1) = 0 by nlinarith) with h2x | hx1'
        exacts [hz (by linarith), hx0 (by linarith)]
      have hden : ((x 0 : ℂ) - Complex.I * x 1) / (1 - x 2) + 1 ≠ 0 := by
        rw [div_add_one h1z]; exact div_ne_zero hden' h1z
      simp only [hx0, ↓reduceIte, hden, OnePoint.coe_eq_coe, Complex.ofReal_neg, sub_neg_eq_add]
      rw [← sub_eq_add_neg ((↑(x 0) - Complex.I * ↑(x 1)) / (1 - ↑(x 2))),
        div_sub_one h1z, div_add_one h1z]
      field_simp [h1z, h1x, hden']
      have hcx : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hx
      linear_combination -hcx + (x 1 : ℂ) ^ 2 * Complex.I_sq

/-- `kleinM₁` preserves the parameter set $E$. -/
theorem kleinM₁_mem_stab : kleinM₁ ∈ stabSetPGL kleinESet := by
  refine mem_stabSetPGL_of_finite kleinESet_finite ?_; rintro _ ⟨j, rfl⟩
  rw [← stereoProj_poleVec j, ← stereoProj_kleinR₁]
  refine ⟨![0, 1, 4, 5, 3, 2] j, ?_⟩
  rw [← stereoProj_poleVec]; congr 1
  fin_cases j <;> ext i <;> fin_cases i <;> simp [kleinR₁, poleVec]

/-- `kleinM₂` preserves the parameter set $E$. -/
theorem kleinM₂_mem_stab : kleinM₂ ∈ stabSetPGL kleinESet := by
  refine mem_stabSetPGL_of_finite kleinESet_finite ?_; rintro _ ⟨j, rfl⟩
  rw [← stereoProj_poleVec j, ← stereoProj_kleinR₂ (poleVec_normSq j)]
  refine ⟨![2, 3, 1, 0, 4, 5] j, ?_⟩
  rw [← stereoProj_poleVec]; congr 1
  fin_cases j <;> ext i <;> fin_cases i <;> simp [kleinR₂, poleVec]

private lemma so3_mulVec_normSq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (R.1 *ᵥ x) 0 ^ 2 + (R.1 *ᵥ x) 1 ^ 2 + (R.1 *ᵥ x) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  have hdot : (R.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, so3_mul_transpose]
  simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
private def so3StereoSubgroup : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | ∃ γ : PGL(2, ℂ), γ ∈ stabSetPGL kleinESet ∧ ∀ x : Fin 3 → ℝ,
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 → stereoProj (R.1 *ᵥ x) = γ • stereoProj x}
  one_mem' := ⟨1, one_mem _, fun x _ ↦ by simp [Matrix.one_mulVec]⟩
  mul_mem' {R₁ R₂} h₁ h₂ := by
    obtain ⟨γ₁, hs₁, hγ₁⟩ := h₁; obtain ⟨γ₂, hs₂, hγ₂⟩ := h₂
    refine ⟨γ₁ * γ₂, mul_mem hs₁ hs₂, fun x hx ↦ ?_⟩
    change stereoProj ((R₁.1 * R₂.1) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, hγ₁ _ (by rw [so3_mulVec_normSq, hx]), hγ₂ x hx, mul_smul]
  inv_mem' {R} h := by
    obtain ⟨γ, hs, hγ⟩ := h; refine ⟨γ⁻¹, inv_mem hs, fun x hx ↦ ?_⟩
    have hact := hγ ((R⁻¹).1 *ᵥ x) (by rw [so3_mulVec_normSq, hx])
    rw [Matrix.mulVec_mulVec, show R.1 * (R⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel R),
      Matrix.one_mulVec] at hact
    rw [hact, inv_smul_smul]
private lemma kleinSO3Subgroup_le_so3Stereo : kleinSO3Subgroup ≤ so3StereoSubgroup := by
  rw [kleinSO3Subgroup, Subgroup.closure_le]; rintro x (rfl | rfl)
  exacts [⟨kleinM₁, kleinM₁_mem_stab, fun v _ ↦ stereoProj_kleinR₁ v⟩,
    ⟨kleinM₂, kleinM₂_mem_stab, fun _ hv ↦ stereoProj_kleinR₂ hv⟩]
private lemma stereoProj_unique_pgl (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ₁ γ₂ : PGL(2, ℂ)}
    (h₁ : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      stereoProj (R.1 *ᵥ x) = γ₁ • stereoProj x)
    (h₂ : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      stereoProj (R.1 *ᵥ x) = γ₂ • stereoProj x) : γ₁ = γ₂ := by
  have heq (j : Fin 6) : γ₁ • kleinE j = γ₂ • kleinE j := by
    rw [← stereoProj_poleVec j, ← h₁ (poleVec j) (poleVec_normSq j),
      h₂ (poleVec j) (poleVec_normSq j)]
  exact pgl_eq_of_smul_zero_one_infty
    (by simpa [kleinE, kleinEG, ptOfVec_of_ne_zero] using heq 1)
    (by simpa [kleinE, kleinEG, ptOfVec_of_ne_zero] using heq 2)
    (by simpa [kleinE, kleinEG] using heq 0)

/-- Stereographic homomorphism $H_{\mathrm{SO}(3)} \to^* \mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}})$
mapping $R_1 \mapsto M_1$ and $R_2 \mapsto M_2$. -/
noncomputable def so3ToStab : kleinSO3Subgroup →* stabSetPGL kleinESet where
  toFun R := ⟨Classical.choose (kleinSO3Subgroup_le_so3Stereo R.2),
    (Classical.choose_spec (kleinSO3Subgroup_le_so3Stereo R.2)).1⟩
  map_one' := Subtype.ext <| stereoProj_unique_pgl 1
    (Classical.choose_spec (kleinSO3Subgroup_le_so3Stereo (1 : kleinSO3Subgroup).2)).2
    (fun x _ ↦ by simp [Matrix.one_mulVec])
  map_mul' R₁ R₂ := Subtype.ext <| by
    have h₁ := (Classical.choose_spec (kleinSO3Subgroup_le_so3Stereo R₁.2)).2
    have h₂ := (Classical.choose_spec (kleinSO3Subgroup_le_so3Stereo R₂.2)).2
    have h₁₂ := (Classical.choose_spec (kleinSO3Subgroup_le_so3Stereo (R₁ * R₂).2)).2
    refine stereoProj_unique_pgl (R₁ * R₂).1 h₁₂ fun x hx ↦ ?_
    rw [show (R₁ * R₂).1.1 = R₁.1.1 * R₂.1.1 from rfl, ← Matrix.mulVec_mulVec,
      h₁ _ (by rw [so3_mulVec_normSq, hx]), h₂ x hx, ← mul_smul]; rfl

private lemma stereoProj_eq_coe_iff {y : Fin 3 → ℝ} {w : ℂ} (h : stereoProj y = (w : OnePoint ℂ)) :
    y 2 ≠ 1 ∧ (y 0 : ℂ) - Complex.I * y 1 = w * (1 - y 2) := by
  rw [stereoProj] at h; split_ifs at h with hz
  · exact False.elim (OnePoint.infty_ne_coe _ h)
  · rw [OnePoint.coe_eq_coe, div_eq_iff (fun h0 ↦
      hz (by exact_mod_cast (sub_eq_zero.mp h0).symm))] at h; exact ⟨hz, h⟩
private lemma so3ToStab_injective : Function.Injective so3ToStab := by
  suffices hker : ∀ R : kleinSO3Subgroup, so3ToStab R = 1 → R = 1 from fun R₁ R₂ h12 ↦
    eq_of_inv_mul_eq_one (hker (R₁⁻¹ * R₂) (by rw [map_mul, map_inv, h12, inv_mul_cancel]))
  intro R hR
  have hact := (Classical.choose_spec (kleinSO3Subgroup_le_so3Stereo R.2)).2
  rw [show Classical.choose (kleinSO3Subgroup_le_so3Stereo R.2) = 1 from
    congrArg Subtype.val hR] at hact
  have hst (j : Fin 6) : stereoProj (R.1.1 *ᵥ poleVec j) = kleinE j := by
    rw [hact (poleVec j) (poleVec_normSq j), one_smul, stereoProj_poleVec j]
  have hn (j : Fin 6) :
      (R.1.1 *ᵥ poleVec j) 0 ^ 2 + (R.1.1 *ᵥ poleVec j) 1 ^ 2 +
        (R.1.1 *ᵥ poleVec j) 2 ^ 2 = 1 := by rw [so3_mulVec_normSq, poleVec_normSq]
  have hp0 : R.1.1 *ᵥ poleVec 0 = poleVec 0 := by
    set v := R.1.1 *ᵥ poleVec 0; have he := hst 0
    rw [stereoProj, show kleinE 0 = ∞ by simp [kleinE, kleinEG]] at he
    split_ifs at he with hz
    · have hz' : v 2 = 1 := hz
      have hsum : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        have h01 := hn 0; change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 at h01
        rw [hz', one_pow] at h01; linarith
      have ⟨h0sq, h1sq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))).mp hsum
      have h0 := sq_eq_zero_iff.mp h0sq
      have h1 := sq_eq_zero_iff.mp h1sq
      ext i; fin_cases i <;> simp [poleVec, h0, h1, hz']
    · exact False.elim (OnePoint.coe_ne_infty _ he)
  have hp2 : R.1.1 *ᵥ poleVec 2 = poleVec 2 := by
    set v := R.1.1 *ᵥ poleVec 2
    obtain ⟨hz, h⟩ := stereoProj_eq_coe_iff (w := 1)
      ((hst 2).trans (by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]))
    have him : -v 1 = 0 := by simpa using congrArg Complex.im h
    have hre : v 0 = 1 - v 2 := by simpa using congrArg Complex.re h
    rcases mul_eq_zero.mp (show 2 * v 2 * (v 2 - 1) = 0 by nlinarith [hn 2]) with h2 | h1
    · ext i; fin_cases i <;> simp [poleVec] <;> linarith
    · exact absurd (sub_eq_zero.mp h1) hz
  have hp5 : R.1.1 *ᵥ poleVec 5 = poleVec 5 := by
    set v := R.1.1 *ᵥ poleVec 5
    obtain ⟨hz, h⟩ := stereoProj_eq_coe_iff (w := -Complex.I)
      ((hst 5).trans (by simp [kleinE, kleinEG, ptOfVec_of_ne_zero]))
    have hre : v 0 = 0 := by simpa using congrArg Complex.re h
    have him : -v 1 = -(1 - v 2) := by simpa using congrArg Complex.im h
    rcases mul_eq_zero.mp (show 2 * v 2 * (v 2 - 1) = 0 by nlinarith [hn 5]) with h2 | h1
    · ext i; fin_cases i <;> simp [poleVec] <;> linarith
    · exact absurd (sub_eq_zero.mp h1) hz
  have hm (k : Fin 3) : R.1.1 *ᵥ Pi.single k 1 = Pi.single k 1 := by
    fin_cases k
    · simpa [show (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = poleVec 2 by
        ext i; fin_cases i <;> simp [poleVec]] using hp2
    · simpa [show (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) = poleVec 5 by
        ext i; fin_cases i <;> simp [poleVec]] using hp5
    · simpa [show (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = poleVec 0 by
        ext i; fin_cases i <;> simp [poleVec]] using hp0
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i m ↦ ?_))
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
    congrFun (hm m) i

/-- **Lemma 5 (`Kleinocta`)**: the projective stabilizer of $E$ in $\mathrm{PGL}(2, \mathbb{C})$
is isomorphic to $S_4$ (`Equiv.Perm (Fin 4)`). -/
theorem kleinocta : Nonempty (stabSetPGL kleinESet ≃* Equiv.Perm (Fin 4)) := by
  refine equiv_perm_fin_four_of_le_card (Subgroup.map_subtype_le so3ToStab.range)
    kleinStab_card_le ?_
  have e₁ : kleinSO3Subgroup ≃* so3ToStab.range := MulEquiv.ofBijective so3ToStab.rangeRestrict
    ⟨fun _ _ h ↦ so3ToStab_injective (congrArg Subtype.val h), so3ToStab.rangeRestrict_surjective⟩
  have e₂ : (so3ToStab.range.map (stabSetPGL kleinESet).subtype) ≃* so3ToStab.range :=
    (Subgroup.equivMapOfInjective so3ToStab.range (stabSetPGL kleinESet).subtype
      Subtype.coe_injective).symm
  exact e₂.trans (e₁.symm.trans kleinSO3IsoSymm4)

/-- Explicit group isomorphism $\mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}}) \simeq^*
\mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 4)$. -/
noncomputable def kleinStabIsoSymm4 : stabSetPGL kleinESet ≃* Equiv.Perm (Fin 4) :=
  Classical.choice kleinocta

private lemma mat2_mul_eq (a b c d e f g h : GaussianInt) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) GaussianInt) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma pgl_gi_eq_one_iff {M : Matrix (Fin 2) (Fin 2) GaussianInt}
    (hM : GaussianInt.toComplex M.det ≠ 0) :
    RingHom.mapPGL GaussianInt.toComplex M hM = 1 ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 :=
  RingHom.mapPGL_eq_one_iff GaussianInt.toComplex GaussianInt.toComplex_injective M hM
private lemma pgl_gi_cube_eq_one {M : Matrix (Fin 2) (Fin 2) GaussianInt}
    (hM : GaussianInt.toComplex M.det ≠ 0)
    (h : (M * (M * M)) 0 1 = 0 ∧ (M * (M * M)) 1 0 = 0 ∧ (M * (M * M)) 0 0 = (M * (M * M)) 1 1) :
    (RingHom.mapPGL GaussianInt.toComplex M hM) ^ 3 = 1 := by
  rw [pow_three, RingHom.mapPGL_mul, RingHom.mapPGL_mul, pgl_gi_eq_one_iff]; exact h
private lemma pgl_gi_pow4_eq_one {M : Matrix (Fin 2) (Fin 2) GaussianInt}
    (hM : GaussianInt.toComplex M.det ≠ 0)
    (h : ((M * M) * (M * M)) 0 1 = 0 ∧ ((M * M) * (M * M)) 1 0 = 0 ∧
      ((M * M) * (M * M)) 0 0 = ((M * M) * (M * M)) 1 1) :
    (RingHom.mapPGL GaussianInt.toComplex M hM) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two, pow_two,
    RingHom.mapPGL_mul, RingHom.mapPGL_mul, pgl_gi_eq_one_iff]; exact h
private lemma bijective_of_orders {H : Type*} [Group H] (φ : H →* Equiv.Perm (Fin 4))
    (hφ : Function.Injective φ) {g₃ g₄ : H}
    (h₃1 : g₃ ≠ 1) (h₃3 : g₃ ^ 3 = 1) (h₄2 : g₄ ^ 2 ≠ 1) (h₄4 : g₄ ^ 4 = 1) :
    Function.Bijective φ :=
  ⟨hφ, MonoidHom.range_eq_top.mp (subgroup_perm_fin_four_eq_top_of_orders
    ⟨g₃, rfl⟩ (fun h ↦ h₃1 (hφ (h.trans (map_one _).symm))) (by rw [← map_pow, h₃3, map_one])
    ⟨g₄, rfl⟩ (fun h ↦ h₄2 (hφ (by rw [← map_pow] at h; exact h.trans (map_one _).symm)))
    (by rw [← map_pow, h₄4, map_one]))⟩

/-- The subgroup generated by $M_1$ and $M_2$ equals $\mathrm{Aut}_E(\mathbb{P}^1_{\mathbb{C}})$. -/
theorem kleinM_closure_eq_stab :
    Subgroup.closure ({⟨kleinM₁, kleinM₁_mem_stab⟩, ⟨kleinM₂, kleinM₂_mem_stab⟩} :
      Set (stabSetPGL kleinESet)) = ⊤ := by
  let m₁ : stabSetPGL kleinESet := ⟨kleinM₁, kleinM₁_mem_stab⟩
  let m₂ : stabSetPGL kleinESet := ⟨kleinM₂, kleinM₂_mem_stab⟩
  let H := Subgroup.closure ({m₁, m₂} : Set (stabSetPGL kleinESet))
  let g₃ : H := ⟨m₁ * m₂, H.mul_mem (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp))⟩
  let g₄ : H := ⟨m₁, Subgroup.subset_closure (by simp)⟩
  have h₃1 : g₃ ≠ 1 := fun h ↦ by
    have h1 : kleinM₁ * kleinM₂ = 1 := congrArg (fun x : H ↦ (x.1 : PGL(2, ℂ))) h
    rw [kleinM₁, kleinM₂, RingHom.mapPGL_mul, pgl_gi_eq_one_iff] at h1
    exact (by decide : ¬((kleinM₁MatG * kleinM₂MatG) 0 1 = 0 ∧ _ ∧ _)) h1
  have h₃3 : g₃ ^ 3 = 1 := Subtype.ext <| Subtype.ext <| by
    change (kleinM₁ * kleinM₂) ^ 3 = 1; rw [kleinM₁, kleinM₂, RingHom.mapPGL_mul]
    refine pgl_gi_cube_eq_one _ ?_
    dsimp [kleinM₁MatG, kleinM₂MatG]; rw [mat2_mul_eq, mat2_mul_eq, mat2_mul_eq]; decide
  have h₄2 : g₄ ^ 2 ≠ 1 := fun h ↦ by
    have h1 : kleinM₁ ^ 2 = 1 := congrArg (fun x : H ↦ (x.1 : PGL(2, ℂ))) h
    rw [kleinM₁, pow_two, RingHom.mapPGL_mul, pgl_gi_eq_one_iff] at h1
    exact (by decide : ¬((kleinM₁MatG * kleinM₁MatG) 0 1 = 0 ∧ _ ∧ _)) h1
  have h₄4 : g₄ ^ 4 = 1 := Subtype.ext <| Subtype.ext <| by
    change kleinM₁ ^ 4 = 1; rw [kleinM₁]; refine pgl_gi_pow4_eq_one _ ?_
    dsimp [kleinM₁MatG]; rw [mat2_mul_eq, mat2_mul_eq]; decide
  have hsurj := (bijective_of_orders (kleinStabIsoSymm4.toMonoidHom.comp H.subtype)
    (kleinStabIsoSymm4.injective.comp H.subtype_injective) h₃1 h₃3 h₄2 h₄4).2
  rw [eq_top_iff]; intro g _; obtain ⟨y, hy⟩ := hsurj (kleinStabIsoSymm4 g)
  exact (kleinStabIsoSymm4.injective hy) ▸ y.2

end SO3AndKleinocta

/-! ### 4. Corollary 3 (`Kleinary`) and Theorem `KS4` -/

section KleinaryAndKS4

/-- The subgroup of projective automorphisms `(L ⟶ L)` setwise preserving `S ∩ L`. -/
def projLineStab {K : Type*} [Field K] (L : ProjLine K) (S : Set (ℙ K (Fin 4 → K))) :
    Subgroup (L ⟶ L) where
  carrier := {f : L ⟶ L | ∀ P : ℙ K L.coe.submodule,
    Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _)
        (f.toEquiv P) ∈ S ↔
      Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _) P ∈ S}
  one_mem' _ := by simp
  mul_mem' {f g} hf hg P := (hg (f.toEquiv P)).trans (hf P)
  inv_mem' {f} hf P := by
    have h := hf ((inv f).toEquiv P); simpa [ProjLineHom.inv_toEquiv] using h.symm

/-- Characterization of membership in `projLineStab L S`. -/
@[simp] theorem mem_projLineStab_iff {K : Type*} [Field K] (L : ProjLine K)
    (S : Set (ℙ K (Fin 4 → K))) (f : L ⟶ L) :
    f ∈ projLineStab L S ↔ ∀ P : ℙ K L.coe.submodule,
      Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _)
        (f.toEquiv P) ∈ S ↔
      Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _) P ∈ S :=
  Iff.rfl

/-- `vertexGroupToPGL u` is a group isomorphism `(u.line ⟶ u.line) ≃* PGL(2, K)`. -/
noncomputable def vertexGroupEquivPGL {K : Type*} [Field K] (u : ParamLine K) :
    (u.line ⟶ u.line) ≃* PGL(2, K) := by
  classical
  refine MulEquiv.ofBijective (vertexGroupToPGL u) ⟨vertexGroupToPGL_injective u, fun γ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  let e' : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin g⁻¹)
  let e := u.basisEquiv.symm.trans (e'.trans u.basisEquiv)
  refine ⟨⟨Projectivization.mapEquiv e, ⟨e, rfl⟩⟩, ?_⟩
  rw [vertexGroupToPGL_apply, inv_eq_iff_eq_inv]
  apply eq_of_smul_eq_smul (α := OnePoint K); intro z; apply u.paramEquiv.injective
  rw [homToPGL_apply, ← map_inv, OnePoint.pglMk_smul, ParamLine.paramEquiv_def,
    Equiv.trans_apply, Equiv.trans_apply, OnePoint.equivProjectivization_smul]
  change Projectivization.mapEquiv e (Projectivization.mapEquiv u.basisEquiv
    (OnePoint.equivProjectivization K z)) = _
  rw [← Equiv.trans_apply, ← Projectivization.mapEquiv_trans,
    show u.basisEquiv.trans e = e'.trans u.basisEquiv by ext1 v; simp [e],
    Projectivization.mapEquiv_trans, Equiv.trans_apply]
  congr 1

/-- Evaluating `vertexGroupEquivPGL u f` gives `(homToPGL f)⁻¹`. -/
@[simp] theorem vertexGroupEquivPGL_apply {K : Type*} [Field K] (u : ParamLine K)
    (f : u.line ⟶ u.line) :
    vertexGroupEquivPGL u f = (homToPGL f)⁻¹ := by
  dsimp [vertexGroupEquivPGL]
  exact vertexGroupToPGL_apply u f

/-- `vertexGroupEquivPGL u` agrees pointwise with `vertexGroupToPGL u`. -/
theorem vertexGroupEquivPGL_eq_vertexGroupToPGL {K : Type*} [Field K] (u : ParamLine K)
    (f : u.line ⟶ u.line) :
    vertexGroupEquivPGL u f = vertexGroupToPGL u f := by
  dsimp [vertexGroupEquivPGL]; rfl

/-- `homToPGL` sends `(vertexGroupEquivPGL u).symm γ` to `γ⁻¹`. -/
@[simp] theorem homToPGL_vertexGroupEquivPGL_symm {K : Type*} [Field K] (u : ParamLine K)
    (γ : PGL(2, K)) :
    homToPGL ((vertexGroupEquivPGL u).symm γ) = γ⁻¹ := by
  have h := (vertexGroupEquivPGL u).apply_symm_apply γ
  rw [vertexGroupEquivPGL_apply, inv_eq_iff_eq_inv] at h
  exact h

private lemma klein_hom_mem_stab {i : Fin 10} (f : kleinLine i ⟶ kleinLine i)
    (hf : ∀ P : ℙ ℂ (kleinLine i).coe.submodule,
      Projectivization.map (kleinLine i).coe.submodule.subtype (Submodule.subtype_injective _)
        (f.toEquiv P) ∈ klein60Set ↔
      Projectivization.map (kleinLine i).coe.submodule.subtype (Submodule.subtype_injective _)
        P ∈ klein60Set) :
    vertexGroupToPGL (kleinParamLine i) f ∈ stabSetPGL kleinESet := by
  rw [mem_stabSetPGL_iff]; intro z
  have hfp := hf ((kleinParamLine i).paramEquiv ((homToPGL f)⁻¹ • z))
  rw [← homToPGL_apply f ((homToPGL f)⁻¹ • z), smul_inv_smul, kleinLine_inter_klein60Set,
    kleinLine_inter_klein60Set, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hfp
  rw [vertexGroupToPGL_apply]; exact hfp.symm

/-- **Corollary 3 (`Kleinary`)**: for every line `L ∈ kleinLineSet`, the projective stabilizer of
`L ∩ klein60Set` is isomorphic to $S_4$. -/
theorem kleinary (i : Fin 10) :
    Nonempty (projLineStab (kleinLine i) klein60Set ≃* Equiv.Perm (Fin 4)) := by
  let e₁ : projLineStab (kleinLine i) klein60Set ≃* stabSetPGL kleinESet :=
    { toFun := fun f ↦ ⟨vertexGroupEquivPGL (kleinParamLine i) f.1, klein_hom_mem_stab f.1 f.2⟩
      invFun := fun γ ↦ ⟨(vertexGroupEquivPGL (kleinParamLine i)).symm γ.1, fun P ↦ by
        obtain ⟨z, rfl⟩ := (kleinParamLine i).paramEquiv.surjective P
        have hhom : homToPGL ((vertexGroupEquivPGL (kleinParamLine i)).symm γ.1) = γ.1⁻¹ := by
          have h := (vertexGroupEquivPGL (kleinParamLine i)).apply_symm_apply γ.1
          change vertexGroupToPGL (kleinParamLine i) _ = γ.1 at h
          rwa [vertexGroupToPGL_apply, inv_eq_iff_eq_inv] at h
        rw [← homToPGL_apply, hhom, kleinLine_inter_klein60Set, kleinLine_inter_klein60Set,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact mem_stabSetPGL_iff.mp (inv_mem γ.2) z⟩
      left_inv := fun f ↦ Subtype.ext
        ((vertexGroupEquivPGL (kleinParamLine i)).symm_apply_apply f.1)
      right_inv := fun γ ↦ Subtype.ext
        ((vertexGroupEquivPGL (kleinParamLine i)).apply_symm_apply γ.1)
      map_mul' := fun f g ↦ Subtype.ext
        (map_mul (vertexGroupEquivPGL (kleinParamLine i)) f.1 g.1) }
  exact ⟨e₁.trans kleinStabIsoSymm4⟩

/-- Gaussian-integer $2 \times 2$ signature matrix for $\pi(L_a, L_b, L_c)$. -/
def kleinSigMatG (a b c : Fin 10) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  projSignatureMatrix (kleinMatG a 0) (kleinMatG a 1) (kleinMatG b 0) (kleinMatG b 1)
    (kleinMatG c 0) (kleinMatG c 1)
private lemma kleinParamLine_signatureMatrix (a b c : Fin 10) :
    (kleinParamLine a).signatureMatrix (kleinParamLine b) (kleinParamLine c) =
      (kleinSigMatG a b c).map GaussianInt.toComplex := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ParamLine.signatureMatrix_def, projSignatureMatrix_def, kleinSigMatG, kleinParamLine,
      det4_map]
private def isInEG (u v : GaussianInt) : Bool :=
  if v == 0 then u != 0
  else u == 0 || u == v || u == -v || u == kleinI * v || u == -kleinI * v
private lemma exists_of_isInEG {u v : GaussianInt} (h : isInEG u v = true) :
    ∃ k : Fin 6, u * (kleinEG k).2 = (kleinEG k).1 * v ∧ (u ≠ 0 ∨ v ≠ 0) := by
  dsimp only [isInEG] at h; split_ifs at h with hv0
  · exact ⟨0, by simp [kleinEG, beq_iff_eq.mp hv0], Or.inl (bne_iff_ne.mp h)⟩
  · have hv : v ≠ 0 := by simpa using hv0
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((h1 | h2) | h3) | h4) | h5
    exacts [⟨1, by simp [kleinEG, h1], Or.inr hv⟩, ⟨2, by simp [kleinEG, h2], Or.inr hv⟩,
      ⟨3, by simp [kleinEG, h3], Or.inr hv⟩, ⟨4, by simp [kleinEG, h4], Or.inr hv⟩,
      ⟨5, by simp [kleinEG, h5], Or.inr hv⟩]
private def matPreservesEG (m00 m01 m10 m11 : GaussianInt) : Bool :=
  isInEG m00 m10 && isInEG m01 m11 && isInEG (m00 + m01) (m10 + m11) &&
  isInEG (-m00 + m01) (-m10 + m11) && isInEG (kleinI * m00 + m01) (kleinI * m10 + m11) &&
  isInEG (-kleinI * m00 + m01) (-kleinI * m10 + m11)
private lemma exists_of_matPreservesEG {m00 m01 m10 m11 : GaussianInt}
    (h : matPreservesEG m00 m01 m10 m11 = true) (j : Fin 6) :
    ∃ k : Fin 6,
      (m00 * (kleinEG j).1 + m01 * (kleinEG j).2) * (kleinEG k).2 =
        (kleinEG k).1 * (m10 * (kleinEG j).1 + m11 * (kleinEG j).2) ∧
      ((m00 * (kleinEG j).1 + m01 * (kleinEG j).2) ≠ 0 ∨
        (m10 * (kleinEG j).1 + m11 * (kleinEG j).2) ≠ 0) := by
  dsimp only [matPreservesEG] at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  fin_cases j <;> [simpa [kleinEG] using exists_of_isInEG h0;
    simpa [kleinEG] using exists_of_isInEG h1;
    simpa [kleinEG] using exists_of_isInEG h2;
    simpa [kleinEG, sub_eq_add_neg] using exists_of_isInEG h3;
    simpa [kleinEG, mul_comm m00, mul_comm m10] using exists_of_isInEG h4;
    simpa [kleinEG, mul_comm m00, mul_comm m10] using exists_of_isInEG h5]
private def kleinBPlucker : Fin 10 → GaussianInt × GaussianInt × GaussianInt ×
    GaussianInt × GaussianInt × GaussianInt :=
  ![(1, 0, 0, 0, 0, 0), (-1, 0, kleinI, kleinI, 0, -1), (-1, -1, 0, 0, -1, -1),
    (-1, kleinI, 0, 0, -kleinI, -1), (-1, 1, 0, 0, 1, -1), (-1, -kleinI, 0, 0, kleinI, -1),
    (-1, 0, 1, -1, 0, -1), (0, 0, 0, 0, 0, 1), (-1, 0, -kleinI, -kleinI, 0, -1),
    (-1, 0, -1, 1, 0, -1)]
private lemma kleinBPlucker_eq : ∀ b : Fin 10,
    kleinBPlucker b =
      let b0 := kleinMatG b 0; let b1 := kleinMatG b 1
      (b0 2 * b1 3 - b0 3 * b1 2, b0 1 * b1 3 - b0 3 * b1 1, b0 1 * b1 2 - b0 2 * b1 1,
       b0 0 * b1 3 - b0 3 * b1 0, b0 0 * b1 2 - b0 2 * b1 0, b0 0 * b1 1 - b0 1 * b1 0) := by
  decide
private def evalPlucker (x y : Fin 4 → GaussianInt) (p : GaussianInt × GaussianInt ×
    GaussianInt × GaussianInt × GaussianInt × GaussianInt) : GaussianInt :=
  (x 0 * y 1 - x 1 * y 0) * p.1 - (x 0 * y 2 - x 2 * y 0) * p.2.1 +
  (x 0 * y 3 - x 3 * y 0) * p.2.2.1 + (x 1 * y 2 - x 2 * y 1) * p.2.2.2.1 -
  (x 1 * y 3 - x 3 * y 1) * p.2.2.2.2.1 + (x 2 * y 3 - x 3 * y 2) * p.2.2.2.2.2
private lemma evalPlucker_eq (x y : Fin 4 → GaussianInt) (b : Fin 10) :
    evalPlucker x y (kleinBPlucker b) = det4 x (kleinMatG b 0) (kleinMatG b 1) y := by
  rw [kleinBPlucker_eq b, ← det4G_eq]; rfl
private def checkTripleE (a b c : Fin 10) : Bool :=
  matPreservesEG
    (-evalPlucker (kleinMatG a 0) (kleinMatG c 1) (kleinBPlucker b))
    (-evalPlucker (kleinMatG a 1) (kleinMatG c 1) (kleinBPlucker b))
    (evalPlucker (kleinMatG a 0) (kleinMatG c 0) (kleinBPlucker b))
    (evalPlucker (kleinMatG a 1) (kleinMatG c 0) (kleinBPlucker b))
private def checkRowA (a : Fin 10) : Bool :=
  (List.finRange 10).all fun b ↦ (List.finRange 10).all fun c ↦
    if a != b && b != c && a < c then checkTripleE a b c else true
private lemma checkRowA_0 : checkRowA 0 = true := by decide
private lemma checkRowA_1 : checkRowA 1 = true := by decide
private lemma checkRowA_2 : checkRowA 2 = true := by decide
private lemma checkRowA_3 : checkRowA 3 = true := by decide
private lemma checkRowA_4 : checkRowA 4 = true := by decide
private lemma checkRowA_5 : checkRowA 5 = true := by decide
private lemma checkRowA_6 : checkRowA 6 = true := by decide
private lemma checkRowA_7 : checkRowA 7 = true := by decide
private lemma checkRowA_8 : checkRowA 8 = true := by decide
private lemma checkRowA_9 : checkRowA 9 = true := by decide
private lemma kleinESet_invariant_lt (a b c : Fin 10) (hab : a ≠ b) (hbc : b ≠ c) (hac : a < c) :
    (kleinParamLine a).signaturePGL (kleinParamLine b) (kleinParamLine c)
        (kleinLines_pairwise_skew a b hab) (kleinLines_pairwise_skew b c hbc) ∈
      stabSetPGL kleinESet := by
  refine mem_stabSetPGL_of_finite kleinESet_finite ?_; rintro _ ⟨j, rfl⟩
  have hsig : (kleinParamLine a).signaturePGL (kleinParamLine b) (kleinParamLine c)
      (kleinLines_pairwise_skew a b hab) (kleinLines_pairwise_skew b c hbc) =
      RingHom.mapPGL GaussianInt.toComplex (kleinSigMatG a b c) (by
        rw [RingHom.map_det GaussianInt.toComplex]
        change ((kleinSigMatG a b c).map GaussianInt.toComplex).det ≠ 0
        rw [← kleinParamLine_signatureMatrix]
        exact (signatureMatrix_det_ne_zero_iff _ _ _).mpr
          ⟨kleinLines_pairwise_skew a b hab, kleinLines_pairwise_skew b c hbc⟩) := by
    rw [ParamLine.signaturePGL_def, RingHom.mapPGL_def, pglOfMat_def]
    congr 1; exact Units.ext (kleinParamLine_signatureMatrix a b c)
  rw [hsig, kleinE, RingHom.mapPGL_smul_ptOfVec _ _ _ _ _
    (Or.elim (kleinEG_ne_zero j) (fun h ↦ Or.inl (gi_ne_zero h)) (fun h ↦ Or.inr (gi_ne_zero h)))]
  have hrow : checkRowA a = true := by
    fin_cases a; exacts [checkRowA_0, checkRowA_1, checkRowA_2, checkRowA_3, checkRowA_4,
      checkRowA_5, checkRowA_6, checkRowA_7, checkRowA_8, checkRowA_9]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hrow b (List.mem_finRange b))
    c (List.mem_finRange c)
  simp only [show (a != b && b != c && decide (a < c)) = true by simp [hab, hbc, hac],
    ↓reduceIte, checkTripleE, evalPlucker_eq] at hchk
  obtain ⟨k, hk, hnz⟩ := exists_of_matPreservesEG hchk j
  simp only [← show kleinSigMatG a b c 0 0 =
      -det4 (kleinMatG a 0) (kleinMatG b 0) (kleinMatG b 1) (kleinMatG c 1) by
      simp [kleinSigMatG, projSignatureMatrix_def],
    ← show kleinSigMatG a b c 0 1 =
      -det4 (kleinMatG a 1) (kleinMatG b 0) (kleinMatG b 1) (kleinMatG c 1) by
      simp [kleinSigMatG, projSignatureMatrix_def],
    ← show kleinSigMatG a b c 1 0 =
      det4 (kleinMatG a 0) (kleinMatG b 0) (kleinMatG b 1) (kleinMatG c 0) by
      simp [kleinSigMatG, projSignatureMatrix_def],
    ← show kleinSigMatG a b c 1 1 =
      det4 (kleinMatG a 1) (kleinMatG b 0) (kleinMatG b 1) (kleinMatG c 0) by
      simp [kleinSigMatG, projSignatureMatrix_def]] at hk hnz
  exact ⟨k, ((ptOfVec_eq_iff GaussianInt.toComplex GaussianInt.toComplex_injective
    hnz (kleinEG_ne_zero k)).mpr hk).symm⟩

/-- Every simple projection $\pi(L_a, L_b, L_c)$ ($a \neq b, b \neq c$) preserves $E$. -/
theorem kleinESet_invariant_simple (a b c : Fin 10) (hab : a ≠ b) (hbc : b ≠ c) :
    (kleinParamLine a).signaturePGL (kleinParamLine b) (kleinParamLine c)
        (kleinLines_pairwise_skew a b hab) (kleinLines_pairwise_skew b c hbc) ∈
      stabSetPGL kleinESet := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact kleinESet_invariant_lt a b c hab hbc hac
  · rw [← homToPGL_lineProjHom, lineProjHom_self, homToPGL_id]; exact one_mem _
  · have hinv : (kleinParamLine a).signaturePGL (kleinParamLine b) (kleinParamLine c)
        (kleinLines_pairwise_skew a b hab) (kleinLines_pairwise_skew b c hbc) =
        ((kleinParamLine c).signaturePGL (kleinParamLine b) (kleinParamLine a)
          (kleinLines_pairwise_skew c b hbc.symm)
          (kleinLines_pairwise_skew b a hab.symm))⁻¹ := by
      rw [← homToPGL_lineProjHom, ← homToPGL_lineProjHom, ← homToPGL_inv, lineProjHom_symm]
    rw [hinv]; exact inv_mem (kleinESet_invariant_lt c b a hbc.symm hab.symm hca)

private def kleinPreservingSubgroupoid : Subgroupoid (ProjLine ℂ) where
  arrows L₁ L₃ := {f : L₁ ⟶ L₃ | ∀ P : ℙ ℂ L₁.coe.submodule,
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        klein60Set ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _)
        (f.toEquiv P) ∈ klein60Set}
  inv {L₁ L₃} f hf P := by
    have h := hf ((inv f).toEquiv P); simpa [ProjLineHom.inv_toEquiv] using h.symm
  mul hf _ hg P := (hf P).trans (hg _)
private lemma kleinConfigSubgroupoid_le_preserving :
    lineConfigSubgroupoid kleinLineSet ≤ kleinPreservingSubgroupoid := by
  refine lineConfigSubgroupoid_le (fun L _ P ↦ by simp) ?_
  rintro L₁ L₂ L₃ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ h₁₂ h₂₃ P
  have hab : a ≠ b := fun h ↦ by subst h; exact h₁₂.ne rfl
  have hbc : b ≠ c := fun h ↦ by subst h; exact h₂₃.ne rfl
  obtain ⟨z, rfl⟩ := (kleinParamLine a).paramEquiv.surjective P
  rw [lineProjHom_paramEquiv, kleinLine_inter_klein60Set, kleinLine_inter_klein60Set,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (mem_stabSetPGL_iff.mp (kleinESet_invariant_simple a b c hab hbc) z).symm

/-- The explicit composition $\pi(L_2, L_3, L_0) \circ \pi(L_0, L_1, L_2)$ has signature
proportional to $\begin{pmatrix} 1 & -i \\ 1 & i \end{pmatrix}$ of order $3$ in
$\mathrm{PGL}(2, \mathbb{C})$. -/
theorem klein_gen3_signature :
    (kleinParamLine 2).signaturePGL (kleinParamLine 3) (kleinParamLine 0)
        (kleinLines_pairwise_skew 2 3 (by decide)) (kleinLines_pairwise_skew 3 0 (by decide)) *
      (kleinParamLine 0).signaturePGL (kleinParamLine 1) (kleinParamLine 2)
        (kleinLines_pairwise_skew 0 1 (by decide)) (kleinLines_pairwise_skew 1 2 (by decide)) =
      RingHom.mapPGL GaussianInt.toComplex !![1, -kleinI; 1, kleinI]
        (fun h ↦ absurd (GaussianInt.toComplex_eq_zero.mp h) (by decide)) := by
  have hmat : kleinSigMatG 2 3 0 * kleinSigMatG 0 1 2 =
      (-1 + kleinI) • (!![1, -kleinI; 1, kleinI] : Matrix (Fin 2) (Fin 2) GaussianInt) := by
    simp only [kleinSigMatG, projSignatureMatrix_def, ← det4G_eq]; decide
  rw [ParamLine.signaturePGL_def, ParamLine.signaturePGL_def, RingHom.mapPGL_def,
    ← pglOfMat_def, ← pglOfMat_def, pglOfMat_mul, pglOfMat_eq_iff]
  refine ⟨1 / GaussianInt.toComplex (-1 + kleinI),
    div_ne_zero one_ne_zero (gi_ne_zero (by decide)), ?_⟩
  have hmul : (kleinParamLine 2).signatureMatrix (kleinParamLine 3) (kleinParamLine 0) *
      (kleinParamLine 0).signatureMatrix (kleinParamLine 1) (kleinParamLine 2) =
      GaussianInt.toComplex (-1 + kleinI) •
        (!![1, -kleinI; 1, kleinI] : Matrix (Fin 2) (Fin 2) GaussianInt).map
          GaussianInt.toComplex := by
    rw [kleinParamLine_signatureMatrix, kleinParamLine_signatureMatrix, ← Matrix.map_mul, hmat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul]
  rw [hmul, smul_smul, one_div_mul_cancel (gi_ne_zero (by decide)), one_smul]

/-- The explicit composition $\pi(L_2, L_7, L_0) \circ \pi(L_0, L_1, L_2)$ has signature
$\begin{pmatrix} 1 & -i \\ -i & 1 \end{pmatrix}$ of order $4$ in
$\mathrm{PGL}(2, \mathbb{C})$. -/
theorem klein_gen4_signature :
    (kleinParamLine 2).signaturePGL (kleinParamLine 7) (kleinParamLine 0)
        (kleinLines_pairwise_skew 2 7 (by decide)) (kleinLines_pairwise_skew 7 0 (by decide)) *
      (kleinParamLine 0).signaturePGL (kleinParamLine 1) (kleinParamLine 2)
        (kleinLines_pairwise_skew 0 1 (by decide)) (kleinLines_pairwise_skew 1 2 (by decide)) =
      RingHom.mapPGL GaussianInt.toComplex !![1, -kleinI; -kleinI, 1]
        (fun h ↦ absurd (GaussianInt.toComplex_eq_zero.mp h) (by decide)) := by
  have hmat : kleinSigMatG 2 7 0 * kleinSigMatG 0 1 2 =
      (!![1, -kleinI; -kleinI, 1] : Matrix (Fin 2) (Fin 2) GaussianInt) := by
    simp only [kleinSigMatG, projSignatureMatrix_def, ← det4G_eq]; decide
  rw [ParamLine.signaturePGL_def, ParamLine.signaturePGL_def, RingHom.mapPGL_def,
    ← pglOfMat_def, ← pglOfMat_def, pglOfMat_mul]
  congr 1
  rw [kleinParamLine_signatureMatrix, kleinParamLine_signatureMatrix, ← Matrix.map_mul, hmat]

/-- The restricted configuration groupoid $(\mathcal{L}, \Pi^*)$ of the Klein configuration is
connected. -/
theorem kleinDistinctGroupoid_connected :
    IsConnectedGroupoid ↑(lineConfigDistinctSubgroupoid kleinLineSet).objs := by
  rw [isConnectedGroupoid_iff]; rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  obtain ⟨a, rfl⟩ := (mem_lineConfigDistinctSubgroupoid_objs_iff kleinLineSet L₁).mp hL₁
  obtain ⟨b, rfl⟩ := (mem_lineConfigDistinctSubgroupoid_objs_iff kleinLineSet L₂).mp hL₂
  by_cases hab : a = b
  · subst hab; exact ⟨𝟙 _⟩
  · let m : Fin 10 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
    have hma : a ≠ m := by fin_cases a <;> fin_cases b <;> decide
    have hmb : m ≠ b := by fin_cases a <;> fin_cases b <;> decide
    exact ⟨⟨lineProjHom (kleinLines_pairwise_skew a m hma) (kleinLines_pairwise_skew m b hmb),
      lineProjHom_mem_lineConfigDistinctSubgroupoid (ℒ := kleinLineSet) ⟨a, rfl⟩ ⟨m, rfl⟩
        ⟨b, rfl⟩ (kleinLines_pairwise_skew a m hma) (kleinLines_pairwise_skew m b hmb)
        (fun h ↦ hab (kleinLines_injective h))⟩⟩

/-- The configuration groupoid $(\mathcal{L}, \Pi)$ of the Klein configuration is connected. -/
theorem kleinGroupoid_connected :
    IsConnectedGroupoid ↑(lineConfigSubgroupoid kleinLineSet).objs := by
  rw [isConnectedGroupoid_iff]; rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  obtain ⟨a, rfl⟩ := (mem_lineConfigSubgroupoid_objs_iff kleinLineSet L₁).mp hL₁
  obtain ⟨b, rfl⟩ := (mem_lineConfigSubgroupoid_objs_iff kleinLineSet L₂).mp hL₂
  obtain ⟨f⟩ := isConnectedGroupoid_iff.mp kleinDistinctGroupoid_connected
    ⟨kleinLine a, (mem_lineConfigDistinctSubgroupoid_objs_iff kleinLineSet _).mpr ⟨a, rfl⟩⟩
    ⟨kleinLine b, (mem_lineConfigDistinctSubgroupoid_objs_iff kleinLineSet _).mpr ⟨b, rfl⟩⟩
  exact ⟨⟨f.1, (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le kleinLineSet) f.2⟩⟩

private theorem klein_vertexGroup_iso_symm4_of_le
    {S : Subgroupoid (ProjLine ℂ)} (hS : S ≤ lineConfigSubgroupoid kleinLineSet)
    (h₀ : kleinLine 0 ∈ S.objs)
    (hgen3 : lineProjHom (kleinLines_pairwise_skew 0 1 (by decide))
          (kleinLines_pairwise_skew 1 2 (by decide)) ≫
        lineProjHom (kleinLines_pairwise_skew 2 3 (by decide))
          (kleinLines_pairwise_skew 3 0 (by decide)) ∈ S.arrows (kleinLine 0) (kleinLine 0))
    (hgen4 : lineProjHom (kleinLines_pairwise_skew 0 1 (by decide))
          (kleinLines_pairwise_skew 1 2 (by decide)) ≫
        lineProjHom (kleinLines_pairwise_skew 2 7 (by decide))
          (kleinLines_pairwise_skew 7 0 (by decide)) ∈ S.arrows (kleinLine 0) (kleinLine 0)) :
    Nonempty (((⟨kleinLine 0, h₀⟩ : S.objs) ⟶ ⟨kleinLine 0, h₀⟩) ≃* Equiv.Perm (Fin 4)) := by
  let v₀ : S.objs := ⟨kleinLine 0, h₀⟩
  let toStab : (v₀ ⟶ v₀) →* stabSetPGL kleinESet :=
    { toFun := fun f ↦ ⟨vertexGroupToPGL (kleinParamLine 0) f.1,
        klein_hom_mem_stab f.1 (fun P ↦ ((Subgroupoid.le_iff _ _).mp
          (hS.trans kleinConfigSubgroupoid_le_preserving) f.2 P).symm)⟩
      map_one' := Subtype.ext (vertexGroupToPGL (kleinParamLine 0)).map_one
      map_mul' := fun f g ↦ Subtype.ext ((vertexGroupToPGL (kleinParamLine 0)).map_mul f.1 g.1) }
  let φ : (v₀ ⟶ v₀) →* Equiv.Perm (Fin 4) := kleinStabIsoSymm4.toMonoidHom.comp toStab
  let g₃ : (v₀ ⟶ v₀) := ⟨_, hgen3⟩; let g₄ : (v₀ ⟶ v₀) := ⟨_, hgen4⟩
  let M₃ : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, -kleinI; 1, kleinI]
  let M₄ : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, -kleinI; -kleinI, 1]
  have h3_val : (toStab g₃ : PGL(2, ℂ)) =
      (RingHom.mapPGL GaussianInt.toComplex M₃ (gi_ne_zero (by decide)))⁻¹ := by
    change vertexGroupToPGL (kleinParamLine 0) (lineProjHom _ _ ≫ lineProjHom _ _) = _
    rw [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom, homToPGL_lineProjHom,
      klein_gen3_signature]
  have h4_val : (toStab g₄ : PGL(2, ℂ)) =
      (RingHom.mapPGL GaussianInt.toComplex M₄ (gi_ne_zero (by decide)))⁻¹ := by
    change vertexGroupToPGL (kleinParamLine 0) (lineProjHom _ _ ≫ lineProjHom _ _) = _
    rw [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom, homToPGL_lineProjHom,
      klein_gen4_signature]
  have h₃1 : g₃ ≠ 1 := fun h ↦ by
    have h1 : (toStab g₃ : PGL(2, ℂ)) = 1 := by rw [h, map_one]; rfl
    rw [h3_val, inv_eq_one, pgl_gi_eq_one_iff] at h1
    exact (by decide : ¬(M₃ 0 1 = 0 ∧ _ ∧ _)) h1
  have h₃3 : g₃ ^ 3 = 1 := Subtype.ext <| vertexGroupToPGL_injective (kleinParamLine 0) <| by
    change (toStab (g₃ ^ 3)).1 = (toStab 1).1
    rw [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one, h3_val, inv_pow, inv_eq_one]
    refine pgl_gi_cube_eq_one _ ?_; dsimp only [M₃]; rw [mat2_mul_eq, mat2_mul_eq]; decide
  have h₄2 : g₄ ^ 2 ≠ 1 := fun h ↦ by
    have hpow : (toStab g₄ : PGL(2, ℂ)) ^ 2 = 1 :=
      congrArg (fun x : stabSetPGL kleinESet ↦ (x : PGL(2, ℂ)))
        (show toStab g₄ ^ 2 = 1 by rw [← map_pow, h, map_one])
    rw [h4_val, inv_pow, inv_eq_one, pow_two, RingHom.mapPGL_mul, pgl_gi_eq_one_iff] at hpow
    exact (by decide : ¬((M₄ * M₄) 0 1 = 0 ∧ _ ∧ _)) hpow
  have h₄4 : g₄ ^ 4 = 1 := Subtype.ext <| vertexGroupToPGL_injective (kleinParamLine 0) <| by
    change (toStab (g₄ ^ 4)).1 = (toStab 1).1
    rw [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one, h4_val, inv_pow, inv_eq_one]
    refine pgl_gi_pow4_eq_one _ ?_; dsimp only [M₄]; rw [mat2_mul_eq, mat2_mul_eq]; decide
  exact ⟨MulEquiv.ofBijective φ (bijective_of_orders φ
    (kleinStabIsoSymm4.injective.comp (fun _ _ hfg ↦ Subtype.ext
      (vertexGroupToPGL_injective (kleinParamLine 0) (congrArg Subtype.val hfg))))
    h₃1 h₃3 h₄2 h₄4)⟩
private lemma klein_distinct_loop (a b c : Fin 10) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    lineProjHom (kleinLines_pairwise_skew a b hab) (kleinLines_pairwise_skew b c hbc) ∈
      (lineConfigDistinctSubgroupoid kleinLineSet).arrows (kleinLine a) (kleinLine c) :=
  lineProjHom_mem_lineConfigDistinctSubgroupoid (ℒ := kleinLineSet) ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
    (kleinLines_pairwise_skew a b hab) (kleinLines_pairwise_skew b c hbc)
    (fun h ↦ hac (kleinLines_injective h))

/-- **Theorem `KS4` (distinct-triple groupoid $(\mathcal{L}, \Pi^*)$)**: the restricted Klein
configuration groupoid has vertex group $S_4$. -/
theorem ks4_distinct :
    HasGroupOfGroupoid ↑(lineConfigDistinctSubgroupoid kleinLineSet).objs (Equiv.Perm (Fin 4)) := by
  have h₀ : kleinLine 0 ∈ (lineConfigDistinctSubgroupoid kleinLineSet).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff kleinLineSet _).mpr ⟨0, rfl⟩
  obtain ⟨e⟩ := klein_vertexGroup_iso_symm4_of_le (lineConfigDistinctSubgroupoid_le kleinLineSet) h₀
    ((lineConfigDistinctSubgroupoid kleinLineSet).mul
      (klein_distinct_loop 0 1 2 (by decide) (by decide) (by decide))
      (klein_distinct_loop 2 3 0 (by decide) (by decide) (by decide)))
    ((lineConfigDistinctSubgroupoid kleinLineSet).mul
      (klein_distinct_loop 0 1 2 (by decide) (by decide) (by decide))
      (klein_distinct_loop 2 7 0 (by decide) (by decide) (by decide)))
  exact hasGroupOfGroupoid_of_isConnectedGroupoid
    kleinDistinctGroupoid_connected ⟨kleinLine 0, h₀⟩ e

/-- **Theorem `KS4`**: the Klein configuration groupoid $(\mathcal{L}, \Pi)$ has automorphism
group $\mathrm{Aut}_{(\mathcal{L}, \Pi)} \cong S_4$. -/
theorem ks4 :
    HasGroupOfGroupoid ↑(lineConfigSubgroupoid kleinLineSet).objs (Equiv.Perm (Fin 4)) := by
  have h₀ : kleinLine 0 ∈ (lineConfigSubgroupoid kleinLineSet).objs :=
    (mem_lineConfigSubgroupoid_objs_iff kleinLineSet _).mpr ⟨0, rfl⟩
  obtain ⟨e⟩ := klein_vertexGroup_iso_symm4_of_le le_rfl h₀
    ((lineConfigSubgroupoid kleinLineSet).mul
      ((Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le kleinLineSet)
        (klein_distinct_loop 0 1 2 (by decide) (by decide) (by decide)))
      ((Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le kleinLineSet)
        (klein_distinct_loop 2 3 0 (by decide) (by decide) (by decide))))
    ((lineConfigSubgroupoid kleinLineSet).mul
      ((Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le kleinLineSet)
        (klein_distinct_loop 0 1 2 (by decide) (by decide) (by decide)))
      ((Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le kleinLineSet)
        (klein_distinct_loop 2 7 0 (by decide) (by decide) (by decide))))
  exact hasGroupOfGroupoid_of_isConnectedGroupoid kleinGroupoid_connected ⟨kleinLine 0, h₀⟩ e

end KleinaryAndKS4

end Papers.arxiv_2511_05454
